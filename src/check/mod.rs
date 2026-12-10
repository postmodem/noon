//! Semantic checker: types, trust boundaries, policies, derives, mutations, styles, and views.

pub(crate) mod confine;
mod expr;
mod routes;
mod view;

use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet};

use crate::ast::{
    self, ColumnModifier, PolicyAction, PolicyAudience, PolicyEffect, StorageTier, TagTier,
};
use crate::diag::{Diagnostic, did_you_mean, empty_parens_decl_diag, empty_parens_variant_diag};
use crate::source::Span;
use crate::style;
use crate::tir::*;

pub fn check(program: ast::Program) -> Result<TirProgram, Vec<Diagnostic>> {
    let mut tir = TirProgram::empty(program);
    let mut errors = Vec::new();
    let items = std::mem::take(&mut tir.ast.items);

    collect_declarations(&mut tir, &items, &mut errors);
    check_consts(&mut tir, &items, &mut errors);
    validate_schemas(&mut tir, &items, &mut errors);
    style::check_styles(&mut tir, &items, &mut errors);
    check_predicates(&mut tir, &items, &mut errors);
    check_policies(&mut tir, &items, &mut errors);
    // Check shared pure functions first, then unified `query` + `derive` DAG
    // (which can infer return types), then `client function` and `server function`
    // (which can call `query`/`derive`), then transitive closure & effect-suffix rules.
    check_defs_for_tiers(&mut tir, &items, &[ast::DefTier::Shared], &mut errors);
    check_derives_and_queries(&mut tir, &items, &mut errors);
    check_defs_for_tiers(
        &mut tir,
        &items,
        &[ast::DefTier::Client, ast::DefTier::Server],
        &mut errors,
    );
    finalize_defs(&mut tir, &items, &mut errors);
    check_mutations(&mut tir, &items, &mut errors);
    check_server_actions(&mut tir, &items, &mut errors);
    check_seeds(&mut tir, &items, &mut errors);
    check_routes_and_views(&mut tir, &items, &mut errors);
    tir.ast.items = items;
    check_client_viewer_policy(&tir, &mut errors);
    confine::check_reveals(&mut tir, &mut errors);
    if errors.is_empty() {
        confine::check_flows(&mut tir, &mut errors);
    }

    if errors.is_empty() {
        Ok(tir)
    } else {
        Err(errors)
    }
}

pub(crate) fn reject_effect_suffix(ident: &ast::Ident, what: &str, errors: &mut Vec<Diagnostic>) {
    if ident.name.ends_with('?') || ident.name.ends_with('!') {
        let suffix = ident.name.chars().last().unwrap();
        errors.push(
            Diagnostic::new(
                format!("{what} `{}` cannot end in `{suffix}`", ident.name),
                ident.span,
            )
            .label("`?` and `!` suffixes are only valid on `predicate`, `function`, and built-in methods"),
        );
    }
}

fn collect_declarations(tir: &mut TirProgram, items: &[ast::Item], errors: &mut Vec<Diagnostic>) {
    let mut type_names: HashMap<String, Span> = HashMap::new();
    let mut value_names: HashMap<String, Span> = HashMap::new();

    let mut register_type = |name: &ast::Ident, errors: &mut Vec<Diagnostic>| -> bool {
        if is_reserved_pascal_name(&name.name) {
            errors.push(
                Diagnostic::new(
                    format!("cannot redeclare built-in name `{}`", name.name),
                    name.span,
                )
                .label("choose a different `PascalCase` name"),
            );
            return false;
        }
        if let Some(&prev) = type_names.get(&name.name) {
            errors.push(
                Diagnostic::new(format!("duplicate declaration `{}`", name.name), name.span)
                    .note("first declared here", prev),
            );
            return false;
        }
        type_names.insert(name.name.clone(), name.span);
        true
    };

    let mut register_value = |name: &ast::Ident, errors: &mut Vec<Diagnostic>| -> bool {
        if let Some(&prev) = value_names.get(&name.name) {
            errors.push(
                Diagnostic::new(format!("duplicate declaration `{}`", name.name), name.span)
                    .note("first declared here", prev),
            );
            return false;
        }
        value_names.insert(name.name.clone(), name.span);
        true
    };

    // Pass 1a: collect all names so forward references resolve cleanly.
    for item in items {
        match &item.kind {
            ast::ItemKind::Const(c) => {
                if register_value(&c.name, errors) {
                    let idx = tir.consts.len();
                    tir.consts.push(ConstInfo {
                        name: c.name.name.clone(),
                        ty: Ty::Error,
                        span: item.span,
                    });
                    tir.const_by_name.insert(c.name.name.clone(), idx);
                }
            }
            ast::ItemKind::Enum(e) => {
                if register_type(&e.name, errors) {
                    let idx = tir.enums.len();
                    let is_unit = e.variants.iter().all(|v| v.fields.is_empty());
                    tir.enums.push(EnumInfo {
                        name: e.name.name.clone(),
                        is_unit,
                        variants: Vec::new(),
                        span: item.span,
                    });
                    tir.enum_by_name.insert(e.name.name.clone(), idx);
                }
            }
            ast::ItemKind::Struct(s) => {
                if register_type(&s.name, errors) {
                    let idx = tir.structs.len();
                    tir.structs.push(StructInfo {
                        name: s.name.name.clone(),
                        fields: Vec::new(),
                        span: item.span,
                    });
                    tir.struct_by_name.insert(s.name.name.clone(), idx);
                }
            }
            ast::ItemKind::Scope(s) => {
                if crate::rir::is_reserved_table_name(&crate::rir::sql_table_name(&s.name.name)) {
                    errors.push(
                        Diagnostic::new(
                            format!("table name `{}` is reserved for system tables", s.name.name),
                            s.name.span,
                        )
                        .label("names mapping to `noon*` or `sqlite*` are reserved"),
                    );
                }
                if register_type(&s.name, errors) {
                    let idx = tir.scopes.len();
                    tir.scopes.push(ScopeInfo {
                        name: s.name.name.clone(),
                        columns: Vec::new(),
                        indexes: Vec::new(),
                        has_policy: s.policy.is_some(),
                        span: item.span,
                    });
                    tir.scope_by_name.insert(s.name.name.clone(), idx);
                }
            }
            ast::ItemKind::Entity(e) => {
                if crate::rir::is_reserved_table_name(&crate::rir::sql_table_name(&e.name.name)) {
                    errors.push(
                        Diagnostic::new(
                            format!("table name `{}` is reserved for system tables", e.name.name),
                            e.name.span,
                        )
                        .label("names mapping to `noon*` or `sqlite*` are reserved"),
                    );
                }
                if register_type(&e.name, errors) {
                    let idx = tir.entities.len();
                    tir.entities.push(EntityInfo {
                        name: e.name.name.clone(),
                        tier: e.tier,
                        scope: None,
                        columns: Vec::new(),
                        indexes: Vec::new(),
                        has_policy: e.policy.is_some(),
                        span: item.span,
                    });
                    tir.entity_by_name.insert(e.name.name.clone(), idx);
                }
            }
            ast::ItemKind::Component(c) => {
                if crate::rir::is_reserved_table_name(&crate::rir::sql_table_name(&c.name.name)) {
                    errors.push(
                        Diagnostic::new(
                            format!("table name `{}` is reserved for system tables", c.name.name),
                            c.name.span,
                        )
                        .label("names mapping to `noon*` or `sqlite*` are reserved"),
                    );
                }
                if register_type(&c.name, errors) {
                    let idx = tir.components.len();
                    tir.components.push(ComponentInfo {
                        name: c.name.name.clone(),
                        tier: c.tier,
                        target: TableRef::Scope(0),
                        columns: Vec::new(),
                        indexes: Vec::new(),
                        has_policy: c.policy.is_some(),
                        span: item.span,
                    });
                    tir.component_by_name.insert(c.name.name.clone(), idx);
                }
            }
            ast::ItemKind::Tag(t) => {
                if crate::rir::is_reserved_table_name(&crate::rir::sql_table_name(&t.name.name)) {
                    errors.push(
                        Diagnostic::new(
                            format!("table name `{}` is reserved for system tables", t.name.name),
                            t.name.span,
                        )
                        .label("names mapping to `noon*` or `sqlite*` are reserved"),
                    );
                }
                if register_type(&t.name, errors) {
                    let idx = tir.tags.len();
                    tir.tags.push(TagInfo {
                        name: t.name.name.clone(),
                        tier: t.tier,
                        target: TableRef::Scope(0),
                        has_policy: t.policy.is_some(),
                        span: item.span,
                    });
                    tir.tag_by_name.insert(t.name.name.clone(), idx);
                }
            }
            ast::ItemKind::ClientResource(r) => {
                if register_type(&r.name, errors) {
                    let idx = tir.client_resources.len();
                    tir.client_resources.push(ClientResourceInfo {
                        name: r.name.name.clone(),
                        fields: Vec::new(),
                        span: item.span,
                    });
                    tir.client_resource_by_name.insert(r.name.name.clone(), idx);
                }
            }
            ast::ItemKind::Predicate(p) => {
                if register_value(&p.name, errors) {
                    let idx = tir.predicates.len();
                    tir.predicates.push(PredicateInfo {
                        name: p.name.name.clone(),
                        params: Vec::new(),
                        read_tables: HashSet::new(),
                        read_columns: BTreeMap::new(),
                        called_defs: BTreeSet::new(),
                        called_queries: BTreeSet::new(),
                        span: item.span,
                    });
                    tir.predicate_by_name.insert(p.name.name.clone(), idx);
                }
            }
            ast::ItemKind::Derive(d) => {
                if register_type(&d.name, errors) {
                    let idx = tir.derives.len();
                    tir.derives.push(DeriveInfo {
                        name: d.name.name.clone(),
                        kind: DeriveKind::Compute,
                        params: Vec::new(),
                        ret: Ty::Error,
                        deps: Vec::new(),
                        reads_tables: HashSet::new(),
                        direct_read_tables: HashSet::new(),
                        read_columns: BTreeMap::new(),
                        called_defs: BTreeSet::new(),
                        called_queries: BTreeSet::new(),
                        uses_viewer: false,
                        uses_client: false,
                        span: item.span,
                    });
                    tir.derive_by_name.insert(d.name.name.clone(), idx);
                }
            }
            ast::ItemKind::Query(q) => {
                if register_type(&q.name, errors) {
                    let idx = tir.derives.len();
                    tir.derives.push(DeriveInfo {
                        name: q.name.name.clone(),
                        kind: DeriveKind::Relational,
                        params: Vec::new(),
                        ret: Ty::Error,
                        deps: Vec::new(),
                        reads_tables: HashSet::new(),
                        direct_read_tables: HashSet::new(),
                        read_columns: BTreeMap::new(),
                        called_defs: BTreeSet::new(),
                        called_queries: BTreeSet::new(),
                        uses_viewer: false,
                        uses_client: false,
                        span: item.span,
                    });
                    tir.derive_by_name.insert(q.name.name.clone(), idx);
                }
            }
            ast::ItemKind::Def(d) => {
                if register_value(&d.name, errors) {
                    let idx = tir.defs.len();
                    tir.defs.push(DefInfo {
                        name: d.name.name.clone(),
                        tier: d.tier,
                        params: Vec::new(),
                        ret: Ty::Unit,
                        read_tables: HashSet::new(),
                        read_columns: BTreeMap::new(),
                        writes_tables: BTreeSet::new(),
                        called_defs: BTreeSet::new(),
                        called_queries: BTreeSet::new(),
                        uses_password_hash: false,
                        uses_password_verify: false,
                        uses_session: false,
                        uses_viewer: false,
                        uses_despawn: false,
                        mutates_non_local: false,
                        reads_db_or_crypto_or_session: false,
                        span: item.span,
                    });
                    tir.def_by_name.insert(d.name.name.clone(), idx);
                }
            }
            ast::ItemKind::Mutation(m) => {
                if register_type(&m.name, errors) {
                    let idx = tir.mutations.len();
                    tir.mutations.push(MutationInfo {
                        name: m.name.name.clone(),
                        params: Vec::new(),
                        ret: Ty::Unit,
                        span: item.span,
                    });
                    tir.mutation_by_name.insert(m.name.name.clone(), idx);
                }
            }
            ast::ItemKind::ServerAction(a) => {
                if register_type(&a.name, errors) {
                    let idx = tir.server_actions.len();
                    tir.server_actions.push(ServerActionInfo {
                        name: a.name.name.clone(),
                        params: Vec::new(),
                        ret: Ty::Unit,
                        has_policy: false,
                        allows_viewer_required: false,
                        uses_password: false,
                        uses_session: false,
                        called_defs: BTreeSet::new(),
                        reveals: Vec::new(),
                        verify_reveals: Vec::new(),
                        span: item.span,
                    });
                    tir.server_action_by_name.insert(a.name.name.clone(), idx);
                }
            }
            ast::ItemKind::Seed(s) => {
                if register_type(&s.name, errors) {
                    let idx = tir.seeds.len();
                    tir.seeds.push(SeedInfo {
                        name: s.name.name.clone(),
                        is_bootstrap: s.is_bootstrap,
                        params: Vec::new(),
                        ret: Ty::Unit,
                        applies: BTreeSet::new(),
                        direct_writes: BTreeSet::new(),
                        transitive_writes: BTreeSet::new(),
                        uses_password_hash_direct: false,
                        uses_password_hash_via: BTreeSet::new(),
                        may_hash: false,
                        may_write: false,
                        span: item.span,
                    });
                    tir.seed_by_name.insert(s.name.name.clone(), idx);
                }
            }
            ast::ItemKind::View(v) => {
                if crate::parser::is_view_element_name(&v.name.name) {
                    errors.push(
                        Diagnostic::new(
                            format!("cannot redeclare built-in view element `{}`", v.name.name),
                            v.name.span,
                        )
                        .label("choose a different `view` name"),
                    );
                } else if register_type(&v.name, errors) {
                    let idx = tir.views.len();
                    tir.views.push(ViewInfo {
                        name: v.name.name.clone(),
                        params: Vec::new(),
                        called_views: HashSet::new(),
                        called_derives: HashSet::new(),
                        called_queries: BTreeSet::new(),
                        called_defs: BTreeSet::new(),
                        read_tables: HashSet::new(),
                        direct_read_tables: HashSet::new(),
                        read_columns: BTreeMap::new(),
                        span: item.span,
                    });
                    tir.view_by_name.insert(v.name.name.clone(), idx);
                }
            }
            ast::ItemKind::Auth(_)
            | ast::ItemKind::Policy(_)
            | ast::ItemKind::Theme(_)
            | ast::ItemKind::Page(_)
            | ast::ItemKind::Style(_)
            | ast::ItemKind::Route(_) => {}
        }
    }

    // Pass 1b: resolve signatures, field types, scopes, component/tag targets, and `auth`.
    let mut auth_span: Option<Span> = None;
    for item in items {
        match &item.kind {
            ast::ItemKind::Enum(e) => {
                if let Some(&idx) = tir.enum_by_name.get(&e.name.name) {
                    if e.variants.is_empty() {
                        errors.push(
                            Diagnostic::new(
                                format!("enum `{}` has no variants", e.name.name),
                                item.span,
                            )
                            .label("declare at least one `PascalCase` variant"),
                        );
                    }
                    if tir.enums[idx].is_unit && e.variants.len() > 256 {
                        errors.push(Diagnostic::new(
                            format!("unit enum `{}` exceeds 256 variants", e.name.name),
                            item.span,
                        ));
                    }
                    let mut seen_v = HashSet::new();
                    let mut variants = Vec::new();
                    for v in &e.variants {
                        if let Some(ep) = v.empty_parens {
                            errors.push(empty_parens_decl_diag(
                                "unit enum variant",
                                &v.name.name,
                                ep,
                            ));
                        }
                        if !seen_v.insert(v.name.name.clone()) {
                            errors.push(Diagnostic::new(
                                format!("duplicate variant `{}` in `{}`", v.name.name, e.name.name),
                                v.name.span,
                            ));
                        }
                        let mut seen_f = HashSet::new();
                        let mut fields = Vec::new();
                        for f in &v.fields {
                            reject_effect_suffix(&f.name, "enum variant field", errors);
                            if !seen_f.insert(f.name.name.clone()) {
                                errors.push(Diagnostic::new(
                                    format!("duplicate field `{}`", f.name.name),
                                    f.name.span,
                                ));
                            }
                            let ty = resolve_type(tir, &f.ty, errors);
                            fields.push((f.name.name.clone(), ty, f.default.is_some()));
                        }
                        variants.push(EnumVariantInfo {
                            name: v.name.name.clone(),
                            fields,
                            span: v.span,
                        });
                    }
                    tir.enums[idx].variants = variants;
                }
            }
            ast::ItemKind::Struct(s) => {
                if let Some(&idx) = tir.struct_by_name.get(&s.name.name) {
                    let mut seen = HashSet::new();
                    let mut fields = Vec::new();
                    for f in &s.fields {
                        reject_effect_suffix(&f.name, "struct field", errors);
                        if !seen.insert(f.name.name.clone()) {
                            errors.push(Diagnostic::new(
                                format!("duplicate field `{}` in `{}`", f.name.name, s.name.name),
                                f.name.span,
                            ));
                        }
                        let ty = resolve_type(tir, &f.ty, errors);
                        fields.push((f.name.name.clone(), ty, f.default.is_some()));
                    }
                    tir.structs[idx].fields = fields;
                }
            }
            ast::ItemKind::Auth(a) => {
                if let Some(prev) = auth_span {
                    errors.push(
                        Diagnostic::new("duplicate `auth` declaration", item.span)
                            .label("only one `auth <UserEntity>` declaration is allowed")
                            .note("first declared here", prev),
                    );
                    continue;
                }
                auth_span = Some(item.span);
                match tir.entity_by_name.get(&a.entity.name).copied() {
                    Some(idx) => {
                        let ent = &tir.entities[idx];
                        if ent.tier != StorageTier::Synced {
                            errors.push(
                                Diagnostic::new(
                                    format!(
                                        "`auth` entity `{}` must be a `synced entity`",
                                        a.entity.name
                                    ),
                                    a.entity.span,
                                )
                                .label("declare it as `synced entity`"),
                            );
                        }
                        tir.auth_user = Some(idx);
                    }
                    None => {
                        errors.push(
                            Diagnostic::new(
                                format!("unknown `auth` entity `{}`", a.entity.name),
                                a.entity.span,
                            )
                            .label("`auth` must reference a global `synced entity`"),
                        );
                    }
                }
            }
            ast::ItemKind::Scope(s) => {
                if let Some(&idx) = tir.scope_by_name.get(&s.name.name) {
                    let cols = resolve_columns(tir, &s.columns, StorageTier::Synced, errors);
                    let idxs = resolve_indexes(&s.name.name, &s.indexes, &cols, false, errors);
                    tir.scopes[idx].columns = cols;
                    tir.scopes[idx].indexes = idxs;
                }
            }
            ast::ItemKind::Entity(e) => {
                if let Some(&idx) = tir.entity_by_name.get(&e.name.name) {
                    let scope = if let Some(sc) = &e.scope {
                        if e.tier == StorageTier::Server {
                            errors.push(
                                Diagnostic::new(
                                    format!(
                                        "`server entity {}` cannot be scoped `in {}`",
                                        e.name.name, sc.name
                                    ),
                                    sc.span,
                                )
                                .label(
                                    "only `synced entity` declarations can live inside a `scope`",
                                ),
                            );
                            None
                        } else if let Some(&sc_idx) = tir.scope_by_name.get(&sc.name) {
                            Some(sc_idx)
                        } else {
                            errors.push(
                                Diagnostic::new(format!("unknown scope `{}`", sc.name), sc.span)
                                    .label("declare it with `scope Name { ... }`"),
                            );
                            None
                        }
                    } else {
                        None
                    };
                    let cols = resolve_columns(tir, &e.columns, e.tier, errors);
                    let idxs =
                        resolve_indexes(&e.name.name, &e.indexes, &cols, scope.is_some(), errors);
                    tir.entities[idx].scope = scope;
                    tir.entities[idx].columns = cols;
                    tir.entities[idx].indexes = idxs;
                }
            }
            ast::ItemKind::Component(c) => {
                if let Some(&idx) = tir.component_by_name.get(&c.name.name) {
                    if let Some(target) = resolve_attachment_target(
                        tir,
                        &c.target,
                        c.tier == StorageTier::Server,
                        errors,
                    ) {
                        tir.components[idx].target = target;
                    }
                    let cols = resolve_columns(tir, &c.columns, c.tier, errors);
                    let idxs = resolve_indexes(&c.name.name, &c.indexes, &cols, false, errors);
                    tir.components[idx].columns = cols;
                    tir.components[idx].indexes = idxs;
                }
            }
            ast::ItemKind::Tag(t) => {
                if let Some(&idx) = tir.tag_by_name.get(&t.name.name)
                    && let Some(target) = resolve_attachment_target(tir, &t.target, false, errors)
                {
                    tir.tags[idx].target = target;
                }
            }
            ast::ItemKind::ClientResource(r) => {
                if let Some(&idx) = tir.client_resource_by_name.get(&r.name.name) {
                    let mut seen = HashSet::new();
                    let mut fields = Vec::new();
                    for f in &r.fields {
                        reject_effect_suffix(&f.name, "client resource field", errors);
                        if !seen.insert(f.name.name.clone()) {
                            errors.push(Diagnostic::new(
                                format!("duplicate field `{}` in `{}`", f.name.name, r.name.name),
                                f.name.span,
                            ));
                        }
                        if f.default.is_none() {
                            errors.push(
                                Diagnostic::new(
                                    format!(
                                        "client resource field `{}.{}` requires a default value",
                                        r.name.name, f.name.name
                                    ),
                                    f.span,
                                )
                                .label("add `= <default>`"),
                            );
                        }
                        let ty = resolve_type(tir, &f.ty, errors);
                        fields.push((f.name.name.clone(), ty));
                    }
                    tir.client_resources[idx].fields = fields;
                }
            }
            ast::ItemKind::Predicate(p) => {
                if p.name.name.ends_with('!') {
                    errors.push(
                        Diagnostic::new(
                            format!("predicate `{}` cannot end in `!`", p.name.name),
                            p.name.span,
                        )
                        .label("predicates are read-only; use trailing `?` instead of `!`"),
                    );
                } else if !p.name.name.ends_with('?') {
                    errors.push(
                        Diagnostic::new(
                            format!("predicate `{}` must end in `?`", p.name.name),
                            p.name.span,
                        )
                        .label("add trailing `?` to read-only `Bool`-returning predicate"),
                    );
                }
                if let Some(ret_ty) = &p.ret {
                    errors.push(
                        Diagnostic::new(
                            format!("`predicate {}` cannot declare a return type", p.name.name),
                            ret_ty.span,
                        )
                        .label("`predicate` always returns `Bool`; omit `-> Bool`"),
                    );
                }
                if let Some(&idx) = tir.predicate_by_name.get(&p.name.name) {
                    let params = resolve_params(tir, &p.params, errors);
                    tir.predicates[idx].params = params;
                }
            }
            ast::ItemKind::Derive(d) => {
                if let Some(&idx) = tir.derive_by_name.get(&d.name.name) {
                    let params = resolve_params(tir, &d.params, errors);
                    let ret = d
                        .ret
                        .as_ref()
                        .map(|t| resolve_type(tir, t, errors))
                        .unwrap_or(Ty::Error);
                    tir.derives[idx].params = params;
                    tir.derives[idx].ret = ret;
                }
            }
            ast::ItemKind::Query(q) => {
                if let Some(&idx) = tir.derive_by_name.get(&q.name.name) {
                    let params = resolve_params(tir, &q.params, errors);
                    let ret = q
                        .ret
                        .as_ref()
                        .map(|t| resolve_type(tir, t, errors))
                        .unwrap_or(Ty::Error);
                    tir.derives[idx].params = params;
                    tir.derives[idx].ret = ret;
                }
            }
            ast::ItemKind::Def(d) => {
                if let Some(&idx) = tir.def_by_name.get(&d.name.name) {
                    let params = resolve_params(tir, &d.params, errors);
                    let ret = d
                        .ret
                        .as_ref()
                        .map(|t| resolve_type(tir, t, errors))
                        .unwrap_or(Ty::Unit);
                    tir.defs[idx].params = params;
                    tir.defs[idx].ret = ret;
                }
            }
            ast::ItemKind::Mutation(m) => {
                if let Some(ret_ty) = &m.ret {
                    errors.push(
                        Diagnostic::new(
                            format!("`mutation {}` cannot declare a return type", m.name.name),
                            ret_ty.span,
                        )
                        .label("mutations do not return values to callers; omit `-> ...`"),
                    );
                }
                if let Some(&idx) = tir.mutation_by_name.get(&m.name.name) {
                    let params = resolve_params(tir, &m.params, errors);
                    tir.mutations[idx].params = params;
                    tir.mutations[idx].ret = Ty::Unit;
                }
            }
            ast::ItemKind::ServerAction(a) => {
                if let Some(&idx) = tir.server_action_by_name.get(&a.name.name) {
                    let params = resolve_params(tir, &a.params, errors);
                    let ret = a
                        .ret
                        .as_ref()
                        .map(|t| resolve_type(tir, t, errors))
                        .unwrap_or(Ty::Unit);
                    tir.server_actions[idx].params = params;
                    tir.server_actions[idx].ret = ret;
                }
            }
            ast::ItemKind::Seed(s) => {
                if let Some(&idx) = tir.seed_by_name.get(&s.name.name) {
                    let mut seen = HashSet::new();
                    let mut params = Vec::new();
                    for p in &s.params {
                        reject_effect_suffix(&p.name, "parameter", errors);
                        if !seen.insert(p.name.name.clone()) {
                            errors.push(Diagnostic::new(
                                format!("duplicate parameter `{}`", p.name.name),
                                p.name.span,
                            ));
                        }
                        let ty = resolve_type(tir, &p.ty, errors);
                        params.push((p.name.name.clone(), ty, false));
                    }
                    let ret = s
                        .ret
                        .as_ref()
                        .map(|t| resolve_type(tir, t, errors))
                        .unwrap_or(Ty::Unit);
                    tir.seeds[idx].params = params;
                    tir.seeds[idx].ret = ret;
                }
            }
            ast::ItemKind::View(v) => {
                if let Some(ep) = v.empty_parens {
                    errors.push(empty_parens_decl_diag(
                        "zero-parameter `view`",
                        &v.name.name,
                        ep,
                    ));
                }
                if let Some(&idx) = tir.view_by_name.get(&v.name.name) {
                    let params = resolve_params(tir, &v.params, errors);
                    tir.views[idx].params = params;
                }
            }
            ast::ItemKind::Const(_)
            | ast::ItemKind::Policy(_)
            | ast::ItemKind::Theme(_)
            | ast::ItemKind::Page(_)
            | ast::ItemKind::Style(_)
            | ast::ItemKind::Route(_) => {}
        }
    }

    // Pass 1c: bind top-level `policy Target` declarations to their targets (order-independent).
    for item in items {
        if let ast::ItemKind::Policy(pol) = &item.kind {
            let tname = &pol.target.name;
            let resolved = if let Some(&idx) = tir.scope_by_name.get(tname) {
                Some(PolicyTarget::Scope(idx))
            } else if let Some(&idx) = tir.entity_by_name.get(tname) {
                if tir.entities[idx].tier == StorageTier::Server {
                    errors.push(
                        Diagnostic::new(
                            format!("`server entity {tname}` cannot have a `policy` declaration"),
                            pol.target.span,
                        )
                        .label("server entities are never client-readable"),
                    );
                    None
                } else {
                    Some(PolicyTarget::Entity(idx))
                }
            } else if let Some(&idx) = tir.component_by_name.get(tname) {
                if tir.components[idx].tier == StorageTier::Server {
                    errors.push(
                        Diagnostic::new(
                            format!(
                                "`server component {tname}` cannot have a `policy` declaration"
                            ),
                            pol.target.span,
                        )
                        .label("server components are never client-readable"),
                    );
                    None
                } else {
                    Some(PolicyTarget::Component(idx))
                }
            } else if let Some(&idx) = tir.tag_by_name.get(tname) {
                if tir.tags[idx].tier == TagTier::Client {
                    errors.push(
                        Diagnostic::new(
                            format!("`client tag {tname}` cannot have a `policy` declaration"),
                            pol.target.span,
                        )
                        .label("client tags exist only on the client"),
                    );
                    None
                } else {
                    Some(PolicyTarget::Tag(idx))
                }
            } else if let Some(&idx) = tir.derive_by_name.get(tname) {
                if tir.derives[idx].kind == DeriveKind::Relational {
                    errors.push(
                        Diagnostic::new(
                            format!("`policy` is not allowed on `query` `{tname}`"),
                            pol.target.span,
                        )
                        .label("queries inherit the policies of the tables they read; declare policies on those tables instead"),
                    );
                } else {
                    errors.push(
                        Diagnostic::new(
                            format!("`policy` is not allowed on `derive` `{tname}`"),
                            pol.target.span,
                        )
                        .label("policies target a `scope`, `synced entity`, `synced component`, `synced tag`, or `server action`"),
                    );
                }
                None
            } else if let Some(&idx) = tir.server_action_by_name.get(tname) {
                Some(PolicyTarget::ServerAction(idx))
            } else {
                errors.push(
                    Diagnostic::new(format!("unknown policy target `{tname}`"), pol.target.span)
                        .label("policies target a `scope`, `synced entity`, `synced component`, `synced tag`, or `server action`"),
                );
                None
            };

            if let Some(target) = resolved {
                if let Some(prev) = tir.policies.get(&target) {
                    errors.push(
                        Diagnostic::new(
                            format!("duplicate `policy {tname}` declaration"),
                            pol.span,
                        )
                        .label("combine all rules into a single `policy` declaration")
                        .note("first `policy` declared here", prev.span),
                    );
                } else {
                    match target {
                        PolicyTarget::Scope(i) => tir.scopes[i].has_policy = true,
                        PolicyTarget::Entity(i) => tir.entities[i].has_policy = true,
                        PolicyTarget::Component(i) => tir.components[i].has_policy = true,
                        PolicyTarget::Tag(i) => tir.tags[i].has_policy = true,
                        PolicyTarget::Query(_) => {}
                        PolicyTarget::ServerAction(i) => {
                            tir.server_actions[i].has_policy = true;
                            let has_viewer_allow = pol.rules.iter().any(|r| {
                                r.effect == PolicyEffect::Allow
                                    && r.audience == PolicyAudience::User
                                    && r.actions.contains(&PolicyAction::Call)
                            });
                            let has_public_rule = pol
                                .rules
                                .iter()
                                .any(|r| r.audience == PolicyAudience::Public);
                            tir.server_actions[i].allows_viewer_required =
                                has_viewer_allow && !has_public_rule;
                        }
                    }
                    tir.policies.insert(target, pol.clone());
                }
            }
        }
    }

    // Check `auth` entity is global (not scoped).
    if let Some(auth_idx) = tir.auth_user
        && tir.entities[auth_idx].scope.is_some()
    {
        let ent = &tir.entities[auth_idx];
        errors.push(
            Diagnostic::new(
                format!("`auth` entity `{}` cannot belong to a `scope`", ent.name),
                ent.span,
            )
            .label("declare the `auth` user entity as a global `synced entity`"),
        );
    }
}

fn check_synced_column_types(
    tir: &TirProgram,
    table_name: &str,
    ast_cols: &[ast::ColumnDecl],
    cols: &[ColumnInfo],
    errors: &mut Vec<Diagnostic>,
) {
    for (ast_c, col) in ast_cols.iter().zip(cols.iter()) {
        if col.modifier != ColumnModifier::Server
            && !col.ty.is_error()
            && is_server_only_type(tir, &col.ty)
        {
            errors.push(
                Diagnostic::new(
                    format!(
                        "synced column `{table_name}.{}` cannot use server-only type `{}`",
                        col.name,
                        col.ty.display(tir)
                    ),
                    ast_c.ty.span,
                )
                .label("mark the column `server` or use a synced type"),
            );
        }
    }
}

fn validate_schemas(tir: &mut TirProgram, items: &[ast::Item], errors: &mut Vec<Diagnostic>) {
    for s in &tir.scopes {
        if !s.has_policy {
            errors.push(
                Diagnostic::new(
                    format!("`scope {}` requires a `policy` declaration", s.name),
                    s.span,
                )
                .label(format!(
                    "add top-level `policy {} {{ ... }}` (all scopes are default-deny)",
                    s.name
                )),
            );
        }
    }
    for e in &tir.entities {
        if e.tier == StorageTier::Synced && e.scope.is_none() && !e.has_policy {
            errors.push(
                Diagnostic::new(
                    format!(
                        "global `synced entity {}` requires a `policy` declaration",
                        e.name
                    ),
                    e.span,
                )
                .label(format!(
                    "add top-level `policy {} {{ ... }}` or scope the entity with `in Scope`",
                    e.name
                )),
            );
        }
    }
    for a in &tir.server_actions {
        if !a.has_policy {
            errors.push(
                Diagnostic::new(
                    format!(
                        "`server action {}` requires a `policy {}` declaration",
                        a.name, a.name
                    ),
                    a.span,
                )
                .label(format!(
                    "add `policy {}` with `allow [Action::Call] for ...`",
                    a.name
                )),
            );
        }
    }

    // Validate column default expressions and tier boundaries.
    for item in items {
        match &item.kind {
            ast::ItemKind::Scope(s) => {
                if let Some(&idx) = tir.scope_by_name.get(&s.name.name) {
                    let cols = tir.scopes[idx].columns.clone();
                    check_synced_column_types(tir, &s.name.name, &s.columns, &cols, errors);
                    check_column_defaults(tir, &s.columns, &cols, errors);
                }
            }
            ast::ItemKind::Entity(e) => {
                if let Some(&idx) = tir.entity_by_name.get(&e.name.name) {
                    let cols = tir.entities[idx].columns.clone();
                    if tir.entities[idx].tier == StorageTier::Synced {
                        check_synced_column_types(tir, &e.name.name, &e.columns, &cols, errors);
                    }
                    check_column_defaults(tir, &e.columns, &cols, errors);
                }
            }
            ast::ItemKind::Component(c) => {
                if let Some(&idx) = tir.component_by_name.get(&c.name.name) {
                    let cols = tir.components[idx].columns.clone();
                    if tir.components[idx].tier == StorageTier::Synced {
                        check_synced_column_types(tir, &c.name.name, &c.columns, &cols, errors);
                    }
                    check_column_defaults(tir, &c.columns, &cols, errors);
                }
            }
            ast::ItemKind::ClientResource(r) => {
                if let Some(&idx) = tir.client_resource_by_name.get(&r.name.name) {
                    let fields = tir.client_resources[idx].fields.clone();
                    for (ast_f, (fname, ty)) in r.fields.iter().zip(fields.iter()) {
                        if !ty.is_error() && is_server_only_type(tir, ty) {
                            errors.push(
                                Diagnostic::new(
                                    format!(
                                        "client resource field `{}.{fname}` cannot use server-only type `{}`",
                                        r.name.name,
                                        ty.display(tir)
                                    ),
                                    ast_f.ty.span,
                                )
                                .label("client resources cannot store server-only types"),
                            );
                        }
                        if !ty.is_error()
                            && let Some(offender) = contains_regex_or_match_type(tir, ty)
                        {
                            errors.push(
                                Diagnostic::new(
                                    format!(
                                        "client resource field `{}.{fname}` cannot store `{offender}`",
                                        r.name.name
                                    ),
                                    ast_f.ty.span,
                                )
                                .label("`Regex` and `RegexMatch` values cannot be stored in `client resource` fields"),
                            );
                        }
                        if let Some(def_expr) = &ast_f.default {
                            let mut ctx =
                                expr::ExprChecker::new(tir, expr::ContextKind::Const, errors);
                            let got = ctx.check_expr(def_expr, Some(ty));
                            if !got.is_error() && !ty.is_error() && &got != ty {
                                ctx.error(
                                    format!(
                                        "default value has type `{}`, expected `{}`",
                                        got.display(ctx.tir),
                                        ty.display(ctx.tir)
                                    ),
                                    def_expr.span,
                                    None,
                                );
                            }
                        }
                    }
                }
            }
            _ => {}
        }
    }
}

fn check_column_defaults(
    tir: &mut TirProgram,
    ast_cols: &[ast::ColumnDecl],
    checked_cols: &[ColumnInfo],
    errors: &mut Vec<Diagnostic>,
) {
    for (ast_c, info) in ast_cols.iter().zip(checked_cols.iter()) {
        if let Some(def_expr) = &ast_c.default {
            let mut ctx = expr::ExprChecker::new(tir, expr::ContextKind::Const, errors);
            let got = ctx.check_expr(def_expr, Some(&info.ty));
            if !got.is_error() && !info.ty.is_error() && got != info.ty {
                ctx.error(
                    format!(
                        "default value for `{}` has type `{}`, expected `{}`",
                        info.name,
                        got.display(ctx.tir),
                        info.ty.display(ctx.tir)
                    ),
                    def_expr.span,
                    None,
                );
            }
        }
    }
}

fn resolve_columns(
    tir: &TirProgram,
    cols: &[ast::ColumnDecl],
    tier: StorageTier,
    errors: &mut Vec<Diagnostic>,
) -> Vec<ColumnInfo> {
    let mut seen = HashSet::new();
    let mut out = Vec::new();
    for c in cols {
        reject_effect_suffix(&c.name, "column", errors);
        if matches!(c.name.name.as_str(), "id" | "scope") {
            errors.push(
                Diagnostic::new(
                    format!("column name `{}` is reserved", c.name.name),
                    c.name.span,
                )
                .label("`id` and `scope` are compiler-managed"),
            );
        }
        if !seen.insert(c.name.name.clone()) {
            errors.push(Diagnostic::new(
                format!("duplicate column `{}`", c.name.name),
                c.name.span,
            ));
        }
        if tier == StorageTier::Server && c.modifier != ColumnModifier::None {
            errors.push(
                Diagnostic::new(
                    format!(
                        "modifier on column `{}` is not valid on a `server` table",
                        c.name.name
                    ),
                    c.span,
                )
                .label("remove the redundant modifier"),
            );
        }
        let ty = resolve_type(tir, &c.ty, errors);
        if !ty.is_error() && !is_valid_column_type(tir, &ty, false) {
            match &ty {
                Ty::Scope(_) | Ty::Entity(_) => {
                    let tname = ty.display(tir);
                    errors.push(
                        Diagnostic::new(
                            format!(
                                "foreign-key column `{}` cannot use bare table type `{tname}`",
                                c.name.name
                            ),
                            c.ty.span,
                        )
                        .label(format!("use `Id<{tname}>` for a foreign-key column")),
                    );
                }
                Ty::Option(inner) if matches!(inner.as_ref(), Ty::Scope(_) | Ty::Entity(_)) => {
                    let tname = inner.display(tir);
                    errors.push(
                        Diagnostic::new(
                            format!(
                                "foreign-key column `{}` cannot use bare table type `Option<{tname}>`",
                                c.name.name
                            ),
                            c.ty.span,
                        )
                        .label(format!("use `Option<Id<{tname}>>` for a foreign-key column")),
                    );
                }
                _ => {
                    let hint = if matches!(ty, Ty::Map(_, _)) {
                        "store relational key-value data in an `entity` table"
                    } else {
                        "use primitives, `Instant`, `OrderKey`, `Id<T>`, unit `enum`, or `Option<T>`"
                    };
                    errors.push(
                        Diagnostic::new(
                            format!(
                                "type `{}` cannot be stored as a table column",
                                ty.display(tir)
                            ),
                            c.ty.span,
                        )
                        .label(hint),
                    );
                }
            }
        }
        if c.modifier == ColumnModifier::Stamped && c.default.is_some() {
            errors.push(
                Diagnostic::new(
                    format!(
                        "`stamped` column `{}` cannot have a default value",
                        c.name.name
                    ),
                    c.span,
                )
                .label("stamped columns are assigned by the server on write"),
            );
        }
        out.push(ColumnInfo {
            name: c.name.name.clone(),
            ty,
            modifier: c.modifier,
            has_default: c.default.is_some(),
            span: c.span,
        });
    }
    out
}

fn is_valid_column_type(tir: &TirProgram, ty: &Ty, inside_option: bool) -> bool {
    match ty {
        Ty::Int | Ty::Float | Ty::Bool | Ty::String | Ty::Instant | Ty::OrderKey | Ty::Id(_) => {
            true
        }
        Ty::Enum(idx) => tir.enums[*idx].is_unit,
        Ty::Option(inner) if !inside_option => is_valid_column_type(tir, inner, true),
        _ => false,
    }
}

fn resolve_indexes(
    table_name: &str,
    indexes: &[ast::IndexDecl],
    cols: &[ColumnInfo],
    is_scoped: bool,
    errors: &mut Vec<Diagnostic>,
) -> Vec<IndexInfo> {
    let mut seen_cols: HashSet<Vec<String>> = HashSet::new();
    let col_names: HashSet<&str> = cols.iter().map(|c| c.name.as_str()).collect();
    let mut out = Vec::new();
    for idx in indexes {
        if idx.columns.is_empty() {
            errors.push(Diagnostic::new(
                format!("index on `{table_name}` must name at least one column"),
                idx.span,
            ));
        }
        let mut names = Vec::new();
        for c in &idx.columns {
            let valid = col_names.contains(c.name.as_str())
                || c.name == "id"
                || (is_scoped && c.name == "scope");
            if !valid {
                let mut d = Diagnostic::new(
                    format!("unknown column `{}` in index on `{table_name}`", c.name),
                    c.span,
                );
                if let Some(sugg) = did_you_mean(&c.name, col_names.iter().copied(), 2) {
                    d = d.label(format!("did you mean `{sugg}`?"));
                }
                errors.push(d);
            }
            names.push(c.name.clone());
        }
        if !names.is_empty() && !seen_cols.insert(names.clone()) {
            errors.push(Diagnostic::new(
                format!(
                    "duplicate index on `{table_name}` for `[{}]`",
                    names.join(", ")
                ),
                idx.span,
            ));
        }
        out.push(IndexInfo {
            name: idx.name.name.clone(),
            columns: names,
            unique: idx.unique,
            span: idx.span,
        });
    }
    out
}

fn resolve_attachment_target(
    tir: &TirProgram,
    ident: &ast::Ident,
    allow_server_target: bool,
    errors: &mut Vec<Diagnostic>,
) -> Option<TableRef> {
    if let Some(&idx) = tir.scope_by_name.get(&ident.name) {
        return Some(TableRef::Scope(idx));
    }
    if let Some(&idx) = tir.entity_by_name.get(&ident.name) {
        if !allow_server_target && tir.entities[idx].tier == StorageTier::Server {
            errors.push(
                Diagnostic::new(
                    format!(
                        "cannot attach synced or client member to `server entity {}`",
                        ident.name
                    ),
                    ident.span,
                )
                .label("use `server component` for server-only entities"),
            );
            return None;
        }
        return Some(TableRef::Entity(idx));
    }
    errors.push(
        Diagnostic::new(format!("unknown target `{}`", ident.name), ident.span)
            .label("targets must be a `scope` or `entity`"),
    );
    None
}

pub(crate) fn resolve_params(
    tir: &TirProgram,
    params: &[ast::Param],
    errors: &mut Vec<Diagnostic>,
) -> Vec<(String, Ty)> {
    let mut seen = HashSet::new();
    let mut out = Vec::new();
    for p in params {
        reject_effect_suffix(&p.name, "parameter", errors);
        if !seen.insert(p.name.name.clone()) {
            errors.push(Diagnostic::new(
                format!("duplicate parameter `{}`", p.name.name),
                p.name.span,
            ));
        }
        let ty = resolve_type(tir, &p.ty, errors);
        out.push((p.name.name.clone(), ty));
    }
    out
}

pub(crate) fn resolve_type(
    tir: &TirProgram,
    ty: &ast::TypeExpr,
    errors: &mut Vec<Diagnostic>,
) -> Ty {
    match &ty.kind {
        ast::TypeKind::Named(name) => match name.as_str() {
            "Int" => Ty::Int,
            "Float" => Ty::Float,
            "Bool" => Ty::Bool,
            "String" => Ty::String,
            "Instant" => Ty::Instant,
            "OrderKey" => Ty::OrderKey,
            "Unit" => Ty::Unit,
            "Viewer" => Ty::Viewer,
            "Regex" => Ty::Regex,
            "RegexMatch" => Ty::RegexMatch,
            _ => {
                if let Some(&i) = tir.scope_by_name.get(name) {
                    Ty::Scope(i)
                } else if let Some(&i) = tir.entity_by_name.get(name) {
                    Ty::Entity(i)
                } else if let Some(&i) = tir.component_by_name.get(name) {
                    Ty::Component(i)
                } else if let Some(&i) = tir.enum_by_name.get(name) {
                    Ty::Enum(i)
                } else if let Some(&i) = tir.struct_by_name.get(name) {
                    Ty::Struct(i)
                } else if let Some(&i) = tir.client_resource_by_name.get(name) {
                    Ty::ClientResource(i)
                } else if is_compile_time_builtin(name) {
                    errors.push(
                        Diagnostic::new(
                            format!(
                                "`{name}` is a compile-time-only built-in and cannot be used as a runtime type"
                            ),
                            ty.span,
                        )
                        .label("compile-time enums, `Color`, and `Public` are only valid in their designated syntax positions"),
                    );
                    Ty::Error
                } else if name == "Map" {
                    errors.push(
                        Diagnostic::new("`Map` requires 2 type arguments `Map<K, V>`", ty.span)
                            .label("write `Map<K, V>` with key and value types"),
                    );
                    Ty::Error
                } else if name == "ServerField" {
                    errors.push(
                        Diagnostic::new("`ServerField` is not supported", ty.span)
                            .label("use `Stamped<T>` instead"),
                    );
                    Ty::Error
                } else {
                    let mut d = Diagnostic::new(format!("unknown type `{name}`"), ty.span);
                    let candidates = tir
                        .scope_by_name
                        .keys()
                        .chain(tir.entity_by_name.keys())
                        .chain(tir.enum_by_name.keys())
                        .chain(tir.struct_by_name.keys())
                        .map(String::as_str);
                    if let Some(sugg) = did_you_mean(name, candidates, 2) {
                        d = d.label(format!("did you mean `{sugg}`?"));
                    }
                    errors.push(d);
                    Ty::Error
                }
            }
        },
        ast::TypeKind::Generic { name, args } => match name.as_str() {
            "Id" => {
                if args.len() != 1 {
                    errors.push(Diagnostic::new("`Id<T>` takes 1 type argument", ty.span));
                    return Ty::Error;
                }
                match resolve_type(tir, &args[0], errors) {
                    Ty::Scope(i) => Ty::Id(TableRef::Scope(i)),
                    Ty::Entity(i) => Ty::Id(TableRef::Entity(i)),
                    Ty::Error => Ty::Error,
                    other => {
                        errors.push(Diagnostic::new(
                            format!(
                                "`Id<{}>` requires a `scope` or `entity` type",
                                other.display(tir)
                            ),
                            args[0].span,
                        ));
                        Ty::Error
                    }
                }
            }
            "Option" => {
                if args.len() != 1 {
                    errors.push(Diagnostic::new(
                        "`Option<T>` takes 1 type argument",
                        ty.span,
                    ));
                    return Ty::Error;
                }
                let inner = resolve_type(tir, &args[0], errors);
                match inner {
                    Ty::Option(_) => {
                        errors.push(
                            Diagnostic::new(
                                format!(
                                    "nested `{}` is not allowed",
                                    Ty::Option(Box::new(inner)).display(tir)
                                ),
                                ty.span,
                            )
                            .label("use an explicit `enum` instead of nested `Option<Option<T>>`"),
                        );
                        Ty::Error
                    }
                    Ty::Unit => {
                        errors.push(
                            Diagnostic::new("`Option<Unit>` is not allowed", ty.span)
                                .label("use a `Bool` or `enum` instead of `Option<Unit>`"),
                        );
                        Ty::Error
                    }
                    other => Ty::Option(Box::new(other)),
                }
            }
            "Map" => {
                if args.len() != 2 {
                    errors.push(Diagnostic::new(
                        "`Map<K, V>` takes 2 type arguments",
                        ty.span,
                    ));
                    return Ty::Error;
                }
                let k_ty = resolve_type(tir, &args[0], errors);
                let v_ty = resolve_type(tir, &args[1], errors);
                let mut ok = true;
                if !k_ty.is_error() && !k_ty.is_valid_map_key_type(tir) {
                    let hint = match &k_ty {
                        Ty::Entity(i) => format!(
                            "use `Id<{}>` via `.id` as the `Map` key",
                            tir.entities[*i].name
                        ),
                        Ty::Scope(i) => format!(
                            "use `Id<{}>` via `.id` as the `Map` key",
                            tir.scopes[*i].name
                        ),
                        _ => "map keys must be `Int`, `Bool`, `String`, `Instant`, `Id<T>`, `OrderKey`, or a unit `enum`".to_string(),
                    };
                    errors.push(
                        Diagnostic::new(
                            format!("type `{}` cannot be used as a `Map` key", k_ty.display(tir)),
                            args[0].span,
                        )
                        .label(hint),
                    );
                    ok = false;
                }
                if !v_ty.is_error() {
                    match &v_ty {
                        Ty::Option(_) => {
                            errors.push(
                                Diagnostic::new(
                                    format!("`Map` value type cannot be `{}`", v_ty.display(tir)),
                                    args[1].span,
                                )
                                .label(
                                    "use an explicit `enum` instead of nested `Option<Option<T>>`",
                                ),
                            );
                            ok = false;
                        }
                        Ty::Unit => {
                            errors.push(
                                Diagnostic::new("`Map` value type cannot be `Unit`", args[1].span)
                                    .label("use a `Bool` or `enum` instead of `Option<Unit>`"),
                            );
                            ok = false;
                        }
                        _ => {}
                    }
                }
                if ok {
                    Ty::Map(Box::new(k_ty), Box::new(v_ty))
                } else {
                    Ty::Error
                }
            }
            "Result" => {
                if args.len() != 2 {
                    errors.push(Diagnostic::new(
                        "`Result<T, E>` takes 2 type arguments",
                        ty.span,
                    ));
                    return Ty::Error;
                }
                Ty::Result(
                    Box::new(resolve_type(tir, &args[0], errors)),
                    Box::new(resolve_type(tir, &args[1], errors)),
                )
            }
            "Stamped" => {
                if args.len() != 1 {
                    errors.push(Diagnostic::new(
                        "`Stamped<T>` takes 1 type argument",
                        ty.span,
                    ));
                    return Ty::Error;
                }
                Ty::Stamped(Box::new(resolve_type(tir, &args[0], errors)))
            }
            "ServerField" => {
                errors.push(
                    Diagnostic::new("`ServerField` is not supported", ty.span)
                        .label("use `Stamped<T>` instead"),
                );
                Ty::Error
            }
            _ => {
                errors.push(
                    Diagnostic::new(format!("unknown generic type `{name}`"), ty.span)
                        .label("built-in generics are `Id<T>`, `Map<K, V>`, `Option<T>`, `Result<T, E>`, and `Stamped<T>`"),
                );
                Ty::Error
            }
        },
        ast::TypeKind::List(inner) => Ty::List(Box::new(resolve_type(tir, inner, errors))),
        ast::TypeKind::NamedTuple(fields) => {
            if fields.len() < 2 {
                errors.push(Diagnostic::new(
                    "named tuple type requires at least 2 fields",
                    ty.span,
                ));
            }
            let mut out = Vec::new();
            for (n, fty) in fields {
                reject_effect_suffix(n, "tuple field", errors);
                out.push((n.name.clone(), resolve_type(tir, fty, errors)));
            }
            Ty::NamedTuple(out)
        }
    }
}

fn check_consts(tir: &mut TirProgram, items: &[ast::Item], errors: &mut Vec<Diagnostic>) {
    let n = tir.consts.len();
    let mut ast_by_idx: Vec<Option<ast::ConstDecl>> = vec![None; n];
    let mut deps: Vec<Vec<(usize, Span)>> = vec![Vec::new(); n];

    for item in items {
        if let ast::ItemKind::Const(c) = &item.kind
            && let Some(&idx) = tir.const_by_name.get(&c.name.name)
            && ast_by_idx[idx].is_none()
        {
            let mut found = Vec::new();
            collect_const_refs_in_expr(&c.value, &tir.const_by_name, &mut found);
            deps[idx] = found;
            ast_by_idx[idx] = Some(c.clone());
        }
    }

    // Cycle detection via DFS, then canonical Kahn topological order by constant name.
    let mut state = vec![0u8; n];
    let mut stack = Vec::new();
    for i in 0..n {
        if state[i] == 0 {
            detect_const_cycles(i, &deps, &mut state, &mut stack, tir, errors);
        }
    }

    let order = kahn_topo_order(n, &deps, |i| tir.consts[i].name.as_str());
    tir.const_order = order.clone();

    for idx in order {
        let Some(c) = ast_by_idx[idx].as_ref() else {
            continue;
        };
        let expected = c.ty.as_ref().map(|t| resolve_type(tir, t, errors));
        let mut checker = expr::ExprChecker::new(tir, expr::ContextKind::Const, errors);
        let got = checker.check_expr(&c.value, expected.as_ref());
        if let Some(exp) = &expected
            && !exp.is_error()
            && !got.is_error()
            && &got != exp
        {
            checker.error(
                format!(
                    "constant `{}` has type `{}`, expected `{}`",
                    c.name.name,
                    got.display(checker.tir),
                    exp.display(checker.tir)
                ),
                c.value.span,
                None,
            );
        }
        tir.consts[idx].ty = expected.unwrap_or(got);
    }
}

fn kahn_topo_order<'a, F>(n: usize, deps: &[Vec<(usize, Span)>], name_of: F) -> Vec<usize>
where
    F: Fn(usize) -> &'a str,
{
    let mut unique_deps: Vec<BTreeSet<usize>> = vec![BTreeSet::new(); n];
    let mut rev: Vec<Vec<usize>> = vec![Vec::new(); n];
    let mut in_deg = vec![0usize; n];
    for (u, edges) in deps.iter().enumerate() {
        for &(v, _) in edges {
            if v != u && unique_deps[u].insert(v) {
                rev[v].push(u);
                in_deg[u] += 1;
            }
        }
    }

    let mut ready: BTreeSet<(String, usize)> = BTreeSet::new();
    for (i, &deg) in in_deg.iter().enumerate() {
        if deg == 0 {
            ready.insert((name_of(i).to_string(), i));
        }
    }

    let mut order = Vec::with_capacity(n);
    while let Some((_, u)) = ready.pop_first() {
        order.push(u);
        for &w in &rev[u] {
            in_deg[w] -= 1;
            if in_deg[w] == 0 {
                ready.insert((name_of(w).to_string(), w));
            }
        }
    }

    // If a cycle was present, append remaining nodes in canonical name order for recovery.
    if order.len() < n {
        let mut rem: Vec<(String, usize)> = (0..n)
            .filter(|i| !order.contains(i))
            .map(|i| (name_of(i).to_string(), i))
            .collect();
        rem.sort();
        order.extend(rem.into_iter().map(|(_, i)| i));
    }
    order
}

fn detect_const_cycles(
    u: usize,
    deps: &[Vec<(usize, Span)>],
    state: &mut [u8],
    stack: &mut Vec<(usize, Span)>,
    tir: &TirProgram,
    errors: &mut Vec<Diagnostic>,
) {
    state[u] = 1;
    for &(v, span) in &deps[u] {
        if state[v] == 1 {
            let mut chain = Vec::new();
            if let Some(pos) = stack.iter().position(|(id, _)| *id == v) {
                for (id, _) in &stack[pos..] {
                    chain.push(tir.consts[*id].name.clone());
                }
            } else {
                chain.push(tir.consts[v].name.clone());
            }
            if u != v {
                chain.push(tir.consts[u].name.clone());
            }
            chain.push(tir.consts[v].name.clone());
            let mut diag = Diagnostic::new(
                format!("circular constant definition: {}", chain.join(" -> ")),
                span,
            )
            .label("constants cannot form a cycle");
            if v != u {
                diag = diag.note(
                    format!("`{}` declared here", tir.consts[v].name),
                    tir.consts[v].span,
                );
            }
            errors.push(diag);
        } else if state[v] == 0 {
            stack.push((u, span));
            detect_const_cycles(v, deps, state, stack, tir, errors);
            stack.pop();
        }
    }
    state[u] = 2;
}

fn collect_const_refs_in_expr(
    expr: &ast::Expr,
    map: &HashMap<String, usize>,
    out: &mut Vec<(usize, Span)>,
) {
    match &expr.kind {
        ast::ExprKind::Const(name) => {
            if let Some(&idx) = map.get(name) {
                out.push((idx, expr.span));
            }
        }
        ast::ExprKind::Str(parts) => {
            for p in parts {
                if let ast::StrPart::Expr(e, _) = p {
                    collect_const_refs_in_expr(e, map, out);
                }
            }
        }
        ast::ExprKind::Unary { expr: e, .. } => collect_const_refs_in_expr(e, map, out),
        ast::ExprKind::Binary { left, right, .. } => {
            collect_const_refs_in_expr(left, map, out);
            collect_const_refs_in_expr(right, map, out);
        }
        ast::ExprKind::Ternary {
            cond,
            then_expr,
            else_expr,
        } => {
            collect_const_refs_in_expr(cond, map, out);
            collect_const_refs_in_expr(then_expr, map, out);
            collect_const_refs_in_expr(else_expr, map, out);
        }
        ast::ExprKind::Call { callee, args, .. } => {
            collect_const_refs_in_expr(callee, map, out);
            for a in args {
                collect_const_refs_in_expr(&a.value, map, out);
            }
        }
        ast::ExprKind::MethodCall { target, args, .. } => {
            collect_const_refs_in_expr(target, map, out);
            for a in args {
                collect_const_refs_in_expr(&a.value, map, out);
            }
        }
        ast::ExprKind::MethodBlock {
            target, args, body, ..
        } => {
            collect_const_refs_in_expr(target, map, out);
            for a in args {
                collect_const_refs_in_expr(&a.value, map, out);
            }
            collect_const_refs_in_expr(body, map, out);
        }
        ast::ExprKind::EnumVariant { args, .. } => {
            for a in args {
                collect_const_refs_in_expr(&a.value, map, out);
            }
        }
        ast::ExprKind::Field { target, .. } => collect_const_refs_in_expr(target, map, out),
        ast::ExprKind::Index { target, index } => {
            collect_const_refs_in_expr(target, map, out);
            collect_const_refs_in_expr(index, map, out);
        }
        ast::ExprKind::List(xs) => {
            for x in xs {
                collect_const_refs_in_expr(x, map, out);
            }
        }
        ast::ExprKind::NamedTuple(fields) => {
            for (_, e) in fields {
                collect_const_refs_in_expr(e, map, out);
            }
        }
        ast::ExprKind::If {
            cond,
            then_block,
            else_block,
        } => {
            collect_const_refs_in_expr(cond, map, out);
            collect_const_refs_in_block(then_block, map, out);
            if let Some(eb) = else_block {
                collect_const_refs_in_block(eb, map, out);
            }
        }
        ast::ExprKind::IfLet { value, body, .. } => {
            collect_const_refs_in_expr(value, map, out);
            collect_const_refs_in_block(body, map, out);
        }
        ast::ExprKind::Case {
            subject,
            arms,
            else_block,
        } => {
            collect_const_refs_in_expr(subject, map, out);
            for arm in arms {
                collect_const_refs_in_block(&arm.body, map, out);
            }
            if let Some(eb) = else_block {
                collect_const_refs_in_block(eb, map, out);
            }
        }
        _ => {}
    }
}

fn collect_const_refs_in_block(
    block: &ast::Block,
    map: &HashMap<String, usize>,
    out: &mut Vec<(usize, Span)>,
) {
    for stmt in &block.stmts {
        match &stmt.kind {
            ast::StmtKind::Expr(e) => {
                collect_const_refs_in_expr(e, map, out);
            }
            ast::StmtKind::Assign { value, .. } => {
                collect_const_refs_in_expr(value, map, out);
            }
            ast::StmtKind::Return { value: Some(e), .. } => collect_const_refs_in_expr(e, map, out),
            _ => {}
        }
    }
}

fn check_predicates(tir: &mut TirProgram, items: &[ast::Item], errors: &mut Vec<Diagnostic>) {
    // Build predicate call graph for non-recursion check.
    let mut call_edges: HashMap<usize, Vec<(usize, Span)>> = HashMap::new();

    for item in items {
        if let ast::ItemKind::Predicate(p) = &item.kind
            && let Some(&idx) = tir.predicate_by_name.get(&p.name.name)
        {
            let params = tir.predicates[idx].params.clone();
            let mut checker = expr::ExprChecker::new(tir, expr::ContextKind::Predicate, errors);
            for (name, ty) in params {
                checker.bind_param(name, ty, p.name.span);
            }
            let got = checker.check_block(&p.body, Some(&Ty::Bool));
            if !got.is_error() && got != Ty::Bool {
                checker.error(
                    format!(
                        "predicate `{}` body has type `{}`, expected `Bool`",
                        p.name.name,
                        got.display(checker.tir)
                    ),
                    p.body.span,
                    None,
                );
            }
            let reads = checker.read_tables.clone();
            let read_cols = checker.read_columns.clone();
            let called_defs = checker.called_defs.clone();
            let called_queries = checker.called_queries.clone();
            let calls = checker.called_predicates.clone();
            drop(checker);
            tir.predicates[idx].read_tables = reads;
            tir.predicates[idx].read_columns = read_cols;
            tir.predicates[idx].called_defs = called_defs;
            tir.predicates[idx].called_queries = called_queries;
            call_edges.insert(idx, calls);
        }
    }

    // Detect recursive predicate cycles.
    let mut state = vec![0u8; tir.predicates.len()];
    for i in 0..tir.predicates.len() {
        if state[i] == 0 {
            detect_pred_cycle(i, &call_edges, &mut state, tir, errors);
        }
    }
}

fn detect_pred_cycle(
    u: usize,
    edges: &HashMap<usize, Vec<(usize, Span)>>,
    state: &mut [u8],
    tir: &TirProgram,
    errors: &mut Vec<Diagnostic>,
) {
    state[u] = 1;
    if let Some(nexts) = edges.get(&u) {
        for &(v, span) in nexts {
            if state[v] == 1 {
                errors.push(
                    Diagnostic::new(
                        format!(
                            "recursive predicate call to `{}` is not allowed",
                            tir.predicates[v].name
                        ),
                        span,
                    )
                    .label("predicates must be acyclic"),
                );
            } else if state[v] == 0 {
                detect_pred_cycle(v, edges, state, tir, errors);
            }
        }
    }
    state[u] = 2;
}

fn check_policies(tir: &mut TirProgram, items: &[ast::Item], errors: &mut Vec<Diagnostic>) {
    let mut seen_targets = HashSet::new();
    for item in items {
        if let ast::ItemKind::Policy(pol) = &item.kind {
            let tname = &pol.target.name;
            let target = if let Some(&idx) = tir.scope_by_name.get(tname) {
                PolicyTarget::Scope(idx)
            } else if let Some(&idx) = tir.entity_by_name.get(tname)
                && tir.entities[idx].tier == StorageTier::Synced
            {
                PolicyTarget::Entity(idx)
            } else if let Some(&idx) = tir.component_by_name.get(tname)
                && tir.components[idx].tier == StorageTier::Synced
            {
                PolicyTarget::Component(idx)
            } else if let Some(&idx) = tir.tag_by_name.get(tname)
                && tir.tags[idx].tier == TagTier::Synced
            {
                PolicyTarget::Tag(idx)
            } else if let Some(&idx) = tir.server_action_by_name.get(tname) {
                PolicyTarget::ServerAction(idx)
            } else {
                continue;
            };
            if seen_targets.insert(target) {
                check_policy_decl(tir, pol, target, errors);
            }
        }
    }
}

fn check_policy_decl(
    tir: &mut TirProgram,
    policy: &ast::PolicyDecl,
    target: PolicyTarget,
    errors: &mut Vec<Diagnostic>,
) {
    let is_action = matches!(target, PolicyTarget::ServerAction(_));
    for rule in &policy.rules {
        // Check duplicate actions and empty `()` within one rule.
        let mut seen_actions = HashSet::new();
        for ((&act, &act_span), &act_ep) in rule
            .actions
            .iter()
            .zip(rule.action_spans.iter())
            .zip(rule.action_empty_parens.iter())
        {
            if let Some(ep) = act_ep {
                errors.push(empty_parens_variant_diag(&format!("Action::{act:?}"), ep));
            }
            if !seen_actions.insert(act) {
                errors.push(
                    Diagnostic::new("duplicate `Action::*` in `policy` rule", act_span)
                        .label("list each action at most once per rule"),
                );
            }
        }

        if is_action && rule.actions.iter().any(|&a| a != PolicyAction::Call) {
            errors.push(
                Diagnostic::new(
                    "`server action` policies support only `Action::Call`",
                    rule.span,
                )
                .label("use `allow [Action::Call] for ...` or `forbid [Action::Call] for ...`"),
            );
        } else if !is_action && rule.actions.contains(&PolicyAction::Call) {
            errors.push(
                Diagnostic::new(
                    "`Action::Call` is only valid in `server action` policies",
                    rule.span,
                )
                .label(
                    "use `Action::Read`, `Action::Insert`, `Action::Update`, or `Action::Delete`",
                ),
            );
        }

        match (rule.effect, rule.audience) {
            (PolicyEffect::Allow, PolicyAudience::Any) => {
                errors.push(
                    Diagnostic::new("`allow` cannot use `for Any`", rule.span)
                        .label("use `for Viewer` or `for Public` on `allow`"),
                );
            }
            (PolicyEffect::Forbid, PolicyAudience::Public) => {
                errors.push(
                    Diagnostic::new("`forbid` cannot use `for Public`", rule.span)
                        .label("use `for Any` or `for Viewer` on `forbid`"),
                );
            }
            (PolicyEffect::Forbid, _) if !rule.has_block => {
                errors.push(
                    Diagnostic::new("`forbid` rule requires a `{ ... }` condition", rule.span)
                        .label("add `{ row => <Bool> }` or `{ user, row => <Bool> }`"),
                );
            }
            _ => {}
        }

        if rule.audience == PolicyAudience::User && tir.auth_user.is_none() {
            errors.push(
                Diagnostic::new(
                    "`for Viewer` policy requires an `auth` declaration",
                    rule.span,
                )
                .label("declare `auth <UserEntity>` at top level"),
            );
        }

        if rule.has_block {
            // Check duplicate parameter names in `{ a, b => ... }` (allowing `_` discards).
            let mut seen_p = HashSet::new();
            for p in &rule.params {
                reject_effect_suffix(p, "policy parameter", errors);
                if p.name != "_" && !seen_p.insert(p.name.as_str()) {
                    errors.push(Diagnostic::new(
                        format!("duplicate policy parameter `{}`", p.name),
                        p.span,
                    ));
                }
            }

            let expected_arity = match (is_action, rule.audience) {
                (true, PolicyAudience::User) => 1,
                (true, PolicyAudience::Public | PolicyAudience::Any) => 0,
                (false, PolicyAudience::User) => 2,
                (false, PolicyAudience::Public | PolicyAudience::Any) => 1,
            };

            if rule.params.len() != expected_arity {
                let hint = match (is_action, expected_arity) {
                    (true, 1) => "write `{ user => <Bool> }`",
                    (true, 0) => "write `{ <Bool> }` without parameters",
                    (false, 2) => "write `{ user, row => <Bool> }`",
                    _ => "write `{ row => <Bool> }`",
                };
                errors.push(
                    Diagnostic::new(
                        format!(
                            "policy block expects {expected_arity} parameter(s), found {}",
                            rule.params.len()
                        ),
                        rule.span,
                    )
                    .label(hint),
                );
                continue;
            }

            if let Some(cond) = &rule.condition {
                let mut checker = expr::ExprChecker::new(tir, expr::ContextKind::Policy, errors);
                match target {
                    PolicyTarget::ServerAction(a_idx) => {
                        let aparams = checker.tir.server_actions[a_idx].params.clone();
                        let aparam_names: HashSet<String> =
                            aparams.iter().map(|(n, _)| n.clone()).collect();
                        for (name, ty) in aparams {
                            checker.bind_param(name, ty, rule.span);
                        }
                        if let Some(viewer_p) = rule.params.first()
                            && viewer_p.name != "_"
                        {
                            if aparam_names.contains(&viewer_p.name) {
                                checker.error(
                                    format!(
                                        "policy parameter `{}` cannot shadow server action parameter `{}`",
                                        viewer_p.name, viewer_p.name
                                    ),
                                    viewer_p.span,
                                    Some(
                                        "choose a distinct binding name for the `Viewer` parameter",
                                    ),
                                );
                            } else {
                                checker.bind_policy_param(
                                    viewer_p.name.clone(),
                                    Ty::Viewer,
                                    viewer_p.span,
                                );
                            }
                        }
                    }
                    _ => {
                        let row_ty = match target {
                            PolicyTarget::Scope(idx) => Ty::Scope(idx),
                            PolicyTarget::Entity(idx) => Ty::Entity(idx),
                            PolicyTarget::Component(idx) => Ty::Component(idx),
                            PolicyTarget::Tag(idx) => {
                                checker.tir.table_ty(checker.tir.tags[idx].target)
                            }
                            PolicyTarget::Query(_) | PolicyTarget::ServerAction(_) => {
                                unreachable!()
                            }
                        };
                        if expected_arity == 2 {
                            if rule.params[0].name != "_" {
                                checker.bind_policy_param(
                                    rule.params[0].name.clone(),
                                    Ty::Viewer,
                                    rule.params[0].span,
                                );
                            }
                            if rule.params[1].name != "_" {
                                checker.bind_policy_param(
                                    rule.params[1].name.clone(),
                                    row_ty,
                                    rule.params[1].span,
                                );
                            }
                        } else if expected_arity == 1 && rule.params[0].name != "_" {
                            checker.bind_policy_param(
                                rule.params[0].name.clone(),
                                row_ty,
                                rule.params[0].span,
                            );
                        }
                    }
                }
                let got = checker.check_expr(cond, Some(&Ty::Bool));
                checker.finish_scope_checks();
                if !got.is_error() && got != Ty::Bool {
                    checker.error(
                        format!(
                            "policy condition has type `{}`, expected `Bool`",
                            got.display(checker.tir)
                        ),
                        cond.span,
                        None,
                    );
                }
            }
        }
    }
}

fn check_defs_for_tiers(
    tir: &mut TirProgram,
    items: &[ast::Item],
    tiers: &[ast::DefTier],
    errors: &mut Vec<Diagnostic>,
) {
    for item in items {
        if let ast::ItemKind::Def(d) = &item.kind
            && tiers.contains(&d.tier)
            && let Some(&idx) = tir.def_by_name.get(&d.name.name)
        {
            let params = tir.defs[idx].params.clone();
            let ret = tir.defs[idx].ret.clone();
            let def_kind = match d.tier {
                ast::DefTier::Shared => "function",
                ast::DefTier::Client => "client function",
                ast::DefTier::Server => "server function",
            };
            let is_server = d.tier == ast::DefTier::Server;
            for ((pname, pty), ast_p) in params.iter().zip(d.params.iter()) {
                if !is_server && !pty.is_error() && is_server_only_type(tir, pty) {
                    errors.push(
                        Diagnostic::new(
                            format!(
                                "`{def_kind} {}` parameter `{pname}` cannot use server-only type `{}`",
                                d.name.name,
                                pty.display(tir)
                            ),
                            ast_p.ty.span,
                        )
                        .label("`function` and `client function` signatures cannot use server-only types"),
                    );
                }
                if contains_viewer_type(tir, pty) {
                    errors.push(
                        Diagnostic::new(
                            format!(
                                "`Viewer` cannot be used in parameter `{pname}` of `{def_kind} {}`",
                                d.name.name
                            ),
                            d.name.span,
                        )
                        .label("`Viewer` is only valid in `predicate` parameters and `policy` `for Viewer` bindings; pass the `auth` user entity type instead"),
                    );
                }
            }
            if !is_server && !ret.is_error() && is_server_only_type(tir, &ret) {
                let ret_span = d.ret.as_ref().map(|t| t.span).unwrap_or(d.name.span);
                errors.push(
                    Diagnostic::new(
                        format!(
                            "`{def_kind} {}` cannot return server-only type `{}`",
                            d.name.name,
                            ret.display(tir)
                        ),
                        ret_span,
                    )
                    .label(
                        "`function` and `client function` signatures cannot use server-only types",
                    ),
                );
            }
            if contains_viewer_type(tir, &ret) {
                errors.push(
                    Diagnostic::new(
                        format!(
                            "`Viewer` cannot be used in the return type of `{def_kind} {}`",
                            d.name.name
                        ),
                        d.name.span,
                    )
                    .label("`Viewer` is only valid in `predicate` parameters and `policy` `for Viewer` bindings"),
                );
            }
            let ctx_kind = match d.tier {
                ast::DefTier::Shared => expr::ContextKind::Def,
                ast::DefTier::Client => expr::ContextKind::LocalDef,
                ast::DefTier::Server => expr::ContextKind::ServerDef,
            };
            let mut checker = expr::ExprChecker::new(tir, ctx_kind, errors);
            checker.expected_return = Some(ret.clone());
            for (name, ty) in params {
                checker.bind_param(name, ty, d.name.span);
            }
            let body_ty = checker.check_block(&d.body, Some(&ret));
            checker.finish_scope_checks();
            if ret != Ty::Unit
                && !body_ty.is_error()
                && body_ty != Ty::Never
                && !ret.is_error()
                && body_ty != ret
            {
                checker.error(
                    format!(
                        "`{def_kind} {}` returns `{}`, expected `{}`",
                        d.name.name,
                        body_ty.display(checker.tir),
                        ret.display(checker.tir)
                    ),
                    d.body.span,
                    None,
                );
            }
            let def_reads = checker.read_tables.clone();
            let def_read_cols = checker.read_columns.clone();
            let def_writes = checker.written_tables.clone();
            let def_called_defs = checker.called_defs.clone();
            let def_called_queries = checker.called_queries.clone();
            let def_called_derives = checker.called_derives.clone();
            let uses_password_hash = checker.uses_password_hash;
            let uses_password_verify = checker.uses_password_verify;
            let uses_session = checker.uses_session;
            let uses_viewer = checker.uses_viewer;
            let uses_despawn = checker.uses_despawn;
            let mutates_non_local = checker.mutates_non_local;
            drop(checker);
            let mut all_called_queries = def_called_queries;
            let mut query_uses_viewer = false;
            for &d_idx in &def_called_derives {
                if tir.derives[d_idx].kind == DeriveKind::Relational {
                    all_called_queries.insert(d_idx);
                    if tir.derives[d_idx].uses_viewer {
                        query_uses_viewer = true;
                    }
                }
            }
            let reads_db_or_crypto_or_session = !def_reads.is_empty()
                || !def_writes.is_empty()
                || !all_called_queries.is_empty()
                || uses_password_hash
                || uses_password_verify
                || uses_session;
            tir.defs[idx].read_tables = def_reads;
            tir.defs[idx].read_columns = def_read_cols;
            tir.defs[idx].writes_tables = def_writes;
            tir.defs[idx].called_defs = def_called_defs;
            tir.defs[idx].called_queries = all_called_queries;
            tir.defs[idx].uses_password_hash = uses_password_hash;
            tir.defs[idx].uses_password_verify = uses_password_verify;
            tir.defs[idx].uses_session = uses_session;
            tir.defs[idx].uses_viewer = uses_viewer || query_uses_viewer;
            tir.defs[idx].uses_despawn = uses_despawn;
            tir.defs[idx].mutates_non_local = mutates_non_local;
            tir.defs[idx].reads_db_or_crypto_or_session = reads_db_or_crypto_or_session;
        }
    }
}

fn finalize_defs(tir: &mut TirProgram, items: &[ast::Item], errors: &mut Vec<Diagnostic>) {
    // Fixed-point transitive propagation across `called_defs`.
    let n = tir.defs.len();
    loop {
        let mut changed = false;
        for i in 0..n {
            let callees: Vec<usize> = tir.defs[i].called_defs.iter().copied().collect();
            for c in callees {
                if c == i {
                    continue;
                }
                let c_reads: Vec<TableRef> = tir.defs[c].read_tables.iter().copied().collect();
                for t in c_reads {
                    if tir.defs[i].read_tables.insert(t) {
                        changed = true;
                    }
                }
                let c_writes: Vec<TableRef> = tir.defs[c].writes_tables.iter().copied().collect();
                for t in c_writes {
                    if tir.defs[i].writes_tables.insert(t) {
                        changed = true;
                    }
                }
                let c_queries: Vec<usize> = tir.defs[c].called_queries.iter().copied().collect();
                for q in c_queries {
                    if tir.defs[i].called_queries.insert(q) {
                        changed = true;
                    }
                }
                if tir.defs[c].uses_password_hash && !tir.defs[i].uses_password_hash {
                    tir.defs[i].uses_password_hash = true;
                    changed = true;
                }
                if tir.defs[c].uses_password_verify && !tir.defs[i].uses_password_verify {
                    tir.defs[i].uses_password_verify = true;
                    changed = true;
                }
                if tir.defs[c].uses_session && !tir.defs[i].uses_session {
                    tir.defs[i].uses_session = true;
                    changed = true;
                }
                if tir.defs[c].uses_viewer && !tir.defs[i].uses_viewer {
                    tir.defs[i].uses_viewer = true;
                    changed = true;
                }
                if tir.defs[c].uses_despawn && !tir.defs[i].uses_despawn {
                    tir.defs[i].uses_despawn = true;
                    changed = true;
                }
                if tir.defs[c].mutates_non_local && !tir.defs[i].mutates_non_local {
                    tir.defs[i].mutates_non_local = true;
                    changed = true;
                }
                if tir.defs[c].reads_db_or_crypto_or_session
                    && !tir.defs[i].reads_db_or_crypto_or_session
                {
                    tir.defs[i].reads_db_or_crypto_or_session = true;
                    changed = true;
                }
            }
        }
        if !changed {
            break;
        }
    }

    // Reject direct or mutual recursion among `server function`s that perform DB reads/writes,
    // `Password.*`, or `Session.*!`.
    let mut state = vec![0u8; n];
    let mut stack: Vec<usize> = Vec::new();
    let mut reported_rec: HashSet<usize> = HashSet::new();
    for i in 0..n {
        if tir.defs[i].tier == ast::DefTier::Server && state[i] == 0 {
            detect_server_def_cycles(i, tir, &mut state, &mut stack, &mut reported_rec, errors);
        }
    }

    // Enforce `?` / bare / `!` effect-suffix triad and crypto-before-write on `server function`.
    for item in items {
        if let ast::ItemKind::Def(d) = &item.kind
            && let Some(&idx) = tir.def_by_name.get(&d.name.name)
        {
            let info = &tir.defs[idx];
            let name = &d.name.name;
            let ends_q = name.ends_with('?');
            let ends_b = name.ends_with('!');
            if info.mutates_non_local {
                if !ends_b {
                    let hint = if ends_q {
                        format!(
                            "mutating functions end in `!` only, not `?` (rename to `{}!`)",
                            name.trim_end_matches('?')
                        )
                    } else {
                        format!("add trailing `!` to state-mutating function `{name}!`")
                    };
                    errors.push(
                        Diagnostic::new(
                            format!("state-mutating function `{name}` must end in `!`"),
                            d.name.span,
                        )
                        .label(hint),
                    );
                }
            } else if info.ret == Ty::Bool {
                if !ends_q {
                    let base = name.trim_end_matches('!');
                    let hint = if ends_b {
                        format!(
                            "remove `!` and add `?` on read-only `Bool`-returning function `{base}?`"
                        )
                    } else {
                        format!("add trailing `?` to read-only `Bool`-returning function `{base}?`")
                    };
                    errors.push(
                        Diagnostic::new(
                            format!("read-only `Bool` function `{name}` must end in `?`"),
                            d.name.span,
                        )
                        .label(hint),
                    );
                }
            } else if !info.ret.is_error() {
                if ends_b {
                    let base = name.trim_end_matches('!');
                    errors.push(
                        Diagnostic::new(
                            format!("read-only function `{name}` cannot end in `!`"),
                            d.name.span,
                        )
                        .label(format!("remove `!` from read-only function `{base}`")),
                    );
                } else if ends_q {
                    let base = name.trim_end_matches('?');
                    errors.push(
                        Diagnostic::new(
                            format!("non-`Bool` function `{name}` cannot end in `?`"),
                            d.name.span,
                        )
                        .label(format!("remove `?` from non-`Bool` function `{base}`")),
                    );
                }
            }

            if d.tier == ast::DefTier::Server {
                let _ = check_crypto_before_write_block(tir, &d.body, false, false, errors);
            }
        }
    }
}

fn detect_server_def_cycles(
    u: usize,
    tir: &TirProgram,
    state: &mut [u8],
    stack: &mut Vec<usize>,
    reported: &mut HashSet<usize>,
    errors: &mut Vec<Diagnostic>,
) {
    state[u] = 1;
    stack.push(u);
    for &v in &tir.defs[u].called_defs {
        if tir.defs[v].tier != ast::DefTier::Server {
            continue;
        }
        if state[v] == 1 {
            let pos = stack.iter().position(|&x| x == v).unwrap_or(0);
            let cycle = &stack[pos..];
            if cycle
                .iter()
                .any(|&idx| tir.defs[idx].reads_db_or_crypto_or_session)
                && reported.insert(v)
            {
                errors.push(
                    Diagnostic::new(
                        format!(
                            "recursive `server function` `{}` cannot perform database, `Password`, or `Session` operations",
                            tir.defs[v].name
                        ),
                        tir.defs[v].span,
                    )
                    .label("keep `server function` call graphs acyclic when performing DB, `Password`, or `Session` effects"),
                );
            }
        } else if state[v] == 0 {
            detect_server_def_cycles(v, tir, state, stack, reported, errors);
        }
    }
    stack.pop();
    state[u] = 2;
}

fn check_derives_and_queries(
    tir: &mut TirProgram,
    items: &[ast::Item],
    errors: &mut Vec<Diagnostic>,
) {
    #[derive(Clone, Copy)]
    enum DeclRef<'a> {
        Query(&'a ast::QueryDecl),
        Derive(&'a ast::DeriveDecl),
    }

    let n = tir.derives.len();
    let mut deps: Vec<Vec<(usize, Span)>> = vec![Vec::new(); n];
    let mut ast_by_idx: Vec<Option<DeclRef<'_>>> = vec![None; n];

    for item in items {
        match &item.kind {
            ast::ItemKind::Query(q) => {
                if let Some(&idx) = tir.derive_by_name.get(&q.name.name) {
                    ast_by_idx[idx] = Some(DeclRef::Query(q));
                    let mut found = Vec::new();
                    collect_derive_refs_in_block(&q.body, &tir.derive_by_name, &mut found);
                    deps[idx] = found;
                }
            }
            ast::ItemKind::Derive(d) => {
                if let Some(&idx) = tir.derive_by_name.get(&d.name.name) {
                    ast_by_idx[idx] = Some(DeclRef::Derive(d));
                    let mut found = Vec::new();
                    collect_derive_refs_in_block(&d.body, &tir.derive_by_name, &mut found);
                    deps[idx] = found;
                }
            }
            _ => {}
        }
    }

    // Cycle detection via DFS, then canonical Kahn topological order by name.
    let mut state = vec![0u8; n];
    let mut dfs_order = Vec::with_capacity(n);
    for i in 0..n {
        if state[i] == 0 {
            topo_derive(i, &deps, &mut state, &mut dfs_order, tir, errors);
        }
    }
    let order = kahn_topo_order(n, &deps, |i| tir.derives[i].name.as_str());
    tir.derive_order = order.clone();

    for idx in order {
        let Some(decl) = ast_by_idx[idx].as_ref() else {
            continue;
        };
        let (is_query, name, ast_params, ast_ret, body) = match decl {
            DeclRef::Query(q) => (true, &q.name, &q.params, &q.ret, &q.body),
            DeclRef::Derive(d) => (false, &d.name, &d.params, &d.ret, &d.body),
        };
        let kind_word = if is_query { "query" } else { "derive" };
        tir.derives[idx].kind = if is_query {
            DeriveKind::Relational
        } else {
            DeriveKind::Compute
        };

        if is_query {
            let valid_rel = body.stmts.len() == 1
                && matches!(
                    &body.stmts[0].kind,
                    ast::StmtKind::Expr(e) if expr::is_relational_derive_expr(e, tir)
                );
            if !valid_rel {
                errors.push(
                    Diagnostic::new(
                        format!(
                            "`query {}` body must be a single SQL-lowered relational chain",
                            name.name
                        ),
                        body.span,
                    )
                    .label("use `derive` for pure reactive computations"),
                );
            }
        }

        let mut unique_dep_pairs: Vec<(String, usize)> = deps[idx]
            .iter()
            .map(|(d_idx, _)| (tir.derives[*d_idx].name.clone(), *d_idx))
            .collect();
        unique_dep_pairs.sort();
        unique_dep_pairs.dedup_by_key(|(_, d_idx)| *d_idx);
        tir.derives[idx].deps = unique_dep_pairs
            .into_iter()
            .map(|(_, d_idx)| d_idx)
            .collect();

        let kind_plural = if kind_word == "query" {
            "queries"
        } else {
            "derives"
        };
        let params = tir.derives[idx].params.clone();
        for ((pname, pty), ast_p) in params.iter().zip(ast_params.iter()) {
            if !pty.is_error() && is_server_only_type(tir, pty) {
                errors.push(
                    Diagnostic::new(
                        format!(
                            "`{kind_word} {}` parameter `{pname}` cannot use server-only type `{}`",
                            name.name,
                            pty.display(tir)
                        ),
                        ast_p.ty.span,
                    )
                    .label(format!("{kind_plural} cannot expose server-only types")),
                );
            }
            if contains_viewer_type(tir, pty) {
                errors.push(
                    Diagnostic::new(
                        format!(
                            "`Viewer` cannot be used in parameter `{pname}` of `{kind_word} {}`",
                            name.name
                        ),
                        name.span,
                    )
                    .label("use `Viewer.current()` or pass the `auth` user entity type instead"),
                );
            }
        }
        let declared_ret = if ast_ret.is_some() {
            let rt = tir.derives[idx].ret.clone();
            if !rt.is_error() && is_server_only_type(tir, &rt) {
                let ret_span = ast_ret.as_ref().map(|t| t.span).unwrap_or(name.span);
                errors.push(
                    Diagnostic::new(
                        format!(
                            "`{kind_word} {}` cannot return server-only type `{}`",
                            name.name,
                            rt.display(tir)
                        ),
                        ret_span,
                    )
                    .label(format!("{kind_plural} cannot expose server-only types")),
                );
            }
            if contains_viewer_type(tir, &rt) {
                errors.push(
                    Diagnostic::new(
                        format!(
                            "`Viewer` cannot be used in the return type of `{kind_word} {}`",
                            name.name
                        ),
                        name.span,
                    )
                    .label("return the `auth` user entity type instead"),
                );
            }
            Some(rt)
        } else {
            None
        };
        let ctx_kind = if is_query {
            expr::ContextKind::Query
        } else {
            expr::ContextKind::DeriveCompute
        };
        let mut checker = expr::ExprChecker::new(tir, ctx_kind, errors);
        for (pname, ty) in params {
            checker.bind_param(pname, ty, name.span);
        }
        let got = checker.check_block(body, declared_ret.as_ref());
        checker.finish_scope_checks();
        if let Some(exp) = &declared_ret
            && !exp.is_error()
            && !got.is_error()
            && got != Ty::Never
            && &got != exp
        {
            checker.error(
                format!(
                    "`{kind_word} {}` has type `{}`, expected `{}`",
                    name.name,
                    got.display(checker.tir),
                    exp.display(checker.tir)
                ),
                body.span,
                None,
            );
        }
        let reads = checker.read_tables.clone();
        let direct_reads = checker.direct_read_tables.clone();
        let read_cols = checker.read_columns.clone();
        let called_defs = checker.called_defs.clone();
        let called_queries = checker.called_queries.clone();
        let own_uses_viewer = checker.uses_viewer;
        let own_uses_client = checker.uses_client;
        drop(checker);
        let uses_viewer = own_uses_viewer
            || tir.derives[idx]
                .deps
                .iter()
                .any(|&dep| tir.derives[dep].uses_viewer);
        let uses_client = own_uses_client
            || tir.derives[idx]
                .deps
                .iter()
                .any(|&dep| tir.derives[dep].uses_client);
        tir.derives[idx].ret = declared_ret.unwrap_or(got);
        tir.derives[idx].reads_tables = reads;
        tir.derives[idx].direct_read_tables = direct_reads;
        tir.derives[idx].read_columns = read_cols;
        tir.derives[idx].called_defs = called_defs;
        tir.derives[idx].called_queries = called_queries;
        tir.derives[idx].uses_viewer = uses_viewer;
        tir.derives[idx].uses_client = uses_client;
    }
}

fn topo_derive(
    u: usize,
    deps: &[Vec<(usize, Span)>],
    state: &mut [u8],
    order: &mut Vec<usize>,
    tir: &TirProgram,
    errors: &mut Vec<Diagnostic>,
) {
    state[u] = 1;
    for &(v, span) in &deps[u] {
        if state[v] == 1 {
            errors.push(
                Diagnostic::new(
                    format!(
                        "cyclic `derive` dependency involving `{}` and `{}`",
                        tir.derives[u].name, tir.derives[v].name
                    ),
                    span,
                )
                .label("the `derive` graph must be a DAG"),
            );
        } else if state[v] == 0 {
            topo_derive(v, deps, state, order, tir, errors);
        }
    }
    state[u] = 2;
    order.push(u);
}

fn collect_derive_refs_in_block(
    block: &ast::Block,
    map: &HashMap<String, usize>,
    out: &mut Vec<(usize, Span)>,
) {
    for stmt in &block.stmts {
        match &stmt.kind {
            ast::StmtKind::Assign { value, .. } => collect_derive_refs_in_expr(value, map, out),
            ast::StmtKind::Return { value: Some(e), .. } => {
                collect_derive_refs_in_expr(e, map, out)
            }
            ast::StmtKind::While { cond, body } => {
                collect_derive_refs_in_expr(cond, map, out);
                collect_derive_refs_in_block(body, map, out);
            }
            ast::StmtKind::Each {
                collection,
                key,
                body,
                ..
            } => {
                collect_derive_refs_in_expr(collection, map, out);
                if let Some(k) = key {
                    collect_derive_refs_in_expr(&k.expr, map, out);
                }
                collect_derive_refs_in_block(body, map, out);
            }
            ast::StmtKind::Expr(e) => collect_derive_refs_in_expr(e, map, out),
            _ => {}
        }
    }
}

fn collect_derive_refs_in_expr(
    expr: &ast::Expr,
    map: &HashMap<String, usize>,
    out: &mut Vec<(usize, Span)>,
) {
    match &expr.kind {
        ast::ExprKind::TypeRef(name) => {
            if let Some(&idx) = map.get(name) {
                out.push((idx, expr.span));
            }
        }
        ast::ExprKind::Call { callee, args, .. } => {
            collect_derive_refs_in_expr(callee, map, out);
            for a in args {
                collect_derive_refs_in_expr(&a.value, map, out);
            }
        }
        ast::ExprKind::MethodCall { target, args, .. } => {
            collect_derive_refs_in_expr(target, map, out);
            for a in args {
                collect_derive_refs_in_expr(&a.value, map, out);
            }
        }
        ast::ExprKind::MethodBlock {
            target, args, body, ..
        } => {
            collect_derive_refs_in_expr(target, map, out);
            for a in args {
                collect_derive_refs_in_expr(&a.value, map, out);
            }
            collect_derive_refs_in_expr(body, map, out);
        }
        ast::ExprKind::Ternary {
            cond,
            then_expr,
            else_expr,
        } => {
            collect_derive_refs_in_expr(cond, map, out);
            collect_derive_refs_in_expr(then_expr, map, out);
            collect_derive_refs_in_expr(else_expr, map, out);
        }
        ast::ExprKind::EnumVariant { args, .. } => {
            for a in args {
                collect_derive_refs_in_expr(&a.value, map, out);
            }
        }
        ast::ExprKind::Field { target, .. } => collect_derive_refs_in_expr(target, map, out),
        ast::ExprKind::Index { target, index } => {
            collect_derive_refs_in_expr(target, map, out);
            collect_derive_refs_in_expr(index, map, out);
        }
        ast::ExprKind::Unary { expr, .. } => collect_derive_refs_in_expr(expr, map, out),
        ast::ExprKind::Binary { left, right, .. } => {
            collect_derive_refs_in_expr(left, map, out);
            collect_derive_refs_in_expr(right, map, out);
        }
        ast::ExprKind::List(xs) => {
            for x in xs {
                collect_derive_refs_in_expr(x, map, out);
            }
        }
        ast::ExprKind::NamedTuple(fs) => {
            for (_, x) in fs {
                collect_derive_refs_in_expr(x, map, out);
            }
        }
        ast::ExprKind::If {
            cond,
            then_block,
            else_block,
        } => {
            collect_derive_refs_in_expr(cond, map, out);
            collect_derive_refs_in_block(then_block, map, out);
            if let Some(eb) = else_block {
                collect_derive_refs_in_block(eb, map, out);
            }
        }
        ast::ExprKind::IfLet { value, body, .. } => {
            collect_derive_refs_in_expr(value, map, out);
            collect_derive_refs_in_block(body, map, out);
        }
        ast::ExprKind::Case {
            subject,
            arms,
            else_block,
        } => {
            collect_derive_refs_in_expr(subject, map, out);
            for arm in arms {
                collect_derive_refs_in_block(&arm.body, map, out);
            }
            if let Some(eb) = else_block {
                collect_derive_refs_in_block(eb, map, out);
            }
        }
        ast::ExprKind::Str(parts) => {
            for p in parts {
                if let ast::StrPart::Expr(e, _) = p {
                    collect_derive_refs_in_expr(e, map, out);
                }
            }
        }
        _ => {}
    }
}

fn check_mutations(tir: &mut TirProgram, items: &[ast::Item], errors: &mut Vec<Diagnostic>) {
    for item in items {
        if let ast::ItemKind::Mutation(m) = &item.kind
            && let Some(&idx) = tir.mutation_by_name.get(&m.name.name)
        {
            let params = tir.mutations[idx].params.clone();
            let ret = tir.mutations[idx].ret.clone();
            // Reject server-only and Viewer types in mutation parameters/returns.
            for (pname, pty) in &params {
                if is_server_only_type(tir, pty) {
                    errors.push(
                        Diagnostic::new(
                            format!(
                                "mutation parameter `{pname}` cannot use server-only type `{}`",
                                pty.display(tir)
                            ),
                            m.name.span,
                        )
                        .label("mutations operate strictly on synced scopes and entities"),
                    );
                }
                if contains_viewer_type(tir, pty) {
                    errors.push(
                        Diagnostic::new(
                            format!(
                                "`Viewer` cannot be used in parameter `{pname}` of `mutation {}`",
                                m.name.name
                            ),
                            m.name.span,
                        )
                        .label("pass the `auth` user entity type instead"),
                    );
                }
                if let Some(offender) = contains_regex_or_match_type(tir, pty) {
                    errors.push(
                        Diagnostic::new(
                            format!(
                                "`mutation {}` parameter `{pname}` cannot use `{offender}`",
                                m.name.name
                            ),
                            m.name.span,
                        )
                        .label("`Regex` and `RegexMatch` cannot cross mutation or wire boundaries"),
                    );
                }
            }
            if contains_viewer_type(tir, &ret) {
                errors.push(
                    Diagnostic::new(
                        format!(
                            "`Viewer` cannot be used in the return type of `mutation {}`",
                            m.name.name
                        ),
                        m.name.span,
                    )
                    .label("return the `auth` user entity type instead"),
                );
            }
            if let Some(offender) = contains_regex_or_match_type(tir, &ret) {
                errors.push(
                    Diagnostic::new(
                        format!("`mutation {}` cannot return `{offender}`", m.name.name),
                        m.name.span,
                    )
                    .label("`Regex` and `RegexMatch` cannot cross mutation or wire boundaries"),
                );
            }
            let mut checker = expr::ExprChecker::new(tir, expr::ContextKind::Mutation, errors);
            checker.expected_return = Some(ret.clone());
            for (name, ty) in params {
                checker.bind_param(name, ty, m.name.span);
            }
            let body_ty = checker.check_block(&m.body, Some(&ret));
            checker.finish_scope_checks();
            if ret != Ty::Unit
                && !body_ty.is_error()
                && body_ty != Ty::Never
                && !ret.is_error()
                && body_ty != ret
            {
                checker.error(
                    format!(
                        "`mutation {}` returns `{}`, expected `{}`",
                        m.name.name,
                        body_ty.display(checker.tir),
                        ret.display(checker.tir)
                    ),
                    m.body.span,
                    None,
                );
            }
        }
    }
}

fn check_server_actions(tir: &mut TirProgram, items: &[ast::Item], errors: &mut Vec<Diagnostic>) {
    for item in items {
        if let ast::ItemKind::ServerAction(a) = &item.kind
            && let Some(&idx) = tir.server_action_by_name.get(&a.name.name)
        {
            let params = tir.server_actions[idx].params.clone();
            let ret = tir.server_actions[idx].ret.clone();
            for ((_, pty), ast_p) in params.iter().zip(a.params.iter()) {
                if let Some(offender) = forbidden_wire_type(tir, pty) {
                    errors.push(
                        Diagnostic::new(
                            format!(
                                "`server action {}` cannot expose `{offender}` across the wire",
                                a.name.name
                            ),
                            ast_p.ty.span,
                        )
                        .label("`server` tables, `Viewer`, `client resource`, `Stamped`, and route targets cannot appear in parameters or return types"),
                    );
                }
            }
            if let Some(offender) = forbidden_wire_type(tir, &ret) {
                let ret_span = a.ret.as_ref().map(|t| t.span).unwrap_or(a.name.span);
                errors.push(
                    Diagnostic::new(
                        format!(
                            "`server action {}` cannot expose `{offender}` across the wire",
                            a.name.name
                        ),
                        ret_span,
                    )
                    .label("`server` tables, `Viewer`, `client resource`, `Stamped`, and route targets cannot appear in parameters or return types"),
                );
            }

            let mut checker = expr::ExprChecker::new(tir, expr::ContextKind::ServerAction, errors);
            checker.current_server_action = Some(idx);
            checker.expected_return = Some(ret.clone());
            for (name, ty) in params {
                checker.bind_param(name, ty, a.name.span);
            }
            let body_ty = checker.check_block(&a.body, Some(&ret));
            checker.finish_scope_checks();
            let mut uses_password = checker.uses_password;
            let mut uses_session = checker.uses_session;
            let called_defs = checker.called_defs.clone();
            if ret != Ty::Unit
                && !body_ty.is_error()
                && body_ty != Ty::Never
                && !ret.is_error()
                && body_ty != ret
            {
                checker.error(
                    format!(
                        "`server action {}` returns `{}`, expected `{}`",
                        a.name.name,
                        body_ty.display(checker.tir),
                        ret.display(checker.tir)
                    ),
                    a.body.span,
                    None,
                );
            }
            drop(checker);
            for &d_idx in &called_defs {
                if tir.defs[d_idx].uses_password_hash || tir.defs[d_idx].uses_password_verify {
                    uses_password = true;
                }
                if tir.defs[d_idx].uses_session {
                    uses_session = true;
                }
            }
            tir.server_actions[idx].uses_password = uses_password;
            tir.server_actions[idx].uses_session = uses_session;
            tir.server_actions[idx].called_defs = called_defs;

            // Enforce crypto-before-write invariant so async `Password.*` never executes
            // inside an open SQLite `BEGIN IMMEDIATE` transaction.
            let _ = check_crypto_before_write_block(tir, &a.body, false, false, errors);
        }
    }
}

fn check_seeds(tir: &mut TirProgram, items: &[ast::Item], errors: &mut Vec<Diagnostic>) {
    let mut adj: Vec<Vec<(usize, Span)>> = vec![Vec::new(); tir.seeds.len()];
    let mut seed_bodies: Vec<Option<ast::Block>> = vec![None; tir.seeds.len()];

    for item in items {
        if let ast::ItemKind::Seed(s) = &item.kind
            && let Some(&idx) = tir.seed_by_name.get(&s.name.name)
        {
            let params = tir.seeds[idx].params.clone();
            let ret = tir.seeds[idx].ret.clone();

            for (p_ast, (pname, pty, _)) in s.params.iter().zip(params.iter()) {
                if let Some(bad) = forbidden_seed_type(tir, pty, false) {
                    errors.push(
                        Diagnostic::new(
                            format!(
                                "`seed {}` parameter `{pname}` cannot use type `{bad}`",
                                s.name.name
                            ),
                            p_ast.span,
                        )
                        .label("seed parameters must be scalars, handles, `Id<T>`, records, enums, `Option`, or lists"),
                    );
                }
            }

            if let Some(bad) = forbidden_seed_type(tir, &ret, true) {
                errors.push(
                    Diagnostic::new(
                        format!("`seed {}` cannot return type `{bad}`", s.name.name),
                        s.ret.as_ref().map(|t| t.span).unwrap_or(s.name.span),
                    )
                    .label("seed return types cannot contain `Viewer`, `ClientResource`, `RouteTarget`, `Stamped`, `Component`, or `Result`"),
                );
            }

            let mut checker = expr::ExprChecker::new(
                tir,
                expr::ContextKind::Seed {
                    is_bootstrap: s.is_bootstrap,
                },
                errors,
            );
            checker.expected_return = Some(ret.clone());
            for (p_ast, (pname, pty, _)) in s.params.iter().zip(params.iter()) {
                checker.bind_param(pname.clone(), pty.clone(), p_ast.name.span);
            }
            let body_ty = checker.check_block(&s.body, Some(&ret));
            checker.finish_scope_checks();
            let mut written_tables = checker.written_tables.clone();
            let applied_seeds = checker.applied_seeds.clone();
            let mut uses_password = checker.uses_password;
            let called_defs = checker.called_defs.clone();
            if ret != Ty::Unit
                && !body_ty.is_error()
                && body_ty != Ty::Never
                && !ret.is_error()
                && body_ty != ret
            {
                checker.error(
                    format!(
                        "`seed {}` returns `{}`, expected `{}`",
                        s.name.name,
                        body_ty.display(checker.tir),
                        ret.display(checker.tir)
                    ),
                    s.body.span,
                    None,
                );
            }
            drop(checker);

            for &d_idx in &called_defs {
                let d_info = &tir.defs[d_idx];
                written_tables.extend(d_info.writes_tables.iter().copied());
                if d_info.uses_password_hash {
                    uses_password = true;
                }
            }

            tir.seeds[idx].direct_writes = written_tables;
            tir.seeds[idx].uses_password_hash_direct = uses_password;
            for &(sub_idx, sp) in &applied_seeds {
                let sub_name = tir.seeds[sub_idx].name.clone();
                tir.seeds[idx].applies.insert(sub_name);
                adj[idx].push((sub_idx, sp));
            }
            seed_bodies[idx] = Some(s.body.clone());
        }
    }

    // Check acyclic seed DAG and compute topological order (callees before callers).
    let n = tir.seeds.len();
    let mut state = vec![0u8; n];
    let mut stack: Vec<usize> = Vec::new();
    let mut order: Vec<usize> = Vec::new();
    for i in 0..n {
        if state[i] == 0 {
            dfs_seed_dag(i, &adj, tir, &mut state, &mut stack, &mut order, errors);
        }
    }
    tir.seed_order = order.clone();

    // Propagate `(may_hash, may_write)`, `transitive_writes`, and `uses_password_hash_via` bottom-up.
    for &idx in &order {
        let mut may_hash = tir.seeds[idx].uses_password_hash_direct;
        let mut may_write = !tir.seeds[idx].direct_writes.is_empty();
        let mut trans_writes = tir.seeds[idx].direct_writes.clone();
        let mut hash_via = BTreeSet::new();
        for &(sub_idx, _) in &adj[idx] {
            if tir.seeds[sub_idx].may_hash {
                may_hash = true;
                hash_via.insert(tir.seeds[sub_idx].name.clone());
            }
            if tir.seeds[sub_idx].may_write {
                may_write = true;
            }
            let sub_w = tir.seeds[sub_idx].transitive_writes.clone();
            trans_writes.extend(sub_w);
        }
        tir.seeds[idx].may_hash = may_hash;
        tir.seeds[idx].may_write = may_write;
        tir.seeds[idx].transitive_writes = trans_writes;
        tir.seeds[idx].uses_password_hash_via = hash_via;
    }

    // Whole-DAG crypto-before-write check for every seed.
    for body in seed_bodies.iter().flatten() {
        let _ = check_crypto_before_write_block(tir, body, false, true, errors);
    }
}

fn dfs_seed_dag(
    u: usize,
    adj: &[Vec<(usize, Span)>],
    tir: &TirProgram,
    state: &mut [u8],
    stack: &mut Vec<usize>,
    order: &mut Vec<usize>,
    errors: &mut Vec<Diagnostic>,
) {
    state[u] = 1;
    stack.push(u);
    for &(v, sp) in &adj[u] {
        if state[v] == 1 {
            let pos = stack.iter().position(|&x| x == v).unwrap_or(0);
            let mut cycle_names: Vec<&str> = stack[pos..]
                .iter()
                .map(|&idx| tir.seeds[idx].name.as_str())
                .collect();
            cycle_names.push(tir.seeds[v].name.as_str());
            errors.push(
                Diagnostic::new(format!("seed cycle: {}", cycle_names.join(" -> ")), sp)
                    .label("seed `run` graph must be acyclic"),
            );
        } else if state[v] == 0 {
            dfs_seed_dag(v, adj, tir, state, stack, order, errors);
        }
    }
    stack.pop();
    state[u] = 2;
    order.push(u);
}

fn forbidden_seed_type(tir: &TirProgram, ty: &Ty, allow_unit: bool) -> Option<String> {
    let mut visited_structs = HashSet::new();
    let mut visited_enums = HashSet::new();
    forbidden_seed_type_rec(
        tir,
        ty,
        allow_unit,
        &mut visited_structs,
        &mut visited_enums,
    )
}

fn forbidden_seed_type_rec(
    tir: &TirProgram,
    ty: &Ty,
    allow_unit: bool,
    visited_structs: &mut HashSet<usize>,
    visited_enums: &mut HashSet<usize>,
) -> Option<String> {
    match ty {
        Ty::Unit if allow_unit => None,
        Ty::Unit
        | Ty::Viewer
        | Ty::ClientResource(_)
        | Ty::RouteTarget
        | Ty::Stamped(_)
        | Ty::Component(_)
        | Ty::TagRef(_)
        | Ty::Regex
        | Ty::RegexMatch
        | Ty::Result(_, _) => Some(ty.display(tir)),
        Ty::Option(inner) | Ty::List(inner) => {
            forbidden_seed_type_rec(tir, inner, false, visited_structs, visited_enums)
        }
        Ty::Map(k, v) => forbidden_seed_type_rec(tir, k, false, visited_structs, visited_enums)
            .or_else(|| forbidden_seed_type_rec(tir, v, false, visited_structs, visited_enums)),
        Ty::NamedTuple(fs) => fs.iter().find_map(|(_, t)| {
            forbidden_seed_type_rec(tir, t, false, visited_structs, visited_enums)
        }),
        Ty::Struct(i) => {
            if !visited_structs.insert(*i) {
                return None;
            }
            tir.structs[*i].fields.iter().find_map(|(_, t, _)| {
                forbidden_seed_type_rec(tir, t, false, visited_structs, visited_enums)
            })
        }
        Ty::Enum(i) => {
            if !visited_enums.insert(*i) {
                return None;
            }
            tir.enums[*i].variants.iter().find_map(|v| {
                v.fields.iter().find_map(|(_, t, _)| {
                    forbidden_seed_type_rec(tir, t, false, visited_structs, visited_enums)
                })
            })
        }
        _ => None,
    }
}

pub(crate) fn check_crypto_before_write_block(
    tir: &TirProgram,
    block: &ast::Block,
    mut wrote: bool,
    is_seed: bool,
    errors: &mut Vec<Diagnostic>,
) -> (bool, bool) {
    let mut diverges = false;
    for stmt in &block.stmts {
        let (st_wrote, st_div) = check_crypto_before_write_stmt(tir, stmt, wrote, is_seed, errors);
        wrote = st_wrote;
        if st_div {
            diverges = true;
            break;
        }
    }
    (wrote, diverges)
}

fn check_crypto_before_write_stmt(
    tir: &TirProgram,
    stmt: &ast::Stmt,
    wrote: bool,
    is_seed: bool,
    errors: &mut Vec<Diagnostic>,
) -> (bool, bool) {
    match &stmt.kind {
        ast::StmtKind::Assign { value, .. } => {
            let (w, d) = check_crypto_before_write_expr(tir, value, wrote, is_seed, errors);
            (w, d)
        }
        ast::StmtKind::Return { value: opt, .. } => {
            let w = if let Some(e) = opt {
                check_crypto_before_write_expr(tir, e, wrote, is_seed, errors).0
            } else {
                wrote
            };
            (w, true)
        }
        ast::StmtKind::Break | ast::StmtKind::Next => (wrote, false),
        ast::StmtKind::While { cond, body } => {
            let (w1, _) = check_crypto_before_write_expr(tir, cond, wrote, is_seed, errors);
            let (body_w, body_div) =
                check_crypto_before_write_block(tir, body, w1, is_seed, errors);
            // If a non-diverging iteration can write, re-check the condition and body with `wrote = true`
            // so a second iteration cannot call `Password.*` after a write.
            if !w1 && body_w && !body_div {
                let mut loop_errs = Vec::new();
                let _ = check_crypto_before_write_expr(tir, cond, true, is_seed, &mut loop_errs);
                let _ = check_crypto_before_write_block(tir, body, true, is_seed, &mut loop_errs);
                errors.extend(loop_errs);
            }
            (w1 || (body_w && !body_div), false)
        }
        ast::StmtKind::Each {
            collection, body, ..
        } => {
            let (w1, _) = check_crypto_before_write_expr(tir, collection, wrote, is_seed, errors);
            let (body_w, body_div) =
                check_crypto_before_write_block(tir, body, w1, is_seed, errors);
            if !w1 && body_w && !body_div {
                let _ = check_crypto_before_write_block(tir, body, true, is_seed, errors);
            }
            (w1 || (body_w && !body_div), false)
        }
        ast::StmtKind::Update { target, args } => {
            let mut w = check_crypto_before_write_expr(tir, target, wrote, is_seed, errors).0;
            for a in args {
                w = check_crypto_before_write_expr(tir, &a.value, w, is_seed, errors).0;
            }
            let _ = w;
            (true, false)
        }
        ast::StmtKind::Despawn { target } => {
            let _ = check_crypto_before_write_expr(tir, target, wrote, is_seed, errors);
            (true, false)
        }
        ast::StmtKind::SetComponent { target, args, .. } => {
            let mut w = check_crypto_before_write_expr(tir, target, wrote, is_seed, errors).0;
            for a in args {
                w = check_crypto_before_write_expr(tir, &a.value, w, is_seed, errors).0;
            }
            let _ = w;
            (true, false)
        }
        ast::StmtKind::Remove { target, .. } | ast::StmtKind::AddTag { target, .. } => {
            let _ = check_crypto_before_write_expr(tir, target, wrote, is_seed, errors);
            (true, false)
        }
        ast::StmtKind::Expr(e) => check_crypto_before_write_expr(tir, e, wrote, is_seed, errors),
        _ => (wrote, false),
    }
}

fn check_crypto_before_write_expr(
    tir: &TirProgram,
    expr: &ast::Expr,
    wrote: bool,
    is_seed: bool,
    errors: &mut Vec<Diagnostic>,
) -> (bool, bool) {
    if tir.entity_ops.contains_key(&expr.span) {
        // Entity mutation statement (`.update`, `.add`, `.remove`, `.despawn`):
        // check sub-expressions first, then mark written.
        match &expr.kind {
            ast::ExprKind::MethodCall { target, args, .. } => {
                let mut w = check_crypto_before_write_expr(tir, target, wrote, is_seed, errors).0;
                for a in args {
                    w = check_crypto_before_write_expr(tir, &a.value, w, is_seed, errors).0;
                }
                let _ = w;
            }
            ast::ExprKind::Field { target, .. } => {
                let _ = check_crypto_before_write_expr(tir, target, wrote, is_seed, errors);
            }
            _ => {}
        }
        return (true, false);
    }

    match &expr.kind {
        ast::ExprKind::Spawn { args, .. } => {
            let mut w = wrote;
            for a in args {
                w = check_crypto_before_write_expr(tir, &a.value, w, is_seed, errors).0;
            }
            let _ = w;
            (true, false)
        }
        ast::ExprKind::Ensure { args, .. } => {
            let mut w = wrote;
            for a in args {
                w = check_crypto_before_write_expr(tir, &a.value, w, is_seed, errors).0;
            }
            let _ = w;
            (true, false)
        }
        ast::ExprKind::Run { name, args, .. } => {
            let mut w = wrote;
            for a in args {
                w = check_crypto_before_write_expr(tir, &a.value, w, is_seed, errors).0;
            }
            if let Some(&s_idx) = tir.seed_by_name.get(&name.name) {
                let sub = &tir.seeds[s_idx];
                if w && sub.may_hash {
                    errors.push(
                        Diagnostic::new(
                            format!(
                                "cannot call `Password.hash` or hashing seed `{}` after a database write",
                                name.name
                            ),
                            expr.span,
                        )
                        .label(
                            "hash passwords and run user-hashing seeds before writing to the database",
                        ),
                    );
                }
                return (w || sub.may_write, false);
            }
            (w, false)
        }
        ast::ExprKind::Field { target, .. } => {
            check_crypto_before_write_expr(tir, target, wrote, is_seed, errors)
        }
        ast::ExprKind::MethodCall {
            target,
            method,
            args,
            ..
        } => {
            if let ast::ExprKind::TypeRef(tn) = &target.kind {
                if tn == "Password" && matches!(method.name.as_str(), "hash" | "verify?") {
                    let mut w = wrote;
                    for a in args {
                        w = check_crypto_before_write_expr(tir, &a.value, w, is_seed, errors).0;
                    }
                    if w {
                        if is_seed {
                            errors.push(
                                Diagnostic::new(
                                    "cannot call `Password.hash` after a database write",
                                    expr.span,
                                )
                                .label("hash passwords and run user-hashing seeds before writing to the database"),
                            );
                        } else {
                            errors.push(
                                Diagnostic::new(
                                    "`Password` calls cannot appear after database or session writes in a `server action`",
                                    expr.span,
                                )
                                .label("compute `Password.hash` or `Password.verify?` before writing to the database or session"),
                            );
                        }
                    }
                    return (w, false);
                }
                if tn == "Session"
                    && matches!(method.name.as_str(), "create!" | "revoke!" | "revoke_all!")
                {
                    let mut w = wrote;
                    for a in args {
                        w = check_crypto_before_write_expr(tir, &a.value, w, is_seed, errors).0;
                    }
                    let _ = w;
                    return (true, false);
                }
            }
            let mut w = check_crypto_before_write_expr(tir, target, wrote, is_seed, errors).0;
            for a in args {
                w = check_crypto_before_write_expr(tir, &a.value, w, is_seed, errors).0;
            }
            (w, false)
        }
        ast::ExprKind::MethodBlock {
            target, args, body, ..
        } => {
            let mut w = check_crypto_before_write_expr(tir, target, wrote, is_seed, errors).0;
            for a in args {
                w = check_crypto_before_write_expr(tir, &a.value, w, is_seed, errors).0;
            }
            let (bw, _) = check_crypto_before_write_expr(tir, body, w, is_seed, errors);
            if bw && !w {
                let _ = check_crypto_before_write_expr(tir, body, true, is_seed, errors);
            }
            (w || bw, false)
        }
        ast::ExprKind::Call { callee, args, .. } => {
            let mut w = check_crypto_before_write_expr(tir, callee, wrote, is_seed, errors).0;
            for a in args {
                w = check_crypto_before_write_expr(tir, &a.value, w, is_seed, errors).0;
            }
            if let ast::ExprKind::Var(name) = &callee.kind
                && let Some(&d_idx) = tir.def_by_name.get(name)
            {
                let d_info = &tir.defs[d_idx];
                if d_info.tier == ast::DefTier::Server {
                    if w && is_seed && d_info.uses_password_hash {
                        errors.push(
                            Diagnostic::new(
                                format!(
                                    "cannot call `server function {}` (uses `Password.hash`) after a database write",
                                    d_info.name
                                ),
                                expr.span,
                            )
                            .label("call password-hashing helpers before writing to the database"),
                        );
                    } else if w
                        && !is_seed
                        && (d_info.uses_password_hash || d_info.uses_password_verify)
                    {
                        errors.push(
                            Diagnostic::new(
                                format!(
                                    "cannot call `server function {}` (uses `Password`) after database or session writes",
                                    d_info.name
                                ),
                                expr.span,
                            )
                            .label("compute `Password.hash` or `Password.verify?` before writing to the database or session"),
                        );
                    }
                    if !d_info.writes_tables.is_empty() || d_info.uses_session {
                        w = true;
                    }
                }
            }
            (w, false)
        }
        ast::ExprKind::EnumVariant { args, .. } => {
            let mut w = wrote;
            for a in args {
                w = check_crypto_before_write_expr(tir, &a.value, w, is_seed, errors).0;
            }
            (w, false)
        }
        ast::ExprKind::Unary { expr: inner, .. } => {
            check_crypto_before_write_expr(tir, inner, wrote, is_seed, errors)
        }
        ast::ExprKind::Binary { left, right, .. } => {
            let (w1, _) = check_crypto_before_write_expr(tir, left, wrote, is_seed, errors);
            let (w2, _) = check_crypto_before_write_expr(tir, right, w1, is_seed, errors);
            (w2, false)
        }
        ast::ExprKind::Ternary {
            cond,
            then_expr,
            else_expr,
        } => {
            let (w0, _) = check_crypto_before_write_expr(tir, cond, wrote, is_seed, errors);
            let (wt, dt) = check_crypto_before_write_expr(tir, then_expr, w0, is_seed, errors);
            let (we, de) = check_crypto_before_write_expr(tir, else_expr, w0, is_seed, errors);
            (w0 || (wt && !dt) || (we && !de), dt && de)
        }
        ast::ExprKind::Index { target, index } => {
            let (w1, _) = check_crypto_before_write_expr(tir, target, wrote, is_seed, errors);
            let (w2, _) = check_crypto_before_write_expr(tir, index, w1, is_seed, errors);
            (w2, false)
        }
        ast::ExprKind::List(xs) => {
            let mut w = wrote;
            for x in xs {
                w = check_crypto_before_write_expr(tir, x, w, is_seed, errors).0;
            }
            (w, false)
        }
        ast::ExprKind::NamedTuple(fs) => {
            let mut w = wrote;
            for (_, x) in fs {
                w = check_crypto_before_write_expr(tir, x, w, is_seed, errors).0;
            }
            (w, false)
        }
        ast::ExprKind::Str(parts) => {
            let mut w = wrote;
            for p in parts {
                if let ast::StrPart::Expr(e, _) = p {
                    w = check_crypto_before_write_expr(tir, e, w, is_seed, errors).0;
                }
            }
            (w, false)
        }
        ast::ExprKind::If {
            cond,
            then_block,
            else_block,
        } => {
            let (w0, _) = check_crypto_before_write_expr(tir, cond, wrote, is_seed, errors);
            let (wt, dt) = check_crypto_before_write_block(tir, then_block, w0, is_seed, errors);
            if let Some(eb) = else_block {
                let (we, de) = check_crypto_before_write_block(tir, eb, w0, is_seed, errors);
                (w0 || (wt && !dt) || (we && !de), dt && de)
            } else {
                (w0 || (wt && !dt), false)
            }
        }
        ast::ExprKind::IfLet { value, body, .. } => {
            let (w0, _) = check_crypto_before_write_expr(tir, value, wrote, is_seed, errors);
            let (wt, dt) = check_crypto_before_write_block(tir, body, w0, is_seed, errors);
            (w0 || (wt && !dt), false)
        }
        ast::ExprKind::Case {
            subject,
            arms,
            else_block,
        } => {
            let (w0, _) = check_crypto_before_write_expr(tir, subject, wrote, is_seed, errors);
            let mut any_non_div_wrote = false;
            let mut all_div = true;
            for arm in arms {
                let (wa, da) = check_crypto_before_write_block(tir, &arm.body, w0, is_seed, errors);
                if !da {
                    all_div = false;
                    if wa {
                        any_non_div_wrote = true;
                    }
                }
            }
            if let Some(eb) = else_block {
                let (we, de) = check_crypto_before_write_block(tir, eb, w0, is_seed, errors);
                if !de {
                    all_div = false;
                    if we {
                        any_non_div_wrote = true;
                    }
                }
            }
            (w0 || any_non_div_wrote, all_div && !arms.is_empty())
        }
        ast::ExprKind::Each {
            collection, body, ..
        } => {
            let (w1, _) = check_crypto_before_write_expr(tir, collection, wrote, is_seed, errors);
            let (body_w, body_div) =
                check_crypto_before_write_block(tir, body, w1, is_seed, errors);
            if !w1 && body_w && !body_div {
                let _ = check_crypto_before_write_block(tir, body, true, is_seed, errors);
            }
            (w1 || (body_w && !body_div), false)
        }
        _ => (wrote, false),
    }
}

pub(crate) struct BackfillCheckResult {
    pub uses_password: bool,
    pub uses_despawn: bool,
}

pub(crate) fn check_backfill_block(
    synth_tir: &mut TirProgram,
    block: &ast::Block,
    forbidden_schema_deps: HashSet<String>,
    errors: &mut Vec<Diagnostic>,
) -> BackfillCheckResult {
    let mut checker =
        expr::ExprChecker::new(synth_tir, expr::ContextKind::MigrationBackfill, errors);
    checker.forbidden_schema_deps = forbidden_schema_deps;
    checker.expected_return = Some(Ty::Unit);
    let _ = checker.check_block(block, Some(&Ty::Unit));
    checker.finish_scope_checks();
    let uses_password = checker.uses_password;
    let uses_despawn = checker.uses_despawn;
    drop(checker);
    let _ = check_crypto_before_write_block(synth_tir, block, false, true, errors);
    BackfillCheckResult {
        uses_password,
        uses_despawn,
    }
}

pub(crate) fn check_const_expr_in_tir(
    tir: &mut TirProgram,
    expr: &ast::Expr,
    expected: &Ty,
    errors: &mut Vec<Diagnostic>,
) -> Ty {
    let mut c = expr::ExprChecker::new(tir, expr::ContextKind::Const, errors);
    c.check_expr(expr, Some(expected))
}

fn check_client_viewer_policy(tir: &TirProgram, errors: &mut Vec<Diagnostic>) {
    let Some(span) = tir.uses_client_viewer else {
        return;
    };
    let Some(auth_idx) = tir.auth_user else {
        return;
    };
    let uname = &tir.entities[auth_idx].name;
    let has_read_allow = tir
        .policy_for(PolicyTarget::Entity(auth_idx))
        .is_some_and(|pol| {
            pol.rules
                .iter()
                .any(|r| r.effect == PolicyEffect::Allow && r.actions.contains(&PolicyAction::Read))
        });
    if !has_read_allow {
        errors.push(
            Diagnostic::new(
                format!("`Viewer.current()` requires an `allow [Action::Read]` rule on `policy {uname}`"),
                span,
            )
            .label(format!(
                "add `allow [Action::Read] for Viewer {{ user, u => u.id == user.id }}` to `policy {uname}`"
            )),
        );
    }
}

/// The codec scalar of a route parameter type and whether it is an `Option`.
pub fn route_scalar(tir: &TirProgram, ty: &Ty) -> (crate::query_codec::Scalar, bool) {
    routes::scalar_of(tir, ty)
}

/// The codec schema of a route's query parameters, in `?` order.
pub fn route_query_schema(
    tir: &TirProgram,
    query: &[QueryParamInfo],
) -> Vec<crate::query_codec::QParam> {
    routes::query_schema(tir, query)
}

/// The specificity order key of a route template's path part (before `?`).
pub fn route_specificity_key(template: &str) -> (Vec<(bool, String)>, usize) {
    let path = template.split('?').next().unwrap_or("");
    let segs: Vec<(bool, String)> = path
        .split('/')
        .filter(|s| !s.is_empty())
        .map(|s| {
            if s.starts_with(':') {
                (true, String::new())
            } else {
                (false, s.to_string())
            }
        })
        .collect();
    let len = segs.len();
    (segs, len)
}

fn check_routes_and_views(tir: &mut TirProgram, items: &[ast::Item], errors: &mut Vec<Diagnostic>) {
    // First register all routes so `Routes.ViewName(...)` resolves inside every view.
    let mut seen_paths: HashMap<Vec<String>, Span> = HashMap::new();
    let mut seen_skeletons: HashMap<Vec<Option<String>>, (String, Span)> = HashMap::new();
    let mut earlier_paths: Vec<(String, Span)> = Vec::new();
    let const_exprs = routes::const_exprs(items);
    for item in items {
        if let ast::ItemKind::Route(r) = &item.kind {
            let tpl = routes::split_template(&r.path, r.path_span, errors);
            let path = tpl.path.clone();
            if !path.starts_with('/') {
                errors.push(
                    Diagnostic::new("route path must start with `/`", r.path_span)
                        .label("prefix the path with `/`"),
                );
            }
            if path.split('/').find(|s| !s.is_empty()) == Some("_noon") {
                errors.push(
                    Diagnostic::new(
                        format!("route path `{path}` uses the reserved prefix `/_noon/`"),
                        r.path_span,
                    )
                    .label("`/_noon/` serves runtime endpoints; choose another first segment"),
                );
            }
            let norm_segs: Vec<String> = path
                .split('/')
                .filter(|s| !s.is_empty())
                .map(str::to_string)
                .collect();
            let skeleton: Vec<Option<String>> = norm_segs
                .iter()
                .map(|s| {
                    if s.starts_with(':') {
                        None
                    } else {
                        Some(s.clone())
                    }
                })
                .collect();
            if let Some(&prev) = seen_paths.get(&norm_segs) {
                errors.push(
                    Diagnostic::new(format!("duplicate route path `{path}`"), r.path_span)
                        .note("first declared here", prev),
                );
            } else {
                seen_paths.insert(norm_segs, r.path_span);
                if let Some((prev_path, prev_span)) = seen_skeletons.get(&skeleton) {
                    errors.push(
                        Diagnostic::new(
                            format!("ambiguous route path `{path}`; conflicts with `{prev_path}`"),
                            r.path_span,
                        )
                        .label("routes cannot share the same static and `:param` segment positions")
                        .note("first declared here", *prev_span),
                    );
                } else {
                    seen_skeletons.insert(skeleton, (path.clone(), r.path_span));
                    routes::check_crossed_overlap(&path, r.path_span, &earlier_paths, errors);
                }
            }
            earlier_paths.push((path.clone(), r.path_span));
            let path_params: Vec<String> = path
                .split('/')
                .filter_map(|seg| seg.strip_prefix(':').map(str::to_string))
                .collect();
            let mut seen_path_params: HashSet<&str> = HashSet::new();
            for pp in &path_params {
                if pp.is_empty() {
                    errors.push(
                        Diagnostic::new(
                            "route path has an empty parameter segment `:`",
                            r.path_span,
                        )
                        .label("name the route parameter after `:`"),
                    );
                } else if !seen_path_params.insert(pp.as_str()) {
                    errors.push(
                        Diagnostic::new(
                            format!("duplicate route path parameter `:{pp}`"),
                            r.path_span,
                        )
                        .label("each `:param` name in a route path must be unique"),
                    );
                }
            }
            if path_params.is_empty()
                && let Some(ep) = r.empty_parens
            {
                errors.push(empty_parens_decl_diag(
                    "zero-parameter `route`",
                    &r.view.name,
                    ep,
                ));
            }
            let plain_params: Vec<ast::Param> = r
                .params
                .iter()
                .map(|p| ast::Param {
                    name: p.name.clone(),
                    ty: p.ty.clone(),
                    span: p.span,
                })
                .collect();
            let params = resolve_params(tir, &plain_params, errors);
            for ((pn, pty), ast_p) in params.iter().zip(r.params.iter()) {
                if !pty.is_error() && is_server_only_type(tir, pty) {
                    errors.push(
                        Diagnostic::new(
                            format!(
                                "route parameter `{pn}` cannot use server-only type `{}`",
                                pty.display(tir)
                            ),
                            ast_p.ty.span,
                        )
                        .label("route parameters cannot expose server-only types"),
                    );
                }
            }
            let declared_names: HashSet<&str> = params.iter().map(|(n, _)| n.as_str()).collect();
            for pp in &path_params {
                if !pp.is_empty() && !declared_names.contains(pp.as_str()) {
                    errors.push(
                        Diagnostic::new(
                            format!("route path parameter `:{pp}` is missing from parameter list"),
                            r.path_span,
                        )
                        .label(format!("add `{pp}: <Type>` after `to {}`", r.view.name)),
                    );
                }
            }
            for q in &tpl.query {
                if !declared_names.contains(q.as_str()) {
                    errors.push(
                        Diagnostic::new(
                            format!("route query parameter `?{q}` is missing from parameter list"),
                            r.path_span,
                        )
                        .label(format!(
                            "add `{q}: <Type> = <default>` after `to {}`",
                            r.view.name
                        )),
                    );
                }
            }
            let mut seen_query = false;
            let mut query_infos: Vec<(String, QueryParamInfo)> = Vec::new();
            for ((pn, pty), ast_p) in params.iter().zip(r.params.iter()) {
                let is_path = path_params.iter().any(|pp| pp == pn);
                let is_query = tpl.query.iter().any(|q| q == pn);
                if !is_path && !is_query {
                    errors.push(
                        Diagnostic::new(
                            format!("route parameter `{pn}` does not appear in `{}`", r.path),
                            r.path_span,
                        )
                        .label(format!("add `:{pn}` to the path or `?{pn}` to the query")),
                    );
                    continue;
                }
                if is_path {
                    if let Some(d) = &ast_p.default {
                        errors.push(
                            Diagnostic::new(
                                format!("path parameter `{pn}` cannot have a default value"),
                                d.span,
                            )
                            .label("only query parameters after `?` take default values"),
                        );
                    }
                    if !pty.is_error() && !routes::path_type_ok(tir, pty) {
                        errors.push(
                            Diagnostic::new(
                                format!(
                                    "path parameter `{pn}` cannot have type `{}`",
                                    pty.display(tir)
                                ),
                                ast_p.ty.span,
                            )
                            .label("allowed path parameter types are `String`, `Int`, `Bool`, unit `enum`, `Id<E>`, `Entity`, and `Scope`"),
                        );
                    } else if !pty.is_error() {
                        routes::check_wire_names(tir, pty, ast_p.ty.span, errors);
                    }
                    continue;
                }
                if !seen_query
                    && params[params.iter().position(|(n, _)| n == pn).unwrap() + 1..]
                        .iter()
                        .any(|(n, _)| path_params.iter().any(|pp| pp == n))
                {
                    errors.push(Diagnostic::new(
                        format!("query parameter `{pn}` must follow all path parameters"),
                        ast_p.span,
                    ));
                }
                seen_query = true;
                if !pty.is_error() && !routes::query_type_ok(tir, pty) {
                    errors.push(
                        Diagnostic::new(
                            format!(
                                "query parameter `{pn}` cannot have type `{}`",
                                pty.display(tir)
                            ),
                            ast_p.ty.span,
                        )
                        .label("allowed query parameter types are `String`, `Int`, `Bool`, unit `enum`, and `Option<...>`"),
                    );
                    continue;
                }
                if !pty.is_error() {
                    routes::check_wire_names(tir, pty, ast_p.ty.span, errors);
                }
                let Some(d) = &ast_p.default else {
                    errors.push(
                        Diagnostic::new(
                            format!("query parameter `{pn}` must have a default value"),
                            ast_p.span,
                        )
                        .label(format!(
                            "add a constant default, e.g. `{pn}: Int = 1` or `{pn}: Option<String> = None`"
                        )),
                    );
                    continue;
                };
                let option_inner = match pty {
                    Ty::Option(inner) => Some(inner),
                    _ => None,
                };
                let is_some_call = matches!(&d.kind, ast::ExprKind::Call { callee, .. }
                    if matches!(&callee.kind, ast::ExprKind::TypeRef(n) if n == "Some"));
                if let Some(inner) = option_inner
                    && is_some_call
                {
                    errors.push(
                        Diagnostic::new(
                            format!("`Option` query parameter `{pn}` must default to `None`"),
                            d.span,
                        )
                        .label(format!(
                            "use `= None` or drop `Option` and use `{} = <default>`",
                            inner.display(tir)
                        )),
                    );
                    continue;
                }
                if !routes::is_default_form(d) {
                    errors.push(Diagnostic::new(
                        format!("query parameter `{pn}` default must be a compile-time constant"),
                        d.span,
                    ));
                    continue;
                }
                if pty.is_error() {
                    continue;
                }
                let got = {
                    let mut checker = expr::ExprChecker::new(tir, expr::ContextKind::Const, errors);
                    checker.check_expr(d, Some(pty))
                };
                if got.is_error() {
                    continue;
                }
                if &got != pty {
                    errors.push(Diagnostic::new(
                        format!(
                            "default of query parameter `{pn}` has type `{}`, expected `{}`",
                            got.display(tir),
                            pty.display(tir)
                        ),
                        d.span,
                    ));
                    continue;
                }
                let value = routes::ConstEval::new(tir, &const_exprs).eval(d);
                let Some(value) = value else {
                    errors.push(Diagnostic::new(
                        format!("query parameter `{pn}` default must be a compile-time constant"),
                        d.span,
                    ));
                    continue;
                };
                if let Some(inner) = option_inner
                    && value != crate::query_codec::QVal::None
                {
                    errors.push(
                        Diagnostic::new(
                            format!("`Option` query parameter `{pn}` must default to `None`"),
                            d.span,
                        )
                        .label(format!(
                            "use `= None` or drop `Option` and use `{} = <default>`",
                            inner.display(tir)
                        )),
                    );
                    continue;
                }
                query_infos.push((
                    pn.clone(),
                    QueryParamInfo {
                        name: pn.clone(),
                        ty: pty.clone(),
                        default: value,
                    },
                ));
            }
            // The query schema in template `?` order.
            let query: Vec<QueryParamInfo> = tpl
                .query
                .iter()
                .filter_map(|q| {
                    query_infos
                        .iter()
                        .find(|(n, _)| n == q)
                        .map(|(_, i)| i.clone())
                })
                .collect();

            if let Some(&view_idx) = tir.view_by_name.get(&r.view.name) {
                let view_params = &tir.views[view_idx].params;
                if view_params.len() != params.len() {
                    errors.push(Diagnostic::new(
                        format!(
                            "route targets view `{}` with {} parameters, expected {}",
                            r.view.name,
                            params.len(),
                            view_params.len()
                        ),
                        r.view.span,
                    ));
                } else {
                    for ((pn, pt), (vn, vt)) in params.iter().zip(view_params.iter()) {
                        if !pt.is_error() && !vt.is_error() && pt != vt {
                            errors.push(Diagnostic::new(
                                format!(
                                    "route parameter `{pn}` has type `{}`, but view parameter `{vn}` expects `{}`",
                                    pt.display(tir),
                                    vt.display(tir)
                                ),
                                r.view.span,
                            ));
                        }
                    }
                }
                let has_entity_or_scope_param = params
                    .iter()
                    .any(|(_, ty)| matches!(ty, Ty::Scope(_) | Ty::Entity(_)));
                if has_entity_or_scope_param && r.not_found.is_none() {
                    errors.push(
                        Diagnostic::new(
                            format!(
                                "route `{}` has a `scope` or `entity` parameter and requires `when Route::NotFound`",
                                r.path
                            ),
                            item.span,
                        )
                        .label("add `when Route::NotFound { ... }` inside the `route` block"),
                    );
                }
                let r_idx = tir.routes.len();
                tir.routes.push(RouteInfo {
                    path: path.clone(),
                    template: r.path.clone(),
                    path_params,
                    view_idx,
                    params,
                    query,
                    auth_gate: None,
                    has_loading: r.loading.is_some(),
                    has_not_found: r.not_found.is_some(),
                    span: item.span,
                });
                if tir.route_by_view.insert(view_idx, r_idx).is_some() {
                    errors.push(Diagnostic::new(
                        format!("view `{}` is bound by more than one `route`", r.view.name),
                        r.view.span,
                    ));
                }
            } else {
                errors.push(Diagnostic::new(
                    format!("unknown view `{}` in `route`", r.view.name),
                    r.view.span,
                ));
            }
        }
    }

    // Sort routes canonically by specificity (static before `:param` segment-by-segment,
    // then segment count) and rebuild `route_by_view` before resolving auth redirect gates.
    tir.routes.sort_by_key(|r| route_specificity_key(&r.path));
    tir.route_by_view.clear();
    for (r_idx, r) in tir.routes.iter().enumerate() {
        tir.route_by_view.entry(r.view_idx).or_insert(r_idx);
    }

    // Validate `unauthenticated:` / `authenticated:` route auth gates and detect redirect cycles.
    for item in items {
        if let ast::ItemKind::Route(r) = &item.kind
            && let Some(&view_idx) = tir.view_by_name.get(&r.view.name)
            && let Some(&r_idx) = tir.route_by_view.get(&view_idx)
        {
            if r.auth_gates.is_empty() {
                continue;
            }
            if tir.auth_user.is_none() {
                errors.push(
                    Diagnostic::new(
                        "route auth redirect requires an `auth <UserEntity>` declaration",
                        r.auth_gates[0].span,
                    )
                    .label("declare `auth <UserEntity>` at top level"),
                );
                continue;
            }
            let has_unauth = r
                .auth_gates
                .iter()
                .any(|g| g.kind == ast::RouteAuthGateKind::Unauthenticated);
            let has_auth = r
                .auth_gates
                .iter()
                .any(|g| g.kind == ast::RouteAuthGateKind::Authenticated);
            if has_unauth && has_auth {
                errors.push(
                    Diagnostic::new(
                        "route cannot declare both `when Route::Unauthenticated` and `when Route::Authenticated`",
                        r.auth_gates[1].span,
                    )
                    .label("keep only one auth redirect overlay per route"),
                );
                continue;
            }
            if r.auth_gates.len() > 1 {
                let label = if has_unauth {
                    "duplicate `when Route::Unauthenticated` overlay on `route`"
                } else {
                    "duplicate `when Route::Authenticated` overlay on `route`"
                };
                errors.push(Diagnostic::new(label, r.auth_gates[1].span));
                continue;
            }
            let gate = &r.auth_gates[0];
            let target_route_idx = match &gate.target.kind {
                ast::ExprKind::EnumVariant {
                    enum_name,
                    variant,
                    args,
                    empty_parens,
                } if enum_name.name == "Routes" => {
                    if let Some(ep) = empty_parens {
                        errors.push(empty_parens_variant_diag(
                            &format!("Routes::{}", variant.name),
                            *ep,
                        ));
                        None
                    } else if !args.is_empty() {
                        errors.push(
                            Diagnostic::new(
                                "route auth redirect target must be a zero-parameter `Routes::<View>`",
                                gate.target.span,
                            )
                            .label("use `Routes::<View>` targeting a route with no `:param` segments"),
                        );
                        None
                    } else if let Some(&tv_idx) = tir.view_by_name.get(&variant.name) {
                        if let Some(&tr_idx) = tir.route_by_view.get(&tv_idx) {
                            if !tir.routes[tr_idx].params.is_empty() {
                                errors.push(
                                    Diagnostic::new(
                                        "route auth redirect target must be a zero-parameter `Routes::<View>`",
                                        gate.target.span,
                                    )
                                    .label("use `Routes::<View>` targeting a route with no `:param` segments"),
                                );
                                None
                            } else {
                                Some(tr_idx)
                            }
                        } else {
                            errors.push(Diagnostic::new(
                                format!("view `{}` has no `route` declaration", variant.name),
                                variant.span,
                            ));
                            None
                        }
                    } else {
                        errors.push(Diagnostic::new(
                            format!("unknown route view `Routes::{}`", variant.name),
                            variant.span,
                        ));
                        None
                    }
                }
                ast::ExprKind::Field { target, field } if matches!(&target.kind, ast::ExprKind::TypeRef(tn) if tn == "Routes") =>
                {
                    errors.push(
                        Diagnostic::new(
                            format!("`Routes.{}` is not valid route syntax", field.name),
                            gate.target.span,
                        )
                        .label(format!(
                            "use `Routes::{}` instead of `Routes.{}`",
                            field.name, field.name
                        )),
                    );
                    None
                }
                ast::ExprKind::MethodCall { target, method, .. } if matches!(&target.kind, ast::ExprKind::TypeRef(tn) if tn == "Routes") =>
                {
                    errors.push(
                        Diagnostic::new(
                            format!("`Routes.{}` is not valid route syntax", method.name),
                            gate.target.span,
                        )
                        .label(format!(
                            "use `Routes::{}` instead of `Routes.{}`",
                            method.name, method.name
                        )),
                    );
                    None
                }
                _ => {
                    errors.push(
                        Diagnostic::new(
                            "route auth redirect target must be a zero-parameter `Routes::<View>`",
                            gate.target.span,
                        )
                        .label("use `Routes::<View>` targeting a route with no `:param` segments"),
                    );
                    None
                }
            };
            if let Some(tr_idx) = target_route_idx {
                tir.routes[r_idx].auth_gate = Some(RouteAuthGateInfo {
                    kind: gate.kind,
                    target_route_idx: tr_idx,
                    span: gate.span,
                });
            }
        }
    }

    // Detect static redirect cycles separately for `unauthenticated:` and `authenticated:`.
    let mut reported_cycle_routes = HashSet::new();
    for start_idx in 0..tir.routes.len() {
        let Some(start_gate) = tir.routes[start_idx].auth_gate else {
            continue;
        };
        let kind = start_gate.kind;
        let mut visited = HashSet::new();
        visited.insert(start_idx);
        let mut cur = start_gate.target_route_idx;
        loop {
            if cur == start_idx {
                if reported_cycle_routes.insert(start_idx) {
                    errors.push(
                        Diagnostic::new(
                            format!(
                                "redirect cycle detected on route `{}`",
                                tir.routes[start_idx].path
                            ),
                            start_gate.span,
                        )
                        .label(
                            "break the cycle so auth redirects terminate at an unredirected route",
                        ),
                    );
                }
                break;
            }
            if !visited.insert(cur) {
                break;
            }
            match tir.routes[cur].auth_gate {
                Some(next_g) if next_g.kind == kind => cur = next_g.target_route_idx,
                _ => break,
            }
        }
    }

    // Forbid `Viewer` in route/view parameter types.
    for r in &tir.routes {
        for (pname, pty) in &r.params {
            if contains_viewer_type(tir, pty) {
                errors.push(
                    Diagnostic::new(
                        format!(
                            "`Viewer` cannot be used in route parameter `{pname}` on `{}`",
                            r.path
                        ),
                        r.span,
                    )
                    .label("use `Viewer.current()` inside the view instead"),
                );
            }
        }
    }
    for v in &tir.views {
        for (pname, pty) in &v.params {
            if contains_viewer_type(tir, pty) {
                errors.push(
                    Diagnostic::new(
                        format!(
                            "`Viewer` cannot be used in parameter `{pname}` of `view {}`",
                            v.name
                        ),
                        v.span,
                    )
                    .label("use `Viewer.current()` or pass the `auth` user entity type instead"),
                );
            }
        }
    }

    // Check `loading` and `not_found` static view blocks on every route.
    for item in items {
        if let ast::ItemKind::Route(r) = &item.kind {
            if let Some(b) = &r.loading {
                view::check_static_route_block(tir, b, errors);
            }
            if let Some(b) = &r.not_found {
                view::check_static_route_block(tir, b, errors);
            }
        }
    }

    // Check all `view` bodies.
    for item in items {
        if let ast::ItemKind::View(v) = &item.kind
            && let Some(&idx) = tir.view_by_name.get(&v.name.name)
        {
            view::check_view_decl(tir, idx, v, errors);
        }
    }
    view::check_child_view_nesting(tir, items, errors);
}

pub(crate) fn is_server_only_type(tir: &TirProgram, ty: &Ty) -> bool {
    let mut visited_structs = HashSet::new();
    let mut visited_enums = HashSet::new();
    is_server_only_type_rec(tir, ty, &mut visited_structs, &mut visited_enums)
}

fn is_server_only_type_rec(
    tir: &TirProgram,
    ty: &Ty,
    visited_structs: &mut HashSet<usize>,
    visited_enums: &mut HashSet<usize>,
) -> bool {
    match ty {
        Ty::Entity(i) => tir.entities[*i].tier == StorageTier::Server,
        Ty::Component(i) => tir.components[*i].tier == StorageTier::Server,
        Ty::Id(t) => tir.table_visibility(*t) == Visibility::ServerOnly,
        Ty::Option(inner) | Ty::List(inner) | Ty::Stamped(inner) => {
            is_server_only_type_rec(tir, inner, visited_structs, visited_enums)
        }
        Ty::Result(a, b) | Ty::Map(a, b) => {
            is_server_only_type_rec(tir, a, visited_structs, visited_enums)
                || is_server_only_type_rec(tir, b, visited_structs, visited_enums)
        }
        Ty::NamedTuple(fs) => fs
            .iter()
            .any(|(_, t)| is_server_only_type_rec(tir, t, visited_structs, visited_enums)),
        Ty::Struct(i) => {
            if !visited_structs.insert(*i) {
                return false;
            }
            tir.structs[*i]
                .fields
                .iter()
                .any(|(_, t, _)| is_server_only_type_rec(tir, t, visited_structs, visited_enums))
        }
        Ty::Enum(i) => {
            if !visited_enums.insert(*i) {
                return false;
            }
            tir.enums[*i].variants.iter().any(|v| {
                v.fields.iter().any(|(_, t, _)| {
                    is_server_only_type_rec(tir, t, visited_structs, visited_enums)
                })
            })
        }
        _ => false,
    }
}

pub(crate) fn contains_viewer_type(tir: &TirProgram, ty: &Ty) -> bool {
    let mut visited_structs = HashSet::new();
    let mut visited_enums = HashSet::new();
    contains_viewer_type_rec(tir, ty, &mut visited_structs, &mut visited_enums)
}

fn contains_viewer_type_rec(
    tir: &TirProgram,
    ty: &Ty,
    visited_structs: &mut HashSet<usize>,
    visited_enums: &mut HashSet<usize>,
) -> bool {
    match ty {
        Ty::Viewer => true,
        Ty::Option(inner) | Ty::List(inner) | Ty::Stamped(inner) => {
            contains_viewer_type_rec(tir, inner, visited_structs, visited_enums)
        }
        Ty::Result(a, b) | Ty::Map(a, b) => {
            contains_viewer_type_rec(tir, a, visited_structs, visited_enums)
                || contains_viewer_type_rec(tir, b, visited_structs, visited_enums)
        }
        Ty::NamedTuple(fs) => fs
            .iter()
            .any(|(_, t)| contains_viewer_type_rec(tir, t, visited_structs, visited_enums)),
        Ty::Struct(i) => {
            if !visited_structs.insert(*i) {
                return false;
            }
            tir.structs[*i]
                .fields
                .iter()
                .any(|(_, t, _)| contains_viewer_type_rec(tir, t, visited_structs, visited_enums))
        }
        Ty::Enum(i) => {
            if !visited_enums.insert(*i) {
                return false;
            }
            tir.enums[*i].variants.iter().any(|v| {
                v.fields.iter().any(|(_, t, _)| {
                    contains_viewer_type_rec(tir, t, visited_structs, visited_enums)
                })
            })
        }
        _ => false,
    }
}

pub(crate) fn forbidden_wire_type(tir: &TirProgram, ty: &Ty) -> Option<String> {
    let mut visited_structs = HashSet::new();
    let mut visited_enums = HashSet::new();
    forbidden_wire_type_rec(tir, ty, &mut visited_structs, &mut visited_enums)
}

fn forbidden_wire_type_rec(
    tir: &TirProgram,
    ty: &Ty,
    visited_structs: &mut HashSet<usize>,
    visited_enums: &mut HashSet<usize>,
) -> Option<String> {
    match ty {
        Ty::Entity(i) if tir.entities[*i].tier == StorageTier::Server => Some(ty.display(tir)),
        Ty::Component(i) if tir.components[*i].tier == StorageTier::Server => Some(ty.display(tir)),
        Ty::Id(t) if tir.table_visibility(*t) == Visibility::ServerOnly => Some(ty.display(tir)),
        Ty::Viewer
        | Ty::ClientResource(_)
        | Ty::RouteTarget
        | Ty::Stamped(_)
        | Ty::Regex
        | Ty::RegexMatch => Some(ty.display(tir)),
        Ty::Option(inner) | Ty::List(inner) => {
            forbidden_wire_type_rec(tir, inner, visited_structs, visited_enums)
        }
        Ty::Result(a, b) | Ty::Map(a, b) => {
            forbidden_wire_type_rec(tir, a, visited_structs, visited_enums)
                .or_else(|| forbidden_wire_type_rec(tir, b, visited_structs, visited_enums))
        }
        Ty::NamedTuple(fs) => fs
            .iter()
            .find_map(|(_, t)| forbidden_wire_type_rec(tir, t, visited_structs, visited_enums)),
        Ty::Struct(i) => {
            if !visited_structs.insert(*i) {
                return None;
            }
            tir.structs[*i].fields.iter().find_map(|(_, t, _)| {
                forbidden_wire_type_rec(tir, t, visited_structs, visited_enums)
            })
        }
        Ty::Enum(i) => {
            if !visited_enums.insert(*i) {
                return None;
            }
            tir.enums[*i].variants.iter().find_map(|v| {
                v.fields.iter().find_map(|(_, t, _)| {
                    forbidden_wire_type_rec(tir, t, visited_structs, visited_enums)
                })
            })
        }
        _ => None,
    }
}

pub(crate) fn contains_regex_type(tir: &TirProgram, ty: &Ty) -> bool {
    let mut visited_structs = HashSet::new();
    let mut visited_enums = HashSet::new();
    contains_regex_type_rec(tir, ty, &mut visited_structs, &mut visited_enums)
}

fn contains_regex_type_rec(
    tir: &TirProgram,
    ty: &Ty,
    visited_structs: &mut HashSet<usize>,
    visited_enums: &mut HashSet<usize>,
) -> bool {
    match ty {
        Ty::Regex => true,
        Ty::Option(inner) | Ty::List(inner) | Ty::Stamped(inner) => {
            contains_regex_type_rec(tir, inner, visited_structs, visited_enums)
        }
        Ty::Result(a, b) | Ty::Map(a, b) => {
            contains_regex_type_rec(tir, a, visited_structs, visited_enums)
                || contains_regex_type_rec(tir, b, visited_structs, visited_enums)
        }
        Ty::NamedTuple(fs) => fs
            .iter()
            .any(|(_, t)| contains_regex_type_rec(tir, t, visited_structs, visited_enums)),
        Ty::Struct(i) => {
            if !visited_structs.insert(*i) {
                return false;
            }
            tir.structs[*i]
                .fields
                .iter()
                .any(|(_, t, _)| contains_regex_type_rec(tir, t, visited_structs, visited_enums))
        }
        Ty::Enum(i) => {
            if !visited_enums.insert(*i) {
                return false;
            }
            tir.enums[*i].variants.iter().any(|v| {
                v.fields.iter().any(|(_, t, _)| {
                    contains_regex_type_rec(tir, t, visited_structs, visited_enums)
                })
            })
        }
        _ => false,
    }
}

pub(crate) fn contains_regex_or_match_type(tir: &TirProgram, ty: &Ty) -> Option<String> {
    let mut visited_structs = HashSet::new();
    let mut visited_enums = HashSet::new();
    contains_regex_or_match_type_rec(tir, ty, &mut visited_structs, &mut visited_enums)
}

fn contains_regex_or_match_type_rec(
    tir: &TirProgram,
    ty: &Ty,
    visited_structs: &mut HashSet<usize>,
    visited_enums: &mut HashSet<usize>,
) -> Option<String> {
    match ty {
        Ty::Regex | Ty::RegexMatch => Some(ty.display(tir)),
        Ty::Option(inner) | Ty::List(inner) | Ty::Stamped(inner) => {
            contains_regex_or_match_type_rec(tir, inner, visited_structs, visited_enums)
        }
        Ty::Result(a, b) | Ty::Map(a, b) => {
            contains_regex_or_match_type_rec(tir, a, visited_structs, visited_enums).or_else(|| {
                contains_regex_or_match_type_rec(tir, b, visited_structs, visited_enums)
            })
        }
        Ty::NamedTuple(fs) => fs.iter().find_map(|(_, t)| {
            contains_regex_or_match_type_rec(tir, t, visited_structs, visited_enums)
        }),
        Ty::Struct(i) => {
            if !visited_structs.insert(*i) {
                return None;
            }
            tir.structs[*i].fields.iter().find_map(|(_, t, _)| {
                contains_regex_or_match_type_rec(tir, t, visited_structs, visited_enums)
            })
        }
        Ty::Enum(i) => {
            if !visited_enums.insert(*i) {
                return None;
            }
            tir.enums[*i].variants.iter().find_map(|v| {
                v.fields.iter().find_map(|(_, t, _)| {
                    contains_regex_or_match_type_rec(tir, t, visited_structs, visited_enums)
                })
            })
        }
        _ => None,
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::parser;
    use crate::source::FileId;

    #[test]
    fn checks_full_screenplay_program_cleanly() {
        let src = r##"
enum Role {
  Owner
  Writer
  Reader
}

enum BlockKind {
  SceneHeading
  Action
  Character
  Parenthetical
  Dialogue
  Transition
}

enum BadgeTone {
  Warning
  Pending
  Saved
}

synced entity User {
  email: String
  display_name: String
  server password_hash: String
}

policy User {
  allow [Action::Read] for Viewer { user, u => u.id == user.id }
}

auth User

scope Screenplay {
  title: String
  stamped updated_at: Instant
}

policy Screenplay {
  allow [Action::Read] for Viewer { user, s => member?(user, s.id) }
  allow [Action::Insert] for Viewer
  allow [Action::Update] for Viewer { user, s => can_edit?(user, s.id) }
  allow [Action::Delete] for Viewer { user, s => owner?(user, s.id) }
  forbid [Action::Update, Action::Delete] for Any { s => s.has?(Archived) }
}

synced entity Membership {
  screenplay: Id<Screenplay>
  user: Id<User>
  role: Role

  unique index [screenplay, user]
}

policy Membership {
  allow [Action::Read] for Viewer { user, m =>
    m.user == user.id || member?(user, m.screenplay)
  }
  allow [Action::Insert, Action::Update, Action::Delete] for Viewer { user, m =>
    owner?(user, m.screenplay)
  }
}

synced entity Block in Screenplay {
  order_key: OrderKey
  kind: BlockKind
  text: String
  stamped updated_at: Instant

  index [order_key, id]
}

synced tag Archived on Screenplay

synced component BeatNote on Block {
  summary: String
}

server component Moderation on Block {
  flag: Bool = false
  reason: String = ""
}

client tag Selected on Block

client resource EditorState {
  show_outline: Bool = true
}

server entity AuditLog {
  actor: Id<User>
  event: String
  created_at: Instant
}

predicate member?(user: Viewer, script: Id<Screenplay>) {
  Membership.all().where { m => m.screenplay == script && m.user == user.id }.any?()
}

predicate can_edit?(user: Viewer, script: Id<Screenplay>) {
  Membership.all().where { m =>
    m.screenplay == script && m.user == user.id &&
      (m.role == Role::Owner || m.role == Role::Writer)
  }.any?()
}

predicate owner?(user: Viewer, script: Id<Screenplay>) {
  Membership.all().where { m =>
    m.screenplay == script && m.user == user.id && m.role == Role::Owner
  }.any?()
}

query OrderedBlocks(script: Screenplay) {
  Block.in(script).order { b => b.order_key }
}

query BlocksWithNotes(script: Screenplay) {
  Block.in(script, with: [BeatNote]).order { b => b.order_key }
}

query Scenes(script: Screenplay) {
  OrderedBlocks(script: script).where { b => b.kind == BlockKind::SceneHeading }
}

derive ScriptMetrics(script: Screenplay) {
  blocks = OrderedBlocks(script: script)
  scenes = Scenes(script: script)
  (scenes: scenes.length(), blocks: blocks.length())
}

function next_block_kind(kind: BlockKind) -> BlockKind {
  match kind {
    BlockKind::SceneHeading { BlockKind::Action }
    BlockKind::Character, BlockKind::Parenthetical { BlockKind::Dialogue }
    BlockKind::Transition { BlockKind::SceneHeading }
    _ { kind }
  }
}

mutation UpdateBlockText(block: Block, text: String) {
  block.update!(text: text)
}

mutation SplitBlock(
  block: Block,
  offset: Int,
  new_id: Id<Block>,
  new_order_key: OrderKey,
) {
  head = block.text.slice(0, offset)
  tail = block.text.slice(offset, block.text.length())
  block.update!(text: head)
  spawn Block(
    id: new_id,
    scope: block.scope,
    order_key: new_order_key,
    kind: next_block_kind(block.kind),
    text: tail,
  )
}

mutation ArchiveScreenplay(script: Screenplay) {
  script.add!(Archived)
}

client function select_only!(target: Block) {
  Selected.clear!()
  target.add!(Selected)
}

theme Parchment {
  color {
    bg: Color.hex("#f6f4ef")
    surface: Color.rgb(255, 255, 255)
    ink: Color.hex("#1c1917")
    muted: Color.hex("#6b6560")
    border: Color.hex("#e2ddd5")
    accent: Color.hex("#b45309")
  }
  space {
    xs: 4px
    sm: 8px
    md: 16px
    lg: 24px
  }
  radius {
    sm: 4px
    md: 8px
  }
  font {
    ui: ["Inter", Font::SystemSans]
    script: ["Courier Prime", "Courier New", Font::Monospace]
  }
  when Media::Dark {
    color {
      bg: Color.hex("#141312")
      surface: Color.hex("#1e1c1a")
      ink: Color.hex("#f5f2eb")
    }
  }
}

page ScriptPrint {
  size: Paper::Letter
  pad: (top: 1in, right: 1in, bottom: 1in, left: 1.5in)
}

style TitleText {
  font_size: 18px
  weight: Weight::Semibold
}

style SectionHeading {
  font_size: 12px
  weight: Weight::Semibold
}

style MutedMeta {
  font_size: 12px
  ink: Theme.color.muted
}

style Badge(tone: BadgeTone) {
  font_size: 12px
  weight: Weight::Medium
  radius: Theme.radius.sm
  pad: (y: 2px, x: Theme.space.sm)
  match tone {
    BadgeTone::Warning {
      bg: Theme.color.accent
      ink: Theme.color.surface
    }
    BadgeTone::Pending {
      bg: Theme.color.border
      ink: Theme.color.muted
    }
    BadgeTone::Saved {
      bg: Theme.color.surface
      ink: Theme.color.ink
    }
  }
}

style OutlineItem(selected: Bool) {
  bg: selected ? Theme.color.border : Color::Transparent
  when State::Hover {
    bg: Theme.color.border
    ink: Theme.color.ink
  }
  when Media::Print {
    hide: true
  }
}

route "/scripts/:script" to ScriptWorkspace(script: Screenplay) {
  when Route::Loading {
    P("Loading script...", pad: Theme.space.lg)
  }
  when Route::NotFound {
    P("Screenplay not found or access denied.", pad: Theme.space.lg)
  }
}

view ScriptWorkspace(script: Screenplay) {
  Main(layout: Layout::Column, width: Size::Fill, min_height: 100vh) {
    Header(layout: Layout::Row, width: Size::Fill, align: Align::Center, justify: Justify::Between, pad: (y: Theme.space.md, x: Theme.space.lg)) {
      Row(gap: Theme.space.md, align: Align::Center) {
        H1(script.title, style: TitleText)
        ScriptStats(script: script)
      }
      Row(gap: Theme.space.sm, align: Align::Center) {
        if script.has?(Archived) {
          Span("Archived", style: Badge(tone: BadgeTone::Warning))
        }
        match script.updated_at {
          Stamped::Pending { Span("Saving...", style: Badge(tone: BadgeTone::Pending)) }
          Stamped::Confirmed(_) { Span("Saved", style: Badge(tone: BadgeTone::Saved)) }
        }
        Button("Archive", align_self: Align::End, on_click: { run ArchiveScreenplay(script: script) })
      }
    }
    Row(width: Size::Fill, grow: 1) {
      if EditorState.show_outline {
        SceneOutline(script: script)
      }
      ScriptEditor(script: script)
    }
  }
}

view ScriptStats(script: Screenplay) {
  stats = ScriptMetrics(script: script)
  Span("#{stats.scenes} scenes, #{stats.blocks} blocks", style: MutedMeta)
}

view SceneOutline(script: Screenplay) {
  Aside(layout: Layout::Column, width: 240px, gap: Theme.space.xs) {
    H2("SCENES", style: SectionHeading)
    Scenes(script: script).each { scene =>
      Button(
        scene.text,
        width: Size::Fill,
        align: Align::Start,
        style: OutlineItem(selected: scene.has?(Selected)),
        on_click: { select_only!(scene) },
      )
    }
  }
}

view ScriptEditor(script: Screenplay) {
  Section(layout: Layout::Column, grow: 1) {
    OrderedBlocks(script: script).each { block =>
      TextArea(
        value: block.text,
        aria_label: "Block text",
        on_input: { val =>
          run UpdateBlockText(block: block, text: val)
        },
      )
    }
    BlocksWithNotes(script: script).each { block =>
      if Some(note) = block.get(BeatNote) {
        Article {
          P(block.text)
          Span(note.summary, style: MutedMeta)
        }
      }
    }
  }
}
"##;
        let prog = parser::parse(FileId(0), src).expect("parse screenplay");
        let tir = check(prog).unwrap_or_else(|errs| {
            panic!("expected clean check, got: {errs:#?}");
        });
        assert_eq!(tir.scopes.len(), 1);
        assert_eq!(tir.derives.len(), 4);
        assert_eq!(tir.derives[0].kind, DeriveKind::Relational);
        assert_eq!(tir.derives[1].kind, DeriveKind::Relational);
        assert_eq!(tir.derives[2].kind, DeriveKind::Relational);
        assert_eq!(tir.derives[3].kind, DeriveKind::Compute);
        assert_eq!(tir.views.len(), 4);
        assert_eq!(tir.routes.len(), 1);
    }
}
