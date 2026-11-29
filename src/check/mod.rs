//! Semantic checker: types, trust boundaries, policies, derives, mutations, styles, and views.

mod expr;
mod view;

use std::collections::{HashMap, HashSet};

use crate::ast::{
    self, ColumnModifier, PolicyAction, PolicyAudience, PolicyEffect, StorageTier, TagTier,
};
use crate::diag::{Diagnostic, did_you_mean};
use crate::source::Span;
use crate::style;
use crate::tir::*;

pub fn check(program: ast::Program) -> Result<TirProgram, Vec<Diagnostic>> {
    let mut tir = TirProgram::empty(program);
    let mut errors = Vec::new();

    collect_declarations(&mut tir, &mut errors);
    validate_schemas(&mut tir, &mut errors);
    style::check_styles(&mut tir, &mut errors);
    check_consts(&mut tir, &mut errors);
    check_predicates(&mut tir, &mut errors);
    check_policies(&mut tir, &mut errors);
    check_defs(&mut tir, &mut errors);
    check_derives(&mut tir, &mut errors);
    check_queries(&mut tir, &mut errors);
    check_mutations(&mut tir, &mut errors);
    check_routes_and_views(&mut tir, &mut errors);

    if errors.is_empty() {
        Ok(tir)
    } else {
        Err(errors)
    }
}

fn collect_declarations(tir: &mut TirProgram, errors: &mut Vec<Diagnostic>) {
    let items = tir.ast.items.clone();
    let mut type_names: HashMap<String, Span> = HashMap::new();
    let mut value_names: HashMap<String, Span> = HashMap::new();

    let mut register_type = |name: &ast::Ident, errors: &mut Vec<Diagnostic>| -> bool {
        if matches!(
            name.name.as_str(),
            "Int"
                | "Float"
                | "Bool"
                | "String"
                | "Instant"
                | "OrderKey"
                | "Unit"
                | "Viewer"
                | "Id"
                | "Option"
                | "Result"
                | "ServerField"
                | "Routes"
                | "Some"
                | "None"
                | "Ok"
                | "Err"
                | "Pending"
                | "Confirmed"
        ) {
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
    for item in &items {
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
            ast::ItemKind::LocalResource(r) => {
                if register_type(&r.name, errors) {
                    let idx = tir.local_resources.len();
                    tir.local_resources.push(LocalResourceInfo {
                        name: r.name.name.clone(),
                        fields: Vec::new(),
                        span: item.span,
                    });
                    tir.local_resource_by_name.insert(r.name.name.clone(), idx);
                }
            }
            ast::ItemKind::Predicate(p) => {
                if register_value(&p.name, errors) {
                    let idx = tir.predicates.len();
                    tir.predicates.push(PredicateInfo {
                        name: p.name.name.clone(),
                        params: Vec::new(),
                        read_tables: HashSet::new(),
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
                        span: item.span,
                    });
                    tir.derive_by_name.insert(d.name.name.clone(), idx);
                }
            }
            ast::ItemKind::Query(q) => {
                if register_value(&q.name, errors) {
                    let idx = tir.queries.len();
                    tir.queries.push(QueryInfo {
                        name: q.name.name.clone(),
                        params: Vec::new(),
                        ret: Ty::Error,
                        reads_tables: HashSet::new(),
                        span: item.span,
                    });
                    tir.query_by_name.insert(q.name.name.clone(), idx);
                }
            }
            ast::ItemKind::Def(d) => {
                if register_value(&d.name, errors) {
                    let idx = tir.defs.len();
                    tir.defs.push(DefInfo {
                        name: d.name.name.clone(),
                        local: d.local,
                        params: Vec::new(),
                        ret: Ty::Unit,
                        span: item.span,
                    });
                    tir.def_by_name.insert(d.name.name.clone(), idx);
                }
            }
            ast::ItemKind::Mutation(m) => {
                if register_value(&m.name, errors) {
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
            ast::ItemKind::View(v) => {
                if register_type(&v.name, errors) {
                    let idx = tir.views.len();
                    tir.views.push(ViewInfo {
                        name: v.name.name.clone(),
                        params: Vec::new(),
                        called_views: HashSet::new(),
                        called_derives: HashSet::new(),
                        called_queries: HashSet::new(),
                        read_tables: HashSet::new(),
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
    for item in &items {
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
                        if !seen_v.insert(v.name.name.clone()) {
                            errors.push(Diagnostic::new(
                                format!("duplicate variant `{}` in `{}`", v.name.name, e.name.name),
                                v.name.span,
                            ));
                        }
                        let mut seen_f = HashSet::new();
                        let mut fields = Vec::new();
                        for f in &v.fields {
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
                if tir.auth_user.is_some() {
                    errors.push(
                        Diagnostic::new("duplicate `auth` declaration", item.span)
                            .label("only one `auth <UserEntity>` declaration is allowed"),
                    );
                    continue;
                }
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
                                    .label("declare it with `scope Name ... end`"),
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
            ast::ItemKind::LocalResource(r) => {
                if let Some(&idx) = tir.local_resource_by_name.get(&r.name.name) {
                    let mut seen = HashSet::new();
                    let mut fields = Vec::new();
                    for f in &r.fields {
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
                                        "local resource field `{}.{}` requires a default value",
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
                    tir.local_resources[idx].fields = fields;
                }
            }
            ast::ItemKind::Predicate(p) => {
                if let Some(&idx) = tir.predicate_by_name.get(&p.name.name) {
                    let params = resolve_params(tir, &p.params, errors);
                    let ret = resolve_type(tir, &p.ret, errors);
                    if !ret.is_error() && ret != Ty::Bool {
                        errors.push(
                            Diagnostic::new("predicate must return `Bool`", p.ret.span)
                                .label("change return type to `-> Bool`"),
                        );
                    }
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
                if let Some(&idx) = tir.query_by_name.get(&q.name.name) {
                    let params = resolve_params(tir, &q.params, errors);
                    let ret = q
                        .ret
                        .as_ref()
                        .map(|t| resolve_type(tir, t, errors))
                        .unwrap_or(Ty::Error);
                    tir.queries[idx].params = params;
                    tir.queries[idx].ret = ret;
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
                if let Some(&idx) = tir.mutation_by_name.get(&m.name.name) {
                    let params = resolve_params(tir, &m.params, errors);
                    let ret = m
                        .ret
                        .as_ref()
                        .map(|t| resolve_type(tir, t, errors))
                        .unwrap_or(Ty::Unit);
                    tir.mutations[idx].params = params;
                    tir.mutations[idx].ret = ret;
                }
            }
            ast::ItemKind::View(v) => {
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

fn validate_schemas(tir: &mut TirProgram, errors: &mut Vec<Diagnostic>) {
    let items = tir.ast.items.clone();
    for item in &items {
        match &item.kind {
            ast::ItemKind::Scope(s) if s.policy.is_none() => {
                errors.push(
                    Diagnostic::new(
                        format!("`scope {}` requires a `policy` block", s.name.name),
                        s.name.span,
                    )
                    .label("add `policy ... end` (all scopes are default-deny)"),
                );
            }
            ast::ItemKind::Entity(e) => match (e.tier, e.scope.is_some(), &e.policy) {
                (StorageTier::Synced, false, None) => {
                    errors.push(
                        Diagnostic::new(
                            format!(
                                "global `synced entity {}` requires a `policy` block",
                                e.name.name
                            ),
                            e.name.span,
                        )
                        .label("add `policy ... end` or scope the entity with `in Scope`"),
                    );
                }
                (StorageTier::Server, _, Some(pol)) => {
                    errors.push(
                        Diagnostic::new(
                            format!(
                                "`server entity {}` cannot have a `policy` block",
                                e.name.name
                            ),
                            pol.span,
                        )
                        .label("server entities are never client-readable"),
                    );
                }
                _ => {}
            },
            ast::ItemKind::Component(c) if c.tier == StorageTier::Server => {
                if let Some(pol) = &c.policy {
                    errors.push(
                        Diagnostic::new(
                            format!(
                                "`server component {}` cannot have a `policy` block",
                                c.name.name
                            ),
                            pol.span,
                        )
                        .label("server components are never client-readable"),
                    );
                }
            }
            ast::ItemKind::Tag(t) if t.tier == TagTier::Local => {
                if let Some(pol) = &t.policy {
                    errors.push(
                        Diagnostic::new(
                            format!("`local tag {}` cannot have a `policy` block", t.name.name),
                            pol.span,
                        )
                        .label("local tags exist only on the client"),
                    );
                }
            }
            _ => {}
        }
    }

    // Validate column default expressions.
    for item in &items {
        match &item.kind {
            ast::ItemKind::Scope(s) => {
                if let Some(&idx) = tir.scope_by_name.get(&s.name.name) {
                    let cols = tir.scopes[idx].columns.clone();
                    check_column_defaults(tir, &s.columns, &cols, errors);
                }
            }
            ast::ItemKind::Entity(e) => {
                if let Some(&idx) = tir.entity_by_name.get(&e.name.name) {
                    let cols = tir.entities[idx].columns.clone();
                    check_column_defaults(tir, &e.columns, &cols, errors);
                }
            }
            ast::ItemKind::Component(c) => {
                if let Some(&idx) = tir.component_by_name.get(&c.name.name) {
                    let cols = tir.components[idx].columns.clone();
                    check_column_defaults(tir, &c.columns, &cols, errors);
                }
            }
            ast::ItemKind::LocalResource(r) => {
                if let Some(&idx) = tir.local_resource_by_name.get(&r.name.name) {
                    let fields = tir.local_resources[idx].fields.clone();
                    for (ast_f, (_, ty)) in r.fields.iter().zip(fields.iter()) {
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
            errors.push(
                Diagnostic::new(
                    format!("type `{}` cannot be stored as a table column", ty.display(tir)),
                    c.ty.span,
                )
                .label("use primitives, `Instant`, `OrderKey`, `Id<T>`, entity links, unit `enum`, or `Option<T>`"),
            );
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
        Ty::Int
        | Ty::Float
        | Ty::Bool
        | Ty::String
        | Ty::Instant
        | Ty::OrderKey
        | Ty::Id(_)
        | Ty::Scope(_)
        | Ty::Entity(_) => true,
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
    let mut seen_names = HashSet::new();
    let col_names: HashSet<&str> = cols.iter().map(|c| c.name.as_str()).collect();
    let mut out = Vec::new();
    for idx in indexes {
        if !seen_names.insert(idx.name.name.clone()) {
            errors.push(Diagnostic::new(
                format!("duplicate index `{}` on `{table_name}`", idx.name.name),
                idx.name.span,
            ));
        }
        if idx.columns.is_empty() {
            errors.push(Diagnostic::new(
                format!("index `{}` must name at least one column", idx.name.name),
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
                    format!("unknown column `{}` in index `{}`", c.name, idx.name.name),
                    c.span,
                );
                if let Some(sugg) = did_you_mean(&c.name, col_names.iter().copied(), 2) {
                    d = d.label(format!("did you mean `{sugg}`?"));
                }
                errors.push(d);
            }
            names.push(c.name.clone());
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
                        "cannot attach synced or local member to `server entity {}`",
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
                } else if let Some(&i) = tir.local_resource_by_name.get(name) {
                    Ty::LocalResource(i)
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
                Ty::Option(Box::new(resolve_type(tir, &args[0], errors)))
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
            "ServerField" => {
                if args.len() != 1 {
                    errors.push(Diagnostic::new(
                        "`ServerField<T>` takes 1 type argument",
                        ty.span,
                    ));
                    return Ty::Error;
                }
                Ty::ServerField(Box::new(resolve_type(tir, &args[0], errors)))
            }
            _ => {
                errors.push(
                    Diagnostic::new(format!("unknown generic type `{name}`"), ty.span)
                        .label("built-in generics are `Id<T>`, `Option<T>`, `Result<T, E>`, and `ServerField<T>`"),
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
                out.push((n.name.clone(), resolve_type(tir, fty, errors)));
            }
            Ty::NamedTuple(out)
        }
    }
}

fn check_consts(tir: &mut TirProgram, errors: &mut Vec<Diagnostic>) {
    let items = tir.ast.items.clone();
    for item in &items {
        if let ast::ItemKind::Const(c) = &item.kind
            && let Some(&idx) = tir.const_by_name.get(&c.name.name)
        {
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
}

fn check_predicates(tir: &mut TirProgram, errors: &mut Vec<Diagnostic>) {
    let items = tir.ast.items.clone();
    // Build predicate call graph for non-recursion check.
    let mut call_edges: HashMap<usize, Vec<(usize, Span)>> = HashMap::new();

    for item in &items {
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
            let calls = checker.called_predicates.clone();
            drop(checker);
            tir.predicates[idx].read_tables = reads;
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

fn check_policies(tir: &mut TirProgram, errors: &mut Vec<Diagnostic>) {
    let items = tir.ast.items.clone();
    for item in &items {
        match &item.kind {
            ast::ItemKind::Scope(s) => {
                if let (Some(pol), Some(&idx)) = (&s.policy, tir.scope_by_name.get(&s.name.name)) {
                    check_policy_block(tir, pol, PolicyTarget::Scope(idx), errors);
                }
            }
            ast::ItemKind::Entity(e) if e.tier == StorageTier::Synced => {
                if let (Some(pol), Some(&idx)) = (&e.policy, tir.entity_by_name.get(&e.name.name)) {
                    check_policy_block(tir, pol, PolicyTarget::Entity(idx), errors);
                }
            }
            ast::ItemKind::Component(c) if c.tier == StorageTier::Synced => {
                if let (Some(pol), Some(&idx)) =
                    (&c.policy, tir.component_by_name.get(&c.name.name))
                {
                    check_policy_block(tir, pol, PolicyTarget::Component(idx), errors);
                }
            }
            ast::ItemKind::Tag(t) if t.tier == TagTier::Synced => {
                if let (Some(pol), Some(&idx)) = (&t.policy, tir.tag_by_name.get(&t.name.name)) {
                    check_policy_block(tir, pol, PolicyTarget::Tag(idx), errors);
                }
            }
            ast::ItemKind::Query(q) => {
                if let (Some(pol), Some(&idx)) = (&q.policy, tir.query_by_name.get(&q.name.name)) {
                    check_policy_block(tir, pol, PolicyTarget::Query(idx), errors);
                }
            }
            _ => {}
        }
    }
}

enum PolicyTarget {
    Scope(usize),
    Entity(usize),
    Component(usize),
    Tag(usize),
    Query(usize),
}

fn check_policy_block(
    tir: &mut TirProgram,
    policy: &ast::PolicyBlock,
    target: PolicyTarget,
    errors: &mut Vec<Diagnostic>,
) {
    for rule in &policy.rules {
        if matches!(target, PolicyTarget::Query(_))
            && rule.actions.iter().any(|&a| a != PolicyAction::Read)
        {
            errors.push(
                Diagnostic::new("`query` policies support only the `read` action", rule.span)
                    .label("use `allow read` or `forbid read`"),
            );
        }

        match (rule.effect, rule.audience) {
            (PolicyEffect::Allow, PolicyAudience::Any) => {
                errors.push(
                    Diagnostic::new("`allow` rule requires an explicit audience", rule.span)
                        .label("write `for user when ...` or `for public`"),
                );
            }
            (PolicyEffect::Allow, PolicyAudience::User) if rule.condition.is_none() => {
                errors.push(
                    Diagnostic::new(
                        "`allow ... for user` requires a `when` condition",
                        rule.span,
                    )
                    .label("add `when <Bool>` (e.g. `when true` for any signed-in user)"),
                );
            }
            (PolicyEffect::Forbid, PolicyAudience::Public) => {
                errors.push(
                    Diagnostic::new("`forbid` cannot use `for public`", rule.span)
                        .label("use `forbid <actions> when <cond>` or `forbid <actions> for user when <cond>`"),
                );
            }
            (PolicyEffect::Forbid, _) if rule.condition.is_none() => {
                errors.push(
                    Diagnostic::new("`forbid` rule requires a `when` condition", rule.span)
                        .label("add `when <Bool>`"),
                );
            }
            _ => {}
        }

        if rule.audience == PolicyAudience::User && tir.auth_user.is_none() {
            errors.push(
                Diagnostic::new(
                    "`for user` policy requires an `auth` declaration",
                    rule.span,
                )
                .label("declare `auth <UserEntity>` at top level"),
            );
        }

        if let Some(cond) = &rule.condition {
            let mut checker = expr::ExprChecker::new(tir, expr::ContextKind::Policy, errors);
            if rule.audience == PolicyAudience::User {
                checker.bind_param("user".into(), Ty::Viewer, rule.span);
            }
            match &target {
                PolicyTarget::Scope(idx) => {
                    checker.bind_param("scope".into(), Ty::Scope(*idx), rule.span);
                }
                PolicyTarget::Entity(idx) => {
                    checker.bind_param("row".into(), Ty::Entity(*idx), rule.span);
                }
                PolicyTarget::Component(idx) => {
                    checker.bind_param("row".into(), Ty::Component(*idx), rule.span);
                }
                PolicyTarget::Tag(idx) => match checker.tir.tags[*idx].target {
                    TableRef::Scope(s_idx) => {
                        checker.bind_param("scope".into(), Ty::Scope(s_idx), rule.span);
                    }
                    TableRef::Entity(e_idx) => {
                        checker.bind_param("row".into(), Ty::Entity(e_idx), rule.span);
                    }
                    _ => {}
                },
                PolicyTarget::Query(idx) => {
                    let qparams = checker.tir.queries[*idx].params.clone();
                    for (name, ty) in qparams {
                        checker.bind_param(name, ty, rule.span);
                    }
                }
            }
            let got = checker.check_expr(cond, Some(&Ty::Bool));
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

fn check_defs(tir: &mut TirProgram, errors: &mut Vec<Diagnostic>) {
    let items = tir.ast.items.clone();
    for item in &items {
        if let ast::ItemKind::Def(d) = &item.kind
            && let Some(&idx) = tir.def_by_name.get(&d.name.name)
        {
            let params = tir.defs[idx].params.clone();
            let ret = tir.defs[idx].ret.clone();
            let ctx_kind = if d.local {
                expr::ContextKind::LocalDef
            } else {
                expr::ContextKind::Def
            };
            let mut checker = expr::ExprChecker::new(tir, ctx_kind, errors);
            checker.expected_return = Some(ret.clone());
            for (name, ty) in params {
                checker.bind_param(name, ty, d.name.span);
            }
            let body_ty = checker.check_block(&d.body, Some(&ret));
            checker.finish_scope_checks();
            if ret != Ty::Unit && !body_ty.is_error() && !ret.is_error() && body_ty != ret {
                checker.error(
                    format!(
                        "`def {}` returns `{}`, expected `{}`",
                        d.name.name,
                        body_ty.display(checker.tir),
                        ret.display(checker.tir)
                    ),
                    d.body.span,
                    None,
                );
            }
        }
    }
}

fn check_derives(tir: &mut TirProgram, errors: &mut Vec<Diagnostic>) {
    let items = tir.ast.items.clone();
    let n = tir.derives.len();
    let mut deps: Vec<Vec<(usize, Span)>> = vec![Vec::new(); n];
    let mut ast_by_idx: Vec<Option<ast::DeriveDecl>> = vec![None; n];

    for item in &items {
        if let ast::ItemKind::Derive(d) = &item.kind
            && let Some(&idx) = tir.derive_by_name.get(&d.name.name)
        {
            ast_by_idx[idx] = Some(d.clone());
            let mut found = Vec::new();
            collect_derive_refs_in_block(&d.body, &tir.derive_by_name, &mut found);
            deps[idx] = found;
        }
    }

    // Topological sort + cycle detection.
    let mut state = vec![0u8; n];
    let mut order = Vec::with_capacity(n);
    for i in 0..n {
        if state[i] == 0 {
            topo_derive(i, &deps, &mut state, &mut order, tir, errors);
        }
    }
    tir.derive_order = order.clone();

    for idx in order {
        let Some(d) = ast_by_idx[idx].as_ref() else {
            continue;
        };
        let is_relational = d.body.stmts.len() == 1
            && matches!(
                d.body.stmts[0].kind,
                ast::StmtKind::Expr(ast::Expr {
                    kind: ast::ExprKind::Query(_),
                    ..
                })
            );
        tir.derives[idx].kind = if is_relational {
            DeriveKind::Relational
        } else {
            DeriveKind::Compute
        };
        tir.derives[idx].deps = deps[idx].iter().map(|(d_idx, _)| *d_idx).collect();

        let params = tir.derives[idx].params.clone();
        let declared_ret = if d.ret.is_some() {
            Some(tir.derives[idx].ret.clone())
        } else {
            None
        };
        let ctx_kind = if is_relational {
            expr::ContextKind::DeriveRelational
        } else {
            expr::ContextKind::DeriveCompute
        };
        let mut checker = expr::ExprChecker::new(tir, ctx_kind, errors);
        for (name, ty) in params {
            checker.bind_param(name, ty, d.name.span);
        }
        let got = checker.check_block(&d.body, declared_ret.as_ref());
        checker.finish_scope_checks();
        if let Some(exp) = &declared_ret
            && !exp.is_error()
            && !got.is_error()
            && &got != exp
        {
            checker.error(
                format!(
                    "`derive {}` has type `{}`, expected `{}`",
                    d.name.name,
                    got.display(checker.tir),
                    exp.display(checker.tir)
                ),
                d.body.span,
                None,
            );
        }
        let reads = checker.read_tables.clone();
        drop(checker);
        tir.derives[idx].ret = declared_ret.unwrap_or(got);
        tir.derives[idx].reads_tables = reads;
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
            ast::StmtKind::Return(Some(e)) => collect_derive_refs_in_expr(e, map, out),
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
        ast::ExprKind::Query(q) => {
            if let Some(&idx) = map.get(&q.source.target.name) {
                out.push((idx, q.source.target.span));
            }
            if let Some(args) = &q.source.target_args {
                for a in args {
                    collect_derive_refs_in_expr(&a.value, map, out);
                }
            }
            if let Some(sc) = &q.source.scope {
                collect_derive_refs_in_expr(sc, map, out);
            }
            for st in &q.stages {
                match st {
                    ast::QueryStage::Where { cond, .. } => {
                        collect_derive_refs_in_expr(cond, map, out);
                    }
                    ast::QueryStage::Join { on, .. } => {
                        collect_derive_refs_in_expr(on, map, out);
                    }
                    ast::QueryStage::OrderBy { keys, .. } => {
                        for k in keys {
                            collect_derive_refs_in_expr(&k.expr, map, out);
                        }
                    }
                    ast::QueryStage::Limit { count, .. } => {
                        collect_derive_refs_in_expr(count, map, out);
                    }
                    ast::QueryStage::Select { fields, .. } => {
                        for (_, e) in fields {
                            collect_derive_refs_in_expr(e, map, out);
                        }
                    }
                    ast::QueryStage::First { .. } => {}
                }
            }
        }
        ast::ExprKind::Call { callee, args } => {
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
        ast::ExprKind::List(xs) | ast::ExprKind::Tuple(xs) => {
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
            ..
        } => {
            collect_derive_refs_in_expr(cond, map, out);
            collect_derive_refs_in_block(then_block, map, out);
            if let Some(eb) = else_block {
                collect_derive_refs_in_block(eb, map, out);
            }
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
                if let ast::StrPart::Expr(e) = p {
                    collect_derive_refs_in_expr(e, map, out);
                }
            }
        }
        _ => {}
    }
}

fn check_queries(tir: &mut TirProgram, errors: &mut Vec<Diagnostic>) {
    let items = tir.ast.items.clone();
    for item in &items {
        if let ast::ItemKind::Query(q) = &item.kind
            && let Some(&idx) = tir.query_by_name.get(&q.name.name)
        {
            let params = tir.queries[idx].params.clone();
            let declared_ret = if q.ret.is_some() {
                Some(tir.queries[idx].ret.clone())
            } else {
                None
            };
            let mut checker = expr::ExprChecker::new(tir, expr::ContextKind::Query, errors);
            for (name, ty) in params {
                checker.bind_param(name, ty, q.name.span);
            }
            let got = checker.check_block(&q.body, declared_ret.as_ref());
            checker.finish_scope_checks();
            if let Some(exp) = &declared_ret
                && !exp.is_error()
                && !got.is_error()
                && &got != exp
            {
                checker.error(
                    format!(
                        "`query {}` returns `{}`, expected `{}`",
                        q.name.name,
                        got.display(checker.tir),
                        exp.display(checker.tir)
                    ),
                    q.body.span,
                    None,
                );
            }
            let reads = checker.read_tables.clone();
            drop(checker);
            tir.queries[idx].ret = declared_ret.unwrap_or(got);
            tir.queries[idx].reads_tables = reads;
        }
    }
}

fn check_mutations(tir: &mut TirProgram, errors: &mut Vec<Diagnostic>) {
    let items = tir.ast.items.clone();
    for item in &items {
        if let ast::ItemKind::Mutation(m) = &item.kind
            && let Some(&idx) = tir.mutation_by_name.get(&m.name.name)
        {
            let params = tir.mutations[idx].params.clone();
            let ret = tir.mutations[idx].ret.clone();
            // Reject server-only types in mutation parameters.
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
            }
            let mut checker = expr::ExprChecker::new(tir, expr::ContextKind::Mutation, errors);
            checker.expected_return = Some(ret.clone());
            for (name, ty) in params {
                checker.bind_param(name, ty, m.name.span);
            }
            let body_ty = checker.check_block(&m.body, Some(&ret));
            checker.finish_scope_checks();
            if ret != Ty::Unit && !body_ty.is_error() && !ret.is_error() && body_ty != ret {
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

fn check_routes_and_views(tir: &mut TirProgram, errors: &mut Vec<Diagnostic>) {
    let items = tir.ast.items.clone();

    // First register all routes so `Routes.ViewName(...)` resolves inside every view.
    let mut seen_paths = HashSet::new();
    for item in &items {
        if let ast::ItemKind::Route(r) = &item.kind {
            if !r.path.starts_with('/') {
                errors.push(
                    Diagnostic::new("route path must start with `/`", r.path_span)
                        .label("prefix the path with `/`"),
                );
            }
            if !seen_paths.insert(r.path.clone()) {
                errors.push(Diagnostic::new(
                    format!("duplicate route path `{}`", r.path),
                    r.path_span,
                ));
            }
            let path_params: Vec<String> = r
                .path
                .split('/')
                .filter_map(|seg| seg.strip_prefix(':').map(str::to_string))
                .collect();
            let params = resolve_params(tir, &r.params, errors);
            let declared_names: HashSet<&str> = params.iter().map(|(n, _)| n.as_str()).collect();
            for pp in &path_params {
                if !declared_names.contains(pp.as_str()) {
                    errors.push(
                        Diagnostic::new(
                            format!("route path parameter `:{pp}` is missing from parameter list"),
                            r.path_span,
                        )
                        .label(format!("add `{pp}: <Type>` after `-> {}`", r.view.name)),
                    );
                }
            }
            for (pn, _) in &params {
                if !path_params.iter().any(|pp| pp == pn) {
                    errors.push(Diagnostic::new(
                        format!(
                            "route parameter `{pn}` does not appear as `:{pn}` in path `{}`",
                            r.path
                        ),
                        r.path_span,
                    ));
                }
            }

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
                let r_idx = tir.routes.len();
                tir.routes.push(RouteInfo {
                    path: r.path.clone(),
                    path_params,
                    view_idx,
                    params,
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

    // Check `loading` and `not_found` static view blocks on every route.
    for item in &items {
        if let ast::ItemKind::Route(r) = &item.kind {
            view::check_static_route_block(tir, &r.loading, errors);
            view::check_static_route_block(tir, &r.not_found, errors);
        }
    }

    // Check all `view` bodies.
    for item in &items {
        if let ast::ItemKind::View(v) = &item.kind
            && let Some(&idx) = tir.view_by_name.get(&v.name.name)
        {
            view::check_view_decl(tir, idx, v, errors);
        }
    }
}

pub(crate) fn is_server_only_type(tir: &TirProgram, ty: &Ty) -> bool {
    match ty {
        Ty::Entity(i) => tir.entities[*i].tier == StorageTier::Server,
        Ty::Component(i) => tir.components[*i].tier == StorageTier::Server,
        Ty::Id(t) => tir.table_visibility(*t) == Visibility::ServerOnly,
        Ty::Option(inner) | Ty::List(inner) | Ty::ServerField(inner) => {
            is_server_only_type(tir, inner)
        }
        Ty::Result(a, b) => is_server_only_type(tir, a) || is_server_only_type(tir, b),
        Ty::NamedTuple(fs) => fs.iter().any(|(_, t)| is_server_only_type(tir, t)),
        _ => false,
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::parser;
    use crate::source::FileId;

    #[test]
    fn checks_full_screenplay_program_cleanly() {
        let src = r#"
enum Role
  Owner
  Writer
  Reader
end

enum BlockKind
  SceneHeading
  Action
  Character
  Parenthetical
  Dialogue
  Transition
end

enum BadgeTone
  Warning
  Pending
  Saved
end

synced entity User
  email: String
  display_name: String
  server password_hash: String

  policy
    allow read for user when row.id == user.id
  end
end

auth User

scope Screenplay
  title: String
  stamped updated_at: Instant

  policy
    allow read for user when is_member(user, scope)
    allow insert for user when true
    allow update for user when can_edit(user, scope)
    allow delete for user when is_owner(user, scope)
    forbid update, delete when scope.has?(Archived)
  end
end

synced entity Membership
  screenplay: Screenplay
  user: User
  role: Role

  index by_script_user(screenplay, user) unique

  policy
    allow read for user when row.user == user.id || is_member(user, row.screenplay)
    allow insert, update, delete for user when is_owner(user, row.screenplay)
  end
end

synced entity Block in Screenplay
  order_key: OrderKey
  kind: BlockKind
  text: String
  stamped updated_at: Instant

  index by_script_order(order_key, id)
end

synced tag Archived on Screenplay

synced component BeatNote on Block
  summary: String
end

server component Moderation on Block
  flag: Bool = false
  reason: String = ""
end

local tag Selected on Block

local resource EditorState
  show_outline: Bool = true
end

server entity AuditLog
  actor: User
  event: String
  created_at: Instant
end

predicate is_member(user: Viewer, script: Screenplay) -> Bool
  exists(
    from Membership as m
      |> where m.screenplay == script && m.user == user.id
  )
end

predicate can_edit(user: Viewer, script: Screenplay) -> Bool
  exists(
    from Membership as m
      |> where m.screenplay == script && m.user == user.id
      |> where m.role == Role.Owner || m.role == Role.Writer
  )
end

predicate is_owner(user: Viewer, script: Screenplay) -> Bool
  exists(
    from Membership as m
      |> where m.screenplay == script && m.user == user.id
      |> where m.role == Role.Owner
  )
end

derive OrderedBlocks(script: Screenplay)
  from Block as b in script
    |> order by b.order_key asc, b.id asc
end

derive Scenes(script: Screenplay)
  from OrderedBlocks(script) as b
    |> where b.kind == BlockKind.SceneHeading
end

derive ScriptMetrics(script: Screenplay)
  blocks = OrderedBlocks(script)
  scenes = Scenes(script)
  (scenes: scenes.len, blocks: blocks.len)
end

def next_block_kind(kind: BlockKind) -> BlockKind
  case kind
  when BlockKind.SceneHeading
    BlockKind.Action
  when BlockKind.Character, BlockKind.Parenthetical
    BlockKind.Dialogue
  when BlockKind.Transition
    BlockKind.SceneHeading
  else
    kind
  end
end

mutation update_block_text(block: Block, text: String)
  update block(text: text)
end

mutation split_block(
  block: Block,
  offset: Int,
  new_id: Id<Block>,
  new_order_key: OrderKey,
)
  head = block.text.slice(0, offset)
  tail = block.text.slice(offset, block.text.len)
  update block(text: head)
  spawn Block(
    id: new_id,
    order_key: new_order_key,
    kind: next_block_kind(block.kind),
    text: tail,
  ) in block.scope
end

mutation archive_screenplay(script: Screenplay)
  add Archived to script
end

local def select_only(target: Block)
  clear Selected
  add Selected to target
end

theme Paper
  color
    bg: #f6f4ef
    surface: #ffffff
    ink: #1c1917
    muted: #6b6560
    border: #e2ddd5
    accent: #b45309
  end
  dark
    bg: #141312
    surface: #1e1c1a
    ink: #f5f2eb
  end
  space
    xs: 4px
    sm: 8px
    md: 16px
    lg: 24px
  end
  radius
    sm: 4px
    md: 8px
  end
  font
    ui: "Inter", system_sans
    script: "Courier Prime", "Courier New", monospace
  end
end

page ScriptPrint
  size: letter
  pad: (top: 1in, right: 1in, bottom: 1in, left: 1.5in)
end

style Badge(tone: BadgeTone)
  size: 12px
  weight: medium
  radius: radius.sm
  pad: (y: 2px, x: space.sm)
  case tone
  when BadgeTone.Warning
    bg: color.accent
    ink: color.surface
  when BadgeTone.Pending
    bg: color.border
    ink: color.muted
  when BadgeTone.Saved
    bg: color.surface
    ink: color.ink
  end
end

style OutlineItem(selected: Bool)
  bg: if selected then color.border else transparent end
  hover
    bg: color.border
    ink: color.ink
  end
  print
    hide: true
  end
end

route "/scripts/:script" -> ScriptWorkspace(script: Screenplay)
  loading
    p("Loading script...", pad: space.lg)
  end
  not_found
    p("Screenplay not found or access denied.", pad: space.lg)
  end
end

view ScriptWorkspace(script: Screenplay)
  main(column, width: fill, min_height: 100vh) do
    header(row, width: fill, align: center, justify: between, pad: (y: space.md, x: space.lg)) do
      row(gap: space.md, align: center) do
        h1(script.title, size: 18px, weight: semibold)
        ScriptStats(script)
      end
      row(gap: space.sm, align: center) do
        span("Archived", style: Badge(BadgeTone.Warning), when: script.has?(Archived))
        case script.updated_at
        when Pending
          span("Saving...", style: Badge(BadgeTone.Pending))
        when Confirmed(_)
          span("Saved", style: Badge(BadgeTone.Saved))
        end
        button("Archive", align_self: end, on_click: run archive_screenplay(script))
      end
    end
    row(width: fill, grow: 1) do
      SceneOutline(script, when: EditorState.show_outline)
      ScriptEditor(script)
    end
  end
end

view ScriptStats(script: Screenplay)
  stats = ScriptMetrics(script)
  span("{stats.scenes} scenes, {stats.blocks} blocks", size: 12px, ink: color.muted)
end

view SceneOutline(script: Screenplay)
  aside(column, width: 240px, gap: space.xs) do
    h2("SCENES", size: 12px, weight: semibold)
    each Scenes(script) do |scene|
      button(
        scene.text,
        width: fill,
        align: start,
        style: OutlineItem(selected: scene.has?(Selected)),
        on_click: select_only(scene),
      )
    end
  end
end

view ScriptEditor(script: Screenplay)
  section(column, grow: 1) do
    each OrderedBlocks(script) do |block|
      textarea(
        value: block.text,
        label: "Block text",
        on_input: do |val|
          run update_block_text(block: block, text: val)
        end,
      )
    end
  end
end
"#;
        let prog = parser::parse(FileId(0), src).expect("parse screenplay");
        let tir = check(prog).unwrap_or_else(|errs| {
            panic!("expected clean check, got: {errs:#?}");
        });
        assert_eq!(tir.scopes.len(), 1);
        assert_eq!(tir.derives.len(), 3);
        assert_eq!(tir.views.len(), 4);
        assert_eq!(tir.routes.len(), 1);
    }
}
