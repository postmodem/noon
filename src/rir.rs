//! Relational IR (`RirProgram`): SQLite DDL, `schema_version`, route-coalesced query shredding,
//! policy hoisting, dependency extraction, and index analysis.

use std::collections::{BTreeMap, BTreeSet, HashSet};

use crate::ast::{self, ColumnModifier, NullsOrder, PolicyAction, SortDir, StorageTier, TagTier};
use crate::sha256;
use crate::tir::*;

type OrderByKey = (String, SortDir, Option<NullsOrder>);
type OrderByMap = BTreeMap<TableRef, Vec<OrderByKey>>;

pub struct RirProgram {
    pub ddl: String,
    pub schema_version: String,
    pub routes: Vec<RoutePlan>,
    pub derives: Vec<DerivePlan>,
}

#[derive(Clone, Debug)]
pub struct RoutePlan {
    pub route_idx: usize,
    pub path: String,
    pub view_name: String,
    pub hoisted_guards: Vec<HoistedGuard>,
    pub read_revocation_deps: Vec<String>,
    pub write_policy_deps: Vec<String>,
    pub slices: Vec<RouteSlice>,
    pub pruned_components: Vec<String>,
    pub index_warnings: Vec<String>,
}

#[derive(Clone, Debug)]
pub struct HoistedGuard {
    pub target_name: String,
    pub param_name: String,
    pub predicates: Vec<String>,
}

#[derive(Clone, Debug)]
pub enum SliceScopeBinding {
    /// Route parameter directly provides the scope (already checked by hoisted guard).
    RouteParam { param_name: String },
    /// Scoped via an expression (e.g. `scene.script` or a top-level constant `CONST`)
    /// whose target scope must be read-checked before querying.
    Expr { expr: ast::Expr, scope_idx: usize },
}

#[derive(Clone, Debug)]
pub struct RouteSlice {
    pub name: String,
    pub table: TableRef,
    pub table_name: String,
    pub scope_binding: Option<SliceScopeBinding>,
    pub pk_param: Option<String>,
    pub projected_columns: Vec<String>,
    pub joined_tags: Vec<String>,
    pub joined_components: Vec<(String, Vec<String>)>,
    pub sql: String,
    pub wire_tuple: Vec<String>,
    pub index_used: String,
}

#[derive(Clone, Debug)]
pub struct DerivePlan {
    pub name: String,
    pub mode: String,
    pub deps: Vec<String>,
}

pub fn build(tir: &TirProgram) -> RirProgram {
    let ddl = emit_ddl(tir);
    let schema_version = compute_schema_version_from_tir(tir);

    let mut routes = Vec::new();
    for (r_idx, route) in tir.routes.iter().enumerate() {
        routes.push(plan_route(tir, r_idx, route));
    }

    let mut derives = Vec::new();
    for &d_idx in &tir.derive_order {
        let info = &tir.derives[d_idx];
        let mode = match info.kind {
            DeriveKind::Relational => "incremental (relational filter/sort)".to_string(),
            DeriveKind::Compute => "incremental (compute over derives)".to_string(),
        };
        let deps: Vec<String> = info
            .deps
            .iter()
            .map(|&dep| tir.derives[dep].name.clone())
            .collect();
        derives.push(DerivePlan {
            name: info.name.clone(),
            mode,
            deps,
        });
    }

    RirProgram {
        ddl,
        schema_version,
        routes,
        derives,
    }
}

pub fn sql_table_name(name: &str) -> String {
    let mut out = String::new();
    for (i, ch) in name.chars().enumerate() {
        if ch.is_uppercase() {
            if i > 0 {
                out.push('_');
            }
            out.push(ch.to_ascii_lowercase());
        } else {
            out.push(ch);
        }
    }
    out
}

pub fn is_reserved_table_name(sql_name: &str) -> bool {
    sql_name == "noon"
        || sql_name.starts_with("noon_")
        || sql_name == "sqlite"
        || sql_name.starts_with("sqlite_")
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum CanonicalTableKind {
    Scope,
    GlobalEntity,
    ScopedEntity,
    Component,
    SyncedTag,
}

impl CanonicalTableKind {
    fn tag(self) -> &'static str {
        match self {
            CanonicalTableKind::Scope => "scope",
            CanonicalTableKind::GlobalEntity => "global_entity",
            CanonicalTableKind::ScopedEntity => "scoped_entity",
            CanonicalTableKind::Component => "component",
            CanonicalTableKind::SyncedTag => "synced_tag",
        }
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CanonicalColumn {
    pub name: String,
    pub ty_desc: String,
    pub optional: bool,
    pub modifier: ColumnModifier,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CanonicalIndex {
    pub name: String,
    pub unique: bool,
    pub sql_columns: Vec<String>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CanonicalTable {
    pub kind: CanonicalTableKind,
    pub name: String,
    pub sql_name: String,
    pub tier: StorageTier,
    pub parent_sql_name: Option<String>,
    pub columns: Vec<CanonicalColumn>,
    pub indexes: Vec<CanonicalIndex>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CanonicalSchema {
    pub tables: Vec<CanonicalTable>,
    pub auth_sql_name: Option<String>,
}

pub fn hash_canonical_schema(schema: &CanonicalSchema) -> String {
    let mut tables = schema.tables.clone();
    tables.sort_by(|a, b| {
        a.kind
            .cmp(&b.kind)
            .then_with(|| a.sql_name.cmp(&b.sql_name))
    });

    let mut desc = String::new();
    for tbl in &mut tables {
        tbl.columns.sort_by(|a, b| a.name.cmp(&b.name));
        tbl.indexes.sort_by(|a, b| a.name.cmp(&b.name));
        let tier_str = match tbl.tier {
            StorageTier::Synced => "Synced",
            StorageTier::Server => "Server",
        };
        let parent_str = tbl.parent_sql_name.as_deref().unwrap_or("-");
        desc.push_str(&format!(
            "T|{}|{}|{}|{}|{}\n",
            tbl.kind.tag(),
            tbl.name,
            tbl.sql_name,
            tier_str,
            parent_str
        ));
        for col in &tbl.columns {
            let mod_str = match col.modifier {
                ColumnModifier::None => "None",
                ColumnModifier::Server => "Server",
                ColumnModifier::Stamped => "Stamped",
            };
            let opt_str = if col.optional { "opt" } else { "req" };
            desc.push_str(&format!(
                "C|{}|{}|{}|{}\n",
                col.name, col.ty_desc, opt_str, mod_str
            ));
        }
        for idx in &tbl.indexes {
            let uniq_str = if idx.unique { "unique" } else { "index" };
            desc.push_str(&format!(
                "I|{}|{}|{}\n",
                uniq_str,
                idx.name,
                idx.sql_columns.join(",")
            ));
        }
    }
    if let Some(auth) = &schema.auth_sql_name {
        desc.push_str(&format!("A|{auth}\n"));
    } else {
        desc.push_str("A|-\n");
    }
    sha256::sha256_hex_prefix(desc.as_bytes(), 16)
}

fn canonical_index_sql_cols(idx: &IndexInfo, is_scoped: bool) -> Vec<String> {
    let mut cols: Vec<String> = Vec::new();
    if is_scoped && !idx.columns.iter().any(|c| c == "scope" || c == "_scope") {
        cols.push("_scope".to_string());
    }
    for c in &idx.columns {
        if c == "scope" {
            cols.push("_scope".to_string());
        } else {
            cols.push(c.clone());
        }
    }
    cols
}

fn canonical_col_from_tir(tir: &TirProgram, col: &ColumnInfo) -> CanonicalColumn {
    let (inner, optional) = match &col.ty {
        Ty::Option(i) => (i.as_ref(), true),
        other => (other, false),
    };
    let ty_desc = match inner {
        Ty::Int => "Int".to_string(),
        Ty::Float => "Float".to_string(),
        Ty::Bool => "Bool".to_string(),
        Ty::String => "String".to_string(),
        Ty::Instant => "Instant".to_string(),
        Ty::OrderKey => "OrderKey".to_string(),
        Ty::Id(tref) => format!("Id<{}>", sql_table_name(tir.table_name(*tref))),
        Ty::Scope(s_idx) => format!("Scope<{}>", sql_table_name(&tir.scopes[*s_idx].name)),
        Ty::Entity(e_idx) => format!("Entity<{}>", sql_table_name(&tir.entities[*e_idx].name)),
        Ty::Enum(e_idx) => {
            let e = &tir.enums[*e_idx];
            let mut vars: Vec<&str> = e.variants.iter().map(|v| v.name.as_str()).collect();
            vars.sort();
            format!("Enum<{}[{}]>", e.name, vars.join(","))
        }
        other => format!("Other<{}>", other.display(tir)),
    };
    CanonicalColumn {
        name: col.name.clone(),
        ty_desc,
        optional,
        modifier: col.modifier,
    }
}

pub fn canonical_schema_from_tir(tir: &TirProgram) -> CanonicalSchema {
    let mut tables = Vec::new();
    for scope in &tir.scopes {
        tables.push(CanonicalTable {
            kind: CanonicalTableKind::Scope,
            name: scope.name.clone(),
            sql_name: sql_table_name(&scope.name),
            tier: StorageTier::Synced,
            parent_sql_name: None,
            columns: scope
                .columns
                .iter()
                .map(|c| canonical_col_from_tir(tir, c))
                .collect(),
            indexes: scope
                .indexes
                .iter()
                .map(|idx| CanonicalIndex {
                    name: idx.name.clone(),
                    unique: idx.unique,
                    sql_columns: canonical_index_sql_cols(idx, false),
                })
                .collect(),
        });
    }
    for ent in &tir.entities {
        let (kind, parent_sql_name, is_scoped) = match ent.scope {
            Some(sc_idx) => (
                CanonicalTableKind::ScopedEntity,
                Some(sql_table_name(&tir.scopes[sc_idx].name)),
                true,
            ),
            None => (CanonicalTableKind::GlobalEntity, None, false),
        };
        tables.push(CanonicalTable {
            kind,
            name: ent.name.clone(),
            sql_name: sql_table_name(&ent.name),
            tier: ent.tier,
            parent_sql_name,
            columns: ent
                .columns
                .iter()
                .map(|c| canonical_col_from_tir(tir, c))
                .collect(),
            indexes: ent
                .indexes
                .iter()
                .map(|idx| CanonicalIndex {
                    name: idx.name.clone(),
                    unique: idx.unique,
                    sql_columns: canonical_index_sql_cols(idx, is_scoped),
                })
                .collect(),
        });
    }
    for comp in &tir.components {
        tables.push(CanonicalTable {
            kind: CanonicalTableKind::Component,
            name: comp.name.clone(),
            sql_name: sql_table_name(&comp.name),
            tier: comp.tier,
            parent_sql_name: Some(sql_table_name(tir.table_name(comp.target))),
            columns: comp
                .columns
                .iter()
                .map(|c| canonical_col_from_tir(tir, c))
                .collect(),
            indexes: comp
                .indexes
                .iter()
                .map(|idx| CanonicalIndex {
                    name: idx.name.clone(),
                    unique: idx.unique,
                    sql_columns: canonical_index_sql_cols(idx, false),
                })
                .collect(),
        });
    }
    for tag in &tir.tags {
        if tag.tier != TagTier::Synced {
            continue;
        }
        tables.push(CanonicalTable {
            kind: CanonicalTableKind::SyncedTag,
            name: tag.name.clone(),
            sql_name: sql_table_name(&tag.name),
            tier: StorageTier::Synced,
            parent_sql_name: Some(sql_table_name(tir.table_name(tag.target))),
            columns: Vec::new(),
            indexes: Vec::new(),
        });
    }
    let auth_sql_name = tir
        .auth_user
        .map(|idx| sql_table_name(&tir.entities[idx].name));
    CanonicalSchema {
        tables,
        auth_sql_name,
    }
}

pub fn compute_schema_version_from_tir(tir: &TirProgram) -> String {
    hash_canonical_schema(&canonical_schema_from_tir(tir))
}

fn emit_ddl(tir: &TirProgram) -> String {
    let mut out = String::new();

    // 1. Scopes (sorted by SQL table name)
    let mut scope_idxs: Vec<usize> = (0..tir.scopes.len()).collect();
    scope_idxs.sort_by_key(|&i| sql_table_name(&tir.scopes[i].name));
    for s_idx in scope_idxs {
        let scope = &tir.scopes[s_idx];
        let tbl = sql_table_name(&scope.name);
        out.push_str(&format!("CREATE TABLE IF NOT EXISTS {tbl} (\n"));
        let mut lines = vec!["  id TEXT PRIMARY KEY".to_string()];
        for col in &scope.columns {
            lines.push(format!("  {}", sql_column_def(tir, col)));
        }
        out.push_str(&lines.join(",\n"));
        out.push_str("\n) STRICT;\n");
        for idx in &scope.indexes {
            out.push_str(&sql_index_def(&tbl, idx, false));
        }
        out.push('\n');
    }

    // 2. Entities (global first, then scoped, each phase sorted by SQL table name)
    for is_scoped in [false, true] {
        let mut ent_idxs: Vec<usize> = (0..tir.entities.len())
            .filter(|&i| tir.entities[i].scope.is_some() == is_scoped)
            .collect();
        ent_idxs.sort_by_key(|&i| sql_table_name(&tir.entities[i].name));
        for e_idx in ent_idxs {
            let ent = &tir.entities[e_idx];
            let tbl = sql_table_name(&ent.name);
            out.push_str(&format!("CREATE TABLE IF NOT EXISTS {tbl} (\n"));
            let mut lines = vec!["  id TEXT PRIMARY KEY".to_string()];
            if let Some(sc_idx) = ent.scope {
                let sc_tbl = sql_table_name(&tir.scopes[sc_idx].name);
                lines.push(format!(
                    "  _scope TEXT NOT NULL REFERENCES {sc_tbl}(id) ON DELETE CASCADE"
                ));
            }
            for col in &ent.columns {
                lines.push(format!("  {}", sql_column_def(tir, col)));
            }
            out.push_str(&lines.join(",\n"));
            out.push_str("\n) STRICT;\n");
            if is_scoped {
                out.push_str(&format!(
                    "CREATE INDEX IF NOT EXISTS idx_{tbl}__scope ON {tbl}(_scope);\n"
                ));
            }
            for idx in &ent.indexes {
                out.push_str(&sql_index_def(&tbl, idx, is_scoped));
            }
            out.push('\n');
        }
    }

    // 3. Components (synced & server, sorted by SQL table name)
    let mut comp_idxs: Vec<usize> = (0..tir.components.len()).collect();
    comp_idxs.sort_by_key(|&i| sql_table_name(&tir.components[i].name));
    for c_idx in comp_idxs {
        let comp = &tir.components[c_idx];
        let tbl = sql_table_name(&comp.name);
        let target_tbl = sql_table_name(tir.table_name(comp.target));
        out.push_str(&format!("CREATE TABLE IF NOT EXISTS {tbl} (\n"));
        let mut lines = vec![format!(
            "  entity_id TEXT PRIMARY KEY REFERENCES {target_tbl}(id) ON DELETE CASCADE"
        )];
        for col in &comp.columns {
            lines.push(format!("  {}", sql_column_def(tir, col)));
        }
        out.push_str(&lines.join(",\n"));
        out.push_str("\n) STRICT;\n");
        for idx in &comp.indexes {
            out.push_str(&sql_index_def(&tbl, idx, false));
        }
        out.push('\n');
    }

    // 4. Synced tags (sorted by SQL table name; client tags are client-only, never in SQL)
    let mut tag_idxs: Vec<usize> = (0..tir.tags.len())
        .filter(|&i| tir.tags[i].tier == TagTier::Synced)
        .collect();
    tag_idxs.sort_by_key(|&i| sql_table_name(&tir.tags[i].name));
    for t_idx in tag_idxs {
        let tag = &tir.tags[t_idx];
        let tbl = sql_table_name(&tag.name);
        let target_tbl = sql_table_name(tir.table_name(tag.target));
        out.push_str(&format!(
            "CREATE TABLE IF NOT EXISTS {tbl} (\n  entity_id TEXT PRIMARY KEY REFERENCES {target_tbl}(id) ON DELETE CASCADE\n) STRICT;\n\n"
        ));
    }

    // 5. System tables
    out.push_str(
        "CREATE TABLE IF NOT EXISTS noon_clients (\n  client_id TEXT PRIMARY KEY,\n  last_mutation_id INTEGER NOT NULL,\n  last_response_json TEXT NOT NULL\n) STRICT;\n",
    );
    if let Some(u_idx) = tir.auth_user {
        let u_tbl = sql_table_name(&tir.entities[u_idx].name);
        out.push_str(&format!(
            "\nCREATE TABLE IF NOT EXISTS noon_sessions (\n  token_hash TEXT PRIMARY KEY,\n  user_id TEXT NOT NULL REFERENCES {u_tbl}(id) ON DELETE CASCADE,\n  created_at INTEGER NOT NULL CHECK (created_at BETWEEN -9007199254740991 AND 9007199254740991),\n  expires_at INTEGER NOT NULL CHECK (expires_at BETWEEN -9007199254740991 AND 9007199254740991)\n) STRICT;\nCREATE INDEX IF NOT EXISTS idx_noon_sessions_user_id ON noon_sessions (user_id);\nCREATE INDEX IF NOT EXISTS idx_noon_sessions_expires_at ON noon_sessions (expires_at);\n"
        ));
    }

    out
}

fn sql_column_def(tir: &TirProgram, col: &ColumnInfo) -> String {
    let (inner, nullable) = match &col.ty {
        Ty::Option(i) => (i.as_ref(), true),
        other => (other, false),
    };
    let null_clause = if nullable { "" } else { " NOT NULL" };
    match inner {
        Ty::Int | Ty::Instant => format!(
            "{} INTEGER{null_clause} CHECK({} >= -9007199254740991 AND {} <= 9007199254740991)",
            col.name, col.name, col.name
        ),
        Ty::Float => format!("{} REAL{null_clause}", col.name),
        Ty::Bool => format!(
            "{} INTEGER{null_clause} CHECK({} IN (0, 1))",
            col.name, col.name
        ),
        Ty::String | Ty::OrderKey | Ty::Id(_) => format!("{} TEXT{null_clause}", col.name),
        Ty::Scope(s_idx) => {
            let target = sql_table_name(&tir.scopes[*s_idx].name);
            format!(
                "{} TEXT{null_clause} REFERENCES {target}(id) ON DELETE CASCADE",
                col.name
            )
        }
        Ty::Entity(e_idx) => {
            let target = sql_table_name(&tir.entities[*e_idx].name);
            format!(
                "{} TEXT{null_clause} REFERENCES {target}(id) ON DELETE CASCADE",
                col.name
            )
        }
        Ty::Enum(e_idx) => {
            let mut names: Vec<&str> = tir.enums[*e_idx]
                .variants
                .iter()
                .map(|v| v.name.as_str())
                .collect();
            names.sort();
            let quoted: Vec<String> = names.iter().map(|n| format!("'{n}'")).collect();
            format!(
                "{} TEXT{null_clause} CHECK({} IN ({}))",
                col.name,
                col.name,
                quoted.join(", ")
            )
        }
        _ => format!("{} TEXT{null_clause}", col.name),
    }
}

fn sql_index_def(tbl: &str, idx: &IndexInfo, is_scoped: bool) -> String {
    let unique = if idx.unique { "UNIQUE " } else { "" };
    let mut cols: Vec<String> = Vec::new();
    if is_scoped && !idx.columns.iter().any(|c| c == "scope" || c == "_scope") {
        cols.push("_scope".to_string());
    }
    for c in &idx.columns {
        if c == "scope" {
            cols.push("_scope".to_string());
        } else {
            cols.push(c.clone());
        }
    }
    format!(
        "CREATE {unique}INDEX IF NOT EXISTS idx_{tbl}_{} ON {tbl}({});\n",
        idx.name,
        cols.join(", ")
    )
}

fn plan_route(tir: &TirProgram, route_idx: usize, route: &RouteInfo) -> RoutePlan {
    // 1. Collect all transitively reachable views and derives from this route.
    let mut reach_views = BTreeSet::new();
    let mut stack = vec![route.view_idx];
    while let Some(v_idx) = stack.pop() {
        if reach_views.insert(v_idx) {
            for &child in &tir.views[v_idx].called_views {
                stack.push(child);
            }
        }
    }

    let mut reach_derives = BTreeSet::new();
    let mut d_stack: Vec<usize> = reach_views
        .iter()
        .flat_map(|&v| tir.views[v].called_derives.iter().copied())
        .collect();
    while let Some(d_idx) = d_stack.pop() {
        if reach_derives.insert(d_idx) {
            for &dep in &tir.derives[d_idx].deps {
                d_stack.push(dep);
            }
        }
    }

    let mut reach_tables: BTreeSet<TableRef> = BTreeSet::new();
    for (_, pty) in &route.params {
        match pty {
            Ty::Scope(i) => {
                reach_tables.insert(TableRef::Scope(*i));
            }
            Ty::Entity(i) => {
                reach_tables.insert(TableRef::Entity(*i));
            }
            _ => {}
        }
    }
    for &v in &reach_views {
        reach_tables.extend(tir.views[v].read_tables.iter().copied());
    }
    for &d in &reach_derives {
        reach_tables.extend(tir.derives[d].reads_tables.iter().copied());
    }

    // 2. Collect exact columns read, sort orders, and scope expressions on each reachable table.
    let mut read_cols_by_table: BTreeMap<TableRef, BTreeSet<String>> = BTreeMap::new();
    let mut order_by_entity: OrderByMap = BTreeMap::new();
    let mut scope_exprs: BTreeMap<TableRef, ast::Expr> = BTreeMap::new();
    collect_route_column_reads(
        tir,
        &reach_views,
        &reach_derives,
        &mut read_cols_by_table,
        &mut order_by_entity,
        &mut scope_exprs,
    );

    // 3. Hoisted route guards & read-revocation vs. write-policy dependencies.
    let mut hoisted_guards = Vec::new();
    let mut read_rev_deps: BTreeSet<String> = BTreeSet::new();
    let mut write_pol_deps: BTreeSet<String> = BTreeSet::new();

    for (pname, pty) in &route.params {
        match pty {
            Ty::Scope(s_idx) => {
                let sname = tir.scopes[*s_idx].name.clone();
                read_rev_deps.insert(sname.clone());
                write_pol_deps.insert(sname.clone());
                let (read_preds, r_deps, w_deps) =
                    extract_policy_deps(tir, TableRef::Scope(*s_idx));
                read_rev_deps.extend(r_deps);
                write_pol_deps.extend(w_deps);
                hoisted_guards.push(HoistedGuard {
                    target_name: sname,
                    param_name: pname.clone(),
                    predicates: read_preds,
                });
            }
            Ty::Entity(e_idx) => {
                let ename = tir.entities[*e_idx].name.clone();
                read_rev_deps.insert(ename.clone());
                write_pol_deps.insert(ename.clone());
                let (read_preds, r_deps, w_deps) =
                    extract_policy_deps(tir, TableRef::Entity(*e_idx));
                read_rev_deps.extend(r_deps);
                write_pol_deps.extend(w_deps);
                hoisted_guards.push(HoistedGuard {
                    target_name: ename,
                    param_name: pname.clone(),
                    predicates: read_preds,
                });
            }
            _ => {}
        }
    }

    // 4. Determine which synced tags/components are read vs pruned.
    let mut read_tags_for: BTreeMap<TableRef, Vec<usize>> = BTreeMap::new();
    let mut read_comps_for: BTreeMap<TableRef, Vec<usize>> = BTreeMap::new();
    let mut pruned_components = Vec::new();

    for &tref in &reach_tables {
        match tref {
            TableRef::Tag(t_idx) => {
                let tag = &tir.tags[t_idx];
                if tag.tier == TagTier::Synced {
                    read_tags_for.entry(tag.target).or_default().push(t_idx);
                }
            }
            TableRef::Component(c_idx) => {
                let comp = &tir.components[c_idx];
                if comp.tier == StorageTier::Synced {
                    read_comps_for.entry(comp.target).or_default().push(c_idx);
                }
            }
            _ => {}
        }
    }

    for tags in read_tags_for.values_mut() {
        tags.sort_by(|a, b| tir.tags[*a].name.cmp(&tir.tags[*b].name));
    }
    for comps in read_comps_for.values_mut() {
        comps.sort_by(|a, b| tir.components[*a].name.cmp(&tir.components[*b].name));
    }

    for (c_idx, comp) in tir.components.iter().enumerate() {
        if comp.tier == StorageTier::Synced
            && reach_tables.contains(&comp.target)
            && !reach_tables.contains(&TableRef::Component(c_idx))
        {
            pruned_components.push(comp.name.clone());
        }
    }
    pruned_components.sort();

    // 5. Build flat parameterized SQL slices for every reachable scope & synced entity.
    let mut slices = Vec::new();
    let mut index_warnings = Vec::new();

    let mut scope_param_for: BTreeMap<usize, String> = BTreeMap::new();
    let mut entity_param_for: BTreeMap<usize, String> = BTreeMap::new();
    let route_param_names: HashSet<String> = route.params.iter().map(|(n, _)| n.clone()).collect();
    for (pname, pty) in &route.params {
        match pty {
            Ty::Scope(i) => {
                scope_param_for.insert(*i, pname.clone());
            }
            Ty::Entity(i) => {
                entity_param_for.insert(*i, pname.clone());
            }
            _ => {}
        }
    }

    // Emit scope slices first (by name), then synced entity slices (by name).
    let mut ordered_tables: Vec<TableRef> = reach_tables
        .iter()
        .copied()
        .filter(|t| {
            matches!(t, TableRef::Scope(_))
                || matches!(t, TableRef::Entity(i) if tir.entities[*i].tier == StorageTier::Synced)
        })
        .collect();
    ordered_tables.sort_by(|a, b| {
        let rank = |t: &TableRef| match t {
            TableRef::Scope(_) => 0u8,
            _ => 1u8,
        };
        (rank(a), tir.table_name(*a)).cmp(&(rank(b), tir.table_name(*b)))
    });

    for tref in ordered_tables {
        let slice = build_table_slice(
            tir,
            tref,
            &scope_param_for,
            &entity_param_for,
            &route_param_names,
            &scope_exprs,
            &read_cols_by_table,
            &read_tags_for,
            &read_comps_for,
            &order_by_entity,
            &mut index_warnings,
        );
        slices.push(slice);
    }
    index_warnings.sort();

    RoutePlan {
        route_idx,
        path: route.path.clone(),
        view_name: tir.views[route.view_idx].name.clone(),
        hoisted_guards,
        read_revocation_deps: read_rev_deps.into_iter().collect(),
        write_policy_deps: write_pol_deps.into_iter().collect(),
        slices,
        pruned_components,
        index_warnings,
    }
}

fn is_route_evaluable_scope_expr(
    tir: &TirProgram,
    expr: &ast::Expr,
    route_param_names: &HashSet<String>,
) -> bool {
    match &expr.kind {
        ast::ExprKind::Var(v) => route_param_names.contains(v),
        ast::ExprKind::Const(c) => tir.const_by_name.contains_key(c),
        ast::ExprKind::Field { target, .. } => {
            is_route_evaluable_scope_expr(tir, target, route_param_names)
        }
        _ => false,
    }
}

#[allow(clippy::too_many_arguments)]
fn build_table_slice(
    tir: &TirProgram,
    tref: TableRef,
    scope_param_for: &BTreeMap<usize, String>,
    entity_param_for: &BTreeMap<usize, String>,
    route_param_names: &HashSet<String>,
    scope_exprs: &BTreeMap<TableRef, ast::Expr>,
    read_cols_by_table: &BTreeMap<TableRef, BTreeSet<String>>,
    read_tags_for: &BTreeMap<TableRef, Vec<usize>>,
    read_comps_for: &BTreeMap<TableRef, Vec<usize>>,
    order_by_entity: &OrderByMap,
    index_warnings: &mut Vec<String>,
) -> RouteSlice {
    let type_name = tir.table_name(tref).to_string();
    let tbl = sql_table_name(&type_name);
    let cols = tir.table_columns(tref);

    // Choose minimal projected client-visible columns (always `id`; never `server` columns).
    let explicit_reads = read_cols_by_table.get(&tref);
    let mut projected = vec!["id".to_string()];
    let mut is_scoped = false;
    let mut scope_binding = None;
    let mut pk_param = None;

    match tref {
        TableRef::Scope(s_idx) => {
            pk_param = scope_param_for.get(&s_idx).cloned();
        }
        TableRef::Entity(e_idx) => {
            pk_param = entity_param_for.get(&e_idx).cloned();
            if let Some(sc_idx) = tir.entities[e_idx].scope {
                is_scoped = true;
                if let Some(pname) = scope_param_for.get(&sc_idx) {
                    scope_binding = Some(SliceScopeBinding::RouteParam {
                        param_name: pname.clone(),
                    });
                } else if let Some(sc_expr) = scope_exprs.get(&tref)
                    && is_route_evaluable_scope_expr(tir, sc_expr, route_param_names)
                {
                    scope_binding = Some(SliceScopeBinding::Expr {
                        expr: sc_expr.clone(),
                        scope_idx: sc_idx,
                    });
                }
            }
        }
        _ => {}
    }

    for col in cols {
        if col.modifier == ColumnModifier::Server {
            continue;
        }
        let include = explicit_reads.is_none_or(|set| set.is_empty() || set.contains(&col.name));
        if include {
            projected.push(col.name.clone());
        }
    }

    let mut select_exprs: Vec<String> = projected.iter().map(|c| format!("t.{c}")).collect();
    let mut wire_tuple: Vec<String> = projected.clone();
    let mut joins = Vec::new();
    let mut joined_tags = Vec::new();
    let mut joined_components = Vec::new();

    if let Some(t_idxs) = read_tags_for.get(&tref) {
        for &t_idx in t_idxs {
            let tname = &tir.tags[t_idx].name;
            let t_sql = sql_table_name(tname);
            let alias = format!("tag_{t_sql}");
            joins.push(format!(
                "LEFT JOIN {t_sql} AS {alias} ON {alias}.entity_id = t.id"
            ));
            select_exprs.push(format!("({alias}.entity_id IS NOT NULL) AS has_{tname}"));
            wire_tuple.push(format!("has_{tname}"));
            joined_tags.push(tname.clone());
        }
    }

    if let Some(c_idxs) = read_comps_for.get(&tref) {
        for &c_idx in c_idxs {
            let comp = &tir.components[c_idx];
            let c_sql = sql_table_name(&comp.name);
            let alias = format!("comp_{c_sql}");
            joins.push(format!(
                "LEFT JOIN {c_sql} AS {alias} ON {alias}.entity_id = t.id"
            ));
            select_exprs.push(format!(
                "({alias}.entity_id IS NOT NULL) AS __has_{}",
                comp.name
            ));
            let mut c_cols = Vec::new();
            for col in &comp.columns {
                if col.modifier == ColumnModifier::Server {
                    continue;
                }
                select_exprs.push(format!("{alias}.{} AS {}_{}", col.name, c_sql, col.name));
                wire_tuple.push(format!("{}.{}", comp.name, col.name));
                c_cols.push(col.name.clone());
            }
            joined_components.push((comp.name.clone(), c_cols));
        }
    }

    let mut sql = format!("SELECT {} FROM {tbl} AS t", select_exprs.join(", "));
    for j in &joins {
        sql.push(' ');
        sql.push_str(j);
    }

    if pk_param.is_some() {
        sql.push_str(" WHERE t.id = ?");
    } else if is_scoped && scope_binding.is_some() {
        sql.push_str(" WHERE t._scope = ?");
    }

    let mut order_by = order_by_entity.get(&tref).cloned().unwrap_or_default();
    if pk_param.is_none() {
        let ends_with_id = order_by.last().is_some_and(|(c, _, _)| c == "id");
        if !ends_with_id {
            order_by.push(("id".to_string(), SortDir::Asc, None));
        }
        let order_parts: Vec<String> = order_by
            .iter()
            .map(|(col, dir, nulls)| {
                let d = match dir {
                    SortDir::Asc => "ASC",
                    SortDir::Desc => "DESC",
                };
                let collate = if col == "id" || is_string_col(cols, col) {
                    " COLLATE BINARY"
                } else {
                    ""
                };
                let nulls_sql = match nulls {
                    Some(NullsOrder::First) => " NULLS FIRST",
                    Some(NullsOrder::Last) => " NULLS LAST",
                    None => "",
                };
                format!("t.{col}{collate} {d}{nulls_sql}")
            })
            .collect();
        sql.push_str(&format!(" ORDER BY {}", order_parts.join(", ")));
    }

    // Index usage analysis.
    let index_used = if pk_param.is_some() {
        format!("PRIMARY KEY ({tbl}.id)")
    } else {
        match find_covering_index(tir, tref, is_scoped, &order_by) {
            Some(idx_desc) => idx_desc,
            None => {
                index_warnings.push(format!(
                    "table `{type_name}` lacks an index covering its filter/sort order"
                ));
                "FULL SCAN".to_string()
            }
        }
    };

    let slice_name = if joined_tags.is_empty() && joined_components.is_empty() {
        type_name.clone()
    } else {
        let mut parts = vec![type_name.clone()];
        parts.extend(joined_tags.iter().cloned());
        parts.extend(joined_components.iter().map(|(c, _)| c.clone()));
        parts.join(" + ")
    };

    RouteSlice {
        name: slice_name,
        table: tref,
        table_name: type_name,
        scope_binding,
        pk_param,
        projected_columns: projected,
        joined_tags,
        joined_components,
        sql,
        wire_tuple,
        index_used,
    }
}

fn is_string_col(cols: &[ColumnInfo], name: &str) -> bool {
    cols.iter().any(|c| {
        if c.name != name {
            return false;
        }
        let inner = match &c.ty {
            Ty::Option(i) => i.as_ref(),
            other => other,
        };
        matches!(inner, Ty::String | Ty::OrderKey | Ty::Id(_) | Ty::Enum(_))
    })
}

fn find_covering_index(
    tir: &TirProgram,
    tref: TableRef,
    is_scoped: bool,
    order_by: &[OrderByKey],
) -> Option<String> {
    let indexes = match tref {
        TableRef::Scope(i) => &tir.scopes[i].indexes,
        TableRef::Entity(i) => &tir.entities[i].indexes,
        TableRef::Component(i) => &tir.components[i].indexes,
        TableRef::Tag(_) => return None,
    };
    let tbl = sql_table_name(tir.table_name(tref));
    let sort_cols: Vec<&str> = order_by.iter().map(|(c, _, _)| c.as_str()).collect();

    for idx in indexes {
        if idx.columns.len() >= sort_cols.len()
            && sort_cols
                .iter()
                .zip(idx.columns.iter())
                .all(|(a, b)| a == b)
        {
            return Some(format!("idx_{tbl}_{}", idx.name));
        }
    }
    if is_scoped && (sort_cols.is_empty() || sort_cols == ["id"]) {
        return Some(format!("idx_{tbl}__scope"));
    }
    if !is_scoped && sort_cols == ["id"] {
        return Some(format!("PRIMARY KEY ({tbl}.id)"));
    }
    None
}

fn extract_policy_deps(
    tir: &TirProgram,
    tref: TableRef,
) -> (Vec<String>, BTreeSet<String>, BTreeSet<String>) {
    let mut read_preds = Vec::new();
    let mut read_deps = BTreeSet::new();
    let mut write_deps = BTreeSet::new();

    let ptarget = match tref {
        TableRef::Scope(i) => PolicyTarget::Scope(i),
        TableRef::Entity(i) => PolicyTarget::Entity(i),
        TableRef::Component(i) => PolicyTarget::Component(i),
        TableRef::Tag(i) => PolicyTarget::Tag(i),
    };
    let Some(policy) = tir.policy_for(ptarget) else {
        return (read_preds, read_deps, write_deps);
    };

    for rule in &policy.rules {
        let Some(cond) = &rule.condition else {
            continue;
        };
        let mut preds = BTreeSet::new();
        let mut deps = BTreeSet::new();
        collect_policy_expr_refs(tir, cond, &mut preds, &mut deps);

        let touches_read = rule.actions.contains(&PolicyAction::Read);
        let touches_write = rule.actions.iter().any(|a| {
            matches!(
                a,
                PolicyAction::Insert | PolicyAction::Update | PolicyAction::Delete
            )
        });

        for p_idx in &preds {
            let pinfo = &tir.predicates[*p_idx];
            if touches_read && !read_preds.contains(&pinfo.name) {
                read_preds.push(pinfo.name.clone());
            }
            for &tbl in &pinfo.read_tables {
                let name = tir.table_name(tbl).to_string();
                if touches_read {
                    read_deps.insert(name.clone());
                }
                if touches_write {
                    write_deps.insert(name);
                }
            }
        }
        for tname in deps {
            if touches_read {
                read_deps.insert(tname.clone());
            }
            if touches_write {
                write_deps.insert(tname);
            }
        }
    }

    read_preds.sort();
    (read_preds, read_deps, write_deps)
}

fn collect_policy_expr_refs(
    tir: &TirProgram,
    expr: &ast::Expr,
    preds: &mut BTreeSet<usize>,
    deps: &mut BTreeSet<String>,
) {
    if let Some(rq) = tir.relational_queries.get(&expr.span) {
        for &tref in &rq.active_tables {
            deps.insert(tir.table_name(tref).to_string());
        }
        for &tref in rq
            .source
            .with_filters
            .iter()
            .chain(rq.source.without_filters.iter())
        {
            deps.insert(tir.table_name(tref).to_string());
        }
        if let Some(sc) = &rq.source.scope {
            collect_policy_expr_refs(tir, sc, preds, deps);
        }
        for st in &rq.stages {
            match st {
                RelStage::Where { cond, .. } => collect_policy_expr_refs(tir, cond, preds, deps),
                RelStage::Join { on, .. } => collect_policy_expr_refs(tir, on, preds, deps),
                RelStage::Any {
                    cond: Some(cond), ..
                } => collect_policy_expr_refs(tir, cond, preds, deps),
                _ => {}
            }
        }
        return;
    }

    match &expr.kind {
        ast::ExprKind::Var(_) => {
            if let Some(&p_idx) = tir.zero_arg_predicate_calls.get(&expr.span) {
                preds.insert(p_idx);
            }
        }
        ast::ExprKind::Call { callee, args, .. } => {
            if let ast::ExprKind::Var(name) = &callee.kind
                && let Some(&p_idx) = tir.predicate_by_name.get(name)
            {
                preds.insert(p_idx);
            }
            for a in args {
                collect_policy_expr_refs(tir, &a.value, preds, deps);
            }
        }
        ast::ExprKind::MethodCall {
            target,
            method,
            args,
            ..
        } => {
            collect_policy_expr_refs(tir, target, preds, deps);
            if matches!(method.name.as_str(), "get" | "get!")
                && let ast::ExprKind::TypeRef(tname) = &target.kind
            {
                deps.insert(tname.clone());
            }
            if method.name == "has?"
                && let Some(arg) = args.first()
                && let ast::ExprKind::TypeRef(tag_name) = &arg.value.kind
            {
                deps.insert(tag_name.clone());
            }
            for a in args {
                collect_policy_expr_refs(tir, &a.value, preds, deps);
            }
        }
        ast::ExprKind::MethodBlock {
            target, args, body, ..
        } => {
            collect_policy_expr_refs(tir, target, preds, deps);
            for a in args {
                collect_policy_expr_refs(tir, &a.value, preds, deps);
            }
            collect_policy_expr_refs(tir, body, preds, deps);
        }
        ast::ExprKind::Binary { left, right, .. } => {
            collect_policy_expr_refs(tir, left, preds, deps);
            collect_policy_expr_refs(tir, right, preds, deps);
        }
        ast::ExprKind::Unary { expr, .. } => collect_policy_expr_refs(tir, expr, preds, deps),
        ast::ExprKind::Ternary {
            cond,
            then_expr,
            else_expr,
        } => {
            collect_policy_expr_refs(tir, cond, preds, deps);
            collect_policy_expr_refs(tir, then_expr, preds, deps);
            collect_policy_expr_refs(tir, else_expr, preds, deps);
        }
        ast::ExprKind::If {
            cond,
            then_block,
            else_block,
            ..
        } => {
            collect_policy_expr_refs(tir, cond, preds, deps);
            for s in &then_block.stmts {
                if let ast::StmtKind::Expr(e) = &s.kind {
                    collect_policy_expr_refs(tir, e, preds, deps);
                }
            }
            if let Some(eb) = else_block {
                for s in &eb.stmts {
                    if let ast::StmtKind::Expr(e) = &s.kind {
                        collect_policy_expr_refs(tir, e, preds, deps);
                    }
                }
            }
        }
        ast::ExprKind::Case {
            subject,
            arms,
            else_block,
        } => {
            collect_policy_expr_refs(tir, subject, preds, deps);
            for arm in arms {
                for s in &arm.body.stmts {
                    if let ast::StmtKind::Expr(e) = &s.kind {
                        collect_policy_expr_refs(tir, e, preds, deps);
                    }
                }
            }
            if let Some(eb) = else_block {
                for s in &eb.stmts {
                    if let ast::StmtKind::Expr(e) = &s.kind {
                        collect_policy_expr_refs(tir, e, preds, deps);
                    }
                }
            }
        }
        _ => {}
    }
}

fn collect_route_column_reads(
    tir: &TirProgram,
    reach_views: &BTreeSet<usize>,
    reach_derives: &BTreeSet<usize>,
    reads: &mut BTreeMap<TableRef, BTreeSet<String>>,
    order_by_entity: &mut OrderByMap,
    scope_exprs: &mut BTreeMap<TableRef, ast::Expr>,
) {
    let mut visited_fields: HashSet<String> = HashSet::new();
    for item in &tir.ast.items {
        match &item.kind {
            ast::ItemKind::Derive(d) => {
                if let Some(&d_idx) = tir.derive_by_name.get(&d.name.name)
                    && reach_derives.contains(&d_idx)
                {
                    collect_block_field_names(
                        tir,
                        &d.body,
                        &mut visited_fields,
                        order_by_entity,
                        scope_exprs,
                    );
                    if let Some(ast::Stmt {
                        kind: ast::StmtKind::Expr(expr),
                        ..
                    }) = d.body.stmts.first()
                        && let Some(rq) = tir.relational_queries.get(&expr.span)
                    {
                        let src_tref = match rq.source.kind {
                            RelSourceKind::Entity(e_idx) => Some(TableRef::Entity(e_idx)),
                            RelSourceKind::Scope(s_idx) => Some(TableRef::Scope(s_idx)),
                            RelSourceKind::Derive { .. } => None,
                        };
                        if let Some(tref) = src_tref {
                            if let Some(sc_expr) = &rq.source.scope {
                                scope_exprs.entry(tref).or_insert_with(|| sc_expr.clone());
                            }
                            let cols = tir.table_columns(tref);
                            for st in &rq.stages {
                                if let RelStage::Order { keys, .. } = st {
                                    let mut spec = Vec::new();
                                    for k in keys {
                                        if let ast::ExprKind::Field { target, field } = &k.expr.kind
                                            && let ast::ExprKind::Var(p) = &target.kind
                                            && k.params.first().is_some_and(|fp| fp == p)
                                        {
                                            let nullable = cols
                                                .iter()
                                                .find(|c| c.name == field.name)
                                                .is_some_and(|c| matches!(c.ty, Ty::Option(_)));
                                            let dir =
                                                if k.desc { SortDir::Desc } else { SortDir::Asc };
                                            let nulls = k.nulls.or(if nullable {
                                                Some(NullsOrder::Last)
                                            } else {
                                                None
                                            });
                                            spec.push((field.name.clone(), dir, nulls));
                                            visited_fields.insert(field.name.clone());
                                        }
                                    }
                                    if !spec.is_empty() {
                                        order_by_entity.entry(tref).or_insert(spec);
                                    }
                                }
                            }
                        }
                    }
                }
            }
            ast::ItemKind::View(v) => {
                if let Some(&v_idx) = tir.view_by_name.get(&v.name.name)
                    && reach_views.contains(&v_idx)
                {
                    collect_block_field_names(
                        tir,
                        &v.body,
                        &mut visited_fields,
                        order_by_entity,
                        scope_exprs,
                    );
                }
            }
            _ => {}
        }
    }

    for (s_idx, scope) in tir.scopes.iter().enumerate() {
        let entry = reads.entry(TableRef::Scope(s_idx)).or_default();
        for col in &scope.columns {
            if col.modifier != ColumnModifier::Server && visited_fields.contains(&col.name) {
                entry.insert(col.name.clone());
            }
        }
    }
    for (e_idx, ent) in tir.entities.iter().enumerate() {
        if ent.tier != StorageTier::Synced {
            continue;
        }
        let entry = reads.entry(TableRef::Entity(e_idx)).or_default();
        for col in &ent.columns {
            if col.modifier != ColumnModifier::Server && visited_fields.contains(&col.name) {
                entry.insert(col.name.clone());
            }
        }
    }
}

fn collect_block_field_names(
    tir: &TirProgram,
    block: &ast::Block,
    out: &mut HashSet<String>,
    order_by_entity: &mut OrderByMap,
    scope_exprs: &mut BTreeMap<TableRef, ast::Expr>,
) {
    for stmt in &block.stmts {
        collect_stmt_field_names(tir, stmt, out, order_by_entity, scope_exprs);
    }
}

fn collect_stmt_field_names(
    tir: &TirProgram,
    stmt: &ast::Stmt,
    out: &mut HashSet<String>,
    order_by_entity: &mut OrderByMap,
    scope_exprs: &mut BTreeMap<TableRef, ast::Expr>,
) {
    match &stmt.kind {
        ast::StmtKind::Assign { value, .. } => {
            collect_expr_field_names(tir, value, out, order_by_entity, scope_exprs);
        }
        ast::StmtKind::Element { args, body, .. } => {
            for a in args {
                collect_expr_field_names(tir, &a.value, out, order_by_entity, scope_exprs);
            }
            if let Some(b) = body {
                collect_block_field_names(tir, b, out, order_by_entity, scope_exprs);
            }
        }
        ast::StmtKind::Each {
            collection,
            key,
            body,
            ..
        } => {
            collect_expr_field_names(tir, collection, out, order_by_entity, scope_exprs);
            if let Some(k) = key {
                collect_expr_field_names(tir, &k.expr, out, order_by_entity, scope_exprs);
            }
            collect_block_field_names(tir, body, out, order_by_entity, scope_exprs);
        }
        ast::StmtKind::Every {
            entity,
            scope,
            order,
            body,
            ..
        } => {
            if let Some(&e_idx) = tir.entity_by_name.get(&entity.name) {
                let tref = TableRef::Entity(e_idx);
                if let Some(sc_expr) = scope {
                    collect_expr_field_names(tir, sc_expr, out, order_by_entity, scope_exprs);
                    scope_exprs.entry(tref).or_insert_with(|| sc_expr.clone());
                }
                if let Some(ord) = order {
                    collect_expr_field_names(tir, &ord.expr, out, order_by_entity, scope_exprs);
                    if let ast::ExprKind::Field { target, field } = &ord.expr.kind
                        && let ast::ExprKind::Var(p) = &target.kind
                        && p == &ord.param.name
                    {
                        let nullable = tir.entities[e_idx]
                            .columns
                            .iter()
                            .find(|c| c.name == field.name)
                            .is_some_and(|c| matches!(c.ty, Ty::Option(_)));
                        let nulls = if nullable {
                            Some(NullsOrder::Last)
                        } else {
                            None
                        };
                        order_by_entity
                            .entry(tref)
                            .or_insert_with(|| vec![(field.name.clone(), SortDir::Asc, nulls)]);
                    }
                }
            }
            collect_block_field_names(tir, body, out, order_by_entity, scope_exprs);
        }
        ast::StmtKind::While { cond, body } => {
            collect_expr_field_names(tir, cond, out, order_by_entity, scope_exprs);
            collect_block_field_names(tir, body, out, order_by_entity, scope_exprs);
        }
        ast::StmtKind::PostfixIf {
            stmt: inner, cond, ..
        } => {
            collect_expr_field_names(tir, cond, out, order_by_entity, scope_exprs);
            collect_stmt_field_names(tir, inner, out, order_by_entity, scope_exprs);
        }
        ast::StmtKind::Expr(e) => {
            collect_expr_field_names(tir, e, out, order_by_entity, scope_exprs);
        }
        ast::StmtKind::Return(Some(e)) => {
            collect_expr_field_names(tir, e, out, order_by_entity, scope_exprs);
        }
        ast::StmtKind::RunMutation { args, .. } => {
            for a in args {
                collect_expr_field_names(tir, &a.value, out, order_by_entity, scope_exprs);
            }
        }
        ast::StmtKind::Navigate { target } => {
            collect_expr_field_names(tir, target, out, order_by_entity, scope_exprs);
        }
        _ => {}
    }
}

fn collect_expr_field_names(
    tir: &TirProgram,
    expr: &ast::Expr,
    out: &mut HashSet<String>,
    order_by_entity: &mut OrderByMap,
    scope_exprs: &mut BTreeMap<TableRef, ast::Expr>,
) {
    match &expr.kind {
        ast::ExprKind::Field { target, field } => {
            out.insert(field.name.clone());
            collect_expr_field_names(tir, target, out, order_by_entity, scope_exprs);
        }
        ast::ExprKind::MethodCall { target, args, .. } => {
            collect_expr_field_names(tir, target, out, order_by_entity, scope_exprs);
            for a in args {
                collect_expr_field_names(tir, &a.value, out, order_by_entity, scope_exprs);
            }
        }
        ast::ExprKind::MethodBlock {
            target, args, body, ..
        } => {
            collect_expr_field_names(tir, target, out, order_by_entity, scope_exprs);
            for a in args {
                collect_expr_field_names(tir, &a.value, out, order_by_entity, scope_exprs);
            }
            collect_expr_field_names(tir, body, out, order_by_entity, scope_exprs);
        }
        ast::ExprKind::Call { callee, args, .. } => {
            collect_expr_field_names(tir, callee, out, order_by_entity, scope_exprs);
            for a in args {
                collect_expr_field_names(tir, &a.value, out, order_by_entity, scope_exprs);
            }
        }
        ast::ExprKind::Binary { left, right, .. } => {
            collect_expr_field_names(tir, left, out, order_by_entity, scope_exprs);
            collect_expr_field_names(tir, right, out, order_by_entity, scope_exprs);
        }
        ast::ExprKind::Unary { expr, .. } => {
            collect_expr_field_names(tir, expr, out, order_by_entity, scope_exprs);
        }
        ast::ExprKind::Index { target, index } => {
            collect_expr_field_names(tir, target, out, order_by_entity, scope_exprs);
            collect_expr_field_names(tir, index, out, order_by_entity, scope_exprs);
        }
        ast::ExprKind::List(items) | ast::ExprKind::Tuple(items) => {
            for e in items {
                collect_expr_field_names(tir, e, out, order_by_entity, scope_exprs);
            }
        }
        ast::ExprKind::NamedTuple(fields) => {
            for (_, e) in fields {
                collect_expr_field_names(tir, e, out, order_by_entity, scope_exprs);
            }
        }
        ast::ExprKind::Str(parts) => {
            for p in parts {
                if let ast::StrPart::Expr(e) = p {
                    collect_expr_field_names(tir, e, out, order_by_entity, scope_exprs);
                }
            }
        }
        ast::ExprKind::Ternary {
            cond,
            then_expr,
            else_expr,
        } => {
            collect_expr_field_names(tir, cond, out, order_by_entity, scope_exprs);
            collect_expr_field_names(tir, then_expr, out, order_by_entity, scope_exprs);
            collect_expr_field_names(tir, else_expr, out, order_by_entity, scope_exprs);
        }
        ast::ExprKind::If {
            cond,
            then_block,
            else_block,
            ..
        } => {
            collect_expr_field_names(tir, cond, out, order_by_entity, scope_exprs);
            collect_block_field_names(tir, then_block, out, order_by_entity, scope_exprs);
            if let Some(eb) = else_block {
                collect_block_field_names(tir, eb, out, order_by_entity, scope_exprs);
            }
        }
        ast::ExprKind::Case {
            subject,
            arms,
            else_block,
        } => {
            collect_expr_field_names(tir, subject, out, order_by_entity, scope_exprs);
            for arm in arms {
                collect_block_field_names(tir, &arm.body, out, order_by_entity, scope_exprs);
            }
            if let Some(eb) = else_block {
                collect_block_field_names(tir, eb, out, order_by_entity, scope_exprs);
            }
        }
        ast::ExprKind::Each {
            collection,
            key,
            body,
            ..
        } => {
            collect_expr_field_names(tir, collection, out, order_by_entity, scope_exprs);
            if let Some(k) = key {
                collect_expr_field_names(tir, &k.expr, out, order_by_entity, scope_exprs);
            }
            collect_block_field_names(tir, body, out, order_by_entity, scope_exprs);
        }
        ast::ExprKind::EnumVariant { args, .. } => {
            for a in args {
                collect_expr_field_names(tir, &a.value, out, order_by_entity, scope_exprs);
            }
        }
        ast::ExprKind::HandlerBlock { body, .. } => {
            collect_block_field_names(tir, body, out, order_by_entity, scope_exprs);
        }
        ast::ExprKind::HandlerStmt(stmt) => {
            collect_stmt_field_names(tir, stmt, out, order_by_entity, scope_exprs);
        }
        _ => {}
    }
}
