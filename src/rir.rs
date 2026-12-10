//! Relational IR (`RirProgram`): SQLite DDL, `schema_version`, route-coalesced query shredding,
//! policy hoisting, dependency extraction, and index analysis.

use std::collections::{BTreeMap, BTreeSet};

use crate::ast::{self, ColumnModifier, NullsOrder, PolicyAction, SortDir, StorageTier, TagTier};
use crate::sha256;
use crate::source::Span;
use crate::sql_predicate::{
    BranchCond, ExistsMode, SqlPredicate, SqlVal, SubstEnv, SubstVal, coalesce_predicates,
    collect_predicate_joins, eval_route_val, eval_sql_val, extract_index_constraints,
    extract_route_predicate, extract_sql_predicate, extract_sql_predicate_in, is_viewer_current,
    predicate_covers, simplify_predicate, static_guard,
};
use crate::tir::*;

pub type OrderByKey = (String, SortDir, Option<NullsOrder>);

pub struct RirProgram {
    pub ddl: String,
    pub schema_version: String,
    pub routes: Vec<RoutePlan>,
    pub derives: Vec<DerivePlan>,
    /// Route query calls that cannot load as route slices.
    pub diagnostics: Vec<crate::diag::Diagnostic>,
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

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum SliceScopeBinding {
    /// Route parameter directly provides the scope (already checked by hoisted guard).
    RouteParam { param_name: String },
    /// Scoped via a route-evaluable `SqlVal` (e.g. `scene.script` or a top-level constant `CONST`)
    /// whose target scope must be read-checked before querying.
    Val { val: SqlVal, scope_idx: usize },
}

#[derive(Clone, Debug)]
pub enum RouteSliceKind {
    Rows,
    Count {
        derive_name: String,
        arg_vals: Vec<SqlVal>,
        policy_filtered: bool,
        residual_filtered: bool,
        rq_span: Option<Span>,
        derive_params: Vec<(String, Ty)>,
    },
    /// One route query call loaded in SQL: its page, distinct tuples, or
    /// `EXISTS`-filtered rows, keyed by the call's arguments.
    Query {
        derive_name: String,
        arg_vals: Vec<SqlVal>,
        /// The call returns `Option<E>` (`.first()`).
        first: bool,
        /// The rows are `.select` tuples (no `id`).
        tuple: bool,
    },
}

#[derive(Clone, Debug)]
pub struct RouteSlice {
    pub kind: RouteSliceKind,
    pub name: String,
    pub table: TableRef,
    pub table_name: String,
    pub scope_binding: Option<SliceScopeBinding>,
    pub pk_param: Option<String>,
    pub where_predicate: SqlPredicate,
    pub projected_columns: Vec<String>,
    pub joined_tags: Vec<String>,
    pub joined_components: Vec<(String, Vec<String>)>,
    pub sql: String,
    /// The statement `sql` prints.
    pub term: crate::sqlterm::Entry,
    pub wire_tuple: Vec<String>,
    pub index_used: String,
    /// The rows' `ORDER BY` keys, ending with `id`; empty for a single-row slice.
    pub order_by: Vec<OrderByKey>,
    /// The bind parameters of `sql` in text order.
    pub binds: Vec<SliceBind>,
    /// The slice needs a row read check that has no SQL translation: rows
    /// are filtered by the general policy definition instead.
    pub policy_fallback: bool,
    /// Joined tags and components whose own read policy has no SQL
    /// translation (presence is filtered by the general definition).
    pub member_fallback: Vec<String>,
    /// Policy `EXISTS` or join tables without an index led by a bound
    /// equality column: `(table, bound equality columns, join form)`.
    pub policy_index_gaps: Vec<(String, Vec<String>, bool)>,
    /// With a read policy in `sql`: the statement selecting the ids the slice
    /// selects without it, and its binds.
    pub candidates: Option<(String, Vec<SliceBind>)>,
    /// A read policy with residuals, decided per row in JavaScript.
    pub residual: Option<SliceResidual>,
    /// A row slice's statement restricted to one row (`t.id = ?`, bound
    /// after `binds`) without its order.
    pub point: Option<crate::sqlterm::Entry>,
    /// How the slice is kept current after a write.
    pub maintenance: Maintenance,
    /// The static condition under which a `Query` or `Count` slice runs;
    /// `None` when it always runs.
    pub branch: Option<BranchCond>,
}

impl RouteSlice {
    /// The tables, tags, and components whose read policy the slice decides
    /// row by row with the general definition, which runs policy statements
    /// for each row the slice considers.
    pub fn row_by_row_policies(&self) -> Vec<String> {
        let mut out = Vec::new();
        if self.policy_fallback {
            out.push(self.table_name.clone());
        }
        for m in &self.member_fallback {
            if !out.contains(m) {
                out.push(m.clone());
            }
        }
        out
    }

    /// A `Query` slice, or a `Count` slice with a correlated `EXISTS` or a
    /// value computed at load time or read from the viewer: any write to a
    /// table of its `requery` set, its own table included, re-runs it, and
    /// no write is routed by row image.
    pub fn requeries_on_own_table(&self) -> bool {
        match self.kind {
            RouteSliceKind::Query { .. } => true,
            RouteSliceKind::Count { .. } => {
                self.where_predicate.has_exists() || self.where_predicate.has_route_bind()
            }
            RouteSliceKind::Rows => false,
        }
    }

    /// Whether the slice reads the viewer's columns (`requery` on the
    /// `auth` table).
    fn binds_viewer_col(&self) -> bool {
        self.binds.iter().any(|b| match b {
            SliceBind::Where(v) | SliceBind::Limit(v) | SliceBind::Offset(v) => {
                matches!(v, SqlVal::ViewerCol { .. })
            }
            _ => false,
        })
    }
}

/// A route slice's maintenance class.
#[derive(Clone, Debug, PartialEq)]
pub enum Maintenance {
    /// Changes route by key and pushed predicate alone.
    Keyed { key: Option<String> },
    /// Changes to the slice's own table route by key and predicate with a
    /// read decision per routed image; a write to a table in `requery_on`
    /// re-runs the slice.
    PolicyKeyed {
        key: Option<String>,
        requery_on: Vec<String>,
    },
    /// A count re-run after a write to a table in `on`.
    Requery { on: Vec<String> },
}

impl Maintenance {
    /// The tables whose writes re-run the slice.
    pub fn requery_on(&self) -> &[String] {
        match self {
            Maintenance::Keyed { .. } => &[],
            Maintenance::PolicyKeyed { requery_on, .. } => requery_on,
            Maintenance::Requery { on } => on,
        }
    }
}

impl std::fmt::Display for Maintenance {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        let keyed = |key: &Option<String>| match key {
            Some(k) => format!("keyed ({k})"),
            None => "keyed".to_string(),
        };
        match self {
            Maintenance::Keyed { key } => write!(f, "{}", keyed(key)),
            Maintenance::PolicyKeyed { key, requery_on } => {
                write!(f, "{}, policy point check", keyed(key))?;
                if !requery_on.is_empty() {
                    write!(f, "; requery on write to {}", requery_on.join(", "))?;
                }
                Ok(())
            }
            Maintenance::Requery { on } => {
                let on: Vec<String> = on.iter().map(|t| sql_table_name(t)).collect();
                write!(f, "requery on [{}]", on.join(", "))
            }
        }
    }
}

/// The maintenance class of `slice` on its route.
fn maintenance_of(tir: &TirProgram, slice: &RouteSlice) -> Maintenance {
    let deps: Vec<String> = slice_read_policy_deps(tir, slice).into_iter().collect();
    match &slice.kind {
        RouteSliceKind::Count { .. } | RouteSliceKind::Query { .. } => {
            let mut on: BTreeSet<String> = deps.into_iter().collect();
            on.insert(slice.table_name.clone());
            let mut inner = Vec::new();
            slice.where_predicate.exists_tables(&mut inner);
            on.extend(inner.iter().map(|t| tir.table_name(*t).to_string()));
            on.extend(slice.joined_tags.iter().cloned());
            on.extend(slice.joined_components.iter().map(|(c, _)| c.clone()));
            if slice.binds_viewer_col()
                && let Some(u) = tir.auth_user
            {
                on.insert(tir.entities[u].name.clone());
            }
            Maintenance::Requery {
                on: on.into_iter().collect(),
            }
        }
        RouteSliceKind::Rows => {
            let scoped =
                matches!(slice.table, TableRef::Entity(e) if tir.entities[e].scope.is_some());
            let key = if slice.pk_param.is_some() {
                Some("id".to_string())
            } else if scoped && slice.scope_binding.is_some() {
                Some("_scope".to_string())
            } else {
                None
            };
            if slice.candidates.is_some() || slice.policy_fallback {
                Maintenance::PolicyKeyed {
                    key,
                    requery_on: deps,
                }
            } else {
                Maintenance::Keyed { key }
            }
        }
    }
}

/// A slice's read policy with residuals: the statement selects the columns
/// the residuals read and each SQL atom as a boolean column, and each row is
/// decided by `q`'s rule combination.
#[derive(Clone, Debug)]
pub struct SliceResidual {
    pub q: crate::policy_sql::MixedQ,
    /// The subject columns the residuals read and each one's index in the row.
    pub img: Vec<(String, usize)>,
    /// The index of the first atom column.
    pub atom_start: usize,
}

/// The read policy of a slice of `tref` whose rules need residuals: a pure
/// SQL part (the scope's question for a scoped entity whose scope is not
/// bound) and the table's own rules mixed.
pub fn slice_read_mixed(
    tir: &TirProgram,
    tref: TableRef,
    scope_bound: bool,
) -> Option<(Option<crate::policy_sql::SqlB>, crate::policy_sql::MixedQ)> {
    use crate::policy_sql::{RowRef, Term, Translator};
    let mut tr = Translator::new(tir);
    match tref {
        TableRef::Scope(_) => Some((None, tr.own_mixed(tref, PolicyAction::Read)?)),
        TableRef::Entity(e) => {
            let ent = &tir.entities[e];
            match ent.scope {
                Some(_) if scope_bound && ent.has_policy => {
                    Some((None, tr.own_mixed(tref, PolicyAction::Read)?))
                }
                Some(s) if !scope_bound && ent.has_policy => {
                    let parent = tr.question_id(
                        TableRef::Scope(s),
                        PolicyAction::Read,
                        Term::Col(RowRef::Subject, "_scope".into()),
                    )?;
                    Some((Some(parent), tr.own_mixed(tref, PolicyAction::Read)?))
                }
                Some(_) => None,
                None => Some((None, tr.own_mixed(tref, PolicyAction::Read)?)),
            }
        }
        _ => None,
    }
}

/// One bind parameter of a route slice statement.
#[derive(Clone, Debug)]
pub enum SliceBind {
    /// The route parameter used as the primary key.
    PkParam(String),
    /// The scope id the slice is bound to.
    Scope,
    Where(SqlVal),
    Policy(crate::policy_sql::Bind),
    /// A `LIMIT` count (traps `InvalidLimit` when negative).
    Limit(SqlVal),
    /// An `OFFSET` count (traps `InvalidOffset` when negative).
    Offset(SqlVal),
}

/// The read filter a route slice of `tref` needs after the hoisted guards:
/// `None` when the guards cover it, `Some(None)` when the policy has no SQL
/// translation, otherwise the SQL boolean over the slice row `t`.
pub fn slice_read_filter(
    tir: &TirProgram,
    tref: TableRef,
    pk_bound: bool,
    scope_bound: bool,
) -> Option<Option<crate::policy_sql::SqlB>> {
    use crate::policy_sql::Translator;
    if pk_bound {
        return None;
    }
    let mut tr = Translator::new(tir);
    match tref {
        TableRef::Scope(_) => Some(tr.question(tref, PolicyAction::Read)),
        TableRef::Entity(e) => {
            let ent = &tir.entities[e];
            if ent.scope.is_some() && scope_bound {
                if ent.has_policy {
                    Some(tr.own_question(tref, PolicyAction::Read))
                } else {
                    None
                }
            } else {
                Some(tr.question(tref, PolicyAction::Read))
            }
        }
        _ => None,
    }
}

#[derive(Clone, Debug)]
pub struct DerivePlan {
    pub name: String,
    pub mode: String,
    pub deps: Vec<String>,
}

/// Returns `true` if `derive` `d_idx` is a single-table non-joined relational `.count` derive.
pub fn is_single_table_relational_count_derive(tir: &TirProgram, d_idx: usize) -> bool {
    if tir.derives[d_idx].kind != DeriveKind::Relational {
        return false;
    }
    let Some(rq) = find_derive_rq(tir, d_idx) else {
        return false;
    };
    rq.is_count && !rq.stages.iter().any(|s| matches!(s, RelStage::Join { .. }))
}

fn find_derive_body(tir: &TirProgram, d_idx: usize) -> Option<&ast::Block> {
    let target_name = &tir.derives[d_idx].name;
    for item in &tir.ast.items {
        match &item.kind {
            ast::ItemKind::Derive(d) if &d.name.name == target_name => return Some(&d.body),
            ast::ItemKind::Query(q) if &q.name.name == target_name => return Some(&q.body),
            _ => {}
        }
    }
    None
}

pub fn find_derive_rq(tir: &TirProgram, d_idx: usize) -> Option<&RelationalQuery> {
    let body = find_derive_body(tir, d_idx)?;
    if let Some(ast::Stmt {
        kind: ast::StmtKind::Expr(expr),
        ..
    }) = body.stmts.first()
    {
        return tir.relational_queries.get(&expr.span);
    }
    None
}

fn find_view_decl(tir: &TirProgram, v_idx: usize) -> Option<&ast::ViewDecl> {
    let target_name = &tir.views[v_idx].name;
    for item in &tir.ast.items {
        if let ast::ItemKind::View(v) = &item.kind
            && &v.name.name == target_name
        {
            return Some(v);
        }
    }
    None
}

fn find_query_decl(tir: &TirProgram, q_idx: usize) -> Option<&ast::QueryDecl> {
    let target_name = &tir.queries[q_idx].name;
    for item in &tir.ast.items {
        if let ast::ItemKind::Query(q) = &item.kind
            && &q.name.name == target_name
        {
            return Some(q);
        }
    }
    None
}

pub fn build(tir: &TirProgram) -> RirProgram {
    let ddl = emit_ddl(tir);
    let schema_version = compute_schema_version_from_tir(tir);

    let mut routes = Vec::new();
    let mut diagnostics: Vec<crate::diag::Diagnostic> = Vec::new();
    for (r_idx, route) in tir.routes.iter().enumerate() {
        let (plan, diags) = plan_route(tir, r_idx, route);
        routes.push(plan);
        // A call reached from several routes is reported once.
        for d in diags {
            if !diagnostics
                .iter()
                .any(|x| x.span == d.span && x.message == d.message)
            {
                diagnostics.push(d);
            }
        }
    }

    let mut derives = Vec::new();
    for &d_idx in &tir.derive_order {
        let info = &tir.derives[d_idx];
        let query_slice = routes.iter().flat_map(|r| &r.slices).any(|s| {
            matches!(&s.kind, RouteSliceKind::Query { derive_name, .. } if *derive_name == info.name)
        });
        let exists_count_slice = routes.iter().flat_map(|r| &r.slices).any(|s| {
            matches!(&s.kind, RouteSliceKind::Count { derive_name, .. } if *derive_name == info.name)
                && s.where_predicate.has_exists()
        });
        let mode = match info.kind {
            _ if query_slice => "server (`Query` slice rows)".to_string(),
            _ if exists_count_slice => "server (`Count` slice)".to_string(),
            DeriveKind::Relational if is_single_table_relational_count_derive(tir, d_idx) => {
                "incremental (relational count)".to_string()
            }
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
        diagnostics,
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

pub fn canonical_index_sql_cols(idx: &IndexInfo, is_scoped: bool) -> Vec<String> {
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
    use crate::sqlterm::q_ident;
    let mut out = String::new();

    // 1. Scopes (sorted by SQL table name)
    let mut scope_idxs: Vec<usize> = (0..tir.scopes.len()).collect();
    scope_idxs.sort_by_key(|&i| sql_table_name(&tir.scopes[i].name));
    for s_idx in scope_idxs {
        let scope = &tir.scopes[s_idx];
        let tbl = sql_table_name(&scope.name);
        out.push_str(&format!("CREATE TABLE IF NOT EXISTS {} (\n", q_ident(&tbl)));
        let mut lines = vec!["  \"id\" TEXT PRIMARY KEY".to_string()];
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
            out.push_str(&format!("CREATE TABLE IF NOT EXISTS {} (\n", q_ident(&tbl)));
            let mut lines = vec!["  \"id\" TEXT PRIMARY KEY".to_string()];
            if let Some(sc_idx) = ent.scope {
                let sc_tbl = sql_table_name(&tir.scopes[sc_idx].name);
                lines.push(format!(
                    "  \"_scope\" TEXT NOT NULL REFERENCES {}(\"id\") ON DELETE CASCADE",
                    q_ident(&sc_tbl)
                ));
            }
            for col in &ent.columns {
                lines.push(format!("  {}", sql_column_def(tir, col)));
            }
            out.push_str(&lines.join(",\n"));
            out.push_str("\n) STRICT;\n");
            if is_scoped {
                out.push_str(&format!(
                    "CREATE INDEX IF NOT EXISTS {} ON {}(\"_scope\");\n",
                    q_ident(&format!("idx_{tbl}__scope")),
                    q_ident(&tbl)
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
        out.push_str(&format!("CREATE TABLE IF NOT EXISTS {} (\n", q_ident(&tbl)));
        let mut lines = vec![format!(
            "  \"entity_id\" TEXT PRIMARY KEY REFERENCES {}(\"id\") ON DELETE CASCADE",
            q_ident(&target_tbl)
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
            "CREATE TABLE IF NOT EXISTS {} (\n  \"entity_id\" TEXT PRIMARY KEY REFERENCES {}(\"id\") ON DELETE CASCADE\n) STRICT;\n\n",
            q_ident(&tbl),
            q_ident(&target_tbl)
        ));
    }

    // 5. System tables
    out.push_str(
        "CREATE TABLE IF NOT EXISTS noon_clients (\n  client_id TEXT PRIMARY KEY,\n  last_mutation_id INTEGER NOT NULL,\n  last_response_json TEXT NOT NULL\n) STRICT;\n",
    );
    if let Some(u_idx) = tir.auth_user {
        let u_tbl = sql_table_name(&tir.entities[u_idx].name);
        out.push_str(&format!(
            "\nCREATE TABLE IF NOT EXISTS noon_sessions (\n  token_hash TEXT PRIMARY KEY,\n  user_id TEXT NOT NULL REFERENCES {}(\"id\") ON DELETE CASCADE,\n  created_at INTEGER NOT NULL CHECK (created_at BETWEEN -9007199254740991 AND 9007199254740991),\n  expires_at INTEGER NOT NULL CHECK (expires_at BETWEEN -9007199254740991 AND 9007199254740991)\n) STRICT;\nCREATE INDEX IF NOT EXISTS idx_noon_sessions_user_id ON noon_sessions (user_id);\nCREATE INDEX IF NOT EXISTS idx_noon_sessions_expires_at ON noon_sessions (expires_at);\n",
            q_ident(&u_tbl)
        ));
    }

    out
}

fn sql_column_def(tir: &TirProgram, col: &ColumnInfo) -> String {
    use crate::sqlterm::q_ident;
    let (inner, nullable) = match &col.ty {
        Ty::Option(i) => (i.as_ref(), true),
        other => (other, false),
    };
    let null_clause = if nullable { "" } else { " NOT NULL" };
    let qc = q_ident(&col.name);
    match inner {
        Ty::Int | Ty::Instant => format!(
            "{qc} INTEGER{null_clause} CHECK({qc} >= -9007199254740991 AND {qc} <= 9007199254740991)"
        ),
        Ty::Float => format!("{qc} REAL{null_clause}"),
        Ty::Bool => format!("{qc} INTEGER{null_clause} CHECK({qc} IN (0, 1))"),
        Ty::String | Ty::OrderKey => format!("{qc} TEXT{null_clause}"),
        Ty::Id(TableRef::Scope(s_idx)) | Ty::Scope(s_idx) => {
            let target = sql_table_name(&tir.scopes[*s_idx].name);
            format!(
                "{qc} TEXT{null_clause} REFERENCES {}(\"id\") ON DELETE CASCADE",
                q_ident(&target)
            )
        }
        Ty::Id(TableRef::Entity(e_idx)) | Ty::Entity(e_idx) => {
            let target = sql_table_name(&tir.entities[*e_idx].name);
            format!(
                "{qc} TEXT{null_clause} REFERENCES {}(\"id\") ON DELETE CASCADE",
                q_ident(&target)
            )
        }
        Ty::Id(_) => format!("{qc} TEXT{null_clause}"),
        Ty::Enum(e_idx) => {
            let mut names: Vec<&str> = tir.enums[*e_idx]
                .variants
                .iter()
                .map(|v| v.name.as_str())
                .collect();
            names.sort();
            let quoted: Vec<String> = names.iter().map(|n| format!("'{n}'")).collect();
            format!(
                "{qc} TEXT{null_clause} CHECK({qc} IN ({}))",
                quoted.join(", ")
            )
        }
        _ => format!("{qc} TEXT{null_clause}"),
    }
}

fn sql_index_def(tbl: &str, idx: &IndexInfo, is_scoped: bool) -> String {
    use crate::sqlterm::q_ident;
    let unique = if idx.unique { "UNIQUE " } else { "" };
    let mut cols: Vec<String> = Vec::new();
    if is_scoped && !idx.columns.iter().any(|c| c == "scope" || c == "_scope") {
        cols.push(q_ident("_scope"));
    }
    for c in &idx.columns {
        if c == "scope" {
            cols.push(q_ident("_scope"));
        } else {
            cols.push(q_ident(c));
        }
    }
    format!(
        "CREATE {unique}INDEX IF NOT EXISTS {} ON {}({});\n",
        q_ident(&format!("idx_{tbl}_{}", idx.name)),
        q_ident(tbl),
        cols.join(", ")
    )
}

#[derive(Clone, Debug)]
struct RowConsumer {
    scope_binding: Option<SliceScopeBinding>,
    predicate: SqlPredicate,
    order_by: Option<Vec<OrderByKey>>,
}

#[derive(Clone, Debug)]
struct CountCandidate {
    derive_idx: usize,
    derive_name: String,
    table: TableRef,
    scope_binding: Option<SliceScopeBinding>,
    predicate: SqlPredicate,
    exact_predicate: bool,
    arg_vals: Vec<SqlVal>,
    rq_span: Span,
    derive_params: Vec<(String, Ty)>,
    branch: Option<BranchCond>,
}

/// A route query call's shape in SQL: its base table, filter, order, page,
/// and projection.
#[derive(Clone, Debug)]
struct QueryShape {
    table: TableRef,
    scope_binding: Option<SliceScopeBinding>,
    predicate: SqlPredicate,
    /// `(column, descending, nulls)` in key order.
    order: Vec<OrderByKey>,
    limit: Option<SqlVal>,
    offset: Option<SqlVal>,
    /// The `.select` fields: `(field, column)`.
    select: Option<Vec<(String, String)>>,
    distinct: bool,
    first: bool,
}

#[derive(Clone, Debug)]
struct QueryCandidate {
    derive_idx: usize,
    derive_name: String,
    shape: QueryShape,
    arg_vals: Vec<SqlVal>,
    branch: Option<BranchCond>,
    call_span: Span,
    feature: &'static str,
}

/// A route query call that cannot load as a route slice: the condition it
/// fails first (Section 5.3 order).
#[derive(Clone, Debug)]
struct Refusal {
    derive_name: String,
    call_span: Span,
    feature: &'static str,
    reason: String,
}

struct RouteCollector<'a> {
    tir: &'a TirProgram,
    row_consumers: BTreeMap<TableRef, Vec<RowConsumer>>,
    count_candidates: Vec<CountCandidate>,
    query_candidates: Vec<QueryCandidate>,
    refusals: Vec<Refusal>,
    row_reach_tables: BTreeSet<TableRef>,
    visited: BTreeSet<String>,
    /// The views and derives being visited, by index and environment.
    active: BTreeSet<String>,
    /// The static branch conditions around the expression being visited.
    branch: Vec<BranchCond>,
    /// Derives reached as `Query` or `Count` candidates (or refused).
    candidate_derives: BTreeSet<usize>,
    /// Derives reached through any other call.
    other_derives: BTreeSet<usize>,
}

impl<'a> RouteCollector<'a> {
    fn new(tir: &'a TirProgram) -> Self {
        Self {
            tir,
            row_consumers: BTreeMap::new(),
            count_candidates: Vec::new(),
            query_candidates: Vec::new(),
            refusals: Vec::new(),
            row_reach_tables: BTreeSet::new(),
            visited: BTreeSet::new(),
            active: BTreeSet::new(),
            branch: Vec::new(),
            candidate_derives: BTreeSet::new(),
            other_derives: BTreeSet::new(),
        }
    }

    fn env_key(env: &SubstEnv) -> String {
        let parts: Vec<String> = env
            .iter()
            .map(|(k, v)| match v {
                SubstVal::Sql(sv) => format!("{k}={}", sv.canon_key()),
                SubstVal::Viewer => format!("{k}=@viewer"),
                SubstVal::Dynamic => format!("{k}=*"),
            })
            .collect();
        parts.join(";")
    }

    /// The current branch condition.
    fn current_branch(&self) -> Option<BranchCond> {
        BranchCond::all(&self.branch)
    }

    fn branch_key(&self) -> String {
        self.current_branch().map(|b| b.key()).unwrap_or_default()
    }

    /// Visits a block under an extra branch condition (`None`: no extra
    /// condition).
    fn visit_block_under(
        &mut self,
        cond: Option<BranchCond>,
        block: &ast::Block,
        env: &mut SubstEnv,
    ) {
        let pushed = cond.is_some();
        if let Some(c) = cond {
            self.branch.push(c);
        }
        self.visit_block(block, env);
        if pushed {
            self.branch.pop();
        }
    }

    fn record_row_consumer(
        &mut self,
        tref: TableRef,
        scope_binding: Option<SliceScopeBinding>,
        predicate: SqlPredicate,
        order_by: Option<Vec<OrderByKey>>,
    ) {
        self.row_reach_tables.insert(tref);
        self.row_consumers
            .entry(tref)
            .or_default()
            .push(RowConsumer {
                scope_binding,
                predicate,
                order_by,
            });
    }

    fn visit_view(&mut self, v_idx: usize, env: &SubstEnv) {
        let frame = format!("V:{v_idx}:{}", Self::env_key(env));
        let key = format!("{frame}:{}", self.branch_key());
        if self.active.contains(&frame) || !self.visited.insert(key) {
            return;
        }
        self.row_reach_tables
            .extend(self.tir.views[v_idx].direct_read_tables.iter().copied());
        if let Some(vdecl) = find_view_decl(self.tir, v_idx) {
            self.active.insert(frame.clone());
            let mut local_env = env.clone();
            self.visit_block(&vdecl.body, &mut local_env);
            self.active.remove(&frame);
        }
    }

    /// The environment of a call: each parameter's argument as a route
    /// value, or `Dynamic`; and the first parameter without a static value.
    fn call_env(
        &self,
        params: &[(String, Ty)],
        call_args: &[ast::CallArg],
        caller_env: &SubstEnv,
    ) -> (SubstEnv, Vec<SqlVal>, Option<String>) {
        let mut child_env = SubstEnv::new();
        let mut vals = Vec::with_capacity(params.len());
        let mut dynamic = None;
        for (i, (pname, _)) in params.iter().enumerate() {
            let val_opt = call_args
                .iter()
                .find(|a| a.name.as_ref().is_some_and(|n| &n.name == pname))
                .or_else(|| call_args.get(i).filter(|a| a.name.is_none()))
                .and_then(|a| eval_route_val(self.tir, caller_env, &a.value));
            match val_opt {
                Some(sv) => {
                    vals.push(sv.clone());
                    child_env.insert(pname.clone(), SubstVal::Sql(sv));
                }
                None => {
                    dynamic.get_or_insert_with(|| pname.clone());
                    child_env.insert(pname.clone(), SubstVal::Dynamic);
                }
            }
        }
        (child_env, vals, dynamic)
    }

    fn visit_query(&mut self, q_idx: usize, env: &SubstEnv) {
        let key = format!("Q:{q_idx}:{}", Self::env_key(env));
        if !self.visited.insert(key) {
            return;
        }
        self.row_reach_tables
            .extend(self.tir.queries[q_idx].reads_tables.iter().copied());
        if let Some(qdecl) = find_query_decl(self.tir, q_idx) {
            let mut local_env = env.clone();
            self.visit_block(&qdecl.body, &mut local_env);
        }
    }

    fn visit_derive_call(
        &mut self,
        d_idx: usize,
        call_args: &[ast::CallArg],
        caller_env: &SubstEnv,
        call_span: Span,
    ) {
        let dinfo = &self.tir.derives[d_idx];
        let (child_env, static_args, dynamic) = self.call_env(&dinfo.params, call_args, caller_env);
        let all_args_static = dynamic.is_none();

        // A call that pages, deduplicates, or filters by a nested `.any?()`
        // loads as a `Query` or `Count` slice, or is refused.
        if dinfo.kind == DeriveKind::Relational
            && let Some(rq) = find_derive_rq(self.tir, d_idx)
            && let Some(feature) = query_feature(self.tir, rq)
        {
            self.candidate_derives.insert(d_idx);
            let derive_name = dinfo.name.clone();
            let refuse = |reason: String| Refusal {
                derive_name: derive_name.clone(),
                call_span,
                feature,
                reason,
            };
            if let Some(p) = dynamic {
                self.refusals
                    .push(refuse(format!("dynamic argument `{p}`")));
                return;
            }
            match self.query_shape(rq, &child_env, rq.is_count) {
                Err((_, reason)) => self.refusals.push(refuse(reason)),
                Ok(shape) if rq.is_count => {
                    let branch = self.current_branch();
                    self.count_candidates.push(CountCandidate {
                        derive_idx: d_idx,
                        derive_name,
                        table: shape.table,
                        scope_binding: shape.scope_binding,
                        predicate: shape.predicate,
                        exact_predicate: true,
                        arg_vals: static_args,
                        rq_span: rq.span,
                        derive_params: dinfo.params.clone(),
                        branch,
                    });
                }
                Ok(shape) => {
                    let branch = self.current_branch();
                    self.query_candidates.push(QueryCandidate {
                        derive_idx: d_idx,
                        derive_name,
                        shape,
                        arg_vals: static_args,
                        branch,
                        call_span,
                        feature,
                    });
                }
            }
            return;
        }

        // Check if this is an eligible single-table relational `.count` derive.
        if all_args_static
            && !dinfo.uses_client
            && is_single_table_relational_count_derive(self.tir, d_idx)
            && let Some(cand) = self.try_extract_count_candidate(d_idx, &child_env, &static_args)
        {
            self.candidate_derives.insert(d_idx);
            self.count_candidates.push(cand);
            return;
        }
        self.other_derives.insert(d_idx);

        let frame = format!("D:{d_idx}:{}", Self::env_key(&child_env));
        let key = format!("{frame}:{}", self.branch_key());
        if self.active.contains(&frame) || !self.visited.insert(key) {
            return;
        }

        // Non-scalar derive: direct tables are row-reachable; upstream derives are visited recursively.
        self.row_reach_tables
            .extend(dinfo.direct_read_tables.iter().copied());
        if let Some(dbody) = find_derive_body(self.tir, d_idx) {
            self.active.insert(frame.clone());
            if dinfo.kind == DeriveKind::Relational
                && let Some(ast::Stmt {
                    kind: ast::StmtKind::Expr(expr),
                    ..
                }) = dbody.stmts.first()
                && let Some(rq) = self.tir.relational_queries.get(&expr.span)
            {
                self.visit_relational_query(rq, &child_env);
            } else {
                let mut local_env = child_env;
                self.visit_block(dbody, &mut local_env);
            }
            self.active.remove(&frame);
        }
    }

    /// The SQL shape of a route query call to `rq` with arguments `env`, or
    /// the first Section 5.3 condition it fails and why. A count checks
    /// conditions 2, 3, 5, and 6.
    fn query_shape(
        &self,
        rq: &RelationalQuery,
        env: &SubstEnv,
        count: bool,
    ) -> Result<QueryShape, (u8, String)> {
        let tir = self.tir;
        // The chain's levels, outermost first, each with its environment.
        let mut levels: Vec<(&RelationalQuery, SubstEnv, Option<usize>)> = Vec::new();
        let mut cur = rq;
        let mut cur_env = env.clone();
        let mut cur_idx: Option<usize> = None;
        loop {
            levels.push((cur, cur_env.clone(), cur_idx));
            match &cur.source.kind {
                RelSourceKind::Derive { idx, args } => {
                    let up = &tir.derives[*idx];
                    let Some(up_rq) = find_derive_rq(tir, *idx) else {
                        return Err((3, "`.where` does not lower to SQL".into()));
                    };
                    let (up_env, _, dynamic) = self.call_env(&up.params, args, &cur_env);
                    if let Some(p) = dynamic {
                        return Err((1, format!("dynamic argument `{p}`")));
                    }
                    cur = up_rq;
                    cur_env = up_env;
                    cur_idx = Some(*idx);
                }
                _ => break,
            }
        }
        // Condition 2: a table root and no `.join`.
        for (lv, _, _) in &levels {
            for st in &lv.stages {
                if let RelStage::Join { target, .. } = st {
                    return Err((2, format!("it joins `{}`", tir.table_name(*target))));
                }
            }
        }
        let (root, root_env, _) = levels.last().expect("a level");
        let tref = match root.source.kind {
            RelSourceKind::Entity(e) => TableRef::Entity(e),
            RelSourceKind::Scope(s) => TableRef::Scope(s),
            RelSourceKind::Derive { .. } => unreachable!("the root level has a table source"),
        };
        let scope_binding = match tref {
            TableRef::Entity(e) => match tir.entities[e].scope {
                Some(sc_idx) => {
                    let sv = root
                        .source
                        .scope
                        .as_ref()
                        .and_then(|sc| eval_sql_val(tir, root_env, sc));
                    match sv {
                        Some(sv) => Some(sql_val_to_scope_binding(sv, sc_idx)),
                        None => return Err((1, "dynamic argument `scope`".into())),
                    }
                }
                None => None,
            },
            _ => None,
        };
        // Condition 3: every filter is exact in SQL, and the order keys are
        // columns.
        let where_err = || (3, "`.where` does not lower to SQL".to_string());
        let mut predicates = Vec::new();
        let mut plain = Vec::new();
        for (lv, lv_env, _) in &levels {
            for &wf in lv.source.with_filters.iter() {
                match wf {
                    TableRef::Tag(t)
                        if tir.tags[t].tier == TagTier::Synced && !tir.tags[t].has_policy =>
                    {
                        predicates.push(SqlPredicate::HasTag(t));
                    }
                    TableRef::Component(c)
                        if tir.components[c].tier == StorageTier::Synced
                            && !tir.components[c].has_policy =>
                    {
                        predicates.push(SqlPredicate::HasComp(c));
                    }
                    _ => return Err(where_err()),
                }
            }
            for &wf in lv.source.without_filters.iter() {
                match wf {
                    TableRef::Tag(t)
                        if tir.tags[t].tier == TagTier::Synced && !tir.tags[t].has_policy =>
                    {
                        predicates.push(SqlPredicate::WithoutTag(t));
                    }
                    TableRef::Component(c)
                        if tir.components[c].tier == StorageTier::Synced
                            && !tir.components[c].has_policy =>
                    {
                        predicates.push(SqlPredicate::WithoutComp(c));
                    }
                    _ => return Err(where_err()),
                }
            }
            for st in &lv.stages {
                if let RelStage::Where { params, cond, .. } = st {
                    let row_param = params.first().map(String::as_str).unwrap_or("__r");
                    let (p, ex) = extract_route_predicate(
                        tir,
                        row_param,
                        tref,
                        lv_env,
                        cond,
                        ExistsMode::Plain,
                    );
                    if !ex {
                        return Err(where_err());
                    }
                    plain.push(p);
                    let (p, ex) = extract_route_predicate(
                        tir,
                        row_param,
                        tref,
                        lv_env,
                        cond,
                        ExistsMode::Checked,
                    );
                    predicates.push(p);
                    if !ex {
                        // The inner read question of an `EXISTS` has no SQL
                        // form (condition 5, checked below).
                        predicates.push(SqlPredicate::False);
                    }
                }
            }
        }
        let order = if count {
            Vec::new()
        } else {
            query_order(
                tir,
                &levels.iter().map(|(l, _, _)| *l).collect::<Vec<_>>(),
                tref,
            )
            .ok_or((3, "`.order` key does not lower to SQL".to_string()))?
        };
        // Condition 4: `.offset` and `.limit` counts are route bind
        // expressions.
        let mut limit = None;
        let mut offset = None;
        if !count {
            for st in &rq.stages {
                let (count_expr, name) = match st {
                    RelStage::Offset { count, .. } => (count, "offset"),
                    RelStage::Limit { count, .. } => (count, "limit"),
                    _ => continue,
                };
                let v = eval_route_val(tir, env, count_expr)
                    .filter(|v| crate::sql_predicate::bind_expr(v.clone()).is_some())
                    .ok_or((
                        4,
                        format!("`.{name}` argument is not a route bind expression"),
                    ))?;
                if name == "offset" {
                    offset = Some(v);
                } else {
                    limit = Some(v);
                }
            }
        }
        // Condition 5: the read policies of the base table and of every
        // `EXISTS` inner table lower to SQL.
        let scope_bound = scope_binding.is_some();
        if matches!(slice_read_filter(tir, tref, false, scope_bound), Some(None)) {
            return Err((
                5,
                format!(
                    "read policy of `{}` is decided row by row",
                    tir.table_name(tref)
                ),
            ));
        }
        let plain_predicate = simplify_predicate(SqlPredicate::And(plain));
        let mut inner = Vec::new();
        plain_predicate.exists_tables(&mut inner);
        for t in inner {
            if crate::policy_sql::Translator::new(tir)
                .question(t, PolicyAction::Read)
                .is_none()
            {
                return Err((
                    5,
                    format!(
                        "read policy of `{}` is decided row by row",
                        tir.table_name(t)
                    ),
                ));
            }
        }
        // Condition 6: no upstream query pages, projects, or deduplicates.
        for (lv, _, idx) in levels.iter().skip(1) {
            let name = &tir.derives[idx.expect("an upstream derive")].name;
            for st in &lv.stages {
                let stage = match st {
                    RelStage::Limit { .. } => "limit",
                    RelStage::Offset { .. } => "offset",
                    RelStage::Select { .. } => "select",
                    RelStage::Distinct { .. } => "distinct",
                    RelStage::Join { .. } => "join",
                    _ => continue,
                };
                return Err((6, format!("upstream `{name}` has `.{stage}`")));
            }
        }
        let predicate = simplify_predicate(SqlPredicate::And(predicates));
        if matches!(predicate, SqlPredicate::False)
            && !matches!(plain_predicate, SqlPredicate::False)
        {
            return Err(where_err());
        }
        // Condition 7: entity rows or a tuple of direct columns.
        let mut select = None;
        let mut distinct = false;
        if !count {
            if rq.is_any {
                return Err((7, "it returns `Bool`, not rows".into()));
            }
            for st in &rq.stages {
                match st {
                    RelStage::Select { params, fields, .. } => {
                        let p = params.first().map(String::as_str).unwrap_or("__r");
                        let mut out = Vec::new();
                        for (k, e) in fields {
                            match direct_column(tir, tref, p, e) {
                                Some(c) => out.push((k.clone(), c)),
                                None => {
                                    return Err((
                                        7,
                                        format!("`.select` field `{k}` is not a direct column"),
                                    ));
                                }
                            }
                        }
                        select = Some(out);
                    }
                    RelStage::Distinct { .. } => distinct = true,
                    _ => {}
                }
            }
        }
        Ok(QueryShape {
            table: tref,
            scope_binding,
            predicate,
            order,
            limit,
            offset,
            select,
            distinct,
            first: rq.is_first,
        })
    }

    fn try_extract_count_candidate(
        &self,
        d_idx: usize,
        env: &SubstEnv,
        arg_vals: &[SqlVal],
    ) -> Option<CountCandidate> {
        let rq = find_derive_rq(self.tir, d_idx)?;
        if !rq.is_count {
            return None;
        }
        // Unwrap linear single-table upstream derive chains (rejecting joins/limit/offset/client).
        let (tref, scope_binding, predicate, exact) =
            self.flatten_single_table_rq(rq, env, true)?;
        Some(CountCandidate {
            derive_idx: d_idx,
            derive_name: self.tir.derives[d_idx].name.clone(),
            table: tref,
            scope_binding,
            predicate,
            exact_predicate: exact,
            arg_vals: arg_vals.to_vec(),
            rq_span: rq.span,
            derive_params: self.tir.derives[d_idx].params.clone(),
            branch: self.current_branch(),
        })
    }

    /// Flattens a single-table relational query (possibly chained over single-table upstream derives)
    /// into `(base_table, scope_binding, combined_predicate, is_exact)`.
    /// When `for_count` is true, refuses upstream derives containing `.join`, `.limit`, `.offset`,
    /// `.select`, or `uses_client`.
    fn flatten_single_table_rq(
        &self,
        rq: &RelationalQuery,
        env: &SubstEnv,
        for_count: bool,
    ) -> Option<(TableRef, Option<SliceScopeBinding>, SqlPredicate, bool)> {
        if rq.stages.iter().any(|s| matches!(s, RelStage::Join { .. })) {
            return None;
        }
        let (tref, scope_binding, mut predicates, mut exact) = match &rq.source.kind {
            RelSourceKind::Scope(s_idx) => (TableRef::Scope(*s_idx), None, Vec::new(), true),
            RelSourceKind::Entity(e_idx) => {
                let tref = TableRef::Entity(*e_idx);
                let sb = if let Some(sc_idx) = self.tir.entities[*e_idx].scope {
                    let sc_expr = rq.source.scope.as_ref()?;
                    let sv = eval_sql_val(self.tir, env, sc_expr)?;
                    Some(sql_val_to_scope_binding(sv, sc_idx))
                } else {
                    None
                };
                (tref, sb, Vec::new(), true)
            }
            RelSourceKind::Derive { idx, args } => {
                let up_info = &self.tir.derives[*idx];
                if for_count && up_info.uses_client {
                    return None;
                }
                let up_rq = find_derive_rq(self.tir, *idx)?;
                if for_count
                    && up_rq.stages.iter().any(|s| {
                        matches!(
                            s,
                            RelStage::Join { .. }
                                | RelStage::Limit { .. }
                                | RelStage::Offset { .. }
                                | RelStage::Select { .. }
                                | RelStage::Distinct { .. }
                        )
                    })
                {
                    return None;
                }
                let mut up_env = SubstEnv::new();
                for (i, (pname, _)) in up_info.params.iter().enumerate() {
                    if let Some(sv) = args
                        .iter()
                        .find(|a| a.name.as_ref().is_some_and(|n| &n.name == pname))
                        .or_else(|| args.get(i).filter(|a| a.name.is_none()))
                        .and_then(|a| {
                            if for_count {
                                eval_route_val(self.tir, env, &a.value)
                            } else {
                                eval_sql_val(self.tir, env, &a.value)
                            }
                        })
                    {
                        up_env.insert(pname.clone(), SubstVal::Sql(sv));
                    } else {
                        up_env.insert(pname.clone(), SubstVal::Dynamic);
                    }
                }
                let (tref, sb, up_predicate, up_exact) =
                    self.flatten_single_table_rq(up_rq, &up_env, for_count)?;
                (tref, sb, vec![up_predicate], up_exact)
            }
        };

        // Add `with:` / `without:` filters
        for &wf in &rq.source.with_filters {
            match wf {
                TableRef::Tag(t_idx) => {
                    if self.tir.tags[t_idx].tier == TagTier::Synced {
                        predicates.push(SqlPredicate::HasTag(t_idx));
                        if self.tir.tags[t_idx].has_policy {
                            exact = false;
                        }
                    } else {
                        exact = false;
                    }
                }
                TableRef::Component(c_idx) => {
                    if self.tir.components[c_idx].tier == StorageTier::Synced {
                        predicates.push(SqlPredicate::HasComp(c_idx));
                        if self.tir.components[c_idx].has_policy {
                            exact = false;
                        }
                    } else {
                        exact = false;
                    }
                }
                _ => {}
            }
        }
        for &wof in &rq.source.without_filters {
            match wof {
                TableRef::Tag(t_idx) => {
                    if self.tir.tags[t_idx].tier == TagTier::Synced
                        && !self.tir.tags[t_idx].has_policy
                    {
                        predicates.push(SqlPredicate::WithoutTag(t_idx));
                    } else {
                        exact = false;
                    }
                }
                TableRef::Component(c_idx) => {
                    if self.tir.components[c_idx].tier == StorageTier::Synced
                        && !self.tir.components[c_idx].has_policy
                    {
                        predicates.push(SqlPredicate::WithoutComp(c_idx));
                    } else {
                        exact = false;
                    }
                }
                _ => {}
            }
        }

        // Extract `.where` stages
        for st in &rq.stages {
            if let RelStage::Where { params, cond, .. } = st {
                let row_param = params.first().map(String::as_str).unwrap_or("__r");
                // A count slice runs a nested `.any?()` as a correlated
                // `EXISTS` with the inner table's read question; a row slice
                // keeps it as a residual.
                let mode = if for_count {
                    ExistsMode::Checked
                } else {
                    ExistsMode::Off
                };
                let (p, ex) = if for_count {
                    extract_route_predicate(self.tir, row_param, tref, env, cond, mode)
                } else {
                    extract_sql_predicate_in(self.tir, row_param, tref, env, cond, mode)
                };
                let (p_safe, safe_ex) = strip_policy_without_predicates(self.tir, p);
                predicates.push(p_safe);
                if !ex || !safe_ex {
                    exact = false;
                }
            }
        }

        Some((
            tref,
            scope_binding,
            simplify_predicate(SqlPredicate::And(predicates)),
            exact,
        ))
    }

    fn visit_relational_query(&mut self, rq: &RelationalQuery, env: &SubstEnv) {
        for &tref in &rq.active_tables {
            self.row_reach_tables.insert(tref);
        }
        for &tref in rq
            .source
            .with_filters
            .iter()
            .chain(rq.source.without_filters.iter())
        {
            self.row_reach_tables.insert(tref);
        }

        // If joined, every joined table is conservatively widened to `True` unless narrowed;
        // base table still extracts single-table `.where` prefixes before `.join`.
        let has_join = rq.stages.iter().any(|s| matches!(s, RelStage::Join { .. }));
        if has_join {
            for &tref in &rq.active_tables {
                if matches!(tref, TableRef::Scope(_) | TableRef::Entity(_)) {
                    self.record_row_consumer(tref, None, SqlPredicate::True, None);
                }
            }
        }

        match &rq.source.kind {
            RelSourceKind::Scope(s_idx) => {
                let tref = TableRef::Scope(*s_idx);
                let (predicate, order_by) = self.extract_rq_predicate_and_order(rq, tref, env);
                self.record_row_consumer(tref, None, predicate, order_by);
            }
            RelSourceKind::Entity(e_idx) => {
                let tref = TableRef::Entity(*e_idx);
                let sb = self.tir.entities[*e_idx].scope.and_then(|sc_idx| {
                    let sc_expr = rq.source.scope.as_ref()?;
                    let sv = eval_sql_val(self.tir, env, sc_expr)?;
                    Some(sql_val_to_scope_binding(sv, sc_idx))
                });
                let (predicate, order_by) = self.extract_rq_predicate_and_order(rq, tref, env);
                self.record_row_consumer(tref, sb, predicate, order_by);
            }
            RelSourceKind::Derive { idx, args } => {
                self.visit_derive_call(*idx, args, env, rq.source.span);
                // Also record order_by if this downstream derive orders the upstream table
                // (an upstream that loads as a `Query` slice reads no table here).
                let upstream_query = find_derive_rq(self.tir, *idx)
                    .is_some_and(|up| query_feature(self.tir, up).is_some());
                if !upstream_query
                    && let Some((tref, sb, predicate, _)) =
                        self.flatten_single_table_rq(rq, env, false)
                {
                    let order_by = extract_rq_order_by(self.tir, rq, tref);
                    if order_by.is_some() {
                        self.record_row_consumer(tref, sb, predicate, order_by);
                    }
                }
            }
        }
    }

    fn extract_rq_predicate_and_order(
        &self,
        rq: &RelationalQuery,
        tref: TableRef,
        env: &SubstEnv,
    ) -> (SqlPredicate, Option<Vec<OrderByKey>>) {
        let mut predicates = Vec::new();
        for &wf in &rq.source.with_filters {
            match wf {
                TableRef::Tag(t_idx) if self.tir.tags[t_idx].tier == TagTier::Synced => {
                    predicates.push(SqlPredicate::HasTag(t_idx));
                }
                TableRef::Component(c_idx)
                    if self.tir.components[c_idx].tier == StorageTier::Synced =>
                {
                    predicates.push(SqlPredicate::HasComp(c_idx));
                }
                _ => {}
            }
        }
        for &wof in &rq.source.without_filters {
            match wof {
                TableRef::Tag(t_idx)
                    if self.tir.tags[t_idx].tier == TagTier::Synced
                        && !self.tir.tags[t_idx].has_policy =>
                {
                    predicates.push(SqlPredicate::WithoutTag(t_idx));
                }
                TableRef::Component(c_idx)
                    if self.tir.components[c_idx].tier == StorageTier::Synced
                        && !self.tir.components[c_idx].has_policy =>
                {
                    predicates.push(SqlPredicate::WithoutComp(c_idx));
                }
                _ => {}
            }
        }
        for st in &rq.stages {
            match st {
                RelStage::Join { .. } => break,
                RelStage::Where { params, cond, .. } => {
                    let row_param = params.first().map(String::as_str).unwrap_or("__r");
                    let (p, _) = extract_sql_predicate(self.tir, row_param, tref, env, cond);
                    let (p_safe, _) = strip_policy_without_predicates(self.tir, p);
                    predicates.push(p_safe);
                }
                _ => {}
            }
        }
        let order_by = extract_rq_order_by(self.tir, rq, tref);
        (simplify_predicate(SqlPredicate::And(predicates)), order_by)
    }

    fn visit_block(&mut self, block: &ast::Block, env: &mut SubstEnv) {
        for stmt in &block.stmts {
            self.visit_stmt(stmt, env);
        }
    }

    fn visit_stmt(&mut self, stmt: &ast::Stmt, env: &mut SubstEnv) {
        match &stmt.kind {
            ast::StmtKind::Assign {
                target, value, op, ..
            } => {
                self.visit_expr(value, env);
                if let ast::AssignTarget::Local(ident) = target {
                    // An immutable `=` binding carries route bind expressions
                    // and viewer values; a mutable one only plain values.
                    let sv = if *op == ast::AssignOp::Assign {
                        eval_route_val(self.tir, env, value)
                    } else {
                        eval_sql_val(self.tir, env, value)
                    };
                    if let Some(sv) = sv {
                        env.insert(ident.name.clone(), SubstVal::Sql(sv));
                    } else {
                        env.insert(ident.name.clone(), SubstVal::Dynamic);
                    }
                }
            }
            ast::StmtKind::Element {
                name, args, body, ..
            } => {
                for a in args {
                    self.visit_expr(&a.value, env);
                }
                // Check if this element is actually a child view call!
                if let Some(&child_v_idx) = self.tir.view_by_name.get(&name.name) {
                    let child_params = &self.tir.views[child_v_idx].params;
                    let (child_env, _, _) = self.call_env(child_params, args, env);
                    self.visit_view(child_v_idx, &child_env);
                }
                if let Some(b) = body {
                    let mut child = env.clone();
                    self.visit_block(b, &mut child);
                }
            }
            ast::StmtKind::Each {
                collection,
                key,
                binding,
                body,
                ..
            } => {
                self.visit_expr(collection, env);
                let mut child = env.clone();
                child.insert(binding.name.clone(), SubstVal::Dynamic);
                if let Some(k) = key {
                    let mut kenv = child.clone();
                    kenv.insert(k.param.name.clone(), SubstVal::Dynamic);
                    self.visit_expr(&k.expr, &kenv);
                }
                self.visit_block(body, &mut child);
            }
            ast::StmtKind::While { cond, body } => {
                self.visit_expr(cond, env);
                let mut child = env.clone();
                self.visit_block(body, &mut child);
            }
            ast::StmtKind::Expr(e) => self.visit_expr(e, env),
            ast::StmtKind::OnKey { body, .. } => self.visit_expr(body, env),
            ast::StmtKind::Return { value: Some(e), .. } => self.visit_expr(e, env),
            ast::StmtKind::Navigate { target } => self.visit_expr(target, env),
            _ => {}
        }
    }

    fn visit_expr(&mut self, expr: &ast::Expr, env: &SubstEnv) {
        if let Some(rq) = self.tir.relational_queries.get(&expr.span) {
            self.visit_relational_query(rq, env);
            return;
        }
        match &expr.kind {
            ast::ExprKind::TypeRef(_) => {
                if let Some(&d_idx) = self.tir.zero_arg_derive_calls.get(&expr.span) {
                    self.visit_derive_call(d_idx, &[], env, expr.span);
                } else if let Some(&v_idx) = self.tir.zero_arg_view_calls.get(&expr.span) {
                    self.visit_view(v_idx, &SubstEnv::new());
                }
            }
            ast::ExprKind::Call { callee, args, .. } => {
                for a in args {
                    self.visit_expr(&a.value, env);
                }
                if let ast::ExprKind::TypeRef(name) = &callee.kind {
                    if let Some(&d_idx) = self.tir.derive_by_name.get(name) {
                        self.visit_derive_call(d_idx, args, env, expr.span);
                    } else if let Some(&v_idx) = self.tir.view_by_name.get(name) {
                        let child_params = &self.tir.views[v_idx].params;
                        let (child_env, _, _) = self.call_env(child_params, args, env);
                        self.visit_view(v_idx, &child_env);
                    } else if let Some(&q_idx) = self.tir.query_by_name.get(name) {
                        let mut q_env = SubstEnv::new();
                        for (i, (pname, _)) in self.tir.queries[q_idx].params.iter().enumerate() {
                            if let Some(sv) = args
                                .iter()
                                .find(|a| a.name.as_ref().is_some_and(|n| &n.name == pname))
                                .or_else(|| args.get(i).filter(|a| a.name.is_none()))
                                .and_then(|a| eval_sql_val(self.tir, env, &a.value))
                            {
                                q_env.insert(pname.clone(), SubstVal::Sql(sv));
                            } else {
                                q_env.insert(pname.clone(), SubstVal::Dynamic);
                            }
                        }
                        self.visit_query(q_idx, &q_env);
                    }
                } else {
                    self.visit_expr(callee, env);
                }
            }
            ast::ExprKind::Field { target, .. } => self.visit_expr(target, env),
            ast::ExprKind::MethodCall { target, args, .. } => {
                self.visit_expr(target, env);
                for a in args {
                    self.visit_expr(&a.value, env);
                }
            }
            ast::ExprKind::MethodBlock {
                target,
                args,
                params,
                body,
                ..
            } => {
                self.visit_expr(target, env);
                for a in args {
                    self.visit_expr(&a.value, env);
                }
                let mut child = env.clone();
                for p in params {
                    child.insert(p.name.clone(), SubstVal::Dynamic);
                }
                self.visit_expr(body, &child);
            }
            ast::ExprKind::Binary { left, right, .. } => {
                self.visit_expr(left, env);
                self.visit_expr(right, env);
            }
            ast::ExprKind::Unary { expr: inner, .. } => self.visit_expr(inner, env),
            ast::ExprKind::Index { target, index } => {
                self.visit_expr(target, env);
                self.visit_expr(index, env);
            }
            ast::ExprKind::List(xs) => {
                for x in xs {
                    self.visit_expr(x, env);
                }
            }
            ast::ExprKind::NamedTuple(fs) => {
                for (_, x) in fs {
                    self.visit_expr(x, env);
                }
            }
            ast::ExprKind::Str(parts) => {
                for p in parts {
                    if let ast::StrPart::Expr(e, _) = p {
                        self.visit_expr(e, env);
                    }
                }
            }
            ast::ExprKind::Ternary {
                cond,
                then_expr,
                else_expr,
            } => {
                self.visit_expr(cond, env);
                self.visit_expr(then_expr, env);
                self.visit_expr(else_expr, env);
            }
            ast::ExprKind::If {
                cond,
                then_block,
                else_block,
            } => {
                self.visit_expr(cond, env);
                // A static condition guards the `Query` and `Count` slices
                // of each arm.
                let c = static_guard(self.tir, env, cond).map(BranchCond::Guard);
                let mut tenv = env.clone();
                self.visit_block_under(c.clone(), then_block, &mut tenv);
                if let Some(eb) = else_block {
                    let mut eenv = env.clone();
                    self.visit_block_under(c.map(|c| c.negate()), eb, &mut eenv);
                }
            }
            ast::ExprKind::IfLet {
                pattern,
                value,
                body,
            } => {
                self.visit_expr(value, env);
                let mut child = env.clone();
                shadow_pattern(pattern, &mut child);
                let subject = self.match_subject(value, env);
                let arm = subject
                    .as_ref()
                    .and_then(|s| arm_cond(self.tir, s, std::slice::from_ref(pattern)));
                let cond = arm.map(|(c, bind)| {
                    if let Some((name, v)) = bind {
                        child.insert(name, v);
                    }
                    c
                });
                self.visit_block_under(cond, body, &mut child);
            }
            ast::ExprKind::Case {
                subject,
                arms,
                else_block,
            } => {
                self.visit_expr(subject, env);
                // Each arm's condition over a static subject, or none for
                // every arm when one pattern is not static.
                let subj = self.match_subject(subject, env);
                type ArmCond = (Option<BranchCond>, Option<(String, SubstVal)>);
                let conds: Option<Vec<ArmCond>> = subj.as_ref().and_then(|s| {
                    let mut out: Vec<ArmCond> = Vec::new();
                    let mut earlier: Vec<BranchCond> = Vec::new();
                    for arm in arms {
                        if arm
                            .patterns
                            .iter()
                            .any(|p| matches!(p.kind, ast::PatternKind::Wildcard))
                        {
                            out.push((BranchCond::all(&earlier), None));
                            continue;
                        }
                        let (c, bind) = arm_cond(self.tir, s, &arm.patterns)?;
                        earlier.push(c.negate());
                        out.push((Some(c), bind));
                    }
                    if else_block.is_some() {
                        out.push((BranchCond::all(&earlier), None));
                    }
                    Some(out)
                });
                for (i, arm) in arms.iter().enumerate() {
                    let mut aenv = env.clone();
                    for pat in &arm.patterns {
                        shadow_pattern(pat, &mut aenv);
                    }
                    let cond = conds.as_ref().and_then(|cs| {
                        let (c, bind) = cs[i].clone();
                        if let Some((name, v)) = bind {
                            aenv.insert(name, v);
                        }
                        c
                    });
                    self.visit_block_under(cond, &arm.body, &mut aenv);
                }
                if let Some(eb) = else_block {
                    let mut eenv = env.clone();
                    let cond = conds.as_ref().and_then(|cs| cs[arms.len()].0.clone());
                    self.visit_block_under(cond, eb, &mut eenv);
                }
            }
            ast::ExprKind::Each {
                collection,
                key,
                binding,
                body,
                ..
            } => {
                self.visit_expr(collection, env);
                let mut child = env.clone();
                child.insert(binding.name.clone(), SubstVal::Dynamic);
                if let Some(k) = key {
                    let mut kenv = child.clone();
                    kenv.insert(k.param.name.clone(), SubstVal::Dynamic);
                    self.visit_expr(&k.expr, &kenv);
                }
                self.visit_block(body, &mut child);
            }
            ast::ExprKind::EnumVariant { args, .. } => {
                for a in args {
                    self.visit_expr(&a.value, env);
                }
            }
            ast::ExprKind::Run { args, .. }
            | ast::ExprKind::CallAction { args, .. }
            | ast::ExprKind::Spawn { args, .. }
            | ast::ExprKind::Ensure { args, .. } => {
                for a in args {
                    self.visit_expr(&a.value, env);
                }
            }
            ast::ExprKind::HandlerBlock { param, body } => {
                let mut child = env.clone();
                if let Some(p) = param {
                    child.insert(p.name.clone(), SubstVal::Dynamic);
                }
                self.visit_block(body, &mut child);
            }
            _ => {}
        }
    }
}

/// The subject of a `match` or `if Some(x) =` whose arms are static branch
/// conditions: `Viewer.current()`, or a route parameter of unit `enum`,
/// `Bool`, or `Option` type.
enum MatchSubject {
    Viewer,
    Param { name: String, ty: Ty },
}

impl RouteCollector<'_> {
    fn match_subject(&self, value: &ast::Expr, env: &SubstEnv) -> Option<MatchSubject> {
        if is_viewer_current(value) {
            return Some(MatchSubject::Viewer);
        }
        match eval_route_val(self.tir, env, value)? {
            SqlVal::RouteParam {
                param_name,
                col: None,
                ty,
            } => {
                let ok = match &ty {
                    Ty::Option(_) | Ty::Bool => true,
                    Ty::Enum(e) => self.tir.enums[*e].is_unit,
                    _ => false,
                };
                ok.then_some(MatchSubject::Param {
                    name: param_name,
                    ty,
                })
            }
            _ => None,
        }
    }
}

/// The branch condition of a `match` arm (or `if Some(x) =`) on a static
/// subject, and the binding its `Some(x)` pattern gives `x`; `None` when a
/// pattern is not static.
fn arm_cond(
    tir: &TirProgram,
    subject: &MatchSubject,
    patterns: &[ast::Pattern],
) -> Option<(BranchCond, Option<(String, SubstVal)>)> {
    use crate::tir::{GuardCmp, GuardExpr as G};
    let binding = |b: &ast::PatternBinding, v: SubstVal| match b {
        ast::PatternBinding::Ident(id) => Some((id.name.clone(), v)),
        ast::PatternBinding::Wildcard(_) => None,
    };
    match subject {
        MatchSubject::Viewer => match patterns {
            [
                ast::Pattern {
                    kind:
                        ast::PatternKind::PreludePayload {
                            variant,
                            binding: b,
                        },
                    ..
                },
            ] if variant == "Some" => {
                Some((BranchCond::ViewerPresent, binding(b, SubstVal::Viewer)))
            }
            [
                ast::Pattern {
                    kind: ast::PatternKind::PreludeUnit { name, .. },
                    ..
                },
            ] if name == "None" => Some((BranchCond::ViewerAbsent, None)),
            _ => None,
        },
        MatchSubject::Param { name, ty } => {
            let param = || Box::new(G::Param(name.clone()));
            let text = |t: &Ty| matches!(t, Ty::String | Ty::Id(_));
            let mut guards = Vec::new();
            let mut bind = None;
            for p in patterns {
                let g = match (&p.kind, ty) {
                    (
                        ast::PatternKind::PreludePayload {
                            variant,
                            binding: b,
                        },
                        Ty::Option(inner),
                    ) if variant == "Some" => {
                        if patterns.len() == 1 {
                            bind = binding(
                                b,
                                SubstVal::Sql(SqlVal::RouteParam {
                                    param_name: name.clone(),
                                    col: None,
                                    ty: (**inner).clone(),
                                }),
                            );
                        }
                        G::Cmp(GuardCmp::Ne, text(inner), param(), Box::new(G::None))
                    }
                    (ast::PatternKind::PreludeUnit { name: n, .. }, Ty::Option(inner))
                        if n == "None" =>
                    {
                        G::Cmp(GuardCmp::Eq, text(inner), param(), Box::new(G::None))
                    }
                    (ast::PatternKind::Bool(b), Ty::Bool) => {
                        G::Cmp(GuardCmp::Eq, false, param(), Box::new(G::Bool(*b)))
                    }
                    (
                        ast::PatternKind::EnumVariant {
                            enum_name,
                            variant,
                            fields,
                            positional: None,
                            ..
                        },
                        Ty::Enum(e),
                    ) if fields.is_empty() && tir.enums[*e].name == enum_name.name => {
                        let vi = tir.enums[*e]
                            .variants
                            .iter()
                            .position(|v| v.name == variant.name)?;
                        G::Cmp(GuardCmp::Eq, false, param(), Box::new(G::Variant(*e, vi)))
                    }
                    _ => return None,
                };
                guards.push(g);
            }
            let mut it = guards.into_iter();
            let first = it.next()?;
            let g = it.fold(first, |a, b| G::Or(Box::new(a), Box::new(b)));
            Some((BranchCond::Guard(g), bind))
        }
    }
}

/// The feature that makes a route call of `rq` a `Query` or `Count`
/// candidate: the first of `.offset`/`.limit` in its chain, `.distinct()`,
/// or a nested `.any?()` in a `.where` of its chain or an upstream query it
/// flattens.
fn query_feature(tir: &TirProgram, rq: &RelationalQuery) -> Option<&'static str> {
    for st in &rq.stages {
        match st {
            RelStage::Offset { .. } => return Some(".offset"),
            RelStage::Limit { .. } => return Some(".limit"),
            _ => {}
        }
    }
    if rq
        .stages
        .iter()
        .any(|s| matches!(s, RelStage::Distinct { .. }))
    {
        return Some(".distinct()");
    }
    let mut cur = rq;
    let mut seen = BTreeSet::new();
    loop {
        if where_has_nested_any(tir, cur) {
            return Some(".any?()");
        }
        match &cur.source.kind {
            RelSourceKind::Derive { idx, .. } if seen.insert(*idx) => {
                cur = find_derive_rq(tir, *idx)?;
            }
            _ => return None,
        }
    }
}

/// Whether a `.where` of `rq` holds a nested `.any?()` chain.
fn where_has_nested_any(tir: &TirProgram, rq: &RelationalQuery) -> bool {
    rq.stages.iter().any(|st| {
        let RelStage::Where { cond, .. } = st else {
            return false;
        };
        let b = cond.span;
        tir.relational_queries.iter().any(|(span, inner)| {
            inner.is_any && b.file == span.file && b.start <= span.start && span.end <= b.end
        })
    })
}

/// The column a `.select` field or order key `p.col` names on `tref`.
fn direct_column(tir: &TirProgram, tref: TableRef, p: &str, e: &ast::Expr) -> Option<String> {
    let ast::ExprKind::Field { target, field } = &e.kind else {
        return None;
    };
    if !matches!(&target.kind, ast::ExprKind::Var(v) if v == p) {
        return None;
    }
    if field.name == "id" {
        return Some("id".into());
    }
    tir.table_columns(tref)
        .iter()
        .find(|c| c.name == field.name && c.modifier != ColumnModifier::Server)
        .map(|c| c.name.clone())
}

/// The `ORDER BY` keys of a query chain (its levels, outermost first) over
/// `tref`: the outermost `.order`, keys over a `.select` tuple mapped to
/// their columns; `None` when a key is not a column.
fn query_order(
    tir: &TirProgram,
    levels: &[&RelationalQuery],
    tref: TableRef,
) -> Option<Vec<OrderByKey>> {
    let cols = tir.table_columns(tref);
    for lv in levels {
        let mut select: Option<(&str, &[(String, ast::Expr)])> = None;
        let mut keys_out = None;
        for st in &lv.stages {
            match st {
                RelStage::Select { params, fields, .. } => {
                    select = Some((params.first().map(String::as_str).unwrap_or("__r"), fields));
                }
                RelStage::Order { keys, .. } => {
                    let mut out = Vec::new();
                    for k in keys {
                        let p = k.params.first().map(String::as_str).unwrap_or("__r");
                        let col = match select {
                            // A key over the projected tuple names a field.
                            Some((sp, fields)) => {
                                let ast::ExprKind::Field { target, field } = &k.expr.kind else {
                                    return None;
                                };
                                if !matches!(&target.kind, ast::ExprKind::Var(v) if v == p) {
                                    return None;
                                }
                                let (_, fe) = fields.iter().find(|(n, _)| *n == field.name)?;
                                direct_column(tir, tref, sp, fe)?
                            }
                            None => direct_column(tir, tref, p, &k.expr)?,
                        };
                        let nullable = cols
                            .iter()
                            .find(|c| c.name == col)
                            .is_some_and(|c| matches!(c.ty, Ty::Option(_)));
                        let dir = if k.desc { SortDir::Desc } else { SortDir::Asc };
                        let nulls = k.nulls.or(nullable.then_some(NullsOrder::Last));
                        out.push((col, dir, nulls));
                    }
                    keys_out = Some(out);
                }
                _ => {}
            }
        }
        if let Some(keys) = keys_out {
            return Some(keys);
        }
    }
    Some(Vec::new())
}

fn shadow_pattern(pat: &ast::Pattern, env: &mut SubstEnv) {
    match &pat.kind {
        ast::PatternKind::PreludePayload {
            binding: ast::PatternBinding::Ident(id),
            ..
        } => {
            env.insert(id.name.clone(), SubstVal::Dynamic);
        }
        ast::PatternKind::EnumVariant {
            fields, positional, ..
        } => {
            for (_, bind) in fields {
                if let ast::PatternBinding::Ident(id) = bind {
                    env.insert(id.name.clone(), SubstVal::Dynamic);
                }
            }
            if let Some(ast::PatternBinding::Ident(id)) = positional {
                env.insert(id.name.clone(), SubstVal::Dynamic);
            }
        }
        _ => {}
    }
}

fn sql_val_to_scope_binding(sv: SqlVal, scope_idx: usize) -> SliceScopeBinding {
    if let SqlVal::RouteParam {
        ref param_name,
        col: None,
        ..
    } = sv
    {
        SliceScopeBinding::RouteParam {
            param_name: param_name.clone(),
        }
    } else {
        SliceScopeBinding::Val { val: sv, scope_idx }
    }
}

/// Strips `WithoutTag`/`WithoutComp` when the tag/component has a `policy` (so denied reads
/// don't drop rows from SQL), and marks `exact = false` if any tag/comp with a policy appears.
fn strip_policy_without_predicates(
    tir: &TirProgram,
    predicate: SqlPredicate,
) -> (SqlPredicate, bool) {
    match predicate {
        SqlPredicate::HasTag(t_idx) => (SqlPredicate::HasTag(t_idx), !tir.tags[t_idx].has_policy),
        SqlPredicate::HasComp(c_idx) => (
            SqlPredicate::HasComp(c_idx),
            !tir.components[c_idx].has_policy,
        ),
        SqlPredicate::WithoutTag(t_idx) => {
            if tir.tags[t_idx].has_policy {
                (SqlPredicate::True, false)
            } else {
                (SqlPredicate::WithoutTag(t_idx), true)
            }
        }
        SqlPredicate::WithoutComp(c_idx) => {
            if tir.components[c_idx].has_policy {
                (SqlPredicate::True, false)
            } else {
                (SqlPredicate::WithoutComp(c_idx), true)
            }
        }
        SqlPredicate::And(ps) => {
            let mut out = Vec::with_capacity(ps.len());
            let mut exact = true;
            for p in ps {
                let (sp, ex) = strip_policy_without_predicates(tir, p);
                out.push(sp);
                exact &= ex;
            }
            (simplify_predicate(SqlPredicate::And(out)), exact)
        }
        SqlPredicate::Or(ps) => {
            let mut out = Vec::with_capacity(ps.len());
            let mut exact = true;
            for p in ps {
                let (sp, ex) = strip_policy_without_predicates(tir, p);
                out.push(sp);
                exact &= ex;
            }
            (simplify_predicate(SqlPredicate::Or(out)), exact)
        }
        other => (other, true),
    }
}

/// Column sort keys of a relational chain over `tref`: its own `.order`, or, when the chain has
/// none and is rooted in another relational derive, that derive's order. `None` means `id`.
fn extract_rq_order_by(
    tir: &TirProgram,
    rq: &RelationalQuery,
    tref: TableRef,
) -> Option<Vec<OrderByKey>> {
    if !rq
        .stages
        .iter()
        .any(|s| matches!(s, RelStage::Order { .. }))
        && let RelSourceKind::Derive { idx, .. } = &rq.source.kind
    {
        let up_rq = find_derive_rq(tir, *idx)?;
        return extract_rq_order_by(tir, up_rq, tref);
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
                    let dir = if k.desc { SortDir::Desc } else { SortDir::Asc };
                    let nulls = k.nulls.or(if nullable {
                        Some(NullsOrder::Last)
                    } else {
                        None
                    });
                    spec.push((field.name.clone(), dir, nulls));
                }
            }
            if !spec.is_empty() {
                return Some(spec);
            }
        }
    }
    None
}

pub fn policy_has_row_read_condition(
    tir: &TirProgram,
    tref: TableRef,
    scope_binding: &Option<SliceScopeBinding>,
) -> bool {
    let ptarget = match tref {
        TableRef::Scope(i) => PolicyTarget::Scope(i),
        TableRef::Entity(e_idx) => {
            let ent = &tir.entities[e_idx];
            if ent.scope.is_some() && !ent.has_policy {
                // Scoped entity inheriting scope policy: hoisted when scope_binding is present!
                return scope_binding.is_none();
            }
            if ent.scope.is_some() && scope_binding.is_none() {
                return true;
            }
            PolicyTarget::Entity(e_idx)
        }
        TableRef::Component(i) => PolicyTarget::Component(i),
        TableRef::Tag(i) => PolicyTarget::Tag(i),
    };
    let Some(pol) = tir.policy_for(ptarget) else {
        return false;
    };
    pol.rules
        .iter()
        .any(|r| r.actions.contains(&PolicyAction::Read) && r.condition.is_some())
}

fn plan_route(
    tir: &TirProgram,
    route_idx: usize,
    route: &RouteInfo,
) -> (RoutePlan, Vec<crate::diag::Diagnostic>) {
    // 1. Collect all transitively reachable views, derives, queries, and defs from this route.
    let mut reach_views = BTreeSet::new();
    let mut v_stack = vec![route.view_idx];
    while let Some(v_idx) = v_stack.pop() {
        if reach_views.insert(v_idx) {
            for &child in &tir.views[v_idx].called_views {
                v_stack.push(child);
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

    let mut reach_queries = BTreeSet::new();
    for &v in &reach_views {
        reach_queries.extend(tir.views[v].called_queries.iter().copied());
    }
    for &d in &reach_derives {
        reach_queries.extend(tir.derives[d].called_queries.iter().copied());
    }
    let mut q_stack: Vec<usize> = reach_queries.iter().copied().collect();
    while let Some(q_idx) = q_stack.pop() {
        for &sub_q in &tir.queries[q_idx].called_queries {
            if reach_queries.insert(sub_q) {
                q_stack.push(sub_q);
            }
        }
    }

    let mut reach_defs = BTreeSet::new();
    let mut def_stack: Vec<usize> = Vec::new();
    for &v in &reach_views {
        def_stack.extend(tir.views[v].called_defs.iter().copied());
    }
    for &d in &reach_derives {
        def_stack.extend(tir.derives[d].called_defs.iter().copied());
    }
    for &q in &reach_queries {
        def_stack.extend(tir.queries[q].called_defs.iter().copied());
    }
    while let Some(def_idx) = def_stack.pop() {
        if reach_defs.insert(def_idx) {
            for &sub in &tir.defs[def_idx].called_defs {
                def_stack.push(sub);
            }
        }
    }

    // 2. Union type-directed, table-qualified `read_columns` across all reachable declarations.
    let mut read_cols_by_table: BTreeMap<TableRef, BTreeSet<String>> = BTreeMap::new();
    let union_cols = |target: &mut BTreeMap<TableRef, BTreeSet<String>>,
                      src: &BTreeMap<TableRef, BTreeSet<String>>| {
        for (&tref, cols) in src {
            target.entry(tref).or_default().extend(cols.iter().cloned());
        }
    };
    for &v in &reach_views {
        union_cols(&mut read_cols_by_table, &tir.views[v].read_columns);
    }
    for &d in &reach_derives {
        union_cols(&mut read_cols_by_table, &tir.derives[d].read_columns);
    }
    for &q in &reach_queries {
        union_cols(&mut read_cols_by_table, &tir.queries[q].read_columns);
    }
    for &def_idx in &reach_defs {
        union_cols(&mut read_cols_by_table, &tir.defs[def_idx].read_columns);
    }

    // 3. Walk call sites from route.view_idx with RouteParam substitution.
    let mut init_env = SubstEnv::new();
    let mut scope_param_for: BTreeMap<usize, String> = BTreeMap::new();
    let mut entity_param_for: BTreeMap<usize, String> = BTreeMap::new();
    let mut collector = RouteCollector::new(tir);

    for (pname, pty) in &route.params {
        init_env.insert(
            pname.clone(),
            SubstVal::Sql(SqlVal::RouteParam {
                param_name: pname.clone(),
                col: None,
                ty: pty.clone(),
            }),
        );
        match pty {
            Ty::Scope(i) => {
                scope_param_for.insert(*i, pname.clone());
                collector.row_reach_tables.insert(TableRef::Scope(*i));
            }
            Ty::Entity(i) => {
                entity_param_for.insert(*i, pname.clone());
                collector.row_reach_tables.insert(TableRef::Entity(*i));
            }
            _ => {}
        }
    }
    for &def_idx in &reach_defs {
        collector
            .row_reach_tables
            .extend(tir.defs[def_idx].read_tables.iter().copied());
    }
    collector.visit_view(route.view_idx, &init_env);

    // Also ensure any table directly read by a reachable derive or query is
    // row-reachable, except through a derive the collector reached only as
    // a `Query` or `Count` candidate (and the upstreams it flattens).
    let candidate_only = |d: usize| {
        collector.candidate_derives.contains(&d) && !collector.other_derives.contains(&d)
    };
    let mut fallback_seen = BTreeSet::new();
    let mut fallback: Vec<usize> = reach_views
        .iter()
        .flat_map(|&v| tir.views[v].called_derives.iter().copied())
        .collect();
    let mut fallback_tables = BTreeSet::new();
    while let Some(d) = fallback.pop() {
        if !fallback_seen.insert(d) || candidate_only(d) {
            continue;
        }
        fallback_tables.extend(tir.derives[d].direct_read_tables.iter().copied());
        fallback.extend(tir.derives[d].deps.iter().copied());
    }
    collector.row_reach_tables.extend(fallback_tables);
    for &q in &reach_queries {
        collector
            .row_reach_tables
            .extend(tir.queries[q].reads_tables.iter().copied());
    }

    // 4. Hoisted route guards & read-revocation vs. write-policy dependencies.
    let mut hoisted_guards = Vec::new();
    let mut read_rev_deps: BTreeSet<String> = BTreeSet::new();
    let mut write_pol_deps: BTreeSet<String> = BTreeSet::new();

    for (pname, pty) in &route.params {
        match pty {
            Ty::Scope(s_idx) => {
                let sname = tir.scopes[*s_idx].name.clone();
                read_rev_deps.insert(sname.clone());
                write_pol_deps.insert(sname.clone());
                let (read_predicates, r_deps, w_deps) =
                    extract_policy_deps(tir, TableRef::Scope(*s_idx));
                read_rev_deps.extend(r_deps);
                write_pol_deps.extend(w_deps);
                hoisted_guards.push(HoistedGuard {
                    target_name: sname,
                    param_name: pname.clone(),
                    predicates: read_predicates,
                });
            }
            Ty::Entity(e_idx) => {
                let ename = tir.entities[*e_idx].name.clone();
                read_rev_deps.insert(ename.clone());
                write_pol_deps.insert(ename.clone());
                let (read_predicates, r_deps, w_deps) =
                    extract_policy_deps(tir, TableRef::Entity(*e_idx));
                read_rev_deps.extend(r_deps);
                write_pol_deps.extend(w_deps);
                hoisted_guards.push(HoistedGuard {
                    target_name: ename,
                    param_name: pname.clone(),
                    predicates: read_predicates,
                });
            }
            _ => {}
        }
    }

    // 5. Determine which synced tags/components are read vs pruned on row-reachable tables.
    let mut read_tags_for: BTreeMap<TableRef, Vec<usize>> = BTreeMap::new();
    let mut read_comps_for: BTreeMap<TableRef, Vec<usize>> = BTreeMap::new();
    let mut pruned_components = Vec::new();

    for &tref in &collector.row_reach_tables {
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
        tags.dedup();
    }
    for comps in read_comps_for.values_mut() {
        comps.sort_by(|a, b| tir.components[*a].name.cmp(&tir.components[*b].name));
        comps.dedup();
    }

    for (c_idx, comp) in tir.components.iter().enumerate() {
        if comp.tier == StorageTier::Synced
            && collector.row_reach_tables.contains(&comp.target)
            && !collector
                .row_reach_tables
                .contains(&TableRef::Component(c_idx))
        {
            pruned_components.push(comp.name.clone());
        }
    }
    pruned_components.sort();

    // 6. Build row slices for every row-reachable scope & synced entity.
    let mut slices = Vec::new();
    let mut index_warnings = Vec::new();
    let mut row_slice_coverage: BTreeMap<
        TableRef,
        (Option<SliceScopeBinding>, Option<String>, SqlPredicate),
    > = BTreeMap::new();

    let mut ordered_tables: Vec<TableRef> = collector
        .row_reach_tables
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
        let consumers = collector
            .row_consumers
            .get(&tref)
            .map(Vec::as_slice)
            .unwrap_or(&[]);
        let slice = build_table_slice(
            tir,
            tref,
            &scope_param_for,
            &entity_param_for,
            consumers,
            &read_cols_by_table,
            &read_tags_for,
            &read_comps_for,
            &mut index_warnings,
        );
        row_slice_coverage.insert(
            tref,
            (
                slice.scope_binding.clone(),
                slice.pk_param.clone(),
                slice.where_predicate.clone(),
            ),
        );
        slices.push(slice);
    }

    // 7. Build scalar `.count` slices for candidates not already covered by a row slice.
    let mut count_candidates = collector.count_candidates;
    // Deduplicate identical (derive_idx, arg_vals) pairs and sort canonically.
    count_candidates.sort_by(|a, b| {
        let ak: Vec<String> = a.arg_vals.iter().map(SqlVal::canon_key).collect();
        let bk: Vec<String> = b.arg_vals.iter().map(SqlVal::canon_key).collect();
        (tir.table_name(a.table), a.derive_name.as_str(), ak).cmp(&(
            tir.table_name(b.table),
            b.derive_name.as_str(),
            bk,
        ))
    });
    // A call reached under several branches runs when any of them holds.
    let mut merged: Vec<(CountCandidate, Vec<Option<BranchCond>>)> = Vec::new();
    for c in count_candidates {
        match merged.last_mut() {
            Some((m, bs)) if m.derive_idx == c.derive_idx && m.arg_vals == c.arg_vals => {
                bs.push(c.branch);
            }
            _ => {
                let b = c.branch.clone();
                merged.push((c, vec![b]));
            }
        }
    }
    let count_candidates: Vec<CountCandidate> = merged
        .into_iter()
        .map(|(mut c, bs)| {
            c.branch = BranchCond::any(&bs);
            c
        })
        .collect();

    for cand in count_candidates {
        let members_in_row_slice =
            tir.derives[cand.derive_idx]
                .direct_read_tables
                .iter()
                .all(|t| {
                    !matches!(t, TableRef::Tag(_) | TableRef::Component(_))
                        || collector.row_reach_tables.contains(t)
                });
        // A count with a correlated `EXISTS` always loads as its own slice:
        // its inner tables reach no row slice through it.
        let covered_by_row_slice = if members_in_row_slice
            && !cand.predicate.has_exists()
            && let Some((row_sb, row_pk, row_predicate)) = row_slice_coverage.get(&cand.table)
        {
            row_pk.is_none()
                && row_sb == &cand.scope_binding
                && predicate_covers(row_predicate, &cand.predicate)
        } else {
            false
        };
        if covered_by_row_slice {
            continue;
        }
        let cslice = build_count_slice(tir, &cand, &mut index_warnings);
        slices.push(cslice);
    }

    // 8. One `Query` slice per distinct call, run when any branch it is
    // reached under holds.
    let mut query_candidates = collector.query_candidates;
    query_candidates.sort_by(|a, b| {
        let ak: Vec<String> = a.arg_vals.iter().map(SqlVal::canon_key).collect();
        let bk: Vec<String> = b.arg_vals.iter().map(SqlVal::canon_key).collect();
        (tir.table_name(a.shape.table), a.derive_name.as_str(), ak).cmp(&(
            tir.table_name(b.shape.table),
            b.derive_name.as_str(),
            bk,
        ))
    });
    let mut merged: Vec<(QueryCandidate, Vec<Option<BranchCond>>)> = Vec::new();
    for c in query_candidates {
        match merged.last_mut() {
            Some((m, bs)) if m.derive_idx == c.derive_idx && m.arg_vals == c.arg_vals => {
                bs.push(c.branch);
            }
            _ => {
                let b = c.branch.clone();
                merged.push((c, vec![b]));
            }
        }
    }
    let mut refusals = collector.refusals;
    for (mut cand, bs) in merged {
        cand.branch = BranchCond::any(&bs);
        match build_query_slice(
            tir,
            &cand,
            &read_cols_by_table,
            &read_tags_for,
            &read_comps_for,
            &mut index_warnings,
        ) {
            Ok(s) => slices.push(s),
            Err(reason) => refusals.push(Refusal {
                derive_name: cand.derive_name.clone(),
                call_span: cand.call_span,
                feature: cand.feature,
                reason,
            }),
        }
    }
    let diagnostics: Vec<crate::diag::Diagnostic> = refusals
        .iter()
        .map(|r| {
            crate::diag::Diagnostic::new(
                format!(
                    "`{}(...)` cannot load as a route slice: {}",
                    r.derive_name, r.reason
                ),
                r.call_span,
            )
            .label(format!(
                "load `{}` without `{}` and page or filter the list in the view with `.slice(a, b)` or `.filter {{ ... }}`",
                r.derive_name, r.feature
            ))
            .note(
                format!("reached from route `{}`", route.template),
                route.span,
            )
        })
        .collect();

    for (i, slice) in slices.iter().enumerate() {
        for (table, eq, join) in &slice.policy_index_gaps {
            let decl = crate::policy_sql::table_decl_name(tir, table);
            let form = if *join { "policy join" } else { "policy check" };
            let fix = if eq.is_empty() {
                "add an index on the columns it compares".to_string()
            } else {
                format!("add `index [{}]`", eq.join(", "))
            };
            index_warnings.push(format!(
                "route {} slice {} {}: {form} on `{decl}` scans; {fix} to `{decl}`",
                route.path,
                i + 1,
                slice.name
            ));
        }
    }

    index_warnings.sort();
    index_warnings.dedup();

    for slice in &mut slices {
        read_rev_deps.extend(slice_read_policy_deps(tir, slice));
        slice.maintenance = maintenance_of(tir, slice);
    }

    let plan = RoutePlan {
        route_idx,
        path: route.path.clone(),
        view_name: tir.views[route.view_idx].name.clone(),
        hoisted_guards,
        read_revocation_deps: read_rev_deps.into_iter().collect(),
        write_policy_deps: write_pol_deps.into_iter().collect(),
        slices,
        pruned_components,
        index_warnings,
    };
    (plan, diagnostics)
}

#[allow(clippy::too_many_arguments)]
fn build_table_slice(
    tir: &TirProgram,
    tref: TableRef,
    scope_param_for: &BTreeMap<usize, String>,
    entity_param_for: &BTreeMap<usize, String>,
    consumers: &[RowConsumer],
    read_cols_by_table: &BTreeMap<TableRef, BTreeSet<String>>,
    read_tags_for: &BTreeMap<TableRef, Vec<usize>>,
    read_comps_for: &BTreeMap<TableRef, Vec<usize>>,
    index_warnings: &mut Vec<String>,
) -> RouteSlice {
    let type_name = tir.table_name(tref).to_string();
    let tbl = sql_table_name(&type_name);
    let cols = tir.table_columns(tref);

    let mut is_scoped = false;
    let mut scope_binding: Option<SliceScopeBinding> = None;
    let mut pk_param: Option<String> = None;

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
                } else {
                    // Use consumer scope binding if all consumers share the same scope binding.
                    let unique_sbs: Vec<&SliceScopeBinding> = consumers
                        .iter()
                        .filter_map(|c| c.scope_binding.as_ref())
                        .collect();
                    if let Some(first) = unique_sbs.first()
                        && unique_sbs.iter().all(|sb| sb == first)
                        && unique_sbs.len() == consumers.len()
                    {
                        scope_binding = Some((*first).clone());
                    }
                }
            }
        }
        _ => {}
    }

    // If the route has a PK param for this table AND also scans other rows of the same table
    // via a derive/query/`every` consumer, don't restrict the slice to `WHERE t.id = ?`.
    if pk_param.is_some() && !consumers.is_empty() {
        pk_param = None;
    }

    // Coalesce `SqlPredicate` across all consumers on this route.
    let where_predicate = if pk_param.is_some() || consumers.is_empty() {
        SqlPredicate::True
    } else {
        coalesce_predicates(consumers.iter().map(|c| c.predicate.clone()).collect())
    };

    // Determine primary `order_by` from consumers (first non-empty order spec).
    let mut order_by: Vec<OrderByKey> = consumers
        .iter()
        .find_map(|c| c.order_by.clone())
        .unwrap_or_default();

    // Exact type-directed column projection (no `set.is_empty()` fallback!).
    let explicit_reads = read_cols_by_table.get(&tref);
    let mut projected = vec!["id".to_string()];
    if is_scoped
        && (scope_binding.is_none() || explicit_reads.is_some_and(|set| set.contains("_scope")))
    {
        projected.push("_scope".to_string());
    }
    for col in cols {
        if col.modifier == ColumnModifier::Server {
            continue;
        }
        if explicit_reads.is_some_and(|set| set.contains(&col.name)) {
            projected.push(col.name.clone());
        }
    }

    // The read filter after the hoisted guards, rendered with the slice row `t`.
    let read_filter = slice_read_filter(tir, tref, pk_param.is_some(), scope_binding.is_some());
    let mut policy_fallback = matches!(read_filter, Some(None));
    let mut filter = match read_filter {
        Some(Some(f)) if f != crate::policy_sql::SqlB::True => Some(f),
        _ => None,
    };
    let mut mixed = None;
    let mut mixed_parent = false;
    if policy_fallback
        && let Some((parent, m)) = slice_read_mixed(tir, tref, scope_binding.is_some())
    {
        policy_fallback = false;
        mixed_parent = true;
        filter = parent.filter(|f| *f != crate::policy_sql::SqlB::True);
        mixed = Some(m);
    }
    let join = if mixed_parent {
        None
    } else {
        filter
            .as_ref()
            .and_then(|f| crate::policy_sql::join_form(tir, f))
    };
    let mut policy_index_gaps: Vec<(String, Vec<String>, bool)> = Vec::new();
    if let Some(f) = &filter {
        for (t, eq) in
            crate::policy_sql::unsupported_policy_lookups(tir, f, join.as_ref().map(|j| j.local))
        {
            policy_index_gaps.push((t, eq, join.is_some()));
        }
    }
    use crate::sqlterm::{self, Alias, B, Label, Proj, WherePart};
    let slice_own = is_scoped && scope_binding.is_some();
    let q_read = crate::sqlterm::Question {
        table: tbl.clone(),
        action: PolicyAction::Read,
        own: slice_own,
    };
    // Source 0 is the slice row, or the policy table of a join slice (then
    // the slice row is source 1).
    let t_src = usize::from(join.is_some());
    let outer: Vec<u32> = join.as_ref().map(|j| vec![j.local]).unwrap_or_default();
    let mut sel = match &join {
        Some(j) => {
            let mut s = sqlterm::Select::from(&j.table, Some(Alias::P(1)));
            s.joins.push(sqlterm::Join {
                left: false,
                tbl: tbl.clone(),
                alias: Alias::T,
                col: j.subject_col.clone(),
                on_src: 0,
                on_col: j.join_col.clone(),
            });
            s.subj = 1;
            s.locals = vec![0];
            s
        }
        None => sqlterm::Select::from(&tbl, Some(Alias::T)),
    };
    // The statement parameters other than policy binds, by number.
    let mut params: Vec<SliceBind> = Vec::new();
    let mut member_fallback = Vec::new();
    let mut wire_tuple: Vec<String> = projected.clone();
    for c in &projected {
        sel.projs.push(Proj::Col(t_src, c.clone()));
    }
    let mut joins: Vec<sqlterm::Join> = Vec::new();
    let mut joined_tags = Vec::new();
    let mut joined_components = Vec::new();
    let mut member_srcs: Vec<(bool, usize)> = Vec::new();

    // Ensure any tag/component referenced in `where_predicate` is also LEFT JOINed.
    let mut predicate_tags = BTreeSet::new();
    let mut predicate_comps = BTreeSet::new();
    collect_predicate_joins(&where_predicate, &mut predicate_tags, &mut predicate_comps);

    let mut all_tag_idxs: Vec<usize> = read_tags_for.get(&tref).cloned().unwrap_or_default();
    for t_idx in predicate_tags {
        if !all_tag_idxs.contains(&t_idx) {
            all_tag_idxs.push(t_idx);
        }
    }
    all_tag_idxs.sort_by(|a, b| tir.tags[*a].name.cmp(&tir.tags[*b].name));

    for t_idx in all_tag_idxs {
        let tname = &tir.tags[t_idx].name;
        let t_sql = sql_table_name(tname);
        joins.push(sqlterm::Join {
            left: true,
            tbl: t_sql.clone(),
            alias: Alias::Tag(t_sql.clone()),
            col: "entity_id".into(),
            on_src: t_src,
            on_col: "id".into(),
        });
        member_srcs.push((true, t_idx));
        let src = sel.joins.len() + joins.len();
        let own = if tir.tags[t_idx].has_policy {
            crate::policy_sql::Translator::new(tir)
                .own_question(TableRef::Tag(t_idx), PolicyAction::Read)
        } else {
            Some(crate::policy_sql::SqlB::True)
        };
        let (b, label) = match own {
            Some(crate::policy_sql::SqlB::True) => (B::Tt, Label::Plain),
            Some(q) => (
                B::of(&q, &outer),
                Label::Question(crate::sqlterm::Question {
                    table: t_sql.clone(),
                    action: PolicyAction::Read,
                    own: true,
                }),
            ),
            None => {
                member_fallback.push(tname.clone());
                (B::Tt, Label::Plain)
            }
        };
        sel.projs.push(Proj::Present(
            src,
            "entity_id".into(),
            t_src,
            b,
            format!("has_{tname}"),
            label,
        ));
        wire_tuple.push(format!("has_{tname}"));
        joined_tags.push(tname.clone());
    }

    let mut all_comp_idxs: Vec<usize> = read_comps_for.get(&tref).cloned().unwrap_or_default();
    for c_idx in predicate_comps {
        if !all_comp_idxs.contains(&c_idx) {
            all_comp_idxs.push(c_idx);
        }
    }
    all_comp_idxs.sort_by(|a, b| tir.components[*a].name.cmp(&tir.components[*b].name));

    for c_idx in all_comp_idxs {
        let comp = &tir.components[c_idx];
        let c_sql = sql_table_name(&comp.name);
        joins.push(sqlterm::Join {
            left: true,
            tbl: c_sql.clone(),
            alias: Alias::Comp(c_sql.clone()),
            col: "entity_id".into(),
            on_src: t_src,
            on_col: "id".into(),
        });
        member_srcs.push((false, c_idx));
        let src = sel.joins.len() + joins.len();
        let own = if comp.has_policy {
            crate::policy_sql::Translator::new(tir)
                .own_question(TableRef::Component(c_idx), PolicyAction::Read)
        } else {
            Some(crate::policy_sql::SqlB::True)
        };
        let (b, label) = match own {
            Some(crate::policy_sql::SqlB::True) => (B::Tt, Label::Plain),
            Some(q) => (
                B::of(&q, &outer),
                Label::Question(crate::sqlterm::Question {
                    table: c_sql.clone(),
                    action: PolicyAction::Read,
                    own: true,
                }),
            ),
            None => {
                member_fallback.push(comp.name.clone());
                (B::Tt, Label::Plain)
            }
        };
        sel.projs.push(Proj::Present(
            src,
            "entity_id".into(),
            src,
            b,
            format!("__has_{}", comp.name),
            label,
        ));
        wire_tuple.push(format!("has_{}", comp.name));
        let comp_reads = read_cols_by_table.get(&TableRef::Component(c_idx));
        let mut c_cols = Vec::new();
        for col in &comp.columns {
            if col.modifier == ColumnModifier::Server {
                continue;
            }
            if comp_reads.is_some_and(|set| set.contains(&col.name)) {
                sel.projs.push(Proj::ColAs(
                    src,
                    col.name.clone(),
                    format!("{}_{}", c_sql, col.name),
                ));
                wire_tuple.push(format!("{}.{}", comp.name, col.name));
                c_cols.push(col.name.clone());
            }
        }
        joined_components.push((comp.name.clone(), c_cols));
    }
    sel.wire = (0..sel.projs.len()).collect();

    // A read policy with residuals: the columns they read, then each SQL atom.
    let residual = mixed.map(|q| {
        let need: Vec<String> = match q.residual_cols() {
            Some(cs) => cs.into_iter().collect(),
            None => {
                let mut all = vec!["id".to_string()];
                if is_scoped {
                    all.push("_scope".to_string());
                }
                all.extend(cols.iter().map(|c| c.name.clone()));
                all
            }
        };
        let mut img = Vec::new();
        for c in need {
            let idx = match projected.iter().position(|p| *p == c) {
                Some(i) => i,
                None => {
                    sel.projs.push(Proj::Col(t_src, c.clone()));
                    sel.projs.len() - 1
                }
            };
            img.push((c, idx));
        }
        let atom_start = sel.projs.len();
        for (k, a) in q.atoms().iter().enumerate() {
            sel.projs.push(Proj::Named(
                B::of(a, &outer),
                format!("ok_{}", k + 1),
                Label::Atom(q_read.clone(), k),
            ));
        }
        SliceResidual { q, img, atom_start }
    });
    sel.joins.extend(joins.iter().cloned());
    let member_src = |is_tag: bool, idx: usize| {
        t_src
            + 1
            + member_srcs
                .iter()
                .position(|m| *m == (is_tag, idx))
                .expect("a joined member")
    };

    let mut join_label = None;
    if let Some(j) = &join {
        for c in &j.conds {
            sel.wheres
                .push(WherePart::Policy(B::of(c, &outer), Label::Join));
        }
        join_label = Some(join_label_of(tir, j, q_read.clone()));
    }
    let mut plain: Vec<WherePart> = Vec::new();
    if let Some(pk) = &pk_param {
        plain.push(WherePart::Predicate(sqlterm::Predicate::Cmp(
            t_src,
            "id".into(),
            crate::policy_sql::CmpOp::Eq,
            sqlterm::PVal::Bind(params.len()),
        )));
        params.push(SliceBind::PkParam(pk.clone()));
    } else {
        if is_scoped && scope_binding.is_some() {
            plain.push(WherePart::Predicate(sqlterm::Predicate::Cmp(
                t_src,
                "_scope".into(),
                crate::policy_sql::CmpOp::Eq,
                sqlterm::PVal::Bind(params.len()),
            )));
            params.push(SliceBind::Scope);
        }
        if !where_predicate.is_true() {
            let mut next = params.len();
            let mut vals = Vec::new();
            debug_assert!(
                !where_predicate.has_exists(),
                "a row slice predicate has no `EXISTS`"
            );
            let at = sqlterm::PredicateSrcs {
                tir,
                base: t_src,
                outer: sel.joins.len() + 1,
                member_src: &member_src,
            };
            let p = sqlterm::predicate_term(&where_predicate, &at, &mut next, &mut vals);
            plain.push(WherePart::Predicate(p));
            params.extend(vals.into_iter().map(SliceBind::Where));
        }
    }
    sel.wheres.extend(plain.iter().cloned());
    let candidates = (filter.is_some() || residual.is_some()).then(|| {
        let mut c = sqlterm::Select::from(&tbl, Some(Alias::T));
        c.projs.push(Proj::Col(0, "id".into()));
        for j in &joins {
            let mut j = j.clone();
            j.on_src = 0;
            c.joins.push(j);
        }
        let shift = |w: &WherePart| match w {
            WherePart::Predicate(p) => WherePart::Predicate(shift_predicate(p, t_src)),
            other => other.clone(),
        };
        c.wheres = plain.iter().map(shift).collect();
        (c.stmt().sql(), params.clone())
    });
    if let Some(f) = &filter
        && join.is_none()
    {
        let label = if mixed_parent {
            Label::Atom(
                crate::sqlterm::Question {
                    own: false,
                    ..q_read.clone()
                },
                residual.as_ref().map_or(0, |r| r.q.atoms().len()),
            )
        } else {
            Label::Question(q_read.clone())
        };
        sel.wheres.push(WherePart::Policy(B::of(f, &outer), label));
    }
    // A slice bound by primary key already selects one row.
    let point = if pk_param.is_none() {
        let mut p = sel.clone();
        p.wheres.push(WherePart::Predicate(sqlterm::Predicate::Cmp(
            t_src,
            "id".into(),
            crate::policy_sql::CmpOp::Eq,
            sqlterm::PVal::Bind(params.len()),
        )));
        p
    } else {
        sel.clone()
    };

    if pk_param.is_none() {
        let ends_with_id = order_by.last().is_some_and(|(c, _, _)| c == "id");
        if !ends_with_id {
            order_by.push(("id".to_string(), SortDir::Asc, None));
        }
        sel.order = order_by
            .iter()
            .map(|(col, dir, nulls)| sqlterm::OrderKey {
                src: t_src,
                col: col.clone(),
                collate: col == "id" || is_string_col(cols, col),
                desc: *dir == SortDir::Desc,
                nulls: nulls.as_ref().map(|n| *n == NullsOrder::First),
            })
            .collect();
    }
    let term = sqlterm::Entry {
        stmt: sel.stmt(),
        join: join_label.clone(),
        policy_of: Vec::new(),
    };
    let point_term = sqlterm::Entry {
        stmt: point.stmt(),
        join: join_label,
        policy_of: Vec::new(),
    };
    let binds = slice_binds(&term.stmt, &params);
    let sql = term.stmt.sql();
    let (index_used, maybe_warn) = analyze_index(
        tir,
        tref,
        is_scoped,
        scope_binding.is_some(),
        pk_param.is_some(),
        &where_predicate,
        &order_by,
        &projected,
        !joins.is_empty(),
        false,
    );
    if let Some(w) = maybe_warn {
        index_warnings.push(w);
    }
    let index_used = match &join {
        Some(j) => {
            let subject = if j.subject_col == "id" {
                format!("PRIMARY KEY ({tbl}.id)")
            } else {
                index_used
            };
            format!("{} + {subject}", join_index_used(tir, j))
        }
        None => index_used,
    };

    let slice_name = if joined_tags.is_empty() && joined_components.is_empty() {
        type_name.clone()
    } else {
        let mut parts = vec![type_name.clone()];
        parts.extend(joined_tags.iter().cloned());
        parts.extend(joined_components.iter().map(|(c, _)| c.clone()));
        parts.join(" + ")
    };

    let order_by = if pk_param.is_some() {
        Vec::new()
    } else {
        order_by
    };
    RouteSlice {
        kind: RouteSliceKind::Rows,
        name: slice_name,
        table: tref,
        table_name: type_name,
        scope_binding,
        pk_param,
        where_predicate,
        projected_columns: projected,
        joined_tags,
        joined_components,
        sql,
        term,
        wire_tuple,
        index_used,
        order_by,
        binds,
        policy_fallback,
        member_fallback,
        policy_index_gaps,
        candidates,
        residual,
        point: Some(point_term),
        maintenance: Maintenance::Keyed { key: None },
        branch: None,
    }
}

/// The `Query` slice of a route query call: its filter, the base table's
/// read question, its order with tie-breakers, and its page in one
/// statement; entity rows carry the route's columns, tags, and components
/// of the table, tuples their projected columns. `Err` names a joined tag
/// or component whose read policy is decided row by row.
fn build_query_slice(
    tir: &TirProgram,
    cand: &QueryCandidate,
    read_cols_by_table: &BTreeMap<TableRef, BTreeSet<String>>,
    read_tags_for: &BTreeMap<TableRef, Vec<usize>>,
    read_comps_for: &BTreeMap<TableRef, Vec<usize>>,
    index_warnings: &mut Vec<String>,
) -> Result<RouteSlice, String> {
    use crate::sqlterm::{self, Alias, B, Label, Lim, Proj, WherePart};
    let shape = &cand.shape;
    let tref = shape.table;
    let type_name = tir.table_name(tref).to_string();
    let tbl = sql_table_name(&type_name);
    let cols = tir.table_columns(tref);
    let is_scoped = matches!(tref, TableRef::Entity(e) if tir.entities[e].scope.is_some());
    let scope_bound = shape.scope_binding.is_some();
    let mut sel = sqlterm::Select::from(&tbl, Some(Alias::T));
    let mut projected: Vec<String> = Vec::new();
    let mut wire_tuple: Vec<String> = Vec::new();
    let mut joined_tags = Vec::new();
    let mut joined_components = Vec::new();
    let mut member_fallback: Vec<String> = Vec::new();
    let mut member_srcs: Vec<(bool, usize)> = Vec::new();

    let mut predicate_tags = BTreeSet::new();
    let mut predicate_comps = BTreeSet::new();
    collect_predicate_joins(&shape.predicate, &mut predicate_tags, &mut predicate_comps);
    let (mut tag_idxs, mut comp_idxs): (Vec<usize>, Vec<usize>) = if shape.select.is_some() {
        (Vec::new(), Vec::new())
    } else {
        (
            read_tags_for.get(&tref).cloned().unwrap_or_default(),
            read_comps_for.get(&tref).cloned().unwrap_or_default(),
        )
    };
    let projected_tags = tag_idxs.clone();
    let projected_comps = comp_idxs.clone();
    for t in predicate_tags {
        if !tag_idxs.contains(&t) {
            tag_idxs.push(t);
        }
    }
    for c in predicate_comps {
        if !comp_idxs.contains(&c) {
            comp_idxs.push(c);
        }
    }
    tag_idxs.sort_by(|a, b| tir.tags[*a].name.cmp(&tir.tags[*b].name));
    comp_idxs.sort_by(|a, b| tir.components[*a].name.cmp(&tir.components[*b].name));

    match &shape.select {
        Some(fields) => {
            for (f, c) in fields {
                sel.projs.push(Proj::ColAs(0, c.clone(), f.clone()));
                projected.push(c.clone());
                wire_tuple.push(f.clone());
            }
        }
        None => {
            let explicit_reads = read_cols_by_table.get(&tref);
            projected.push("id".into());
            if is_scoped
                && (!scope_bound || explicit_reads.is_some_and(|set| set.contains("_scope")))
            {
                projected.push("_scope".into());
            }
            for col in cols {
                if col.modifier != ColumnModifier::Server
                    && explicit_reads.is_some_and(|set| set.contains(&col.name))
                {
                    projected.push(col.name.clone());
                }
            }
            for c in &projected {
                sel.projs.push(Proj::Col(0, c.clone()));
            }
            wire_tuple = projected.clone();
        }
    }
    for &t_idx in &tag_idxs {
        let tname = &tir.tags[t_idx].name;
        let t_sql = sql_table_name(tname);
        sel.joins.push(sqlterm::Join {
            left: true,
            tbl: t_sql.clone(),
            alias: Alias::Tag(t_sql.clone()),
            col: "entity_id".into(),
            on_src: 0,
            on_col: "id".into(),
        });
        member_srcs.push((true, t_idx));
        if !projected_tags.contains(&t_idx) {
            continue;
        }
        let src = sel.joins.len();
        let own = if tir.tags[t_idx].has_policy {
            crate::policy_sql::Translator::new(tir)
                .own_question(TableRef::Tag(t_idx), PolicyAction::Read)
        } else {
            Some(crate::policy_sql::SqlB::True)
        };
        let (b, label) = match own {
            Some(crate::policy_sql::SqlB::True) => (B::Tt, Label::Plain),
            Some(q) => (
                B::of(&q, &[]),
                Label::Question(sqlterm::Question {
                    table: t_sql.clone(),
                    action: PolicyAction::Read,
                    own: true,
                }),
            ),
            None => {
                member_fallback.push(tname.clone());
                (B::Tt, Label::Plain)
            }
        };
        sel.projs.push(Proj::Present(
            src,
            "entity_id".into(),
            0,
            b,
            format!("has_{tname}"),
            label,
        ));
        wire_tuple.push(format!("has_{tname}"));
        joined_tags.push(tname.clone());
    }
    for &c_idx in &comp_idxs {
        let comp = &tir.components[c_idx];
        let c_sql = sql_table_name(&comp.name);
        sel.joins.push(sqlterm::Join {
            left: true,
            tbl: c_sql.clone(),
            alias: Alias::Comp(c_sql.clone()),
            col: "entity_id".into(),
            on_src: 0,
            on_col: "id".into(),
        });
        member_srcs.push((false, c_idx));
        if !projected_comps.contains(&c_idx) {
            continue;
        }
        let src = sel.joins.len();
        let own = if comp.has_policy {
            crate::policy_sql::Translator::new(tir)
                .own_question(TableRef::Component(c_idx), PolicyAction::Read)
        } else {
            Some(crate::policy_sql::SqlB::True)
        };
        let (b, label) = match own {
            Some(crate::policy_sql::SqlB::True) => (B::Tt, Label::Plain),
            Some(q) => (
                B::of(&q, &[]),
                Label::Question(sqlterm::Question {
                    table: c_sql.clone(),
                    action: PolicyAction::Read,
                    own: true,
                }),
            ),
            None => {
                member_fallback.push(comp.name.clone());
                (B::Tt, Label::Plain)
            }
        };
        sel.projs.push(Proj::Present(
            src,
            "entity_id".into(),
            src,
            b,
            format!("__has_{}", comp.name),
            label,
        ));
        wire_tuple.push(format!("has_{}", comp.name));
        let comp_reads = read_cols_by_table.get(&TableRef::Component(c_idx));
        let mut c_cols = Vec::new();
        for col in &comp.columns {
            if col.modifier != ColumnModifier::Server
                && comp_reads.is_some_and(|set| set.contains(&col.name))
            {
                sel.projs.push(Proj::ColAs(
                    src,
                    col.name.clone(),
                    format!("{}_{}", c_sql, col.name),
                ));
                wire_tuple.push(format!("{}.{}", comp.name, col.name));
                c_cols.push(col.name.clone());
            }
        }
        joined_components.push((comp.name.clone(), c_cols));
    }
    if let Some(m) = member_fallback.first() {
        return Err(format!("member policy of `{m}` is decided row by row"));
    }
    sel.wire = (0..sel.projs.len()).collect();

    // The filter: the scope, the pushed predicate, and the read question.
    let mut params: Vec<SliceBind> = Vec::new();
    if is_scoped && scope_bound {
        sel.wheres
            .push(WherePart::Predicate(sqlterm::Predicate::Cmp(
                0,
                "_scope".into(),
                crate::policy_sql::CmpOp::Eq,
                sqlterm::PVal::Bind(params.len()),
            )));
        params.push(SliceBind::Scope);
    }
    if !shape.predicate.is_true() {
        let member_src = |is_tag: bool, idx: usize| {
            1 + member_srcs
                .iter()
                .position(|m| *m == (is_tag, idx))
                .expect("a joined member")
        };
        let mut next = params.len();
        let mut vals = Vec::new();
        let at = sqlterm::PredicateSrcs {
            tir,
            base: 0,
            outer: sel.joins.len() + 1,
            member_src: &member_src,
        };
        let p = sqlterm::predicate_term(&shape.predicate, &at, &mut next, &mut vals);
        sel.wheres.push(WherePart::Predicate(p));
        params.extend(vals.into_iter().map(SliceBind::Where));
    }
    let mut policy_index_gaps: Vec<(String, Vec<String>, bool)> = Vec::new();
    match slice_read_filter(tir, tref, false, scope_bound) {
        Some(Some(f)) if f != crate::policy_sql::SqlB::True => {
            for (t, eq) in crate::policy_sql::unsupported_policy_lookups(tir, &f, None) {
                policy_index_gaps.push((t, eq, false));
            }
            sel.wheres.push(WherePart::Policy(
                B::of(&f, &[]),
                Label::Question(sqlterm::Question {
                    table: tbl.clone(),
                    action: PolicyAction::Read,
                    own: is_scoped && scope_bound,
                }),
            ));
        }
        Some(None) => {
            return Err(format!(
                "read policy of `{type_name}` is decided row by row"
            ));
        }
        _ => {}
    }

    // The order: the query's keys, then `id` (or, under `DISTINCT`, the
    // other projected columns) as tie-breakers.
    let mut order_by = shape.order.clone();
    if shape.distinct {
        for c in &projected {
            if !order_by.iter().any(|(k, _, _)| k == c) {
                let nullable = cols
                    .iter()
                    .find(|ci| &ci.name == c)
                    .is_some_and(|ci| matches!(ci.ty, Ty::Option(_)));
                order_by.push((
                    c.clone(),
                    SortDir::Asc,
                    nullable.then_some(NullsOrder::Last),
                ));
            }
        }
    } else if order_by.last().is_none_or(|(c, _, _)| c != "id") {
        order_by.push(("id".to_string(), SortDir::Asc, None));
    }
    sel.order = order_by
        .iter()
        .map(|(col, dir, nulls)| sqlterm::OrderKey {
            src: 0,
            col: col.clone(),
            collate: col == "id" || is_string_col(cols, col),
            desc: *dir == SortDir::Desc,
            nulls: nulls.as_ref().map(|n| *n == NullsOrder::First),
        })
        .collect();
    sel.distinct = shape.distinct;
    match (&shape.limit, &shape.offset) {
        (Some(l), o) => {
            sel.limit = Some(Lim::Bind(params.len()));
            params.push(SliceBind::Limit(l.clone()));
            if let Some(o) = o {
                sel.offset = Some(Lim::Bind(params.len()));
                params.push(SliceBind::Offset(o.clone()));
            }
        }
        (None, Some(o)) => {
            sel.limit = Some(Lim::Lit(if shape.first { 1 } else { -1 }));
            sel.offset = Some(Lim::Bind(params.len()));
            params.push(SliceBind::Offset(o.clone()));
        }
        (None, None) => {
            if shape.first {
                sel.limit = Some(Lim::Lit(1));
            }
        }
    }
    let has_joins = !sel.joins.is_empty();
    let term = sqlterm::Entry::new(sel.stmt());
    let binds = slice_binds(&term.stmt, &params);
    let sql = term.stmt.sql();
    let (index_used, maybe_warn) = analyze_index(
        tir,
        tref,
        is_scoped,
        scope_bound,
        false,
        &shape.predicate,
        &order_by,
        &projected,
        has_joins,
        false,
    );
    if let Some(w) = maybe_warn {
        index_warnings.push(w);
    }
    Ok(RouteSlice {
        kind: RouteSliceKind::Query {
            derive_name: cand.derive_name.clone(),
            arg_vals: cand.arg_vals.clone(),
            first: shape.first,
            tuple: shape.select.is_some(),
        },
        name: format!("{type_name} (query: {})", cand.derive_name),
        table: tref,
        table_name: type_name,
        scope_binding: shape.scope_binding.clone(),
        pk_param: None,
        where_predicate: shape.predicate.clone(),
        projected_columns: projected,
        joined_tags,
        joined_components,
        sql,
        term,
        wire_tuple,
        index_used,
        order_by,
        binds,
        policy_fallback: false,
        member_fallback: Vec::new(),
        policy_index_gaps,
        candidates: None,
        residual: None,
        point: None,
        maintenance: Maintenance::Requery { on: Vec::new() },
        branch: cand.branch.clone(),
    })
}

fn build_count_slice(
    tir: &TirProgram,
    cand: &CountCandidate,
    index_warnings: &mut Vec<String>,
) -> RouteSlice {
    let type_name = tir.table_name(cand.table).to_string();
    let tbl = sql_table_name(&type_name);
    let is_scoped =
        matches!(cand.table, TableRef::Entity(e_idx) if tir.entities[e_idx].scope.is_some());

    let mut predicate_tags = BTreeSet::new();
    let mut predicate_comps = BTreeSet::new();
    collect_predicate_joins(&cand.predicate, &mut predicate_tags, &mut predicate_comps);

    let tag_policy = predicate_tags.iter().any(|&t| tir.tags[t].has_policy);
    let comp_policy = predicate_comps
        .iter()
        .any(|&c| tir.components[c].has_policy);
    let policy_filtered = policy_has_row_read_condition(tir, cand.table, &cand.scope_binding)
        || tag_policy
        || comp_policy;
    let residual_filtered = !cand.exact_predicate || tag_policy || comp_policy;
    let read_filter = slice_read_filter(tir, cand.table, false, cand.scope_binding.is_some());
    let policy_fallback = matches!(read_filter, Some(None));
    let mut member_fallback: Vec<String> = Vec::new();
    for &t_idx in &predicate_tags {
        if tir.tags[t_idx].has_policy
            && crate::policy_sql::Translator::new(tir)
                .own_question(TableRef::Tag(t_idx), PolicyAction::Read)
                .is_none()
        {
            member_fallback.push(tir.tags[t_idx].name.clone());
        }
    }
    for &c_idx in &predicate_comps {
        if tir.components[c_idx].has_policy
            && crate::policy_sql::Translator::new(tir)
                .own_question(TableRef::Component(c_idx), PolicyAction::Read)
                .is_none()
        {
            member_fallback.push(tir.components[c_idx].name.clone());
        }
    }
    let filter = match read_filter {
        Some(Some(f)) if f != crate::policy_sql::SqlB::True => Some(f),
        _ => None,
    };
    let mut policy_index_gaps: Vec<(String, Vec<String>, bool)> = Vec::new();
    if let Some(f) = &filter {
        for (t, eq) in crate::policy_sql::unsupported_policy_lookups(tir, f, None) {
            policy_index_gaps.push((t, eq, false));
        }
    }
    let pure_sql_count = !policy_fallback && !residual_filtered;
    let push_predicate = !cand.predicate.is_true() && !tag_policy && !comp_policy;
    use crate::sqlterm::{self, Alias, B, Label, Proj, WherePart};
    let mut sel = sqlterm::Select::from(&tbl, Some(Alias::T));
    let mut joined_tags = Vec::new();
    let mut joined_components = Vec::new();
    let mut member_srcs: Vec<(bool, usize)> = Vec::new();
    if push_predicate {
        for t_idx in predicate_tags {
            let tname = &tir.tags[t_idx].name;
            let t_sql = sql_table_name(tname);
            sel.joins.push(sqlterm::Join {
                left: true,
                tbl: t_sql.clone(),
                alias: Alias::Tag(t_sql),
                col: "entity_id".into(),
                on_src: 0,
                on_col: "id".into(),
            });
            member_srcs.push((true, t_idx));
            joined_tags.push(tname.clone());
        }
        for c_idx in predicate_comps {
            let cname = &tir.components[c_idx].name;
            let c_sql = sql_table_name(cname);
            sel.joins.push(sqlterm::Join {
                left: true,
                tbl: c_sql.clone(),
                alias: Alias::Comp(c_sql),
                col: "entity_id".into(),
                on_src: 0,
                on_col: "id".into(),
            });
            member_srcs.push((false, c_idx));
            joined_components.push((cname.clone(), Vec::new()));
        }
    }
    let joins = sel.joins.clone();

    if pure_sql_count {
        sel.projs.push(Proj::Count("count".into()));
        sel.wire = vec![0];
    } else {
        sel.projs.push(Proj::Col(0, "id".into()));
        if is_scoped {
            sel.projs.push(Proj::Col(0, "_scope".into()));
        }
        for c in tir.table_columns(cand.table) {
            sel.projs.push(Proj::Col(0, c.name.clone()));
        }
    }

    let mut params: Vec<SliceBind> = Vec::new();
    if is_scoped && cand.scope_binding.is_some() {
        sel.wheres
            .push(WherePart::Predicate(sqlterm::Predicate::Cmp(
                0,
                "_scope".into(),
                crate::policy_sql::CmpOp::Eq,
                sqlterm::PVal::Bind(0),
            )));
        params.push(SliceBind::Scope);
    }
    if push_predicate {
        let member_src = |is_tag: bool, idx: usize| {
            1 + member_srcs
                .iter()
                .position(|m| *m == (is_tag, idx))
                .expect("a joined member")
        };
        let mut next = params.len();
        let mut vals = Vec::new();
        let at = sqlterm::PredicateSrcs {
            tir,
            base: 0,
            outer: sel.joins.len() + 1,
            member_src: &member_src,
        };
        let p = sqlterm::predicate_term(&cand.predicate, &at, &mut next, &mut vals);
        sel.wheres.push(WherePart::Predicate(p));
        params.extend(vals.into_iter().map(SliceBind::Where));
    }
    let candidates = filter.as_ref().map(|_| {
        let mut c = sel.clone();
        c.projs = vec![Proj::Col(0, "id".into())];
        c.wire = Vec::new();
        (c.stmt().sql(), params.clone())
    });
    if let Some(f) = &filter {
        sel.wheres.push(WherePart::Policy(
            B::of(f, &[]),
            Label::Question(sqlterm::Question {
                table: tbl.clone(),
                action: PolicyAction::Read,
                own: is_scoped && cand.scope_binding.is_some(),
            }),
        ));
    }
    let term = sqlterm::Entry::new(sel.stmt());
    let binds = slice_binds(&term.stmt, &params);
    let sql = term.stmt.sql();
    let proj_for_idx = if pure_sql_count {
        Vec::new()
    } else {
        vec!["id".to_string()]
    };
    let (mut index_used, maybe_warn) = analyze_index(
        tir,
        cand.table,
        is_scoped,
        cand.scope_binding.is_some(),
        false,
        &cand.predicate,
        &[],
        &proj_for_idx,
        !joins.is_empty(),
        pure_sql_count,
    );
    if pure_sql_count && filter.is_some() {
        index_used.push_str(" (policy-filtered count)");
    }
    if !pure_sql_count {
        let note = match (policy_filtered, residual_filtered) {
            (true, true) => " (policy-filtered, residual-filtered count)",
            (true, false) => " (policy-filtered count)",
            (false, true) => " (residual-filtered count)",
            (false, false) => "",
        };
        index_used.push_str(note);
    }
    if let Some(w) = maybe_warn {
        index_warnings.push(w);
    }

    RouteSlice {
        kind: RouteSliceKind::Count {
            derive_name: cand.derive_name.clone(),
            arg_vals: cand.arg_vals.clone(),
            policy_filtered,
            residual_filtered,
            rq_span: Some(cand.rq_span),
            derive_params: cand.derive_params.clone(),
        },
        name: format!("{type_name} (count: {})", cand.derive_name),
        table: cand.table,
        table_name: type_name,
        scope_binding: cand.scope_binding.clone(),
        pk_param: None,
        where_predicate: cand.predicate.clone(),
        projected_columns: Vec::new(),
        joined_tags,
        joined_components,
        sql,
        term,
        wire_tuple: vec!["count".to_string()],
        order_by: Vec::new(),
        index_used,
        binds,
        policy_fallback,
        member_fallback,
        policy_index_gaps,
        candidates,
        residual: None,
        point: None,
        maintenance: Maintenance::Requery { on: Vec::new() },
        branch: cand.branch.clone(),
    }
}

/// The bind parameters of a slice statement in text order: parameter `i` is
/// `params[i]`, every other bind a policy bind.
fn slice_binds(stmt: &crate::sqlterm::Stmt, params: &[SliceBind]) -> Vec<SliceBind> {
    stmt.binds()
        .iter()
        .map(|b| match b {
            crate::sqlterm::Bind::Param(i) => params[*i].clone(),
            b => SliceBind::Policy(b.policy_bind(&|_| Ty::String).expect("a policy bind")),
        })
        .collect()
}

/// A relational filter with every source index lowered by `by`.
fn shift_predicate(p: &crate::sqlterm::Predicate, by: usize) -> crate::sqlterm::Predicate {
    use crate::sqlterm::Predicate;
    match p {
        Predicate::Tt => Predicate::Tt,
        Predicate::Ff => Predicate::Ff,
        Predicate::Cmp(s, c, op, v) => Predicate::Cmp(s - by, c.clone(), *op, v.clone()),
        Predicate::InList(s, c, vs) => Predicate::InList(s - by, c.clone(), vs.clone()),
        Predicate::InSelect(s, c, q) => Predicate::InSelect(s - by, c.clone(), q.clone()),
        Predicate::IsNull(s, c, neg) => Predicate::IsNull(s - by, c.clone(), *neg),
        Predicate::And(a, b) => Predicate::And(
            Box::new(shift_predicate(a, by)),
            Box::new(shift_predicate(b, by)),
        ),
        Predicate::Or(a, b) => Predicate::Or(
            Box::new(shift_predicate(a, by)),
            Box::new(shift_predicate(b, by)),
        ),
        Predicate::CmpCol(s1, c1, op, s2, c2) => {
            Predicate::CmpCol(s1 - by, c1.clone(), *op, s2 - by, c2.clone())
        }
        Predicate::Exists(t, p, pol, l, neg) => Predicate::Exists(
            t.clone(),
            Box::new(shift_predicate(p, by)),
            pol.clone(),
            l.clone(),
            *neg,
        ),
    }
}

/// The join label of a join slice: its question, the unique index of the
/// policy table that makes the join duplicate-free, and the policy table's
/// column compared with the viewer id.
fn join_label_of(
    tir: &TirProgram,
    j: &crate::policy_sql::JoinForm,
    q: crate::sqlterm::Question,
) -> crate::sqlterm::JoinLabel {
    use crate::policy_sql::{CmpOp as PCmp, RowRef, SqlB, Term};
    let l = RowRef::Local(j.local);
    let viewer_col = j
        .conds
        .iter()
        .find_map(|c| match c {
            SqlB::Cmp(Term::Col(r, pc), PCmp::Eq, Term::ViewerId)
            | SqlB::Cmp(Term::ViewerId, PCmp::Eq, Term::Col(r, pc))
                if *r == l =>
            {
                Some(pc.clone())
            }
            _ => None,
        })
        .unwrap_or_default();
    let mut decls: Vec<(&[IndexInfo], bool)> = Vec::new();
    for s in &tir.scopes {
        if sql_table_name(&s.name) == j.table {
            decls.push((&s.indexes, false));
        }
    }
    for e in &tir.entities {
        if sql_table_name(&e.name) == j.table {
            decls.push((&e.indexes, e.scope.is_some()));
        }
    }
    let index = decls
        .iter()
        .flat_map(|(idxs, scoped)| idxs.iter().map(move |i| (i, *scoped)))
        .find(|(i, scoped)| {
            let cols = canonical_index_sql_cols(i, *scoped);
            i.unique && cols.iter().all(|c| *c == j.join_col || *c == viewer_col)
        })
        .map(|(i, _)| i.name.clone())
        .unwrap_or_default();
    crate::sqlterm::JoinLabel {
        q,
        index,
        viewer_col,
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

fn is_nullable_col(cols: &[ColumnInfo], name: &str) -> bool {
    cols.iter()
        .find(|c| c.name == name)
        .is_some_and(|c| matches!(c.ty, Ty::Option(_)))
}

#[derive(Clone, Debug, PartialEq, Eq)]
enum OrderMatch {
    Ordered,
    TieBreakSort,
    TempSort(Vec<String>),
}

/// The index that drives a join-form slice from its policy table: the
/// declared index whose leading columns match the most bound equality
/// columns of the join's conditions, else a scan.
fn join_index_used(tir: &TirProgram, j: &crate::policy_sql::JoinForm) -> String {
    use crate::policy_sql::{CmpOp as PCmp, RowRef, SqlB, Term};
    let l = RowRef::Local(j.local);
    let mut eq: BTreeSet<String> = BTreeSet::new();
    for c in &j.conds {
        match c {
            SqlB::Cmp(Term::Col(r, pc), PCmp::Eq | PCmp::Is, other)
            | SqlB::Cmp(other, PCmp::Eq | PCmp::Is, Term::Col(r, pc))
                if *r == l && !matches!(other, Term::Col(_, _)) =>
            {
                eq.insert(pc.clone());
            }
            SqlB::In(Term::Col(r, pc), _) if *r == l => {
                eq.insert(pc.clone());
            }
            _ => {}
        }
    }
    let mut decls: Vec<(&[IndexInfo], bool)> = Vec::new();
    for s in &tir.scopes {
        if sql_table_name(&s.name) == j.table {
            decls.push((&s.indexes, false));
        }
    }
    for e in &tir.entities {
        if sql_table_name(&e.name) == j.table {
            decls.push((&e.indexes, e.scope.is_some()));
        }
    }
    for c in &tir.components {
        if sql_table_name(&c.name) == j.table {
            decls.push((&c.indexes, false));
        }
    }
    let mut best: Option<(usize, String)> = None;
    for (indexes, scoped) in decls {
        for idx in indexes {
            let cols = canonical_index_sql_cols(idx, scoped);
            let n = cols.iter().take_while(|c| eq.contains(*c)).count();
            if n > 0 && best.as_ref().is_none_or(|(b, _)| n > *b) {
                best = Some((n, format!("idx_{}_{}", j.table, idx.name)));
            }
        }
    }
    match best {
        Some((_, name)) => format!("INDEX {name} (seek)"),
        None if eq.contains("id") => format!("PRIMARY KEY ({}.id)", j.table),
        None => format!("SCAN {}", j.table),
    }
}

#[allow(clippy::too_many_arguments)]
fn analyze_index(
    tir: &TirProgram,
    tref: TableRef,
    is_scoped: bool,
    has_scope_filter: bool,
    has_pk_filter: bool,
    where_predicate: &SqlPredicate,
    order_by: &[OrderByKey],
    projected_cols: &[String],
    has_left_joins: bool,
    is_count_sql: bool,
) -> (String, Option<String>) {
    let type_name = tir.table_name(tref);
    let tbl = sql_table_name(type_name);
    let cols = tir.table_columns(tref);

    if has_pk_filter {
        return (format!("PRIMARY KEY ({tbl}.id)"), None);
    }

    let mut constraints = extract_index_constraints(where_predicate);
    if is_scoped && has_scope_filter {
        constraints.eq_cols.insert("_scope".to_string());
        constraints.all_filter_cols.insert("_scope".to_string());
    }

    // Check PK lookup via WHERE `t.id = ?`
    if constraints.eq_cols.contains("id") && !has_left_joins {
        return (format!("PRIMARY KEY ({tbl}.id)"), None);
    }

    // Unfiltered unscoped PK scan (`ORDER BY t.id ASC` or unfiltered `SELECT COUNT(*)`)
    let pk_only_order = order_by.is_empty()
        || (order_by.len() == 1 && order_by[0].0 == "id" && order_by[0].1 == SortDir::Asc);
    if !is_scoped && constraints.all_filter_cols.is_empty() && pk_only_order {
        return (format!("PRIMARY KEY ({tbl}.id)"), None);
    }

    // Columns required in an index for SQLite to treat it as COVERING.
    let mut needed_cols: BTreeSet<String> = constraints.all_filter_cols.clone();
    if !is_count_sql {
        for c in projected_cols {
            needed_cols.insert(c.clone());
        }
        for (c, _, _) in order_by {
            needed_cols.insert(c.clone());
        }
    }

    let declared_indexes = match tref {
        TableRef::Scope(i) => &tir.scopes[i].indexes,
        TableRef::Entity(i) => &tir.entities[i].indexes,
        TableRef::Component(i) => &tir.components[i].indexes,
        TableRef::Tag(_) => &[][..],
    };

    // Build candidate list: declared indexes + built-in `idx_<tbl>__scope` if scoped.
    let mut candidates: Vec<(String, Vec<String>, bool)> = declared_indexes
        .iter()
        .map(|idx| {
            (
                format!("idx_{tbl}_{}", idx.name),
                canonical_index_sql_cols(idx, is_scoped),
                idx.unique,
            )
        })
        .collect();
    if is_scoped {
        candidates.push((
            format!("idx_{tbl}__scope"),
            vec!["_scope".to_string()],
            false,
        ));
    }

    // Best candidate tuple: `(tier_score, filter_score, covering_score, neg_name, description)`
    let mut best: Option<(u8, usize, u8, String, String)> = None;

    for (idx_name, idx_cols, is_unique) in &candidates {
        let mut pos = 0usize;
        let mut consumed_eq = 0usize;
        let mut consumed_in = false;
        let mut range_col: Option<&str> = None;

        while pos < idx_cols.len() {
            let c = idx_cols[pos].as_str();
            if constraints.eq_cols.contains(c) {
                consumed_eq += 1;
                pos += 1;
            } else if constraints.in_cols.contains(c) {
                consumed_in = true;
                pos += 1;
                break;
            } else if constraints.range_cols.contains(c) {
                range_col = Some(c);
                pos += 1;
                break;
            } else {
                break;
            }
        }

        let used_seek = consumed_eq > 0 || consumed_in || range_col.is_some();
        let is_covering = !has_left_joins && needed_cols.iter().all(|c| idx_cols.contains(c));
        let filter_score = consumed_eq * 2 + usize::from(consumed_in || range_col.is_some());

        if is_count_sql {
            if !used_seek && !constraints.all_filter_cols.is_empty() {
                continue;
            }
            if !used_seek && !is_covering {
                continue;
            }
            let tier = if is_covering { 4 } else { 3 };
            let desc = if is_covering {
                format!("COVERING INDEX {idx_name} (count)")
            } else {
                format!("INDEX {idx_name} (count)")
            };
            let cand_key = (
                tier,
                filter_score,
                u8::from(is_covering),
                idx_name.clone(),
                desc,
            );
            if best.as_ref().is_none_or(|b| {
                (
                    cand_key.0,
                    cand_key.1,
                    cand_key.2,
                    std::cmp::Reverse(&cand_key.3),
                ) > (b.0, b.1, b.2, std::cmp::Reverse(&b.3))
            }) {
                best = Some(cand_key);
            }
            continue;
        }

        // Match `order_by` against remaining index columns (or the single range column).
        let order_match = match_order_by_index(
            cols,
            idx_cols,
            *is_unique,
            pos,
            consumed_in,
            range_col,
            &constraints.eq_cols,
            order_by,
        );

        let (tier, desc) = match &order_match {
            OrderMatch::Ordered => {
                let d = if is_covering {
                    format!("COVERING INDEX {idx_name} (seek + ordered)")
                } else {
                    format!("INDEX {idx_name} (seek + ordered)")
                };
                (if is_covering { 5 } else { 4 }, d)
            }
            OrderMatch::TieBreakSort => {
                if !used_seek && order_by.len() <= 1 {
                    continue;
                }
                (3, format!("INDEX {idx_name} (seek + tie-break sort)"))
            }
            OrderMatch::TempSort(rem_cols) => {
                if !used_seek {
                    continue;
                }
                (
                    2,
                    format!(
                        "INDEX {idx_name} (seek only; temp sort on {})",
                        rem_cols.join(", ")
                    ),
                )
            }
        };

        let cand_key = (
            tier,
            filter_score,
            u8::from(is_covering),
            idx_name.clone(),
            desc,
        );
        if best.as_ref().is_none_or(|b| {
            (
                cand_key.0,
                cand_key.1,
                cand_key.2,
                std::cmp::Reverse(&cand_key.3),
            ) > (b.0, b.1, b.2, std::cmp::Reverse(&b.3))
        }) {
            best = Some(cand_key);
        }
    }

    if let Some((_, _, _, _, desc)) = best {
        return (desc, None);
    }

    // Build concrete index suggestion for `FULL SCAN`.
    let mut suggested: Vec<String> = Vec::new();
    for c in &constraints.eq_cols {
        if c != "_scope" && !suggested.contains(c) {
            suggested.push(c.clone());
        }
    }
    for c in &constraints.in_cols {
        if !suggested.contains(c) {
            suggested.push(c.clone());
        }
    }
    for c in &constraints.range_cols {
        if !suggested.contains(c) {
            suggested.push(c.clone());
        }
    }
    for (c, _, _) in order_by {
        if c != "id" && !suggested.contains(c) {
            suggested.push(c.clone());
        }
    }
    let warning = if suggested.is_empty() {
        format!("table `{type_name}` lacks an index covering its filter/sort order")
    } else {
        format!(
            "table `{type_name}` lacks an index covering its filter/sort order (consider `index [{}]`)",
            suggested.join(", ")
        )
    };
    ("FULL SCAN".to_string(), Some(warning))
}

#[allow(clippy::too_many_arguments)]
fn match_order_by_index(
    cols: &[ColumnInfo],
    idx_cols: &[String],
    is_unique: bool,
    pos: usize,
    consumed_in: bool,
    range_col: Option<&str>,
    eq_cols: &BTreeSet<String>,
    order_by: &[OrderByKey],
) -> OrderMatch {
    if order_by.is_empty() {
        return OrderMatch::Ordered;
    }

    // Filter out `order_by` keys that are already equality-constrained.
    let active_order: Vec<&OrderByKey> = order_by
        .iter()
        .filter(|(c, _, _)| !eq_cols.contains(c))
        .collect();
    if active_order.is_empty() {
        return OrderMatch::Ordered;
    }

    // Split off trailing deterministic `id ASC` tie-break if present alongside primary keys.
    let has_trailing_id_tie = active_order.len() >= 2
        && active_order
            .last()
            .is_some_and(|(c, dir, _)| c == "id" && *dir == SortDir::Asc);
    let primary_order = if has_trailing_id_tie {
        &active_order[..active_order.len() - 1]
    } else {
        &active_order[..]
    };

    // Multi-element `IN` prevents SQLite from using index order directly.
    if consumed_in {
        let rem: Vec<String> = active_order.iter().map(|(c, _, _)| c.clone()).collect();
        return OrderMatch::TempSort(rem);
    }

    let mut k_pos = if let Some(rc) = range_col {
        if primary_order.first().is_some_and(|(c, _, _)| c == rc) {
            pos - 1
        } else {
            let rem: Vec<String> = active_order.iter().map(|(c, _, _)| c.clone()).collect();
            return OrderMatch::TempSort(rem);
        }
    } else {
        pos
    };

    // Check consistent sort direction and SQLite NULL-order compatibility across primary keys.
    let expected_dir = primary_order[0].1;
    for (col, dir, nulls) in primary_order {
        if *dir != expected_dir {
            let rem: Vec<String> = active_order.iter().map(|(c, _, _)| c.clone()).collect();
            return OrderMatch::TempSort(rem);
        }
        if is_nullable_col(cols, col) {
            let null_ok = match dir {
                SortDir::Asc => *nulls == Some(NullsOrder::First),
                SortDir::Desc => *nulls == Some(NullsOrder::Last),
            };
            if !null_ok {
                let rem: Vec<String> = active_order.iter().map(|(c, _, _)| c.clone()).collect();
                return OrderMatch::TempSort(rem);
            }
        }
        if k_pos < idx_cols.len() && idx_cols[k_pos] == *col {
            k_pos += 1;
        } else {
            let rem: Vec<String> = active_order.iter().map(|(c, _, _)| c.clone()).collect();
            return OrderMatch::TempSort(rem);
        }
    }

    // All primary order keys matched! Now check trailing `id ASC` tie-break.
    if !has_trailing_id_tie {
        return OrderMatch::Ordered;
    }
    // Eliminated if index is `UNIQUE` and all index columns were consumed by eq + primary_order.
    if is_unique && k_pos == idx_cols.len() {
        return OrderMatch::Ordered;
    }
    // Eliminated if primary sort is `ASC` and the next index column is `id`.
    if expected_dir == SortDir::Asc && k_pos < idx_cols.len() && idx_cols[k_pos] == "id" {
        return OrderMatch::Ordered;
    }
    OrderMatch::TieBreakSort
}

/// Tables read when evaluating the read policy of `tref`, including the parent scope check of a
/// scoped entity and the target check of a tag or component.
fn table_read_policy_deps(tir: &TirProgram, tref: TableRef) -> BTreeSet<String> {
    let (_, mut deps, _) = extract_policy_deps(tir, tref);
    let parent = match tref {
        TableRef::Scope(_) => None,
        TableRef::Entity(e_idx) => tir.entities[e_idx].scope.map(TableRef::Scope),
        TableRef::Tag(t_idx) => Some(tir.tags[t_idx].target),
        TableRef::Component(c_idx) => Some(tir.components[c_idx].target),
    };
    if let Some(parent) = parent {
        deps.insert(tir.table_name(parent).to_string());
        deps.extend(table_read_policy_deps(tir, parent));
    }
    deps
}

/// Tables read by the read-policy checks a route slice runs, other than the slice's own table.
fn slice_read_policy_deps(tir: &TirProgram, slice: &RouteSlice) -> BTreeSet<String> {
    let mut deps = BTreeSet::new();
    if slice.pk_param.is_none()
        && let Some(SliceScopeBinding::Val { scope_idx, .. }) = &slice.scope_binding
    {
        let sc = TableRef::Scope(*scope_idx);
        deps.insert(tir.table_name(sc).to_string());
        deps.extend(table_read_policy_deps(tir, sc));
    }
    let checks_table_policy = match &slice.kind {
        RouteSliceKind::Rows => match slice.table {
            TableRef::Scope(_) => slice.pk_param.is_none(),
            TableRef::Entity(e_idx) => {
                slice.pk_param.is_none()
                    && (slice.scope_binding.is_none() || tir.entities[e_idx].has_policy)
            }
            _ => false,
        },
        RouteSliceKind::Count {
            policy_filtered,
            residual_filtered,
            ..
        } => {
            *policy_filtered
                || (!*residual_filtered
                    && match slice.table {
                        TableRef::Scope(_) => true,
                        TableRef::Entity(e_idx) => {
                            tir.entities[e_idx].has_policy || tir.entities[e_idx].scope.is_none()
                        }
                        _ => false,
                    })
        }
        RouteSliceKind::Query { .. } => match slice.table {
            TableRef::Scope(_) => true,
            TableRef::Entity(e_idx) => {
                slice.scope_binding.is_none() || tir.entities[e_idx].has_policy
            }
            _ => false,
        },
    };
    if checks_table_policy {
        deps.extend(table_read_policy_deps(tir, slice.table));
    }
    // Every correlated `EXISTS` checks its inner table's read question.
    let mut inner = Vec::new();
    slice.where_predicate.exists_tables(&mut inner);
    for t in inner {
        deps.extend(table_read_policy_deps(tir, t));
    }
    for tag_name in &slice.joined_tags {
        let t_idx = tir.tag_by_name[tag_name];
        if tir.tags[t_idx].has_policy {
            deps.extend(table_read_policy_deps(tir, TableRef::Tag(t_idx)));
        }
    }
    for (comp_name, _) in &slice.joined_components {
        let c_idx = tir.component_by_name[comp_name];
        if tir.components[c_idx].has_policy {
            deps.extend(table_read_policy_deps(tir, TableRef::Component(c_idx)));
        }
    }
    deps.remove(tir.table_name(slice.table));
    deps
}

fn extract_policy_deps(
    tir: &TirProgram,
    tref: TableRef,
) -> (Vec<String>, BTreeSet<String>, BTreeSet<String>) {
    let mut read_predicates = Vec::new();
    let mut read_deps = BTreeSet::new();
    let mut write_deps = BTreeSet::new();

    let ptarget = match tref {
        TableRef::Scope(i) => PolicyTarget::Scope(i),
        TableRef::Entity(i) => PolicyTarget::Entity(i),
        TableRef::Component(i) => PolicyTarget::Component(i),
        TableRef::Tag(i) => PolicyTarget::Tag(i),
    };
    let Some(policy) = tir.policy_for(ptarget) else {
        return (read_predicates, read_deps, write_deps);
    };

    for rule in &policy.rules {
        let Some(cond) = &rule.condition else {
            continue;
        };
        let mut predicates = BTreeSet::new();
        let mut deps = BTreeSet::new();
        collect_policy_expr_refs(tir, cond, &mut predicates, &mut deps);

        let touches_read = rule.actions.contains(&PolicyAction::Read);
        let touches_write = rule.actions.iter().any(|a| {
            matches!(
                a,
                PolicyAction::Insert | PolicyAction::Update | PolicyAction::Delete
            )
        });

        for p_idx in &predicates {
            let pinfo = &tir.predicates[*p_idx];
            if touches_read && !read_predicates.contains(&pinfo.name) {
                read_predicates.push(pinfo.name.clone());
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

    read_predicates.sort();
    (read_predicates, read_deps, write_deps)
}

fn collect_policy_expr_refs(
    tir: &TirProgram,
    expr: &ast::Expr,
    predicates: &mut BTreeSet<usize>,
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
            collect_policy_expr_refs(tir, sc, predicates, deps);
        }
        for st in &rq.stages {
            match st {
                RelStage::Where { cond, .. } => {
                    collect_policy_expr_refs(tir, cond, predicates, deps)
                }
                RelStage::Join { on, .. } => collect_policy_expr_refs(tir, on, predicates, deps),
                RelStage::Any {
                    cond: Some(cond), ..
                } => collect_policy_expr_refs(tir, cond, predicates, deps),
                _ => {}
            }
        }
        return;
    }

    match &expr.kind {
        ast::ExprKind::Var(_) => {
            if let Some(&p_idx) = tir.zero_arg_predicate_calls.get(&expr.span) {
                predicates.insert(p_idx);
            }
        }
        ast::ExprKind::Call { callee, args, .. } => {
            if let ast::ExprKind::Var(name) = &callee.kind
                && let Some(&p_idx) = tir.predicate_by_name.get(name)
            {
                predicates.insert(p_idx);
            }
            for a in args {
                collect_policy_expr_refs(tir, &a.value, predicates, deps);
            }
        }
        ast::ExprKind::Field { target, .. } => {
            collect_policy_expr_refs(tir, target, predicates, deps);
        }
        ast::ExprKind::MethodCall {
            target,
            method,
            args,
            ..
        } => {
            collect_policy_expr_refs(tir, target, predicates, deps);
            if matches!(method.name.as_str(), "get" | "must_get")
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
                collect_policy_expr_refs(tir, &a.value, predicates, deps);
            }
        }
        ast::ExprKind::MethodBlock {
            target, args, body, ..
        } => {
            collect_policy_expr_refs(tir, target, predicates, deps);
            for a in args {
                collect_policy_expr_refs(tir, &a.value, predicates, deps);
            }
            collect_policy_expr_refs(tir, body, predicates, deps);
        }
        ast::ExprKind::Binary { left, right, .. } => {
            collect_policy_expr_refs(tir, left, predicates, deps);
            collect_policy_expr_refs(tir, right, predicates, deps);
        }
        ast::ExprKind::Unary { expr, .. } => collect_policy_expr_refs(tir, expr, predicates, deps),
        ast::ExprKind::Ternary {
            cond,
            then_expr,
            else_expr,
        } => {
            collect_policy_expr_refs(tir, cond, predicates, deps);
            collect_policy_expr_refs(tir, then_expr, predicates, deps);
            collect_policy_expr_refs(tir, else_expr, predicates, deps);
        }
        ast::ExprKind::If {
            cond,
            then_block,
            else_block,
        } => {
            collect_policy_expr_refs(tir, cond, predicates, deps);
            for s in &then_block.stmts {
                if let ast::StmtKind::Expr(e) = &s.kind {
                    collect_policy_expr_refs(tir, e, predicates, deps);
                }
            }
            if let Some(eb) = else_block {
                for s in &eb.stmts {
                    if let ast::StmtKind::Expr(e) = &s.kind {
                        collect_policy_expr_refs(tir, e, predicates, deps);
                    }
                }
            }
        }
        ast::ExprKind::IfLet { value, body, .. } => {
            collect_policy_expr_refs(tir, value, predicates, deps);
            for s in &body.stmts {
                if let ast::StmtKind::Expr(e) = &s.kind {
                    collect_policy_expr_refs(tir, e, predicates, deps);
                }
            }
        }
        ast::ExprKind::Case {
            subject,
            arms,
            else_block,
        } => {
            collect_policy_expr_refs(tir, subject, predicates, deps);
            for arm in arms {
                for s in &arm.body.stmts {
                    if let ast::StmtKind::Expr(e) = &s.kind {
                        collect_policy_expr_refs(tir, e, predicates, deps);
                    }
                }
            }
            if let Some(eb) = else_block {
                for s in &eb.stmts {
                    if let ast::StmtKind::Expr(e) = &s.kind {
                        collect_policy_expr_refs(tir, e, predicates, deps);
                    }
                }
            }
        }
        _ => {}
    }
}
