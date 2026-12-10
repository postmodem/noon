//! Typed intermediate representation (`TirProgram`) and type/visibility definitions.

#![allow(dead_code)]

use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet};

use crate::ast::{self, ColumnModifier, StorageTier, TagTier};
use crate::source::Span;

/// Static type of any Noon expression, binding, column, or parameter.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Ty {
    Int,
    Float,
    Bool,
    String,
    Instant,
    OrderKey,
    Unit,
    Viewer,
    Id(TableRef),
    Scope(usize),
    Entity(usize),
    Component(usize),
    Enum(usize),
    Struct(usize),
    ClientResource(usize),
    Option(Box<Ty>),
    Result(Box<Ty>, Box<Ty>),
    Stamped(Box<Ty>),
    List(Box<Ty>),
    Map(Box<Ty>, Box<Ty>),
    Regex,
    RegexMatch,
    NamedTuple(Vec<(String, Ty)>),
    RouteTarget,
    StyleRef,
    TagRef(usize),
    ComponentRef(usize),
    /// Diverging control-flow type (`return`, exhaustive returning `if`/`case`).
    Never,
    /// Placeholder used during error recovery to avoid cascading errors.
    Error,
}

impl Ty {
    pub fn is_error(&self) -> bool {
        matches!(self, Ty::Error)
    }

    pub fn is_valid_key_type(&self, tir: &TirProgram) -> bool {
        match self {
            Ty::Int | Ty::String | Ty::Id(_) | Ty::OrderKey => true,
            Ty::Enum(idx) => tir.enums[*idx].is_unit,
            _ => false,
        }
    }

    pub fn is_valid_map_key_type(&self, tir: &TirProgram) -> bool {
        match self {
            Ty::Int | Ty::Bool | Ty::String | Ty::Instant | Ty::Id(_) | Ty::OrderKey => true,
            Ty::Enum(idx) => tir.enums[*idx].is_unit,
            _ => false,
        }
    }

    pub fn map_key_kind(&self) -> &'static str {
        match self {
            Ty::Int | Ty::Instant => "num",
            Ty::Bool => "bool",
            _ => "str",
        }
    }

    pub fn is_sortable_type(&self, tir: &TirProgram) -> bool {
        let inner = match self {
            Ty::Option(i) => i.as_ref(),
            other => other,
        };
        inner.is_error()
            || matches!(
                inner,
                Ty::Int
                    | Ty::Float
                    | Ty::Bool
                    | Ty::String
                    | Ty::Instant
                    | Ty::OrderKey
                    | Ty::Id(_)
            )
            || matches!(inner, Ty::Enum(idx) if tir.enums[*idx].is_unit)
    }

    pub fn display(&self, tir: &TirProgram) -> String {
        match self {
            Ty::Int => "Int".into(),
            Ty::Float => "Float".into(),
            Ty::Bool => "Bool".into(),
            Ty::String => "String".into(),
            Ty::Instant => "Instant".into(),
            Ty::OrderKey => "OrderKey".into(),
            Ty::Unit => "Unit".into(),
            Ty::Viewer => "Viewer".into(),
            Ty::Id(t) => format!("Id<{}>", tir.table_name(*t)),
            Ty::Scope(i) => tir.scopes[*i].name.clone(),
            Ty::Entity(i) => tir.entities[*i].name.clone(),
            Ty::Component(i) => tir.components[*i].name.clone(),
            Ty::Enum(i) => tir.enums[*i].name.clone(),
            Ty::Struct(i) => tir.structs[*i].name.clone(),
            Ty::ClientResource(i) => tir.client_resources[*i].name.clone(),
            Ty::Option(inner) => format!("Option<{}>", inner.display(tir)),
            Ty::Result(ok, err) => format!("Result<{}, {}>", ok.display(tir), err.display(tir)),
            Ty::Stamped(inner) => format!("Stamped<{}>", inner.display(tir)),
            Ty::List(inner) => format!("[{}]", inner.display(tir)),
            Ty::Map(k, v) => format!("Map<{}, {}>", k.display(tir), v.display(tir)),
            Ty::Regex => "Regex".into(),
            Ty::RegexMatch => "RegexMatch".into(),
            Ty::NamedTuple(fields) => {
                let parts: Vec<String> = fields
                    .iter()
                    .map(|(n, t)| format!("{n}: {}", t.display(tir)))
                    .collect();
                format!("({})", parts.join(", "))
            }
            Ty::RouteTarget => "Route".into(),
            Ty::StyleRef => "Style".into(),
            Ty::TagRef(i) => tir.tags[*i].name.clone(),
            Ty::ComponentRef(i) => tir.components[*i].name.clone(),
            Ty::Never => "<never>".into(),
            Ty::Error => "<error>".into(),
        }
    }
}

/// Identifies a table-backed schema declaration.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub enum TableRef {
    Scope(usize),
    Entity(usize),
    Component(usize),
    Tag(usize),
}

/// A source of secret data: every row of a `server` table (whether rows
/// exist, how many, their order, and every column), or the values of one
/// `server` column of a synced table or one column of a `server` table.
#[derive(Clone, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub enum SecretSource {
    Table(TableRef),
    Column(TableRef, String),
}

impl SecretSource {
    /// `Table` or `Table.column`.
    pub fn display(&self, tir: &TirProgram) -> String {
        match self {
            SecretSource::Table(t) => tir.table_name(*t).to_string(),
            SecretSource::Column(t, c) => format!("{}.{c}", tir.table_name(*t)),
        }
    }

    pub fn table(&self) -> TableRef {
        match self {
            SecretSource::Table(t) | SecretSource::Column(t, _) => *t,
        }
    }

    /// Whether a `reveals:` entry naming `self` declares `other`: an entry
    /// naming a table covers the table and every column of it.
    pub fn covers(&self, other: &SecretSource) -> bool {
        match self {
            SecretSource::Table(t) => other.table() == *t,
            SecretSource::Column(..) => self == other,
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Visibility {
    Synced,
    ServerOnly,
    ClientOnly,
}

#[derive(Clone, Debug)]
pub struct ConstInfo {
    pub name: String,
    pub ty: Ty,
    pub span: Span,
}

#[derive(Clone, Debug)]
pub struct EnumVariantInfo {
    pub name: String,
    pub fields: Vec<(String, Ty, bool)>, // (name, ty, has_default)
    pub span: Span,
}

#[derive(Clone, Debug)]
pub struct EnumInfo {
    pub name: String,
    pub is_unit: bool,
    pub variants: Vec<EnumVariantInfo>,
    pub span: Span,
}

#[derive(Clone, Debug)]
pub struct StructInfo {
    pub name: String,
    pub fields: Vec<(String, Ty, bool)>,
    pub span: Span,
}

#[derive(Clone, Debug)]
pub struct ColumnInfo {
    pub name: String,
    pub ty: Ty,
    pub modifier: ColumnModifier,
    pub has_default: bool,
    pub span: Span,
}

#[derive(Clone, Debug)]
pub struct IndexInfo {
    pub name: String,
    pub columns: Vec<String>,
    pub unique: bool,
    pub span: Span,
}

#[derive(Clone, Debug)]
pub struct ScopeInfo {
    pub name: String,
    pub columns: Vec<ColumnInfo>,
    pub indexes: Vec<IndexInfo>,
    pub has_policy: bool,
    pub span: Span,
}

#[derive(Clone, Debug)]
pub struct EntityInfo {
    pub name: String,
    pub tier: StorageTier,
    pub scope: Option<usize>,
    pub columns: Vec<ColumnInfo>,
    pub indexes: Vec<IndexInfo>,
    pub has_policy: bool,
    pub span: Span,
}

#[derive(Clone, Debug)]
pub struct ComponentInfo {
    pub name: String,
    pub tier: StorageTier,
    pub target: TableRef,
    pub columns: Vec<ColumnInfo>,
    pub indexes: Vec<IndexInfo>,
    pub has_policy: bool,
    pub span: Span,
}

#[derive(Clone, Debug)]
pub struct TagInfo {
    pub name: String,
    pub tier: TagTier,
    pub target: TableRef,
    pub has_policy: bool,
    pub span: Span,
}

#[derive(Clone, Debug)]
pub struct ClientResourceInfo {
    pub name: String,
    pub fields: Vec<(String, Ty)>,
    pub span: Span,
}

#[derive(Clone, Debug)]
pub struct PredicateInfo {
    pub name: String,
    pub params: Vec<(String, Ty)>,
    pub read_tables: HashSet<TableRef>,
    pub read_columns: BTreeMap<TableRef, BTreeSet<String>>,
    pub called_defs: BTreeSet<usize>,
    pub called_queries: BTreeSet<usize>,
    pub span: Span,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum DeriveKind {
    Relational,
    Compute,
}

#[derive(Clone, Debug)]
pub struct DeriveInfo {
    pub name: String,
    pub kind: DeriveKind,
    pub params: Vec<(String, Ty)>,
    pub ret: Ty,
    pub deps: Vec<usize>,
    pub reads_tables: HashSet<TableRef>,
    pub direct_read_tables: HashSet<TableRef>,
    pub read_columns: BTreeMap<TableRef, BTreeSet<String>>,
    pub called_defs: BTreeSet<usize>,
    pub called_queries: BTreeSet<usize>,
    pub uses_viewer: bool,
    pub uses_client: bool,
    pub span: Span,
}

#[derive(Clone, Debug)]
pub struct QueryInfo {
    pub name: String,
    pub params: Vec<(String, Ty)>,
    pub ret: Ty,
    pub reads_tables: HashSet<TableRef>,
    pub read_columns: BTreeMap<TableRef, BTreeSet<String>>,
    pub called_defs: BTreeSet<usize>,
    pub called_queries: BTreeSet<usize>,
    pub uses_viewer: bool,
    pub has_policy: bool,
    pub span: Span,
}

#[derive(Clone, Debug)]
pub struct DefInfo {
    pub name: String,
    pub tier: ast::DefTier,
    pub params: Vec<(String, Ty)>,
    pub ret: Ty,
    pub read_tables: HashSet<TableRef>,
    pub read_columns: BTreeMap<TableRef, BTreeSet<String>>,
    pub writes_tables: BTreeSet<TableRef>,
    pub called_defs: BTreeSet<usize>,
    pub called_queries: BTreeSet<usize>,
    pub uses_password_hash: bool,
    pub uses_password_verify: bool,
    pub uses_session: bool,
    pub uses_viewer: bool,
    pub uses_despawn: bool,
    pub mutates_non_local: bool,
    pub reads_db_or_crypto_or_session: bool,
    pub span: Span,
}

#[derive(Clone, Debug)]
pub struct MutationInfo {
    pub name: String,
    pub params: Vec<(String, Ty)>,
    pub ret: Ty,
    pub span: Span,
}

#[derive(Clone, Debug)]
pub struct ServerActionInfo {
    pub name: String,
    pub params: Vec<(String, Ty)>,
    pub ret: Ty,
    pub has_policy: bool,
    pub allows_viewer_required: bool,
    pub uses_password: bool,
    pub uses_session: bool,
    pub called_defs: BTreeSet<usize>,
    /// The resolved `reveals` entries in the order written.
    pub reveals: Vec<SecretSource>,
    /// The secret sources of each `Password.verify?` hash argument that holds
    /// secret data, by call site in source order.
    pub verify_reveals: Vec<Vec<SecretSource>>,
    pub span: Span,
}

#[derive(Clone, Debug)]
pub struct SeedInfo {
    pub name: String,
    pub is_bootstrap: bool,
    pub params: Vec<(String, Ty, bool)>,
    pub ret: Ty,
    pub applies: BTreeSet<String>,
    pub direct_writes: BTreeSet<TableRef>,
    pub transitive_writes: BTreeSet<TableRef>,
    pub uses_password_hash_direct: bool,
    pub uses_password_hash_via: BTreeSet<String>,
    pub may_hash: bool,
    pub may_write: bool,
    pub span: Span,
}

#[derive(Clone, Debug)]
pub enum EnsureLookup {
    Id,
    UniqueIndex {
        index_name: String,
        /// `(arg_name_in_noon, sql_col_name, col_ty)` pairs for the WHERE clause.
        key_cols: Vec<(String, String, Ty)>,
    },
}

#[derive(Clone, Debug)]
pub struct EnsureOp {
    pub target: TableRef,
    pub lookup: EnsureLookup,
}

/// A comparison in a route guard condition.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum GuardCmp {
    Eq,
    Ne,
    Lt,
    Le,
    Gt,
    Ge,
}

/// A route guard condition over route parameters and constants. `Some(e)` is
/// `e`.
#[derive(Clone, Debug, PartialEq)]
pub enum GuardExpr {
    Int(i64),
    Bool(bool),
    Str(String),
    /// A unit `enum` variant: the enum and variant indices.
    Variant(usize, usize),
    None,
    Param(String),
    /// A top-level `const` by index.
    Const(usize),
    Neg(Box<GuardExpr>),
    Not(Box<GuardExpr>),
    And(Box<GuardExpr>, Box<GuardExpr>),
    Or(Box<GuardExpr>, Box<GuardExpr>),
    /// A comparison; the flag marks `String` operands.
    Cmp(GuardCmp, bool, Box<GuardExpr>, Box<GuardExpr>),
}

/// A route auth gate: its condition (`None` when unconditional), the route
/// it redirects to, and the redirect URL.
#[derive(Clone, Debug)]
pub struct RouteGateInfo {
    pub cond: Option<GuardExpr>,
    pub target_route_idx: usize,
    pub target_url: String,
    pub span: Span,
}

/// A declared query parameter of a route: its name, type, and constant
/// default (a unit `enum` value is its variant index).
#[derive(Clone, Debug)]
pub struct QueryParamInfo {
    pub name: String,
    pub ty: Ty,
    pub default: crate::query_codec::QVal,
}

#[derive(Clone, Debug)]
pub struct RouteInfo {
    /// The path part of the template (before `?`).
    pub path: String,
    /// The whole template string, including any `?a&b` query list.
    pub template: String,
    pub path_params: Vec<String>,
    pub view_idx: usize,
    /// Every parameter in declaration order: path parameters, then query
    /// parameters.
    pub params: Vec<(String, Ty)>,
    /// The query parameters in `?` order.
    pub query: Vec<QueryParamInfo>,
    /// The gate for a public request (`when Route::Unauthenticated`).
    pub unauth_gate: Option<RouteGateInfo>,
    /// The gate for a signed-in viewer (`when Route::Authenticated`).
    pub auth_gate: Option<RouteGateInfo>,
    pub has_loading: bool,
    pub has_not_found: bool,
    pub span: Span,
}

#[derive(Clone, Debug)]
pub struct ViewInfo {
    pub name: String,
    pub params: Vec<(String, Ty)>,
    pub called_views: HashSet<usize>,
    pub called_derives: HashSet<usize>,
    pub called_queries: BTreeSet<usize>,
    pub called_defs: BTreeSet<usize>,
    pub read_tables: HashSet<TableRef>,
    pub direct_read_tables: HashSet<TableRef>,
    pub read_columns: BTreeMap<TableRef, BTreeSet<String>>,
    pub span: Span,
}

#[derive(Clone, Debug, Default)]
pub struct CheckedStyles {
    pub theme: Option<CheckedTheme>,
    pub page: Option<CheckedPage>,
    pub styles: Vec<CheckedStyle>,
    pub style_by_name: HashMap<String, usize>,
}

#[derive(Clone, Debug)]
pub struct CheckedTheme {
    pub name: String,
    pub colors: Vec<(String, String)>,
    pub dark: Vec<(String, String)>,
    pub space: Vec<(String, ast::DimLit)>,
    pub radius: Vec<(String, ast::DimLit)>,
    pub fonts: Vec<(String, Vec<ast::FontItem>)>,
    pub span: Span,
}

#[derive(Clone, Debug)]
pub struct CheckedPage {
    pub name: String,
    pub size: String,
    pub pad: [String; 4], // top, right, bottom, left
    pub span: Span,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum PolicyTarget {
    Scope(usize),
    Entity(usize),
    Component(usize),
    Tag(usize),
    Query(usize),
    ServerAction(usize),
}

#[derive(Clone, Debug)]
pub enum RelSourceKind {
    Scope(usize),
    Entity(usize),
    Derive { idx: usize, args: Vec<ast::CallArg> },
}

#[derive(Clone, Debug)]
pub struct RelSource {
    pub kind: RelSourceKind,
    pub scope: Option<ast::Expr>,
    pub with_filters: Vec<TableRef>,
    pub without_filters: Vec<TableRef>,
    pub span: Span,
}

#[derive(Clone, Debug)]
pub struct RelOrderKey {
    pub params: Vec<String>,
    pub expr: ast::Expr,
    pub desc: bool,
    pub nulls: Option<ast::NullsOrder>,
    pub span: Span,
}

#[derive(Clone, Debug)]
pub enum RelStage {
    Where {
        params: Vec<String>,
        cond: ast::Expr,
        span: Span,
    },
    Join {
        target: TableRef,
        params: Vec<String>,
        on: ast::Expr,
        span: Span,
    },
    Order {
        keys: Vec<RelOrderKey>,
        span: Span,
    },
    Offset {
        count: ast::Expr,
        span: Span,
    },
    Limit {
        count: ast::Expr,
        span: Span,
    },
    Select {
        params: Vec<String>,
        fields: Vec<(String, ast::Expr)>,
        span: Span,
    },
    First {
        span: Span,
    },
    /// `.distinct()` right after `.select`: one row per distinct projected
    /// tuple, keeping the first.
    Distinct {
        span: Span,
    },
    Any {
        params: Vec<String>,
        cond: Option<ast::Expr>,
        span: Span,
    },
    Count {
        span: Span,
    },
}

#[derive(Clone, Debug)]
pub struct RelationalQuery {
    pub source: RelSource,
    pub stages: Vec<RelStage>,
    pub active_tables: Vec<TableRef>,
    pub row_ty: Ty,
    pub is_any: bool,
    pub is_first: bool,
    pub is_count: bool,
    pub span: Span,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum EntityOp {
    Update { target_table: TableRef },
    AddTag { tag_idx: usize },
    AddComponent { comp_idx: usize },
    RemoveComponent { comp_idx: usize },
    RemoveTag { tag_idx: usize },
    Despawn { target_table: TableRef },
    ClearClientTag { tag_idx: usize },
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum MapMutOp {
    Set,
    Remove,
}

#[derive(Clone, Debug)]
pub struct CheckedStyleOverlay {
    pub cond: ast::StyleStateKind,
    pub entries: Vec<ast::StyleEntry>,
    pub span: Span,
}

#[derive(Clone, Debug)]
pub struct CheckedStyle {
    pub name: String,
    pub params: Vec<(String, Ty)>,
    pub base_entries: Vec<ast::StyleEntry>,
    pub overlays: Vec<CheckedStyleOverlay>,
    /// CSS property names set unconditionally in the base style body (used to detect inline-vs-style collisions).
    pub unconditional_css_props: BTreeSet<String>,
    pub span: Span,
}

/// Complete checked program ready for `rir.rs`, `vir.rs`, and emitters.
pub struct TirProgram {
    pub ast: ast::Program,
    pub consts: Vec<ConstInfo>,
    pub const_order: Vec<usize>,
    pub enums: Vec<EnumInfo>,
    pub structs: Vec<StructInfo>,
    pub auth_user: Option<usize>,
    pub scopes: Vec<ScopeInfo>,
    pub entities: Vec<EntityInfo>,
    pub components: Vec<ComponentInfo>,
    pub tags: Vec<TagInfo>,
    pub client_resources: Vec<ClientResourceInfo>,
    pub predicates: Vec<PredicateInfo>,
    pub derives: Vec<DeriveInfo>,
    pub derive_order: Vec<usize>,
    pub queries: Vec<QueryInfo>,
    pub defs: Vec<DefInfo>,
    pub mutations: Vec<MutationInfo>,
    pub server_actions: Vec<ServerActionInfo>,
    pub seeds: Vec<SeedInfo>,
    pub seed_order: Vec<usize>,
    pub routes: Vec<RouteInfo>,
    pub views: Vec<ViewInfo>,
    pub styles: CheckedStyles,
    /// Top-level `policy Target` declarations indexed by resolved target.
    pub policies: HashMap<PolicyTarget, ast::PolicyDecl>,
    /// Normalized relational combinator chains indexed by expression span.
    pub relational_queries: HashMap<Span, RelationalQuery>,
    /// Statement-position receiver entity mutation ops indexed by expression span.
    pub entity_ops: HashMap<Span, EntityOp>,
    /// Statement-position mutable local `Map` mutations (`.set`/`.remove`) indexed by expression span.
    pub map_mut_ops: HashMap<Span, MapMutOp>,
    /// Canonical JS comparator kind (`"num" | "bool" | "str"`) for `Map.empty` and `.group_by` spans.
    pub map_key_kinds: HashMap<Span, &'static str>,
    /// Inferred `Ty::Map(K, V)` for `Map.empty` spans so `JsEmitter::infer_expr_ty` resolves exact types.
    pub map_empty_tys: HashMap<Span, Ty>,
    /// Checked type of every expression, keyed by the expression's span.
    pub expr_types: HashMap<Span, Ty>,
    /// Deduplicated compile-time PikeVM regexes sorted canonically by `(pattern, ignore_case)`.
    pub compiled_regexes: BTreeMap<(String, bool), crate::regex_vm::CompiledRegex>,
    /// Maps each `Regex.compile(...)` call span to its canonical `(pattern, ignore_case)` key.
    pub regex_compile_keys: HashMap<Span, (String, bool)>,
    /// Resolved `ensure Table(by: ...)` operations indexed by expression span.
    pub ensure_ops: HashMap<Span, EnsureOp>,
    /// Resolved target tables for `Id.named(...)` calls indexed by expression span.
    pub named_id_targets: HashMap<Span, TableRef>,
    /// Bare zero-arg `def`/`client def` calls indexed by identifier span.
    pub zero_arg_def_calls: HashMap<Span, usize>,
    /// Bare zero-arg `derive` calls indexed by identifier span.
    pub zero_arg_derive_calls: HashMap<Span, usize>,
    /// Bare zero-arg `predicate` calls indexed by identifier span.
    pub zero_arg_predicate_calls: HashMap<Span, usize>,
    /// Bare zero-arg `view` calls indexed by identifier span.
    pub zero_arg_view_calls: HashMap<Span, usize>,
    /// Bare zero-arg `Routes.<View>` references indexed by expression span.
    pub zero_arg_route_calls: HashMap<Span, usize>,
    /// Maps the declaring span of every local variable to `true` if reassigned (`let`), `false` if single-assignment (`const`).
    pub local_mutated: HashMap<Span, bool>,
    /// First span where `Viewer.current` is read in a client-facing context (`view`, `derive`, `query`, `client def`, handler).
    pub uses_client_viewer: Option<Span>,
    /// Columns of the `auth` user entity read anywhere in the program, by any
    /// expression of its type or of `Viewer`.
    pub auth_read_columns: BTreeSet<String>,

    // Name lookup maps
    pub const_by_name: HashMap<String, usize>,
    pub enum_by_name: HashMap<String, usize>,
    pub struct_by_name: HashMap<String, usize>,
    pub scope_by_name: HashMap<String, usize>,
    pub entity_by_name: HashMap<String, usize>,
    pub component_by_name: HashMap<String, usize>,
    pub tag_by_name: HashMap<String, usize>,
    pub client_resource_by_name: HashMap<String, usize>,
    pub predicate_by_name: HashMap<String, usize>,
    pub derive_by_name: HashMap<String, usize>,
    pub query_by_name: HashMap<String, usize>,
    pub def_by_name: HashMap<String, usize>,
    pub mutation_by_name: HashMap<String, usize>,
    pub server_action_by_name: HashMap<String, usize>,
    pub seed_by_name: HashMap<String, usize>,
    pub view_by_name: HashMap<String, usize>,
    pub route_by_view: HashMap<usize, usize>,
}

impl TirProgram {
    pub fn empty(ast: ast::Program) -> TirProgram {
        TirProgram {
            ast,
            consts: Vec::new(),
            const_order: Vec::new(),
            enums: Vec::new(),
            structs: Vec::new(),
            auth_user: None,
            scopes: Vec::new(),
            entities: Vec::new(),
            components: Vec::new(),
            tags: Vec::new(),
            client_resources: Vec::new(),
            predicates: Vec::new(),
            derives: Vec::new(),
            derive_order: Vec::new(),
            queries: Vec::new(),
            defs: Vec::new(),
            mutations: Vec::new(),
            server_actions: Vec::new(),
            seeds: Vec::new(),
            seed_order: Vec::new(),
            routes: Vec::new(),
            views: Vec::new(),
            styles: CheckedStyles::default(),
            policies: HashMap::new(),
            relational_queries: HashMap::new(),
            entity_ops: HashMap::new(),
            map_mut_ops: HashMap::new(),
            map_key_kinds: HashMap::new(),
            map_empty_tys: HashMap::new(),
            expr_types: HashMap::new(),
            compiled_regexes: BTreeMap::new(),
            regex_compile_keys: HashMap::new(),
            ensure_ops: HashMap::new(),
            named_id_targets: HashMap::new(),
            zero_arg_def_calls: HashMap::new(),
            zero_arg_derive_calls: HashMap::new(),
            zero_arg_predicate_calls: HashMap::new(),
            zero_arg_view_calls: HashMap::new(),
            zero_arg_route_calls: HashMap::new(),
            local_mutated: HashMap::new(),
            uses_client_viewer: None,
            auth_read_columns: BTreeSet::new(),
            const_by_name: HashMap::new(),
            enum_by_name: HashMap::new(),
            struct_by_name: HashMap::new(),
            scope_by_name: HashMap::new(),
            entity_by_name: HashMap::new(),
            component_by_name: HashMap::new(),
            tag_by_name: HashMap::new(),
            client_resource_by_name: HashMap::new(),
            predicate_by_name: HashMap::new(),
            derive_by_name: HashMap::new(),
            query_by_name: HashMap::new(),
            def_by_name: HashMap::new(),
            mutation_by_name: HashMap::new(),
            server_action_by_name: HashMap::new(),
            seed_by_name: HashMap::new(),
            view_by_name: HashMap::new(),
            route_by_view: HashMap::new(),
        }
    }

    pub fn policy_for(&self, target: PolicyTarget) -> Option<&ast::PolicyDecl> {
        self.policies.get(&target)
    }

    pub fn table_name(&self, t: TableRef) -> &str {
        match t {
            TableRef::Scope(i) => &self.scopes[i].name,
            TableRef::Entity(i) => &self.entities[i].name,
            TableRef::Component(i) => &self.components[i].name,
            TableRef::Tag(i) => &self.tags[i].name,
        }
    }

    pub fn table_visibility(&self, t: TableRef) -> Visibility {
        match t {
            TableRef::Scope(_) => Visibility::Synced,
            TableRef::Entity(i) => match self.entities[i].tier {
                StorageTier::Synced => Visibility::Synced,
                StorageTier::Server => Visibility::ServerOnly,
            },
            TableRef::Component(i) => match self.components[i].tier {
                StorageTier::Synced => Visibility::Synced,
                StorageTier::Server => Visibility::ServerOnly,
            },
            TableRef::Tag(i) => match self.tags[i].tier {
                TagTier::Synced => Visibility::Synced,
                TagTier::Client => Visibility::ClientOnly,
            },
        }
    }

    pub fn table_columns(&self, t: TableRef) -> &[ColumnInfo] {
        match t {
            TableRef::Scope(i) => &self.scopes[i].columns,
            TableRef::Entity(i) => &self.entities[i].columns,
            TableRef::Component(i) => &self.components[i].columns,
            TableRef::Tag(_) => &[],
        }
    }

    pub fn table_ty(&self, t: TableRef) -> Ty {
        match t {
            TableRef::Scope(i) => Ty::Scope(i),
            TableRef::Entity(i) => Ty::Entity(i),
            TableRef::Component(i) => Ty::Component(i),
            TableRef::Tag(i) => Ty::TagRef(i),
        }
    }
}

/// Returns true for the 25 compile-time-only built-in names (`Color`, `Public`, `Any`, `Route`, and 21 enums).
pub fn is_compile_time_builtin(name: &str) -> bool {
    matches!(
        name,
        "Color"
            | "Public"
            | "Any"
            | "Route"
            | "Action"
            | "State"
            | "Media"
            | "Nulls"
            | "Layout"
            | "Align"
            | "Justify"
            | "TextAlign"
            | "Weight"
            | "Size"
            | "FontSize"
            | "Line"
            | "Paper"
            | "Font"
            | "InputKind"
            | "ImgLoading"
            | "ObjectFit"
            | "Overflow"
            | "WhiteSpace"
            | "Key"
            | "KeyMod"
    )
}

/// Returns true for every reserved `PascalCase` built-in name across all declaration kinds.
/// Built-in HTML view elements live in a separate view-element namespace and collide only with `view` names.
pub fn is_reserved_pascal_name(name: &str) -> bool {
    matches!(
        name,
        "Int"
            | "Float"
            | "Bool"
            | "String"
            | "Instant"
            | "OrderKey"
            | "Unit"
            | "Viewer"
            | "Id"
            | "Map"
            | "Regex"
            | "RegexMatch"
            | "Option"
            | "Result"
            | "Stamped"
            | "Routes"
            | "Theme"
            | "Password"
            | "Session"
            | "Some"
            | "None"
            | "Ok"
            | "Error"
    ) || is_compile_time_builtin(name)
}
