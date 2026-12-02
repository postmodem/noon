//! NIR: the lowered, typed, first-order Noon IR that defines run-time behavior.
//!
//! A program is a set of monomorphic functions plus static tables. Every
//! expression node carries its type, every operation names its exact
//! semantics, and every effect is an explicit node with a static operand.
//! NIR has no closures and no reference cells: block arguments to built-in
//! combinators are loops, and values have value semantics.

use std::collections::HashMap;

use crate::source::Span;
use crate::tir::TableRef;

pub type FnId = usize;
pub type LocalId = usize;

/// How a row value is laid out.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub enum RowShape {
    /// A row read whole from the client store or the host, columns by name.
    Hydrated,
}

#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub enum Type {
    Unit,
    Int,
    Float,
    Bool,
    String,
    Instant,
    OrderKey,
    Id(TableRef),
    Option(Box<Type>),
    Result(Box<Type>, Box<Type>),
    Stamped(Box<Type>),
    List(Box<Type>),
    Map(Box<Type>, Box<Type>),
    /// Named tuple; fields in declaration order.
    Tuple(Vec<(String, Type)>),
    Struct(usize),
    Enum(usize),
    Regex,
    RegexMatch,
    Row {
        table: TableRef,
        shape: RowShape,
    },
    /// The signed-in user as seen by policies.
    Viewer,
    /// A route URL built by `Routes.<View>`.
    Route,
    /// The type of an expression that never produces a value.
    Never,
}

impl Type {
    pub fn row(table: TableRef) -> Type {
        Type::Row {
            table,
            shape: RowShape::Hydrated,
        }
    }

    pub fn list_elem(&self) -> &Type {
        match self {
            Type::List(t) => t,
            other => panic!("not a list type: {other:?}"),
        }
    }

    pub fn option_inner(&self) -> &Type {
        match self {
            Type::Option(t) => t,
            other => panic!("not an option type: {other:?}"),
        }
    }
}

/// A compile-time value. `Instant`, `Id`, `OrderKey`, and `Route` values are
/// `Int`/`Str` values whose meaning comes from their type.
#[derive(Clone, Debug)]
pub enum Value {
    Unit,
    Int(i64),
    Float(f64),
    Bool(bool),
    Str(String),
    None,
    Some(Box<Value>),
    Ok(Box<Value>),
    Err(Box<Value>),
    Pending,
    Confirmed(Box<Value>),
    List(Vec<Value>),
    /// Entries in canonical key order.
    Map(Vec<(Value, Value)>),
    /// Named tuple or struct fields in declaration order.
    Record(Vec<Value>),
    /// Enum variant index and its payload fields in declaration order.
    Variant(usize, Vec<Value>),
    /// A row; only the differential harness supplies row values.
    #[cfg_attr(not(test), allow(dead_code))]
    Row(Box<RowValue>),
    /// Index into the program's compiled regex table.
    Regex(usize),
    RegexMatch {
        text: String,
        start: i64,
        end: i64,
        groups: Vec<Option<String>>,
    },
}

/// A hydrated row: its id, readable columns, and the attachments a store row
/// carries (components and tags).
#[derive(Clone, Debug)]
#[cfg_attr(not(test), allow(dead_code))]
pub struct RowValue {
    pub table: TableRef,
    pub id: String,
    pub scope: Option<String>,
    /// Column values; a `stamped` column holds `None` while pending.
    pub cols: Vec<(String, Value)>,
    pub comps: Vec<(usize, Option<RowValue>)>,
    pub tags: Vec<(usize, bool)>,
}

impl RowValue {
    pub fn col(&self, name: &str) -> Option<&Value> {
        self.cols.iter().find(|(n, _)| n == name).map(|(_, v)| v)
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum CmpOp {
    Lt,
    Le,
    Gt,
    Ge,
}

/// The ordering an order comparison uses.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum CmpKind {
    /// `Int` and `Instant`.
    Int,
    Float,
    /// `String` and `OrderKey`: Unicode code-point order.
    Str,
}

/// Equality, one comparator per type.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub enum EqKind {
    /// `Int`, `Float`, `Bool`, `String`, unit enums, `Id`, `Instant`, `OrderKey`, `Unit`.
    Scalar,
    /// Row identity (`id`).
    Row,
    Struct(usize),
    Enum(usize),
    List(Type),
    Tuple(Type),
    Option(Type),
    Result(Type),
    Stamped(Type),
    Map(Type),
    RegexMatch,
}

/// How a value of a printable type becomes text.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum TextKind {
    /// `Int` and `Instant`: decimal digits.
    Int,
    /// ECMAScript `Number::toString`.
    Float,
    Bool,
    /// `String`, `Id`, `OrderKey`: the text itself.
    Str,
    /// A unit enum: the variant name.
    UnitEnum(usize),
}

#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub enum Op {
    // Int: checked 53-bit.
    IntAdd,
    IntSub,
    IntMul,
    IntDiv,
    IntRem,
    IntNeg,
    IntAbs,
    IntMin,
    IntMax,
    IntToFloat,
    // Float: canonical `-0.0`, non-finite results trap.
    FloatAdd,
    FloatSub,
    FloatMul,
    FloatDiv,
    FloatRem,
    FloatNeg,
    FloatAbs,
    FloatMin,
    FloatMax,
    FloatTrunc,
    FloatFloor,
    FloatCeil,
    /// Half away from zero.
    FloatRound,
    Not,
    Cmp(CmpKind, CmpOp),
    Eq(EqKind),
    Ne(EqKind),
    // Text.
    ToText(TextKind),
    StrConcat,
    StrLen,
    StrSlice,
    StrIndexOf,
    StrContains,
    StrStartsWith,
    StrEndsWith,
    StrSplit,
    StrReplace,
    StrLower,
    StrUpper,
    StrTrim,
    StrParseInt,
    StrParseFloat,
    ListJoin,
    // Constructors and projections.
    OptSome,
    OptIsSome,
    /// The payload of a `Some` (only reached after `OptIsSome`).
    OptPayload,
    ResultOk,
    ResultErr,
    ResultPayload,
    StampedPending,
    StampedConfirmed,
    StampedPayload,
    MakeTuple,
    TupleField(usize),
    MakeStruct(usize),
    StructField(usize, usize),
    /// `(enum, variant)` with payload fields as operands.
    MakeVariant(usize, usize),
    VariantField(usize, usize, usize),
    RowField(String),
    /// A `stamped` column read as `Stamped<T>`.
    RowStamped(String),
    RowId,
    RowScope,
    // Lists.
    MakeList,
    ListLen,
    ListGet,
    ListSlice,
    ListFirst,
    ListLast,
    ListContains(EqKind),
    /// `(items, keys, desc)`: stable sort of `items` by the parallel `keys`
    /// (of type `key` or `Option<key>`); `None` keys sort last unless
    /// `nulls_first`, independent of `desc`.
    ListSortByKeys {
        key: Type,
        nulls_first: bool,
    },
    /// `(items, keys_1, ..., keys_n)`: stable sort of `items` by the parallel
    /// key lists in order; per key, a `None` sorts last unless `nulls_first`,
    /// independent of `desc`.
    ListSortMulti(Vec<SortKey>),
    /// `(items, keys)`: group `items` by the parallel `keys` into `Map<K, [T]>`.
    ListGroupByKeys,
    /// A `.limit` count: traps `InvalidLimit` when negative.
    CheckLimit,
    /// An `.offset` count: traps `InvalidOffset` when negative.
    CheckOffset,
    // Maps.
    MapEmpty,
    MapGet,
    MapHas,
    MapLen,
    MapKeys,
    MapValues,
    MapEntries,
    // OrderKey.
    OrderKeyFirst,
    OrderKeyAfter,
    OrderKeyBefore,
    OrderKeyBetween,
    // Regex by compiled program id.
    RegexProgram(usize),
    RegexTest,
    RegexFind,
    RegexFindAll,
    RegexReplace,
    MatchText,
    MatchStart,
    MatchEnd,
    MatchGroup,
    /// `Routes.<View>(args)` for route index `i`.
    RouteUrl(usize),
    InstantToMs,
    /// The signed-in user's id.
    ViewerId,
    /// A column of the signed-in user's row.
    ViewerField(String),
}

/// One key of `Op::ListSortMulti`: the key type (`T` of `T` or `Option<T>`).
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct SortKey {
    pub ty: Type,
    pub desc: bool,
    pub nulls_first: bool,
}

/// An effect with its static operand.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub enum Effect {
    /// The transaction or handler instant.
    Now,
    /// A UUIDv7 from the instant and the host RNG.
    NextId,
    StoreGetRow {
        table: TableRef,
        bang: bool,
    },
    CompGet(usize),
    TagHas(usize),
    ViewerCurrent,
    DeriveCall(usize),
    QueryCall(usize),
    ResourceRead {
        resource: usize,
        field: String,
    },
    ActionPending(usize),
    TagAdd(usize),
    TagRemove(usize),
    TagClear(usize),
    ResourceWrite {
        resource: usize,
        field: String,
    },
    /// `run Mutation(...)`; operands in `keys` order.
    Enqueue {
        mutation: usize,
        keys: Vec<String>,
    },
    /// `call Action(...)`; operands in `keys` order.
    CallAction {
        action: usize,
        keys: Vec<String>,
    },
    Navigate,
    /// An inline relational chain (a relational query evaluated over the
    /// store or the host), identified by its source span, with the named
    /// locals visible where it appears.
    RelQuery {
        span: Span,
        env: Vec<LocalId>,
    },
    /// A write to `table` (an entity, scope, component, or synced tag).
    /// Operands: `Insert` into an entity or scope: `id`, `_scope` when the
    /// table is scoped, then the values of `cols`; `Insert` into a component
    /// (an upsert) or a tag: the target row or id, then the values of `cols`;
    /// `Update`: the target row or id, then the values of `cols`; `Delete`:
    /// the target row or id.
    RowWrite {
        table: TableRef,
        kind: WriteKind,
        cols: Vec<String>,
    },
    /// `ensure T(...)` at `span` (whose lookup the checker recorded); operands
    /// are the values of `cols`, the named arguments and defaulted columns.
    EnsureRow {
        span: Span,
        table: TableRef,
        cols: Vec<String>,
    },
    /// `apply Seed(...)`; operands in parameter order.
    SeedCall(usize),
    /// `Id.named(label)` for `table`.
    NamedId(Option<TableRef>),
    /// `Password.hash(text)`: a suspension point.
    PasswordHash,
    /// `Password.verify(plaintext, hash)`: a suspension point.
    PasswordVerify,
    Session(SessionOp),
    /// A `predicate` call; operands in parameter order.
    PredicateCall(usize),
}

/// What a row write does.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum WriteKind {
    Insert,
    Update,
    Delete,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum SessionOp {
    Create,
    Revoke,
    RevokeAll,
}

#[derive(Clone, Debug)]
pub struct Expr {
    pub ty: Type,
    pub kind: ExprKind,
}

#[derive(Clone, Debug)]
pub enum ExprKind {
    Lit(Value),
    Local(LocalId),
    ConstRef(usize),
    Op(Op, Vec<Expr>),
    /// Short-circuit `&&`.
    And(Box<Expr>, Box<Expr>),
    /// Short-circuit `||`.
    Or(Box<Expr>, Box<Expr>),
    /// Lazy conditional.
    Cond(Box<Expr>, Box<Expr>, Box<Expr>),
    Call(FnId, Vec<Expr>),
    Effect(Effect, Vec<Expr>),
}

impl Expr {
    pub fn new(ty: Type, kind: ExprKind) -> Expr {
        Expr { ty, kind }
    }

    pub fn lit(ty: Type, v: Value) -> Expr {
        Expr::new(ty, ExprKind::Lit(v))
    }

    pub fn op(ty: Type, op: Op, args: Vec<Expr>) -> Expr {
        Expr::new(ty, ExprKind::Op(op, args))
    }

    pub fn local(ty: Type, id: LocalId) -> Expr {
        Expr::new(ty, ExprKind::Local(id))
    }

    pub fn as_lit(&self) -> Option<&Value> {
        match &self.kind {
            ExprKind::Lit(v) => Some(v),
            _ => None,
        }
    }
}

#[derive(Clone, Debug, PartialEq)]
pub enum Pat {
    Wildcard,
    Bool(bool),
    Int(i64),
    Str(String),
    None,
    Some,
    Ok,
    Err,
    /// Variant index of the subject's enum.
    Variant(usize),
    Pending,
    Confirmed,
}

#[derive(Clone, Debug)]
pub struct Arm {
    pub pats: Vec<Pat>,
    pub body: Vec<Stmt>,
}

#[derive(Clone, Debug)]
pub enum Stmt {
    /// Declares a local without a value; a later `Assign` gives it one.
    Decl(LocalId),
    Let(LocalId, Expr),
    Assign(LocalId, Expr),
    If(Expr, Vec<Stmt>, Vec<Stmt>),
    Switch {
        subject: LocalId,
        arms: Vec<Arm>,
        default: Option<Vec<Stmt>>,
    },
    /// Bounded loop over a list's elements.
    For {
        var: LocalId,
        list: Expr,
        body: Vec<Stmt>,
    },
    While(Expr, Vec<Stmt>),
    Break,
    Next,
    Return(Option<Expr>),
    Trap(&'static str),
    Expr(Expr),
    /// `local.push(value)`; `owned` mutates in place, otherwise the local
    /// first takes a copy of its list.
    ListPush {
        local: LocalId,
        value: Expr,
        owned: bool,
    },
    /// `local.set(key, value)`; `owned` mutates in place, otherwise the local
    /// first takes a copy of its map.
    MapSet {
        local: LocalId,
        key: Expr,
        value: Expr,
        owned: bool,
    },
    MapRemove {
        local: LocalId,
        key: Expr,
        owned: bool,
    },
}

#[derive(Clone, Debug)]
pub struct Local {
    pub name: String,
    pub ty: Type,
    pub mutable: bool,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum FnOrigin {
    Def(usize),
    ClientDef(usize),
    ComputeDerive(usize),
    Style(usize),
    ConstInit(usize),
    Mutation(usize),
    ServerAction(usize),
    Seed(usize),
    Query(usize),
    Predicate(usize),
    /// A server relational derive body.
    RelDerive(usize),
    /// The stages of a relational chain evaluated over given rows.
    RelEval,
    /// A piece of code lowered where it is emitted: a view hole, an event
    /// handler, a policy rule, a relational stage, or a migration backfill.
    Fragment,
}

#[derive(Clone, Debug)]
#[cfg_attr(not(test), allow(dead_code))]
pub struct Function {
    pub name: String,
    pub origin: FnOrigin,
    pub params: Vec<LocalId>,
    pub locals: Vec<Local>,
    pub ret: Type,
    pub body: Vec<Stmt>,
}

/// A top-level constant: its initializer function and folded value.
#[derive(Clone, Debug)]
pub struct ConstEntry {
    pub name: String,
    pub ty: Type,
    pub init: FnId,
    pub value: Option<Value>,
}

/// A style's class resolution.
#[derive(Clone, Debug)]
pub enum StyleClasses {
    /// Folded class string of a zero-parameter style.
    Fixed(String),
    /// Folded classes for every combination of `Bool` and unit-enum
    /// parameters, indexed in mixed radix with the first parameter most
    /// significant (`Bool`: `false` = 0; enums: variant index).
    Table(Vec<String>),
    /// Not folded: emitted from the style function.
    Dynamic,
}

#[derive(Clone, Debug)]
pub struct StyleEntry {
    pub name: String,
    pub func: FnId,
    pub classes: StyleClasses,
}

#[derive(Clone, Debug, Default)]
pub struct NirProgram {
    pub functions: Vec<Function>,
    pub consts: Vec<ConstEntry>,
    pub styles: Vec<StyleEntry>,
    pub def_fns: HashMap<usize, FnId>,
    pub derive_fns: HashMap<usize, FnId>,
    pub style_by_name: HashMap<String, usize>,
    pub mutation_fns: HashMap<usize, FnId>,
    pub action_fns: HashMap<usize, FnId>,
    pub seed_fns: HashMap<usize, FnId>,
    pub query_fns: HashMap<usize, FnId>,
    pub predicate_fns: HashMap<usize, FnId>,
    /// Server evaluators of relational derives that read only synced data.
    pub rel_derive_fns: HashMap<usize, FnId>,
    /// What each `def` result shares with its parameters (ownership pass).
    pub ret_shares: HashMap<FnId, crate::nir_own::RetShare>,
}
