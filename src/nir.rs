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
    /// The list without its repeated elements, keeping the first of each.
    ListDistinct,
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
    ViewerRequired,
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
    /// Bounded loop over a list's elements; `span` is the source loop or
    /// combinator call it lowers, when there is one.
    For {
        var: LocalId,
        list: Expr,
        body: Vec<Stmt>,
        span: Option<Span>,
    },
    /// A `while` loop and its source span.
    While(Expr, Vec<Stmt>, Option<Span>),
    Break,
    Next,
    Return(Option<Expr>),
    /// `return commit Error(...)` in a `server action` (commit transaction instead of rolling back).
    ReturnCommit(Expr),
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
    ServerDef(usize),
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

pub type SlotId = usize;

/// A view lowered to a template: static markup and dynamic holes in document
/// order, plus one slot per dynamic part with the state it reads.
#[derive(Clone, Debug)]
#[allow(dead_code)]
pub struct ViewTemplate {
    pub name: String,
    pub params: Vec<(String, Type)>,
    pub nodes: Vec<TNode>,
    pub slots: Vec<Slot>,
}

/// A dynamic part of a template.
#[derive(Clone, Debug)]
#[allow(dead_code)]
pub struct Slot {
    pub kind: SlotKind,
    /// What the slot reads, by source, in canonical order.
    pub deps: Vec<Dep>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum SlotKind {
    Text,
    Attr(&'static str),
    Class,
    Value,
    Disabled,
    Region,
    List,
    Child,
    Local,
}

/// One source a slot reads and the columns or fields it reads from it.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Dep {
    pub source: DepSource,
    /// Columns or fields read; empty with `whole` when the value is used whole.
    pub cols: Vec<String>,
    pub whole: bool,
}

#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum DepSource {
    Table(TableRef),
    Derive(usize),
    Query(usize),
    ClientTag(usize),
    Resource(usize),
    Viewer,
    ActionPending(usize),
    /// A view parameter.
    Param(String),
    /// A view-body binding, loop variable, or pattern binding.
    Local(String),
}

/// A template node. Dynamic values are fragment functions whose parameters
/// are the names in scope where they appear.
#[derive(Clone, Debug)]
#[allow(dead_code)]
pub enum TNode {
    /// Markup known at compile time, already escaped.
    Static(String),
    /// A text node's value.
    Text {
        slot: SlotId,
        value: Function,
    },
    /// A view-body binding `name = value`.
    Local {
        slot: SlotId,
        name: String,
        mutable: bool,
        value: Function,
    },
    Element(Box<TElement>),
    /// A conditional range; `marker` when its end is marked with an empty
    /// comment in SSR markup.
    Region {
        slot: SlotId,
        region: Region,
        marker: bool,
    },
    /// A repeated range, always ending with an empty comment in SSR markup.
    List {
        slot: SlotId,
        list: Box<TList>,
    },
    /// A child view instance; arguments in parameter order.
    Child {
        slot: SlotId,
        view: String,
        args: Vec<Option<Function>>,
    },
    /// A declarative keyboard shortcut (`on_key`); emits no DOM nodes.
    KeyBind(TKeyBind),
}

/// A declarative keyboard shortcut lowered into a view template.
#[derive(Clone, Debug)]
pub struct TKeyBind {
    pub key: String,
    pub is_char: bool,
    pub ctrl: bool,
    pub alt: bool,
    pub shift: bool,
    pub meta: bool,
    pub handler: THandler,
}

#[derive(Clone, Debug)]
pub enum Region {
    If {
        cond: Function,
        negate: bool,
        then_nodes: Vec<TNode>,
        else_nodes: Vec<TNode>,
    },
    Case {
        subject: Function,
        arms: Vec<TArm>,
        default: Option<Vec<TNode>>,
        /// Whether the arms' patterns cover every value of the subject.
        exhaustive: bool,
    },
}

/// A `case` arm: its patterns, the names its single pattern binds (name,
/// type, and the projection of the subject), and its nodes.
#[derive(Clone, Debug)]
pub struct TArm {
    pub pats: Vec<Pat>,
    pub bindings: Vec<(String, Type, Op)>,
    pub nodes: Vec<TNode>,
}

#[derive(Clone, Debug)]
#[allow(dead_code)]
pub enum TList {
    /// `.each`: `var` is `None` for `_`.
    Each {
        list: Function,
        var: Option<String>,
        key: Option<(String, Function)>,
        body: Vec<TNode>,
    },
    /// `every Entity, Components..., in:, with:, without:, order:`.
    Every {
        entity: usize,
        components: Vec<usize>,
        scope: Option<Function>,
        with: Vec<TableRef>,
        without: Vec<TableRef>,
        order: Option<(String, Function)>,
        bindings: Vec<Option<String>>,
        body: Vec<TNode>,
    },
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum LinkKind {
    Internal,
    InternalNewTab,
    External,
}

impl LinkKind {
    pub fn as_str(self) -> &'static str {
        match self {
            LinkKind::Internal => "internal",
            LinkKind::InternalNewTab => "internal_new_tab",
            LinkKind::External => "external",
        }
    }
}

#[derive(Clone, Debug)]
#[allow(dead_code)]
pub struct TElement {
    pub tag: &'static str,
    pub class: TClass,
    /// Attributes after `class`, in markup order.
    pub attrs: Vec<TAttr>,
    /// Event types with handlers.
    pub events: Vec<&'static str>,
    /// Event handlers on this element.
    pub handlers: Vec<THandler>,
    /// Link classification for `<a>` elements, used by client navigation and `noon drive`.
    pub link_kind: Option<LinkKind>,
    /// Controlled value slot for `<select>` elements (not emitted as an HTML attribute).
    pub select_value: Option<(SlotId, Function)>,
    /// Direct close-request handler (`on_close:`) for `<dialog>` elements (not delegated).
    pub dialog_close: Option<THandler>,
    pub content: TContent,
}

/// An event handler: its event type, source expression, and the names in
/// scope where it appears with their types.
#[derive(Clone, Debug)]
pub struct THandler {
    pub event: &'static str,
    pub expr: crate::ast::Expr,
    pub env: Vec<(String, crate::tir::Ty)>,
}

#[derive(Clone, Debug)]
#[allow(dead_code)]
pub enum TClass {
    None,
    /// A folded class string.
    Static(String),
    /// `prefix` classes plus a parameterized style's class.
    Style {
        slot: SlotId,
        prefix: String,
        style: usize,
        args: Vec<Function>,
    },
}

#[derive(Clone, Debug)]
#[allow(dead_code)]
pub enum TAttr {
    /// An attribute with a value known at compile time (unescaped).
    Static(&'static str, String),
    Dynamic {
        slot: SlotId,
        name: &'static str,
        value: Function,
    },
    /// `disabled` when `cond` holds.
    Disabled { slot: SlotId, cond: Function },
    /// Dynamic `Img(src:)`: emits `src` only when `safeUrl(value, "image")` holds.
    SafeImgSrc { slot: SlotId, value: Function },
    /// Dynamic `Link(href:)`: emits `href`, optional `target="_blank"`, and
    /// `rel="noopener noreferrer"` only when `safeUrl(value, "link")` holds.
    SafeLinkHref {
        slot: SlotId,
        value: Function,
        new_tab: bool,
    },
}

#[derive(Clone, Debug)]
#[allow(dead_code)]
pub enum TContent {
    /// A void element (`input`).
    Void,
    Children(Vec<TNode>),
    /// A `textarea` and its value slot.
    TextArea {
        slot: SlotId,
        value: Option<Function>,
    },
}

#[derive(Clone, Debug, Default)]
pub struct NirProgram {
    /// View templates by view name.
    pub views: Vec<ViewTemplate>,
    /// Templates of route `not_found` blocks, by route index.
    pub not_found: HashMap<usize, ViewTemplate>,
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
    /// Each policy rule's condition over the viewer, the target row, and a
    /// server action's arguments, by `(policy target, rule index)`.
    pub rule_fns: HashMap<(crate::tir::PolicyTarget, usize), FnId>,
}

/// The kind of declaration that owns server statements, in statement-table
/// order.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub enum OwnerKind {
    /// Transaction control, the viewer statement, session and client rows.
    System,
    Route,
    Mutation,
    ServerAction,
    Query,
    Derive,
    Predicate,
    Def,
    Policy,
    Seed,
    /// Mutation and server action reply frames for the writer's route.
    Reply,
}

/// Where an unbounded loop is: its source span, and the function it is in
/// for a loop the compiler made without one.
#[derive(Clone, Debug, PartialEq)]
pub struct LoopAt {
    pub span: Option<Span>,
    pub func: String,
    /// The route slice (1-based) whose rows each run a row-by-row policy
    /// question.
    pub row_by_row_slice: Option<usize>,
}

/// The statements a piece of server code runs, as a tree over its control
/// flow. `Stmt` names a statement-table id.
#[derive(Clone, Debug, PartialEq)]
pub enum CountNode {
    Stmt(usize),
    Seq(Vec<CountNode>),
    /// Exactly one of the branches runs.
    Alt(Vec<CountNode>),
    /// The body runs once per element of a list parameter.
    LoopParam(String, Box<CountNode>),
    /// The body runs an unknown number of times; the location is printed.
    LoopUnbounded(LoopAt, Box<CountNode>),
    /// The statements of another owner's code.
    Call(OwnerKind, String),
    /// The rest of the enclosing function body does not run (a `return` or
    /// a trap).
    Exit,
    /// A function body: an `Exit` in it ends the body, not the code around it.
    Body(Box<CountNode>),
    /// A server action needs its write transaction: `BEGIN IMMEDIATE` and
    /// `COMMIT` the first time on a path, plus the session check when the
    /// action suspended before.
    TxOpen,
    /// A server action suspends (`Password.*`).
    Await,
    /// A `Session.*` call: its `noon_sessions` statements (a request starts
    /// signed in). `true` when the user `Session.revoke_all` names is the
    /// viewer.
    Session(SessionOp, bool),
}

/// Which statements a count includes.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum CountPart {
    Total,
    /// The statements a server action's write transaction adds.
    Transaction,
    /// Every other statement.
    Body,
}

/// A server action's write-transaction state on a path.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
struct TxState {
    open: bool,
    awaited: bool,
    /// The request's session token was deleted.
    no_token: bool,
}

/// The paths through a count-tree node: those that go on and those that end
/// the body, by transaction state.
#[derive(Clone, Debug, Default)]
struct Paths {
    cont: Vec<(TxState, CountForm)>,
    exit: Vec<(TxState, CountForm)>,
}

impl Paths {
    fn go(st: TxState, f: CountForm) -> Paths {
        Paths {
            cont: vec![(st, f)],
            exit: Vec::new(),
        }
    }

    /// The same paths entered in state `st` (for a node that keeps the state).
    fn with_state(&self, st: TxState) -> Paths {
        let mut out = Paths::default();
        for (_, f) in &self.cont {
            add(&mut out.cont, st, f.clone());
        }
        for (_, f) in &self.exit {
            add(&mut out.exit, st, f.clone());
        }
        out
    }
}

/// Adds a path in state `st`, joining it with the paths already in that state.
fn add(paths: &mut Vec<(TxState, CountForm)>, st: TxState, f: CountForm) {
    match paths.iter_mut().find(|(s, _)| *s == st) {
        Some(e) => e.1 = join(vec![e.1.clone(), f]),
        None => paths.push((st, f)),
    }
}

/// The count of exactly one of several paths: exact only when every path
/// runs the same statements.
fn join(forms: Vec<CountForm>) -> CountForm {
    let mut out = CountForm::stmts(0);
    out.base = forms.iter().map(|f| f.base).max().unwrap_or(0);
    out.exact = forms
        .iter()
        .all(|f| f.exact && f.base == out.base && f.run == forms[0].run);
    if out.exact
        && let Some(f) = forms.first()
    {
        out.run = f.run.clone();
    }
    for f in &forms {
        for (p, k) in &f.per_param {
            match out.per_param.iter_mut().find(|(q, _)| q == p) {
                Some(e) => e.1 = e.1.max(*k),
                None => out.per_param.push((p.clone(), *k)),
            }
        }
        if out.unbounded.is_none() {
            out.unbounded = f.unbounded.clone();
        }
    }
    out
}

impl CountNode {
    /// The same tree with statement indices mapped through `id_of`.
    pub fn renumber(&self, id_of: &[usize]) -> CountNode {
        match self {
            CountNode::Stmt(k) => CountNode::Stmt(id_of[*k]),
            CountNode::Seq(xs) => CountNode::Seq(xs.iter().map(|x| x.renumber(id_of)).collect()),
            CountNode::Alt(xs) => CountNode::Alt(xs.iter().map(|x| x.renumber(id_of)).collect()),
            CountNode::LoopParam(p, b) => {
                CountNode::LoopParam(p.clone(), Box::new(b.renumber(id_of)))
            }
            CountNode::LoopUnbounded(l, b) => {
                CountNode::LoopUnbounded(l.clone(), Box::new(b.renumber(id_of)))
            }
            CountNode::Call(k, n) => CountNode::Call(*k, n.clone()),
            CountNode::Body(b) => CountNode::Body(Box::new(b.renumber(id_of))),
            other => other.clone(),
        }
    }

    /// Whether the node holds transaction bookkeeping of a server action.
    fn has_tx(&self) -> bool {
        match self {
            CountNode::TxOpen | CountNode::Await | CountNode::Session(..) => true,
            CountNode::Seq(xs) | CountNode::Alt(xs) => xs.iter().any(CountNode::has_tx),
            CountNode::LoopParam(_, b) | CountNode::LoopUnbounded(_, b) | CountNode::Body(b) => {
                b.has_tx()
            }
            _ => false,
        }
    }
}

/// The plan-driven server: the statement table in id order and the count
/// tree of every statement owner (route loads, mutations, server actions,
/// and the queries, derives, predicates, and defs they call).
#[derive(Clone, Debug, Default)]
pub struct ServerPlan {
    pub stmts: Vec<String>,
    pub trees: Vec<((OwnerKind, String), CountNode)>,
    /// The auth table columns the viewer statement selects, `id` first.
    pub viewer_cols: Vec<String>,
    /// The viewer columns sent to the client (`viewer_cols` without
    /// `server` columns).
    pub viewer_wire: Vec<String>,
    /// The auth table whose read policy the viewer load decides with the
    /// general definition (its policy statements run once per load).
    pub viewer_policy: Option<String>,
    /// The term of each statement, in id order.
    pub entries: Vec<crate::sqlterm::Entry>,
    /// The JavaScript policy decisions.
    pub decisions: Vec<crate::sqlterm::Decision>,
    /// The `(table, action)` questions decided with the general definition.
    pub general: Vec<(String, crate::ast::PolicyAction)>,
    /// Loop spans printed as `file:line:col` (filled by `locate`).
    pub locs: Vec<(Span, String)>,
}

/// A statement count: exact, an upper bound, a bound in the length of list
/// parameters, or unbounded.
#[derive(Clone, Debug, Default, PartialEq)]
pub struct CountForm {
    /// Statements every path runs (`exact`) or the most any path runs.
    pub base: usize,
    pub exact: bool,
    /// `k * len(param)` terms in order of first appearance.
    pub per_param: Vec<(String, usize)>,
    /// The loop that makes the count unbounded.
    pub unbounded: Option<String>,
    /// The statements an exact count runs, in order: statement-table ids,
    /// or one of the `RUN_*` markers for statements outside the table's
    /// owner code. Empty when the count is not exact.
    run: Vec<usize>,
}

/// A statement counted without naming it (the viewer, the envelope).
const RUN_ANY: usize = usize::MAX;
/// A server action's `BEGIN IMMEDIATE`, `COMMIT`, and session recheck.
const RUN_TX_BEGIN: usize = usize::MAX - 1;
const RUN_TX_COMMIT: usize = usize::MAX - 2;
const RUN_TX_RECHECK: usize = usize::MAX - 3;
/// `noon_sessions` statements.
const RUN_SESSION_INSERT: usize = usize::MAX - 4;
const RUN_SESSION_DELETE: usize = usize::MAX - 5;
const RUN_SESSION_DELETE_ALL: usize = usize::MAX - 6;

impl CountForm {
    pub fn stmts(n: usize) -> CountForm {
        CountForm::running(vec![RUN_ANY; n])
    }

    /// An exact count of the statements `run` names.
    fn running(run: Vec<usize>) -> CountForm {
        CountForm {
            base: run.len(),
            exact: true,
            run,
            ..CountForm::default()
        }
    }

    pub fn then(mut self, o: CountForm) -> CountForm {
        self.base += o.base;
        self.exact &= o.exact;
        if self.exact {
            self.run.extend(o.run);
        } else {
            self.run.clear();
        }
        for (p, k) in o.per_param {
            match self.per_param.iter_mut().find(|(q, _)| *q == p) {
                Some(e) => e.1 += k,
                None => self.per_param.push((p, k)),
            }
        }
        self.unbounded = self.unbounded.or(o.unbounded);
        self
    }

    /// Adds `n` statements every path runs (the viewer, the envelope).
    #[cfg(test)]
    pub fn plus(self, n: usize) -> CountForm {
        self.then(CountForm::stmts(n))
    }
}

impl std::fmt::Display for CountForm {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        if let Some(l) = &self.unbounded {
            return write!(f, "unbounded ({l})");
        }
        let mut terms = Vec::new();
        if self.base > 0 || self.per_param.is_empty() {
            terms.push(self.base.to_string());
        }
        for (p, k) in &self.per_param {
            terms.push(format!("{k}*len({p})"));
        }
        let s = terms.join(" + ");
        if self.exact && self.per_param.is_empty() {
            write!(f, "{s}")
        } else {
            write!(f, "at most {s}")
        }
    }
}

impl ServerPlan {
    /// Names every loop span of the count trees as `file:line:col`, with the
    /// file named as diagnostics name it.
    pub fn locate(&mut self, sources: &crate::source::SourceMap) {
        fn spans(n: &CountNode, out: &mut Vec<Span>) {
            match n {
                CountNode::Stmt(_)
                | CountNode::Call(..)
                | CountNode::Exit
                | CountNode::TxOpen
                | CountNode::Await
                | CountNode::Session(..) => {}
                CountNode::Seq(xs) | CountNode::Alt(xs) => {
                    for x in xs {
                        spans(x, out);
                    }
                }
                CountNode::LoopParam(_, b) | CountNode::Body(b) => spans(b, out),
                CountNode::LoopUnbounded(l, b) => {
                    if let Some(s) = l.span {
                        out.push(s);
                    }
                    spans(b, out);
                }
            }
        }
        let mut all = Vec::new();
        for (_, t) in &self.trees {
            spans(t, &mut all);
        }
        for s in all {
            if self.locs.iter().any(|(x, _)| *x == s) {
                continue;
            }
            let file = sources.file(s.file);
            let (line, col) = file.line_col(s.start);
            self.locs.push((s, format!("{}:{line}:{col}", file.name)));
        }
    }

    /// What makes a loop unbounded: `loop at file:line:col` once located
    /// (else its function), or the route slice whose rows run a row-by-row
    /// policy question.
    fn loop_location(&self, l: &LoopAt) -> String {
        if let Some(n) = l.row_by_row_slice {
            return format!("row-by-row policy on slice {n}");
        }
        let at = l
            .span
            .and_then(|s| self.locs.iter().find(|(x, _)| *x == s))
            .map(|(_, t)| t.clone())
            .unwrap_or_else(|| l.func.clone());
        format!("loop at {at}")
    }

    pub fn tree(&self, kind: OwnerKind, name: &str) -> Option<&CountNode> {
        self.trees
            .iter()
            .find(|((k, n), _)| *k == kind && n == name)
            .map(|(_, t)| t)
    }

    /// The statements `kind name` runs, with the code it calls: the most any
    /// path runs (a path ends at a `return`).
    pub fn count(&self, kind: OwnerKind, name: &str) -> CountForm {
        self.count_part(kind, name, CountPart::Total)
    }

    /// One part of `count`: every statement, only the statements a server
    /// action's write transaction adds (`BEGIN IMMEDIATE`, `COMMIT`, the
    /// session check, and `noon_sessions` statements), or only the others.
    pub fn count_part(&self, kind: OwnerKind, name: &str, part: CountPart) -> CountForm {
        match self.tree(kind, name) {
            Some(t) => self.total(t, part, &mut Vec::new()),
            None => CountForm::stmts(0),
        }
    }

    /// The statements of the viewer load: the viewer statement, and the
    /// auth table's policy statements when its read policy is decided row
    /// by row.
    pub fn viewer_form(&self, has_auth: bool) -> CountForm {
        let base = CountForm::stmts(usize::from(has_auth));
        match (&self.viewer_policy, has_auth) {
            (Some(u), true) => base.then(self.count_tree(&CountNode::Alt(vec![
                CountNode::Seq(Vec::new()),
                CountNode::Call(OwnerKind::Policy, u.clone()),
            ]))),
            _ => base,
        }
    }

    /// The statements a count tree runs.
    pub fn count_tree(&self, n: &CountNode) -> CountForm {
        self.total(n, CountPart::Total, &mut Vec::new())
    }

    fn total(
        &self,
        n: &CountNode,
        part: CountPart,
        stack: &mut Vec<(OwnerKind, String)>,
    ) -> CountForm {
        let p = self.paths(n, TxState::default(), part, stack);
        join(
            p.cont
                .iter()
                .chain(&p.exit)
                .map(|(_, f)| f.clone())
                .collect(),
        )
    }

    /// The paths through `n` entered in transaction state `st`: those that
    /// go on to the next node and those that end the body, each with its
    /// state and count.
    fn paths(
        &self,
        n: &CountNode,
        st: TxState,
        part: CountPart,
        stack: &mut Vec<(OwnerKind, String)>,
    ) -> Paths {
        let body = part != CountPart::Transaction;
        let tx = part != CountPart::Body;
        let go = |n: usize| Paths::go(st, CountForm::stmts(n));
        match n {
            CountNode::Stmt(i) => {
                if body {
                    Paths::go(st, CountForm::running(vec![*i]))
                } else {
                    go(0)
                }
            }
            CountNode::TxOpen => {
                if st.open {
                    return go(0);
                }
                let mut run = Vec::new();
                if tx {
                    run.extend([RUN_TX_BEGIN, RUN_TX_COMMIT]);
                    if st.awaited {
                        run.push(RUN_TX_RECHECK);
                    }
                }
                Paths::go(TxState { open: true, ..st }, CountForm::running(run))
            }
            CountNode::Await => Paths::go(
                TxState {
                    awaited: st.awaited || !st.open,
                    ..st
                },
                CountForm::stmts(0),
            ),
            CountNode::Session(op, viewer) => {
                // Statements, and whether the request still has a session token after.
                let (mut run, no_token) = match op {
                    SessionOp::Create if st.no_token => (vec![RUN_SESSION_INSERT], false),
                    SessionOp::Create => (vec![RUN_SESSION_DELETE, RUN_SESSION_INSERT], false),
                    SessionOp::Revoke if st.no_token => (Vec::new(), true),
                    SessionOp::Revoke => (vec![RUN_SESSION_DELETE], true),
                    SessionOp::RevokeAll => (vec![RUN_SESSION_DELETE_ALL], st.no_token || *viewer),
                };
                if !tx {
                    run.clear();
                }
                Paths::go(TxState { no_token, ..st }, CountForm::running(run))
            }
            CountNode::Exit => Paths {
                cont: Vec::new(),
                exit: vec![(st, CountForm::stmts(0))],
            },
            CountNode::Body(b) => {
                let p = self.paths(b, st, part, stack);
                let mut out = Paths::default();
                for (s, f) in p.cont.into_iter().chain(p.exit) {
                    add(&mut out.cont, s, f);
                }
                out
            }
            CountNode::Seq(xs) => {
                let mut cur = vec![(st, CountForm::stmts(0))];
                let mut exit: Vec<(TxState, CountForm)> = Vec::new();
                for x in xs {
                    // A node without transaction bookkeeping counts the same in every state.
                    let plain =
                        (!x.has_tx()).then(|| self.paths(x, TxState::default(), part, stack));
                    let mut next = Vec::new();
                    for (s, f) in &cur {
                        let p = match &plain {
                            Some(p) => p.with_state(*s),
                            None => self.paths(x, *s, part, stack),
                        };
                        for (s2, f2) in p.exit {
                            add(&mut exit, s2, f.clone().then(f2));
                        }
                        for (s2, f2) in p.cont {
                            add(&mut next, s2, f.clone().then(f2));
                        }
                    }
                    cur = next;
                    if cur.is_empty() {
                        break;
                    }
                }
                Paths { cont: cur, exit }
            }
            CountNode::Alt(xs) => {
                let mut out = Paths::default();
                for x in xs {
                    let p = self.paths(x, st, part, stack);
                    for (s, f) in p.cont {
                        add(&mut out.cont, s, f);
                    }
                    for (s, f) in p.exit {
                        add(&mut out.exit, s, f);
                    }
                }
                out
            }
            CountNode::LoopParam(_, b) | CountNode::LoopUnbounded(_, b) => {
                let p = self.paths(b, st, part, stack);
                let ib = join(
                    p.cont
                        .iter()
                        .chain(&p.exit)
                        .map(|(_, f)| f.clone())
                        .collect(),
                );
                let form = if ib.base == 0 && ib.per_param.is_empty() && ib.unbounded.is_none() {
                    CountForm::stmts(0)
                } else {
                    match n {
                        CountNode::LoopParam(name, _) if ib.per_param.is_empty() => CountForm {
                            base: 0,
                            exact: ib.exact,
                            per_param: vec![(name.clone(), ib.base)],
                            unbounded: ib.unbounded,
                            run: Vec::new(),
                        },
                        CountNode::LoopParam(name, _) => CountForm {
                            unbounded: Some(format!("loop at {name}")),
                            ..CountForm::default()
                        },
                        CountNode::LoopUnbounded(l, _) => CountForm {
                            unbounded: Some(self.loop_location(l)),
                            ..CountForm::default()
                        },
                        _ => unreachable!(),
                    }
                };
                // Zero or more iterations: the entry state or one an iteration leaves.
                let mut out = Paths::go(st, form.clone());
                for (s, _) in &p.cont {
                    add(&mut out.cont, *s, form.clone());
                }
                for (s, _) in &p.exit {
                    add(&mut out.exit, *s, form.clone());
                }
                out
            }
            CountNode::Call(k, name) => {
                let key = (*k, name.clone());
                if stack.contains(&key) {
                    return Paths::go(
                        st,
                        CountForm {
                            unbounded: Some(format!("loop at {name}")),
                            ..CountForm::default()
                        },
                    );
                }
                let Some(t) = self.tree(*k, name) else {
                    return go(0);
                };
                stack.push(key);
                let f = self.total(t, part, stack);
                stack.pop();
                Paths::go(st, f)
            }
        }
    }

    /// The statement-table ids `kind name` runs, in order of first
    /// appearance, including the code it calls.
    pub fn statements(&self, kind: OwnerKind, name: &str) -> Vec<usize> {
        fn walk(
            p: &ServerPlan,
            n: &CountNode,
            out: &mut Vec<usize>,
            stack: &mut Vec<(OwnerKind, String)>,
        ) {
            match n {
                CountNode::Stmt(i) => {
                    if !out.contains(i) {
                        out.push(*i);
                    }
                }
                CountNode::Seq(xs) | CountNode::Alt(xs) => {
                    for x in xs {
                        walk(p, x, out, stack);
                    }
                }
                CountNode::LoopParam(_, b)
                | CountNode::LoopUnbounded(_, b)
                | CountNode::Body(b) => walk(p, b, out, stack),
                CountNode::Exit | CountNode::TxOpen | CountNode::Await | CountNode::Session(..) => {
                }
                CountNode::Call(k, name) => {
                    let key = (*k, name.clone());
                    if stack.contains(&key) {
                        return;
                    }
                    if let Some(t) = p.tree(*k, name) {
                        stack.push(key);
                        walk(p, t, out, stack);
                        stack.pop();
                    }
                }
            }
        }
        let mut out = Vec::new();
        if let Some(t) = self.tree(kind, name) {
            walk(self, t, &mut out, &mut Vec::new());
        }
        out
    }
}
