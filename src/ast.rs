//! Abstract syntax tree for Noon (`.noon`).

#![allow(dead_code)]

use crate::source::Span;

#[derive(Clone, Debug, PartialEq)]
pub struct Ident {
    pub name: String,
    pub span: Span,
}

#[derive(Clone, Debug, PartialEq)]
pub struct RequireDecl {
    pub path: String,
    pub path_span: Span,
    pub span: Span,
}

#[derive(Clone, Debug, PartialEq)]
pub struct Program {
    pub requires: Vec<RequireDecl>,
    pub items: Vec<Item>,
}

#[derive(Clone, Debug, PartialEq)]
pub struct Item {
    pub kind: ItemKind,
    pub span: Span,
}

#[derive(Clone, Debug, PartialEq)]
pub struct EnumVariantRef {
    pub enum_name: Ident,
    pub variant: Ident,
    pub empty_parens: Option<Span>,
    pub span: Span,
}

#[derive(Clone, Debug, PartialEq)]
pub enum ItemKind {
    Const(ConstDecl),
    Enum(EnumDecl),
    Struct(StructDecl),
    Auth(AuthDecl),
    Scope(ScopeDecl),
    Entity(EntityDecl),
    Component(ComponentDecl),
    Tag(TagDecl),
    Policy(PolicyDecl),
    ClientResource(ClientResourceDecl),
    Predicate(PredicateDecl),
    Derive(DeriveDecl),
    Query(QueryDecl),
    Def(DefDecl),
    Mutation(MutationDecl),
    ServerAction(ServerActionDecl),
    Seed(SeedDecl),
    Theme(ThemeDecl),
    Page(PageDecl),
    Style(StyleDecl),
    Route(RouteDecl),
    View(ViewDecl),
}

#[derive(Clone, Debug, PartialEq)]
pub struct ConstDecl {
    pub name: Ident,
    pub ty: Option<TypeExpr>,
    pub value: Expr,
}

#[derive(Clone, Debug, PartialEq)]
pub struct EnumDecl {
    pub name: Ident,
    pub variants: Vec<EnumVariant>,
}

#[derive(Clone, Debug, PartialEq)]
pub struct EnumVariant {
    pub name: Ident,
    pub fields: Vec<FieldDecl>,
    pub empty_parens: Option<Span>,
    pub span: Span,
}

#[derive(Clone, Debug, PartialEq)]
pub struct StructDecl {
    pub name: Ident,
    pub fields: Vec<FieldDecl>,
}

#[derive(Clone, Debug, PartialEq)]
pub struct FieldDecl {
    pub name: Ident,
    pub ty: TypeExpr,
    pub default: Option<Expr>,
    pub span: Span,
}

#[derive(Clone, Debug, PartialEq)]
pub struct AuthDecl {
    pub entity: Ident,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum StorageTier {
    Synced,
    Server,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum TagTier {
    Synced,
    Client,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ColumnModifier {
    None,
    Server,
    Stamped,
}

#[derive(Clone, Debug, PartialEq)]
pub struct ColumnDecl {
    pub modifier: ColumnModifier,
    pub name: Ident,
    pub ty: TypeExpr,
    pub default: Option<Expr>,
    pub span: Span,
}

#[derive(Clone, Debug, PartialEq)]
pub struct IndexDecl {
    pub name: Ident,
    pub columns: Vec<Ident>,
    pub unique: bool,
    pub span: Span,
}

/// Derives a canonical deterministic index identifier from its ordered column list.
pub fn derive_index_name(columns: &[Ident]) -> String {
    columns
        .iter()
        .map(|c| c.name.as_str())
        .collect::<Vec<_>>()
        .join("__")
}

#[derive(Clone, Debug, PartialEq)]
pub struct ScopeDecl {
    pub name: Ident,
    pub columns: Vec<ColumnDecl>,
    pub indexes: Vec<IndexDecl>,
    pub policy: Option<PolicyBlock>,
}

#[derive(Clone, Debug, PartialEq)]
pub struct EntityDecl {
    pub tier: StorageTier,
    pub name: Ident,
    pub scope: Option<Ident>,
    pub columns: Vec<ColumnDecl>,
    pub indexes: Vec<IndexDecl>,
    pub policy: Option<PolicyBlock>,
}

#[derive(Clone, Debug, PartialEq)]
pub struct ComponentDecl {
    pub tier: StorageTier,
    pub name: Ident,
    pub target: Ident,
    pub columns: Vec<ColumnDecl>,
    pub indexes: Vec<IndexDecl>,
    pub policy: Option<PolicyBlock>,
}

#[derive(Clone, Debug, PartialEq)]
pub struct TagDecl {
    pub tier: TagTier,
    pub name: Ident,
    pub target: Ident,
    pub policy: Option<PolicyBlock>,
}

#[derive(Clone, Debug, PartialEq)]
pub struct ClientResourceDecl {
    pub name: Ident,
    pub fields: Vec<FieldDecl>,
}

#[derive(Clone, Debug, PartialEq)]
pub struct PolicyDecl {
    pub target: Ident,
    pub rules: Vec<PolicyRule>,
    pub span: Span,
}

#[derive(Clone, Debug, PartialEq)]
pub struct PolicyBlock {
    pub rules: Vec<PolicyRule>,
    pub span: Span,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum PolicyEffect {
    Allow,
    Forbid,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum PolicyAction {
    Read,
    Insert,
    Update,
    Delete,
    Call,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum PolicyAudience {
    User,
    Public,
    Any,
}

#[derive(Clone, Debug, PartialEq)]
pub struct PolicyRule {
    pub effect: PolicyEffect,
    pub actions: Vec<PolicyAction>,
    pub action_spans: Vec<Span>,
    pub action_empty_parens: Vec<Option<Span>>,
    pub audience: PolicyAudience,
    pub has_block: bool,
    pub params: Vec<Ident>,
    pub condition: Option<Expr>,
    pub span: Span,
}

#[derive(Clone, Debug, PartialEq)]
pub struct Param {
    pub name: Ident,
    pub ty: TypeExpr,
    pub span: Span,
}

#[derive(Clone, Debug, PartialEq)]
pub struct PredicateDecl {
    pub name: Ident,
    pub params: Vec<Param>,
    pub empty_parens: Option<Span>,
    pub ret: Option<TypeExpr>,
    pub body: Block,
}

#[derive(Clone, Debug, PartialEq)]
pub struct DeriveDecl {
    pub name: Ident,
    pub params: Vec<Param>,
    pub empty_parens: Option<Span>,
    pub ret: Option<TypeExpr>,
    pub body: Block,
}

#[derive(Clone, Debug, PartialEq)]
pub struct QueryDecl {
    pub name: Ident,
    pub params: Vec<Param>,
    pub empty_parens: Option<Span>,
    pub ret: Option<TypeExpr>,
    pub policy: Option<PolicyBlock>,
    pub body: Block,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum DefTier {
    Shared,
    Client,
    Server,
}

#[derive(Clone, Debug, PartialEq)]
pub struct DefDecl {
    pub tier: DefTier,
    pub name: Ident,
    pub params: Vec<Param>,
    pub empty_parens: Option<Span>,
    pub ret: Option<TypeExpr>,
    pub body: Block,
}

#[derive(Clone, Debug, PartialEq)]
pub struct MutationDecl {
    pub name: Ident,
    pub params: Vec<Param>,
    pub empty_parens: Option<Span>,
    pub ret: Option<TypeExpr>,
    pub body: Block,
}

#[derive(Clone, Debug, PartialEq)]
pub struct ServerActionDecl {
    pub name: Ident,
    pub params: Vec<Param>,
    pub empty_parens: Option<Span>,
    pub ret: Option<TypeExpr>,
    pub reveals: Option<RevealsClause>,
    pub body: Block,
}

/// A server action's `reveals: [...]` clause: the secret sources it may reveal.
#[derive(Clone, Debug, PartialEq)]
pub struct RevealsClause {
    pub entries: Vec<RevealEntry>,
    pub span: Span,
}

/// One `reveals:` entry: `Table` or `Table.column`.
#[derive(Clone, Debug, PartialEq)]
pub struct RevealEntry {
    pub table: Ident,
    pub column: Option<Ident>,
    pub span: Span,
}

impl RevealEntry {
    /// The entry as written: `Table` or `Table.column`.
    pub fn text(&self) -> String {
        match &self.column {
            Some(c) => format!("{}.{}", self.table.name, c.name),
            None => self.table.name.clone(),
        }
    }
}

#[derive(Clone, Debug, PartialEq)]
pub struct SeedDecl {
    pub is_bootstrap: bool,
    pub name: Ident,
    pub params: Vec<Param>,
    pub empty_parens: Option<Span>,
    pub ret: Option<TypeExpr>,
    pub body: Block,
}

#[derive(Clone, Debug, PartialEq)]
pub struct ThemeOverlay {
    pub when: Vec<EnumVariantRef>,
    pub sections: Vec<ThemeSection>,
    pub span: Span,
}

#[derive(Clone, Debug, PartialEq)]
pub struct ThemeDecl {
    pub name: Ident,
    pub when: Vec<EnumVariantRef>,
    pub sections: Vec<ThemeSection>,
    pub overlays: Vec<ThemeOverlay>,
}

#[derive(Clone, Debug, PartialEq)]
pub struct ThemeSection {
    pub kind: ThemeSectionKind,
    pub entries: Vec<ThemeEntry>,
    pub span: Span,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ThemeSectionKind {
    Color,
    Dark,
    Space,
    Radius,
    Font,
}

#[derive(Clone, Debug, PartialEq)]
pub struct ThemeEntry {
    pub name: Ident,
    pub value: ThemeValue,
    pub span: Span,
}

#[derive(Clone, Debug, PartialEq)]
pub enum ThemeValue {
    Color(String, Span),
    ColorExpr(Expr),
    Dim(DimLit, Span),
    FontStack(Vec<FontItem>),
}

#[derive(Clone, Debug, PartialEq)]
pub enum FontItem {
    Family(String, Span),
    Generic(Ident),
    EnumVariant(EnumVariantRef),
}

#[derive(Clone, Debug, PartialEq)]
pub struct PageDecl {
    pub name: Ident,
    pub props: Vec<StyleProp>,
}

#[derive(Clone, Debug, PartialEq)]
pub struct StyleDecl {
    pub name: Ident,
    pub params: Vec<Param>,
    pub empty_parens: Option<Span>,
    pub when: Vec<EnumVariantRef>,
    pub entries: Vec<StyleEntry>,
}

#[derive(Clone, Debug, PartialEq)]
pub enum StyleEntry {
    Prop(StyleProp),
    Overlay {
        conds: Vec<EnumVariantRef>,
        entries: Vec<StyleEntry>,
        span: Span,
    },
    If {
        cond: Expr,
        then_entries: Vec<StyleEntry>,
        else_entries: Option<Vec<StyleEntry>>,
        span: Span,
    },
    Case {
        subject: Expr,
        arms: Vec<StyleCaseArm>,
        else_entries: Option<Vec<StyleEntry>>,
        span: Span,
    },
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum StyleStateKind {
    Hover,
    Focus,
    Active,
    Disabled,
    Print,
}

#[derive(Clone, Debug, PartialEq)]
pub struct StyleCaseArm {
    pub patterns: Vec<Pattern>,
    pub entries: Vec<StyleEntry>,
    pub span: Span,
}

#[derive(Clone, Debug, PartialEq)]
pub struct StyleProp {
    pub name: Ident,
    pub value: Expr,
    pub span: Span,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum RouteAuthGateKind {
    Unauthenticated,
    Authenticated,
}

#[derive(Clone, Debug, PartialEq)]
pub struct RouteAuthGate {
    pub kind: RouteAuthGateKind,
    /// The `if <BoolExpr>` guard condition, when present.
    pub cond: Option<Expr>,
    pub target: Expr,
    pub span: Span,
}

/// A `route ... to View(...)` parameter: a path parameter, or a query
/// parameter with its `= <expr>` default.
#[derive(Clone, Debug, PartialEq)]
pub struct RouteParam {
    pub name: Ident,
    pub ty: TypeExpr,
    pub default: Option<Expr>,
    pub span: Span,
}

#[derive(Clone, Debug, PartialEq)]
pub struct RouteDecl {
    /// The template string: the path, then an optional `?a&b` query list.
    pub path: String,
    pub path_span: Span,
    pub view: Ident,
    pub params: Vec<RouteParam>,
    pub empty_parens: Option<Span>,
    pub auth_gates: Vec<RouteAuthGate>,
    pub loading: Option<Block>,
    pub not_found: Option<Block>,
}

#[derive(Clone, Debug, PartialEq)]
pub struct ViewDecl {
    pub name: Ident,
    pub params: Vec<Param>,
    pub empty_parens: Option<Span>,
    pub body: Block,
}

#[derive(Clone, Debug, PartialEq)]
pub struct TypeExpr {
    pub kind: TypeKind,
    pub span: Span,
}

#[derive(Clone, Debug, PartialEq)]
pub enum TypeKind {
    Named(String),
    Generic { name: String, args: Vec<TypeExpr> },
    List(Box<TypeExpr>),
    NamedTuple(Vec<(Ident, TypeExpr)>),
}

#[derive(Clone, Debug, PartialEq)]
pub struct Block {
    pub stmts: Vec<Stmt>,
    pub span: Span,
}

#[derive(Clone, Debug, PartialEq)]
pub struct Stmt {
    pub kind: StmtKind,
    pub span: Span,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum AssignOp {
    Assign,
    MutAssign,
}

#[derive(Clone, Debug, PartialEq)]
#[allow(clippy::large_enum_variant)]
pub enum StmtKind {
    Assign {
        target: AssignTarget,
        ty: Option<TypeExpr>,
        op: AssignOp,
        value: Expr,
    },
    Return {
        commit: bool,
        value: Option<Expr>,
    },
    Break,
    Next,
    While {
        cond: Expr,
        body: Block,
    },
    Each {
        collection: Expr,
        key: Option<EachKey>,
        empty_parens: Option<Span>,
        binding: Ident,
        body: Block,
    },
    Update {
        target: Expr,
        args: Vec<CallArg>,
    },
    Despawn {
        target: Expr,
    },
    SetComponent {
        component: Ident,
        target: Expr,
        args: Vec<CallArg>,
    },
    Remove {
        item: Ident,
        target: Expr,
    },
    AddTag {
        tag: Ident,
        target: Expr,
    },
    ClearTag {
        tag: Ident,
    },
    Navigate {
        target: Expr,
    },
    Element {
        name: Ident,
        args: Vec<CallArg>,
        empty_parens: Option<Span>,
        body: Option<Block>,
    },
    OnKey {
        key: Expr,
        mods: Option<Vec<Expr>>,
        with_span: Option<Span>,
        body: Expr,
    },
    Expr(Expr),
}

#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct KeySpec {
    pub key: String,
    pub is_char: bool,
    pub ctrl: bool,
    pub alt: bool,
    pub shift: bool,
    pub meta: bool,
}

impl KeySpec {
    fn mod_prefix(&self) -> String {
        let mut s = String::new();
        if self.ctrl {
            s.push_str("Ctrl+");
        }
        if self.alt {
            s.push_str("Alt+");
        }
        if self.shift {
            s.push_str("Shift+");
        }
        if self.meta {
            s.push_str("Meta+");
        }
        s
    }

    /// Canonical diagnostic label: e.g. `Ctrl+f`, `Shift+ArrowDown`, `Space`.
    pub fn diag_label(&self) -> String {
        let mut s = self.mod_prefix();
        if self.is_char {
            s.push_str(&self.key);
        } else if self.key == " " {
            s.push_str("Space");
        } else {
            s.push_str(&self.key);
        }
        s
    }

    /// Canonical `noon plan` label: e.g. `Ctrl+"f"`, `"j"`, `ArrowRight`.
    pub fn plan_label(&self) -> String {
        let mut s = self.mod_prefix();
        if self.is_char {
            s.push('"');
            for ch in self.key.chars() {
                match ch {
                    '"' => s.push_str("\\\""),
                    '\\' => s.push_str("\\\\"),
                    '\u{08}' => s.push_str("\\b"),
                    '\u{0C}' => s.push_str("\\f"),
                    '\n' => s.push_str("\\n"),
                    '\r' => s.push_str("\\r"),
                    '\t' => s.push_str("\\t"),
                    c if (c as u32) < 0x20 => {
                        use std::fmt::Write;
                        let _ = write!(s, "\\u{:04x}", c as u32);
                    }
                    c => s.push(c),
                }
            }
            s.push('"');
        } else if self.key == " " {
            s.push_str("Space");
        } else {
            s.push_str(&self.key);
        }
        s
    }
}

pub fn parse_key_spec(key: &Expr, mods: Option<&[Expr]>) -> Option<KeySpec> {
    let ExprKind::EnumVariant {
        enum_name,
        variant,
        args,
        empty_parens,
    } = &key.kind
    else {
        return None;
    };
    if enum_name.name != "Key" || empty_parens.is_some() {
        return None;
    }
    let (key_str, is_char) = if variant.name == "Char" {
        if args.len() != 1 || args[0].name.is_some() {
            return None;
        }
        let ExprKind::Str(parts) = &args[0].value.kind else {
            return None;
        };
        let mut s = String::new();
        for part in parts {
            match part {
                StrPart::Lit(lit) => s.push_str(lit),
                StrPart::Expr(_, _) => return None,
            }
        }
        let mut chars = s.chars();
        let c = chars.next()?;
        if chars.next().is_some() {
            return None;
        }
        let code = c as u32;
        if code <= 0x20 || code == 0x7f {
            return None;
        }
        (s, true)
    } else {
        if !args.is_empty() {
            return None;
        }
        let ev_key = match variant.name.as_str() {
            "Enter" => "Enter",
            "Escape" => "Escape",
            "Tab" => "Tab",
            "Backspace" => "Backspace",
            "Delete" => "Delete",
            "Space" => " ",
            "ArrowUp" => "ArrowUp",
            "ArrowDown" => "ArrowDown",
            "ArrowLeft" => "ArrowLeft",
            "ArrowRight" => "ArrowRight",
            "Home" => "Home",
            "End" => "End",
            "PageUp" => "PageUp",
            "PageDown" => "PageDown",
            _ => return None,
        };
        (ev_key.to_string(), false)
    };

    let (mut ctrl, mut alt, mut shift, mut meta) = (false, false, false, false);
    if let Some(list) = mods {
        if list.is_empty() {
            return None;
        }
        for m in list {
            let ExprKind::EnumVariant {
                enum_name,
                variant,
                args,
                empty_parens,
            } = &m.kind
            else {
                return None;
            };
            if enum_name.name != "KeyMod" || !args.is_empty() || empty_parens.is_some() {
                return None;
            }
            match variant.name.as_str() {
                "Ctrl" => {
                    if ctrl {
                        return None;
                    }
                    ctrl = true;
                }
                "Alt" => {
                    if alt {
                        return None;
                    }
                    alt = true;
                }
                "Shift" => {
                    if shift {
                        return None;
                    }
                    shift = true;
                }
                "Meta" => {
                    if meta {
                        return None;
                    }
                    meta = true;
                }
                _ => return None,
            }
        }
    }

    Some(KeySpec {
        key: key_str,
        is_char,
        ctrl,
        alt,
        shift,
        meta,
    })
}

#[derive(Clone, Debug, PartialEq)]
pub enum AssignTarget {
    Local(Ident),
    ResourceField { resource: Ident, field: Ident },
}

#[derive(Clone, Debug, PartialEq)]
pub struct EachKey {
    pub param: Ident,
    pub expr: Expr,
    pub span: Span,
}

#[derive(Clone, Debug, PartialEq)]
pub struct CallArg {
    pub name: Option<Ident>,
    pub value: Expr,
    pub span: Span,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum DimUnit {
    Px,
    Pt,
    In,
    Rem,
    Em,
    Ch,
    Vh,
    Vw,
    Percent,
}

#[derive(Clone, Debug, PartialEq)]
pub struct DimLit {
    pub value: f64,
    pub raw: String,
    pub unit: DimUnit,
}

#[derive(Clone, Debug, PartialEq)]
pub struct Expr {
    pub kind: ExprKind,
    pub span: Span,
}

#[derive(Clone, Debug, PartialEq)]
pub enum ExprKind {
    Int(i64),
    Float(f64),
    Bool(bool),
    Str(Vec<StrPart>),
    Dim(DimLit),
    Color(String),
    List(Vec<Expr>),
    NamedTuple(Vec<(Ident, Expr)>),
    Var(String),
    Const(String),
    TypeRef(String),
    Unary {
        op: UnaryOp,
        expr: Box<Expr>,
    },
    Binary {
        op: BinaryOp,
        left: Box<Expr>,
        right: Box<Expr>,
    },
    Field {
        target: Box<Expr>,
        field: Ident,
    },
    MethodCall {
        target: Box<Expr>,
        method: Ident,
        args: Vec<CallArg>,
        empty_parens: Option<Span>,
    },
    MethodBlock {
        target: Box<Expr>,
        method: Ident,
        args: Vec<CallArg>,
        empty_parens: Option<Span>,
        params: Vec<Ident>,
        body: Box<Expr>,
    },
    Each {
        collection: Box<Expr>,
        key: Option<Box<EachKey>>,
        empty_parens: Option<Span>,
        binding: Ident,
        body: Block,
    },
    EnumVariant {
        enum_name: Ident,
        variant: Ident,
        args: Vec<CallArg>,
        empty_parens: Option<Span>,
    },
    Ternary {
        cond: Box<Expr>,
        then_expr: Box<Expr>,
        else_expr: Box<Expr>,
    },
    Call {
        callee: Box<Expr>,
        args: Vec<CallArg>,
        empty_parens: Option<Span>,
    },
    CallAction {
        name: Ident,
        args: Vec<CallArg>,
        empty_parens: Option<Span>,
    },
    Run {
        name: Ident,
        args: Vec<CallArg>,
        empty_parens: Option<Span>,
    },
    Spawn {
        target: Ident,
        args: Vec<CallArg>,
    },
    Ensure {
        target: Ident,
        by: Vec<Ident>,
        by_span: Span,
        args: Vec<CallArg>,
    },
    Index {
        target: Box<Expr>,
        index: Box<Expr>,
    },
    If {
        cond: Box<Expr>,
        then_block: Block,
        else_block: Option<Block>,
    },
    IfLet {
        pattern: Pattern,
        value: Box<Expr>,
        body: Block,
    },
    Case {
        subject: Box<Expr>,
        arms: Vec<CaseArm>,
        else_block: Option<Block>,
    },
    HandlerBlock {
        param: Option<Ident>,
        body: Block,
    },
}

#[derive(Clone, Debug, PartialEq)]
#[allow(clippy::large_enum_variant)]
pub enum StrPart {
    Lit(String),
    /// An interpolated expression and the span of the whole `#{...}`.
    Expr(Expr, Span),
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum UnaryOp {
    Not,
    Neg,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum BinaryOp {
    Mul,
    Div,
    Rem,
    Add,
    Sub,
    Lt,
    Le,
    Gt,
    Ge,
    Eq,
    Ne,
    And,
    Or,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum SortDir {
    Asc,
    Desc,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum NullsOrder {
    First,
    Last,
}

#[derive(Clone, Debug, PartialEq)]
pub struct CaseArm {
    pub patterns: Vec<Pattern>,
    pub body: Block,
    pub span: Span,
}

#[derive(Clone, Debug, PartialEq)]
pub struct Pattern {
    pub kind: PatternKind,
    pub span: Span,
}

#[derive(Clone, Debug, PartialEq)]
pub enum PatternKind {
    Wildcard,
    Bool(bool),
    Int(i64),
    Str(String),
    PreludeUnit {
        name: String,
        empty_parens: Option<Span>,
    },
    PreludePayload {
        variant: String,
        binding: PatternBinding,
    },
    EnumVariant {
        enum_name: Ident,
        variant: Ident,
        fields: Vec<(Ident, PatternBinding)>,
        positional: Option<PatternBinding>,
        empty_parens: Option<Span>,
    },
}

#[derive(Clone, Debug, PartialEq)]
pub enum PatternBinding {
    Wildcard(Span),
    Ident(Ident),
}
