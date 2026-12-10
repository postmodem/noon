//! Typed SQL predicate IR (`SqlVal`, `SqlPredicate`), call-site parameter substitution,
//! De Morgan NULL-safe normalization, route predicate coalescing, and SQLite rendering.

use std::collections::{BTreeMap, BTreeSet};

use crate::ast::{self, BinaryOp, ColumnModifier, StrPart, UnaryOp};
use crate::policy_sql::CmpOp;
use crate::tir::{TableRef, TirProgram, Ty};

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum SqlCmpOp {
    Lt,
    Le,
    Gt,
    Ge,
}

impl SqlCmpOp {
    pub fn flip(self) -> Self {
        match self {
            SqlCmpOp::Lt => SqlCmpOp::Gt,
            SqlCmpOp::Le => SqlCmpOp::Ge,
            SqlCmpOp::Gt => SqlCmpOp::Lt,
            SqlCmpOp::Ge => SqlCmpOp::Le,
        }
    }

    pub fn negate(self) -> Self {
        match self {
            SqlCmpOp::Lt => SqlCmpOp::Ge,
            SqlCmpOp::Le => SqlCmpOp::Gt,
            SqlCmpOp::Gt => SqlCmpOp::Le,
            SqlCmpOp::Ge => SqlCmpOp::Lt,
        }
    }

    pub fn as_sql(self) -> &'static str {
        match self {
            SqlCmpOp::Lt => "<",
            SqlCmpOp::Le => "<=",
            SqlCmpOp::Gt => ">",
            SqlCmpOp::Ge => ">=",
        }
    }
}

#[derive(Clone, Debug)]
pub enum SqlVal {
    Int(i64),
    Float(f64),
    Bool(bool),
    Str(String),
    RouteParam {
        param_name: String,
        col: Option<String>,
        ty: Ty,
    },
    QueryParam {
        name: String,
        col: Option<String>,
        ty: Ty,
    },
    Const {
        const_idx: usize,
        ty: Ty,
    },
    /// A route bind expression over route parameters and constants.
    Computed(Box<RouteBindExpr>),
    /// The viewer's id (also the viewer's user row as an entity value).
    ViewerId,
    /// A non-`server` column of the viewer's user row.
    ViewerCol {
        col: String,
        ty: Ty,
    },
}

/// An `Int` route bind expression: `+`, `-`, `*`, unary `-`, and
/// `if`/`else` over guard expressions, with literals, `Int` route
/// parameters, and `Int` constants at the leaves.
#[derive(Clone, Debug)]
pub enum RouteBindExpr {
    Val(SqlVal),
    Neg(Box<RouteBindExpr>),
    Add(Box<RouteBindExpr>, Box<RouteBindExpr>),
    Sub(Box<RouteBindExpr>, Box<RouteBindExpr>),
    Mul(Box<RouteBindExpr>, Box<RouteBindExpr>),
    If(
        crate::tir::GuardExpr,
        Box<RouteBindExpr>,
        Box<RouteBindExpr>,
    ),
}

impl RouteBindExpr {
    /// The printed form, which keys the expression.
    pub fn canon_key(&self) -> String {
        match self {
            RouteBindExpr::Val(v) => v.canon_key(),
            RouteBindExpr::Neg(x) => format!("NEG({})", x.canon_key()),
            RouteBindExpr::Add(a, b) => format!("ADD({},{})", a.canon_key(), b.canon_key()),
            RouteBindExpr::Sub(a, b) => format!("SUB({},{})", a.canon_key(), b.canon_key()),
            RouteBindExpr::Mul(a, b) => format!("MUL({},{})", a.canon_key(), b.canon_key()),
            RouteBindExpr::If(c, a, b) => {
                format!("IF({c:?},{},{})", a.canon_key(), b.canon_key())
            }
        }
    }
}

/// A static condition under which a route slice runs: a guard expression
/// over route parameters and constants, or the viewer's presence.
#[derive(Clone, Debug, PartialEq)]
pub enum BranchCond {
    Guard(crate::tir::GuardExpr),
    ViewerPresent,
    ViewerAbsent,
    And(Vec<BranchCond>),
    Or(Vec<BranchCond>),
}

impl BranchCond {
    pub fn key(&self) -> String {
        match self {
            BranchCond::Guard(g) => format!("G{g:?}"),
            BranchCond::ViewerPresent => "V+".into(),
            BranchCond::ViewerAbsent => "V-".into(),
            BranchCond::And(xs) => {
                let ks: Vec<String> = xs.iter().map(BranchCond::key).collect();
                format!("AND({})", ks.join(","))
            }
            BranchCond::Or(xs) => {
                let ks: Vec<String> = xs.iter().map(BranchCond::key).collect();
                format!("OR({})", ks.join(","))
            }
        }
    }

    pub fn negate(&self) -> BranchCond {
        match self {
            BranchCond::Guard(g) => {
                use crate::tir::{GuardCmp, GuardExpr as G};
                BranchCond::Guard(match g {
                    G::Not(x) => (**x).clone(),
                    G::Cmp(GuardCmp::Eq, s, a, b) => G::Cmp(GuardCmp::Ne, *s, a.clone(), b.clone()),
                    G::Cmp(GuardCmp::Ne, s, a, b) => G::Cmp(GuardCmp::Eq, *s, a.clone(), b.clone()),
                    other => G::Not(Box::new(other.clone())),
                })
            }
            BranchCond::ViewerPresent => BranchCond::ViewerAbsent,
            BranchCond::ViewerAbsent => BranchCond::ViewerPresent,
            BranchCond::And(xs) => BranchCond::Or(xs.iter().map(BranchCond::negate).collect()),
            BranchCond::Or(xs) => BranchCond::And(xs.iter().map(BranchCond::negate).collect()),
        }
    }

    /// The conjunction of `conds`, flattened and deduplicated; `None` when
    /// it is always true.
    pub fn all(conds: &[BranchCond]) -> Option<BranchCond> {
        let mut out: Vec<BranchCond> = Vec::new();
        for c in conds {
            let parts = match c {
                BranchCond::And(xs) => xs.clone(),
                other => vec![other.clone()],
            };
            for p in parts {
                if !out.contains(&p) {
                    out.push(p);
                }
            }
        }
        match out.len() {
            0 => None,
            1 => out.pop(),
            _ => Some(BranchCond::And(out)),
        }
    }

    /// The disjunction of the conditions a slice is reached under (`None`
    /// for an unconditional reach); `None` when one reach is unconditional.
    pub fn any(conds: &[Option<BranchCond>]) -> Option<BranchCond> {
        let mut out: Vec<BranchCond> = Vec::new();
        for c in conds {
            let c = c.as_ref()?;
            if !out.contains(c) {
                out.push(c.clone());
            }
        }
        match out.len() {
            0 => None,
            1 => out.pop(),
            _ => Some(BranchCond::Or(out)),
        }
    }
}

impl SqlVal {
    /// Whether the value is an `Int`.
    pub fn is_int(&self) -> bool {
        match self {
            SqlVal::Int(_) | SqlVal::Computed(_) => true,
            SqlVal::RouteParam { ty, .. }
            | SqlVal::QueryParam { ty, .. }
            | SqlVal::Const { ty, .. }
            | SqlVal::ViewerCol { ty, .. } => *ty == Ty::Int,
            _ => false,
        }
    }

    /// Whether the value is computed from the route at load time or read
    /// from the viewer: it binds only in `Query` and `Count` slices.
    pub fn is_route_bind(&self) -> bool {
        matches!(
            self,
            SqlVal::Computed(_) | SqlVal::ViewerId | SqlVal::ViewerCol { .. }
        )
    }

    pub fn canon_key(&self) -> String {
        match self {
            SqlVal::Int(n) => format!("I:{n}"),
            SqlVal::Float(f) => format!("F:{:016x}", f.to_bits()),
            SqlVal::Bool(b) => format!("B:{b}"),
            SqlVal::Str(s) => format!("S:{s:?}"),
            SqlVal::RouteParam {
                param_name, col, ..
            } => format!("RP:{param_name}:{}", col.as_deref().unwrap_or("")),
            SqlVal::QueryParam { name, col, .. } => {
                format!("QP:{name}:{}", col.as_deref().unwrap_or(""))
            }
            SqlVal::Const { const_idx, .. } => format!("C:{const_idx}"),
            SqlVal::Computed(e) => format!("X:{}", e.canon_key()),
            SqlVal::ViewerId => "VI".into(),
            SqlVal::ViewerCol { col, .. } => format!("VC:{col}"),
        }
    }

    pub fn is_option_ty(&self) -> bool {
        match self {
            SqlVal::RouteParam { ty, .. }
            | SqlVal::QueryParam { ty, .. }
            | SqlVal::Const { ty, .. }
            | SqlVal::ViewerCol { ty, .. } => matches!(ty, Ty::Option(_)),
            _ => false,
        }
    }
}

impl PartialEq for SqlVal {
    fn eq(&self, other: &Self) -> bool {
        self.canon_key() == other.canon_key()
    }
}

impl Eq for SqlVal {}

/// A relational filter over the rows of a query. Every column atom names its
/// source: `0` is the query's row and `k` the row of the `k`-th enclosing
/// `EXISTS`, outermost first.
#[derive(Clone, Debug)]
pub enum SqlPredicate {
    True,
    False,
    BoolCol {
        src: usize,
        col: String,
        expected: bool,
    },
    Eq {
        src: usize,
        col: String,
        val: SqlVal,
        nullable: bool,
    },
    Neq {
        src: usize,
        col: String,
        val: SqlVal,
        nullable: bool,
    },
    /// `Option<T>` compared against an `Option<T>` runtime value (`IS ?` / `IS NOT ?`).
    Is {
        src: usize,
        col: String,
        val: SqlVal,
        negated: bool,
    },
    Cmp {
        src: usize,
        col: String,
        op: SqlCmpOp,
        val: SqlVal,
    },
    In {
        src: usize,
        col: String,
        vals: Vec<SqlVal>,
    },
    IsNull(usize, String),
    IsNotNull(usize, String),
    /// A column compared with a column of another (or the same) source:
    /// `IS` / `IS NOT` when either column is `Option<T>`.
    CmpCol {
        lhs_src: usize,
        lhs_col: String,
        op: CmpOp,
        rhs_src: usize,
        rhs_col: String,
    },
    HasTag(usize),
    WithoutTag(usize),
    HasComp(usize),
    WithoutComp(usize),
    /// `[NOT ]EXISTS (SELECT 1 FROM <table> AS eN WHERE <predicate> [AND <policy>] LIMIT 1)`.
    /// `policy` is the inner table's read question over the inner row, or
    /// `None` in a server-authority statement.
    Exists {
        table: TableRef,
        predicate: Box<SqlPredicate>,
        policy: Option<crate::sqlterm::B>,
        negated: bool,
    },
    And(Vec<SqlPredicate>),
    Or(Vec<SqlPredicate>),
}

fn cmp_op_key(op: CmpOp) -> &'static str {
    match op {
        CmpOp::Eq => "=",
        CmpOp::Ne => "!=",
        CmpOp::Is => "IS",
        CmpOp::IsNot => "ISNOT",
        CmpOp::Lt => "<",
        CmpOp::Le => "<=",
        CmpOp::Gt => ">",
        CmpOp::Ge => ">=",
    }
}

impl SqlPredicate {
    pub fn canon_key(&self) -> String {
        match self {
            SqlPredicate::True => "T".to_string(),
            SqlPredicate::False => "F".to_string(),
            SqlPredicate::BoolCol { src, col, expected } => format!("BC:{src}.{col}:{expected}"),
            SqlPredicate::Eq {
                src,
                col,
                val,
                nullable,
            } => {
                format!("EQ:{src}.{col}:{nullable}:{}", val.canon_key())
            }
            SqlPredicate::Neq {
                src,
                col,
                val,
                nullable,
            } => {
                format!("NEQ:{src}.{col}:{nullable}:{}", val.canon_key())
            }
            SqlPredicate::Is {
                src,
                col,
                val,
                negated,
            } => {
                format!("IS:{src}.{col}:{negated}:{}", val.canon_key())
            }
            SqlPredicate::Cmp { src, col, op, val } => {
                format!("CMP:{src}.{col}:{}:{}", op.as_sql(), val.canon_key())
            }
            SqlPredicate::In { src, col, vals } => {
                let parts: Vec<String> = vals.iter().map(SqlVal::canon_key).collect();
                format!("IN:{src}.{col}:[{}]", parts.join(","))
            }
            SqlPredicate::IsNull(s, c) => format!("NULL:{s}.{c}"),
            SqlPredicate::IsNotNull(s, c) => format!("NNULL:{s}.{c}"),
            SqlPredicate::CmpCol {
                lhs_src,
                lhs_col,
                op,
                rhs_src,
                rhs_col,
            } => format!(
                "CC:{lhs_src}.{lhs_col}:{}:{rhs_src}.{rhs_col}",
                cmp_op_key(*op)
            ),
            SqlPredicate::HasTag(i) => format!("HT:{i}"),
            SqlPredicate::WithoutTag(i) => format!("WT:{i}"),
            SqlPredicate::HasComp(i) => format!("HC:{i}"),
            SqlPredicate::WithoutComp(i) => format!("WC:{i}"),
            SqlPredicate::Exists {
                table,
                predicate,
                policy,
                negated,
            } => format!(
                "EX:{table:?}:{negated}:{:?}:({})",
                policy,
                predicate.canon_key()
            ),
            SqlPredicate::And(ps) => {
                let parts: Vec<String> = ps.iter().map(SqlPredicate::canon_key).collect();
                format!("AND({})", parts.join(","))
            }
            SqlPredicate::Or(ps) => {
                let parts: Vec<String> = ps.iter().map(SqlPredicate::canon_key).collect();
                format!("OR({})", parts.join(","))
            }
        }
    }

    pub fn is_true(&self) -> bool {
        matches!(self, SqlPredicate::True)
    }

    /// Whether the predicate has a correlated `EXISTS`.
    pub fn has_exists(&self) -> bool {
        match self {
            SqlPredicate::Exists { .. } => true,
            SqlPredicate::And(ps) | SqlPredicate::Or(ps) => ps.iter().any(SqlPredicate::has_exists),
            _ => false,
        }
    }

    /// Whether a value of the predicate is computed at load time or read
    /// from the viewer.
    pub fn has_route_bind(&self) -> bool {
        match self {
            SqlPredicate::Eq { val, .. }
            | SqlPredicate::Neq { val, .. }
            | SqlPredicate::Is { val, .. }
            | SqlPredicate::Cmp { val, .. } => val.is_route_bind(),
            SqlPredicate::In { vals, .. } => vals.iter().any(SqlVal::is_route_bind),
            SqlPredicate::Exists { predicate, .. } => predicate.has_route_bind(),
            SqlPredicate::And(ps) | SqlPredicate::Or(ps) => {
                ps.iter().any(SqlPredicate::has_route_bind)
            }
            _ => false,
        }
    }

    /// The inner tables of every correlated `EXISTS`, nested ones included.
    pub fn exists_tables(&self, out: &mut Vec<TableRef>) {
        match self {
            SqlPredicate::Exists {
                table, predicate, ..
            } => {
                if !out.contains(table) {
                    out.push(*table);
                }
                predicate.exists_tables(out);
            }
            SqlPredicate::And(ps) | SqlPredicate::Or(ps) => {
                for p in ps {
                    p.exists_tables(out);
                }
            }
            _ => {}
        }
    }
}

impl PartialEq for SqlPredicate {
    fn eq(&self, other: &Self) -> bool {
        self.canon_key() == other.canon_key()
    }
}

impl Eq for SqlPredicate {}

#[derive(Clone, Debug)]
pub enum SubstVal {
    Sql(SqlVal),
    /// The viewer's user row, bound by `Some(me)` on `Viewer.current()`.
    Viewer,
    Dynamic,
}

pub type SubstEnv = BTreeMap<String, SubstVal>;

fn is_sql_scalar_ty(tir: &TirProgram, ty: &Ty) -> bool {
    let inner = match ty {
        Ty::Option(i) => i.as_ref(),
        other => other,
    };
    match inner {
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
        _ => false,
    }
}

/// Evaluates an expression in a substitution environment to a static/bindable `SqlVal`,
/// respecting depth-0/1/2 rules for route/query entity parameters. Route
/// bind expressions and viewer values never evaluate (see `eval_route_val`).
pub fn eval_sql_val(tir: &TirProgram, env: &SubstEnv, expr: &ast::Expr) -> Option<SqlVal> {
    eval_val(tir, env, expr, false)
}

/// `eval_sql_val`, also evaluating `Int` route bind expressions (`+`, `-`,
/// `*`, unary `-`, `if`/`else` over guard expressions) and the viewer's id
/// and non-`server` columns, which `Query` and `Count` slices bind.
pub fn eval_route_val(tir: &TirProgram, env: &SubstEnv, expr: &ast::Expr) -> Option<SqlVal> {
    eval_val(tir, env, expr, true)
}

/// A route bind expression leaf or node of an `Int` value.
pub fn bind_expr(v: SqlVal) -> Option<RouteBindExpr> {
    if !v.is_int()
        || matches!(
            v,
            SqlVal::ViewerCol { .. }
                | SqlVal::QueryParam { .. }
                | SqlVal::RouteParam { col: Some(_), .. }
        )
    {
        return None;
    }
    Some(match v {
        SqlVal::Computed(e) => *e,
        other => RouteBindExpr::Val(other),
    })
}

/// The value of a block that is one expression statement.
fn block_value(b: &ast::Block) -> Option<&ast::Expr> {
    match b.stmts.as_slice() {
        [
            ast::Stmt {
                kind: ast::StmtKind::Expr(e),
                ..
            },
        ] => Some(e),
        _ => None,
    }
}

/// Whether `expr` is `Viewer.current()`.
pub fn is_viewer_current(expr: &ast::Expr) -> bool {
    is_viewer_effect(expr, "current")
}

/// Whether `expr` is `Viewer.<name>()`.
fn is_viewer_effect(expr: &ast::Expr, name: &str) -> bool {
    match &expr.kind {
        ast::ExprKind::Field { target, field } => {
            matches!(&target.kind, ast::ExprKind::TypeRef(t) if t == "Viewer") && field.name == name
        }
        ast::ExprKind::MethodCall {
            target,
            method,
            args,
            ..
        } => {
            matches!(&target.kind, ast::ExprKind::TypeRef(t) if t == "Viewer")
                && method.name == name
                && args.is_empty()
        }
        _ => false,
    }
}

/// A field of the viewer's user row as a bind: `id` is the viewer id, and a
/// non-`server` scalar column is a viewer column.
fn viewer_field(tir: &TirProgram, field: &str) -> Option<SqlVal> {
    if field == "id" {
        return Some(SqlVal::ViewerId);
    }
    let u = tir.auth_user?;
    let col = tir.entities[u].columns.iter().find(|c| c.name == field)?;
    if col.modifier == ColumnModifier::Server || !is_sql_scalar_ty(tir, &col.ty) {
        return None;
    }
    Some(SqlVal::ViewerCol {
        col: col.name.clone(),
        ty: col.ty.clone(),
    })
}

/// A guard expression over route parameters and constants: literals, unit
/// variants, `None`, `Some(..)`, route parameters that are not entities or
/// scopes, constants, unary `-`/`!`, comparisons, `&&`, and `||`.
pub fn static_guard(
    tir: &TirProgram,
    env: &SubstEnv,
    expr: &ast::Expr,
) -> Option<crate::tir::GuardExpr> {
    use crate::tir::{GuardCmp, GuardExpr as G};
    fn text(ty: &Ty) -> bool {
        match ty {
            Ty::Option(i) => text(i),
            Ty::String | Ty::Id(_) => true,
            _ => false,
        }
    }
    let ty_of = |g: &G| -> Option<Ty> {
        match g {
            G::Str(_) => Some(Ty::String),
            G::Param(p) => env.values().find_map(|v| match v {
                SubstVal::Sql(SqlVal::RouteParam {
                    param_name,
                    col: None,
                    ty,
                }) if param_name == p => Some(ty.clone()),
                _ => None,
            }),
            G::Const(i) => Some(tir.consts[*i].ty.clone()),
            _ => None,
        }
    };
    match &expr.kind {
        ast::ExprKind::Int(n) => Some(G::Int(*n)),
        ast::ExprKind::Bool(b) => Some(G::Bool(*b)),
        ast::ExprKind::Str(parts) => {
            let mut s = String::new();
            for p in parts {
                match p {
                    StrPart::Lit(t) => s.push_str(t),
                    StrPart::Expr(..) => return None,
                }
            }
            Some(G::Str(s))
        }
        ast::ExprKind::TypeRef(n) if n == "None" => Some(G::None),
        ast::ExprKind::Call { callee, args, .. }
            if matches!(&callee.kind, ast::ExprKind::TypeRef(n) if n == "Some")
                && args.len() == 1
                && args[0].name.is_none() =>
        {
            static_guard(tir, env, &args[0].value)
        }
        ast::ExprKind::EnumVariant {
            enum_name,
            variant,
            args,
            ..
        } if args.is_empty() => {
            let &ei = tir.enum_by_name.get(&enum_name.name)?;
            if !tir.enums[ei].is_unit {
                return None;
            }
            let vi = tir.enums[ei]
                .variants
                .iter()
                .position(|v| v.name == variant.name)?;
            Some(G::Variant(ei, vi))
        }
        ast::ExprKind::Var(v) => match env.get(v) {
            Some(SubstVal::Sql(SqlVal::RouteParam {
                param_name,
                col: None,
                ty,
            })) if !matches!(ty, Ty::Entity(_) | Ty::Scope(_)) => {
                Some(G::Param(param_name.clone()))
            }
            _ => None,
        },
        ast::ExprKind::Const(name) => {
            let &ci = tir.const_by_name.get(name)?;
            is_sql_scalar_ty(tir, &tir.consts[ci].ty).then_some(G::Const(ci))
        }
        ast::ExprKind::Unary { op, expr: inner } => {
            let x = Box::new(static_guard(tir, env, inner)?);
            Some(match op {
                UnaryOp::Neg => G::Neg(x),
                UnaryOp::Not => G::Not(x),
            })
        }
        ast::ExprKind::Binary { op, left, right } => {
            let cmp = match op {
                BinaryOp::Eq => Some(GuardCmp::Eq),
                BinaryOp::Ne => Some(GuardCmp::Ne),
                BinaryOp::Lt => Some(GuardCmp::Lt),
                BinaryOp::Le => Some(GuardCmp::Le),
                BinaryOp::Gt => Some(GuardCmp::Gt),
                BinaryOp::Ge => Some(GuardCmp::Ge),
                BinaryOp::And | BinaryOp::Or => None,
                _ => return None,
            };
            let l = Box::new(static_guard(tir, env, left)?);
            let r = Box::new(static_guard(tir, env, right)?);
            Some(match (op, cmp) {
                (BinaryOp::And, _) => G::And(l, r),
                (BinaryOp::Or, _) => G::Or(l, r),
                (_, Some(c)) => {
                    let s = [&l, &r].iter().any(|g| ty_of(g).is_some_and(|t| text(&t)));
                    G::Cmp(c, s, l, r)
                }
                _ => return None,
            })
        }
        _ => None,
    }
}

fn eval_val(tir: &TirProgram, env: &SubstEnv, expr: &ast::Expr, binds: bool) -> Option<SqlVal> {
    if binds {
        match &expr.kind {
            ast::ExprKind::Binary { op, left, right }
                if matches!(op, BinaryOp::Add | BinaryOp::Sub | BinaryOp::Mul) =>
            {
                let l = eval_val(tir, env, left, true)?;
                let r = eval_val(tir, env, right, true)?;
                if let (SqlVal::Int(a), SqlVal::Int(b)) = (&l, &r) {
                    let v = match op {
                        BinaryOp::Add => a.checked_add(*b),
                        BinaryOp::Sub => a.checked_sub(*b),
                        _ => a.checked_mul(*b),
                    }?;
                    return (v.unsigned_abs() < (1u64 << 53)).then_some(SqlVal::Int(v));
                }
                let (l, r) = (Box::new(bind_expr(l)?), Box::new(bind_expr(r)?));
                return Some(SqlVal::Computed(Box::new(match op {
                    BinaryOp::Add => RouteBindExpr::Add(l, r),
                    BinaryOp::Sub => RouteBindExpr::Sub(l, r),
                    _ => RouteBindExpr::Mul(l, r),
                })));
            }
            ast::ExprKind::Unary {
                op: UnaryOp::Neg,
                expr: inner,
            } => {
                let v = eval_val(tir, env, inner, true)?;
                if let SqlVal::Int(n) = v {
                    return n.checked_neg().map(SqlVal::Int);
                }
                if v.is_int() {
                    return Some(SqlVal::Computed(Box::new(RouteBindExpr::Neg(Box::new(
                        bind_expr(v)?,
                    )))));
                }
            }
            ast::ExprKind::If {
                cond,
                then_block,
                else_block: Some(else_block),
            } => {
                let c = static_guard(tir, env, cond)?;
                let a = bind_expr(eval_val(tir, env, block_value(then_block)?, true)?)?;
                let b = bind_expr(eval_val(tir, env, block_value(else_block)?, true)?)?;
                return Some(SqlVal::Computed(Box::new(RouteBindExpr::If(
                    c,
                    Box::new(a),
                    Box::new(b),
                ))));
            }
            ast::ExprKind::Var(v) => {
                return match env.get(v) {
                    Some(SubstVal::Sql(sv)) => Some(sv.clone()),
                    Some(SubstVal::Viewer) => Some(SqlVal::ViewerId),
                    _ => None,
                };
            }
            ast::ExprKind::Field { target, field } => {
                if let Some(SqlVal::ViewerId) = eval_val(tir, env, target, true) {
                    return viewer_field(tir, &field.name);
                }
            }
            _ => {}
        }
    }
    // `Viewer.required()` type-checks only directly inside a `server action`
    // whose policy admits signed-in callers only, where `__viewer` is the
    // caller's session record: its id and non-`server` columns bind.
    if is_viewer_effect(expr, "required") {
        return Some(SqlVal::ViewerId);
    }
    if let ast::ExprKind::Field { target, field } = &expr.kind
        && is_viewer_effect(target, "required")
    {
        return viewer_field(tir, &field.name);
    }
    match &expr.kind {
        ast::ExprKind::Int(n) => Some(SqlVal::Int(*n)),
        ast::ExprKind::Float(f) => Some(SqlVal::Float(*f)),
        ast::ExprKind::Bool(b) => Some(SqlVal::Bool(*b)),
        ast::ExprKind::Str(parts) => {
            let mut s = String::new();
            for p in parts {
                match p {
                    StrPart::Lit(lit) => s.push_str(lit),
                    StrPart::Expr(..) => return None,
                }
            }
            Some(SqlVal::Str(s))
        }
        ast::ExprKind::Unary {
            op: UnaryOp::Neg,
            expr: inner,
        } => match eval_val(tir, env, inner, binds)? {
            SqlVal::Int(n) => n.checked_neg().map(SqlVal::Int),
            SqlVal::Float(f) => Some(SqlVal::Float(-f)),
            _ => None,
        },
        ast::ExprKind::EnumVariant {
            enum_name,
            variant,
            args,
            ..
        } if args.is_empty() => {
            let &e_idx = tir.enum_by_name.get(&enum_name.name)?;
            if tir.enums[e_idx].is_unit {
                Some(SqlVal::Str(variant.name.clone()))
            } else {
                None
            }
        }
        ast::ExprKind::Const(cname) => {
            let &c_idx = tir.const_by_name.get(cname)?;
            let ty = tir.consts[c_idx].ty.clone();
            if is_sql_scalar_ty(tir, &ty) {
                Some(SqlVal::Const {
                    const_idx: c_idx,
                    ty,
                })
            } else {
                None
            }
        }
        ast::ExprKind::Var(v) => match env.get(v) {
            Some(SubstVal::Sql(sv)) if binds || !sv.is_route_bind() => Some(sv.clone()),
            _ => None,
        },
        ast::ExprKind::Field { target, field } => {
            let base = eval_val(tir, env, target, binds)?;
            match base {
                SqlVal::RouteParam {
                    param_name,
                    col: None,
                    ty,
                } => {
                    let (col_opt, next_ty) = resolve_param_field(tir, &ty, &field.name)?;
                    Some(SqlVal::RouteParam {
                        param_name,
                        col: col_opt,
                        ty: next_ty,
                    })
                }
                SqlVal::RouteParam {
                    param_name,
                    col: Some(c),
                    ty,
                } => {
                    // Depth-2 `.id` on a direct FK/scope column is still the same SQL column.
                    if field.name == "id" {
                        let tref = match ty {
                            Ty::Entity(i) => Some(TableRef::Entity(i)),
                            Ty::Scope(i) => Some(TableRef::Scope(i)),
                            _ => None,
                        }?;
                        Some(SqlVal::RouteParam {
                            param_name,
                            col: Some(c),
                            ty: Ty::Id(tref),
                        })
                    } else {
                        None
                    }
                }
                SqlVal::QueryParam {
                    name,
                    col: None,
                    ty,
                } => {
                    let (col_opt, next_ty) = resolve_param_field(tir, &ty, &field.name)?;
                    Some(SqlVal::QueryParam {
                        name,
                        col: col_opt,
                        ty: next_ty,
                    })
                }
                SqlVal::QueryParam {
                    name,
                    col: Some(c),
                    ty,
                } => {
                    if field.name == "id" {
                        let tref = match ty {
                            Ty::Entity(i) => Some(TableRef::Entity(i)),
                            Ty::Scope(i) => Some(TableRef::Scope(i)),
                            _ => None,
                        }?;
                        Some(SqlVal::QueryParam {
                            name,
                            col: Some(c),
                            ty: Ty::Id(tref),
                        })
                    } else {
                        None
                    }
                }
                _ => None,
            }
        }
        _ => None,
    }
}

fn resolve_param_field(tir: &TirProgram, ty: &Ty, field: &str) -> Option<(Option<String>, Ty)> {
    match ty {
        Ty::Scope(s_idx) => {
            if field == "id" {
                return Some((None, Ty::Id(TableRef::Scope(*s_idx))));
            }
            let col = tir.scopes[*s_idx]
                .columns
                .iter()
                .find(|c| c.name == field)?;
            if col.modifier == ColumnModifier::Server {
                return None;
            }
            Some((Some(col.name.clone()), col.ty.clone()))
        }
        Ty::Entity(e_idx) => {
            if field == "id" {
                return Some((None, Ty::Id(TableRef::Entity(*e_idx))));
            }
            if field == "scope" {
                let sc_idx = tir.entities[*e_idx].scope?;
                return Some((Some("_scope".to_string()), Ty::Scope(sc_idx)));
            }
            let col = tir.entities[*e_idx]
                .columns
                .iter()
                .find(|c| c.name == field)?;
            if col.modifier == ColumnModifier::Server {
                return None;
            }
            Some((Some(col.name.clone()), col.ty.clone()))
        }
        _ => None,
    }
}
fn is_none_expr(expr: &ast::Expr) -> bool {
    matches!(&expr.kind, ast::ExprKind::TypeRef(name) if name == "None")
}

fn unwrap_some_expr(expr: &ast::Expr) -> Option<&ast::Expr> {
    if let ast::ExprKind::Call { callee, args, .. } = &expr.kind
        && let ast::ExprKind::TypeRef(name) = &callee.kind
        && name == "Some"
        && args.len() == 1
        && args[0].name.is_none()
    {
        Some(&args[0].value)
    } else {
        None
    }
}

/// Negates a comparison operator of two non-`NULL` operands, or `IS` / `IS NOT`.
fn negate_cmp_op(op: CmpOp) -> CmpOp {
    match op {
        CmpOp::Eq => CmpOp::Ne,
        CmpOp::Ne => CmpOp::Eq,
        CmpOp::Is => CmpOp::IsNot,
        CmpOp::IsNot => CmpOp::Is,
        CmpOp::Lt => CmpOp::Ge,
        CmpOp::Le => CmpOp::Gt,
        CmpOp::Gt => CmpOp::Le,
        CmpOp::Ge => CmpOp::Lt,
    }
}

/// Negates a `SqlPredicate` using De Morgan's laws down to NULL-safe SQLite atoms.
/// Returns `None` if negation cannot be expressed soundly without raw `NOT (...)`.
pub fn negate_predicate(predicate: &SqlPredicate) -> Option<SqlPredicate> {
    match predicate {
        SqlPredicate::True => Some(SqlPredicate::False),
        SqlPredicate::False => Some(SqlPredicate::True),
        SqlPredicate::BoolCol { src, col, expected } => Some(SqlPredicate::BoolCol {
            src: *src,
            col: col.clone(),
            expected: !expected,
        }),
        SqlPredicate::Eq {
            src,
            col,
            val,
            nullable,
        } => Some(SqlPredicate::Neq {
            src: *src,
            col: col.clone(),
            val: val.clone(),
            nullable: *nullable,
        }),
        SqlPredicate::Neq {
            src,
            col,
            val,
            nullable,
        } => Some(SqlPredicate::Eq {
            src: *src,
            col: col.clone(),
            val: val.clone(),
            nullable: *nullable,
        }),
        SqlPredicate::Is {
            src,
            col,
            val,
            negated,
        } => Some(SqlPredicate::Is {
            src: *src,
            col: col.clone(),
            val: val.clone(),
            negated: !negated,
        }),
        SqlPredicate::Cmp { src, col, op, val } => Some(SqlPredicate::Cmp {
            src: *src,
            col: col.clone(),
            op: op.negate(),
            val: val.clone(),
        }),
        SqlPredicate::IsNull(s, c) => Some(SqlPredicate::IsNotNull(*s, c.clone())),
        SqlPredicate::IsNotNull(s, c) => Some(SqlPredicate::IsNull(*s, c.clone())),
        SqlPredicate::CmpCol {
            lhs_src,
            lhs_col,
            op,
            rhs_src,
            rhs_col,
        } => Some(SqlPredicate::CmpCol {
            lhs_src: *lhs_src,
            lhs_col: lhs_col.clone(),
            op: negate_cmp_op(*op),
            rhs_src: *rhs_src,
            rhs_col: rhs_col.clone(),
        }),
        SqlPredicate::HasTag(i) => Some(SqlPredicate::WithoutTag(*i)),
        SqlPredicate::WithoutTag(i) => Some(SqlPredicate::HasTag(*i)),
        SqlPredicate::HasComp(i) => Some(SqlPredicate::WithoutComp(*i)),
        SqlPredicate::WithoutComp(i) => Some(SqlPredicate::HasComp(*i)),
        SqlPredicate::Exists {
            table,
            predicate,
            policy,
            negated,
        } => Some(SqlPredicate::Exists {
            table: *table,
            predicate: predicate.clone(),
            policy: policy.clone(),
            negated: !negated,
        }),
        SqlPredicate::In { .. } => None,
        SqlPredicate::And(ps) => {
            let mut out = Vec::with_capacity(ps.len());
            for p in ps {
                out.push(negate_predicate(p)?);
            }
            Some(simplify_predicate(SqlPredicate::Or(out)))
        }
        SqlPredicate::Or(ps) => {
            let mut out = Vec::with_capacity(ps.len());
            for p in ps {
                out.push(negate_predicate(p)?);
            }
            Some(simplify_predicate(SqlPredicate::And(out)))
        }
    }
}

/// How a nested `InnerTable.all().where { ... }.any?()` lowers.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ExistsMode {
    /// It does not lower: the predicate keeps it as a residual.
    Off,
    /// A correlated `EXISTS` with the inner table's read question conjoined
    /// (policy-checked statements).
    Checked,
    /// A correlated `EXISTS` without a policy (server-authority statements).
    Plain,
}

/// Extracts `(sql_predicate, is_exact)` from a `.where` predicate expression.
/// `is_exact == true` guarantees `sql_predicate` is 100% semantically equivalent to `expr`.
/// `is_exact == false` guarantees `expr => sql_predicate` (a sound over-approximation).
/// A nested `.any?()` stays a residual.
pub fn extract_sql_predicate(
    tir: &TirProgram,
    row_param: &str,
    row_tref: TableRef,
    env: &SubstEnv,
    expr: &ast::Expr,
) -> (SqlPredicate, bool) {
    extract_sql_predicate_in(tir, row_param, row_tref, env, expr, ExistsMode::Off)
}

/// `extract_sql_predicate`, lowering a nested `.any?()` to a correlated `EXISTS`
/// as `mode` says.
pub fn extract_sql_predicate_in(
    tir: &TirProgram,
    row_param: &str,
    row_tref: TableRef,
    env: &SubstEnv,
    expr: &ast::Expr,
    mode: ExistsMode,
) -> (SqlPredicate, bool) {
    let mut cx = PredicateCx {
        tir,
        env,
        rows: vec![(row_param.to_string(), row_tref)],
        mode,
        binds: false,
    };
    cx.predicate(expr)
}

/// `extract_sql_predicate_in` for a `Query` or `Count` slice: values may be
/// route bind expressions and viewer values.
pub fn extract_route_predicate(
    tir: &TirProgram,
    row_param: &str,
    row_tref: TableRef,
    env: &SubstEnv,
    expr: &ast::Expr,
    mode: ExistsMode,
) -> (SqlPredicate, bool) {
    let mut cx = PredicateCx {
        tir,
        env,
        rows: vec![(row_param.to_string(), row_tref)],
        mode,
        binds: true,
    };
    cx.predicate(expr)
}

/// The row variables in scope while extracting a predicate: the query's row,
/// then one per enclosing `EXISTS`, outermost first.
struct PredicateCx<'a> {
    tir: &'a TirProgram,
    env: &'a SubstEnv,
    rows: Vec<(String, TableRef)>,
    mode: ExistsMode,
    /// Values may be route bind expressions and viewer values.
    binds: bool,
}

impl PredicateCx<'_> {
    /// The source a row variable names; the innermost binding wins.
    fn row_of(&self, v: &str) -> Option<usize> {
        self.rows.iter().rposition(|(n, _)| n == v)
    }

    /// Whether an expression reads a row variable.
    fn mentions_row(&self, expr: &ast::Expr) -> bool {
        match &expr.kind {
            ast::ExprKind::Var(v) => self.row_of(v).is_some(),
            ast::ExprKind::Field { target, .. } => self.mentions_row(target),
            ast::ExprKind::Unary { expr, .. } => self.mentions_row(expr),
            ast::ExprKind::Call { callee, args, .. } => {
                self.mentions_row(callee) || args.iter().any(|a| self.mentions_row(&a.value))
            }
            ast::ExprKind::MethodCall { target, args, .. } => {
                self.mentions_row(target) || args.iter().any(|a| self.mentions_row(&a.value))
            }
            ast::ExprKind::Binary { left, right, .. } => {
                self.mentions_row(left) || self.mentions_row(right)
            }
            _ => false,
        }
    }

    /// A bindable value that reads no row variable.
    fn value(&self, expr: &ast::Expr) -> Option<SqlVal> {
        if self.mentions_row(expr) {
            return None;
        }
        eval_val(self.tir, self.env, expr, self.binds)
    }

    /// A column of a row in scope: `(src, col, type, nullable)`.
    fn row_col(&self, expr: &ast::Expr) -> Option<(usize, String, Ty, bool)> {
        let tir = self.tir;
        match &expr.kind {
            ast::ExprKind::Var(v) => {
                let src = self.row_of(v)?;
                Some((src, "id".to_string(), Ty::Id(self.rows[src].1), false))
            }
            ast::ExprKind::Field { target, field } => {
                if let ast::ExprKind::Var(v) = &target.kind
                    && let Some(src) = self.row_of(v)
                {
                    let row_tref = self.rows[src].1;
                    if field.name == "id" {
                        return Some((src, "id".to_string(), Ty::Id(row_tref), false));
                    }
                    if field.name == "scope"
                        && let TableRef::Entity(e_idx) = row_tref
                        && let Some(sc_idx) = tir.entities[e_idx].scope
                    {
                        return Some((src, "_scope".to_string(), Ty::Scope(sc_idx), false));
                    }
                    if field.name == "entity"
                        && let TableRef::Component(c_idx) = row_tref
                    {
                        return Some((
                            src,
                            "entity_id".to_string(),
                            Ty::Id(tir.components[c_idx].target),
                            false,
                        ));
                    }
                    let col = tir
                        .table_columns(row_tref)
                        .iter()
                        .find(|c| c.name == field.name)?;
                    let nullable = matches!(col.ty, Ty::Option(_));
                    return Some((src, col.name.clone(), col.ty.clone(), nullable));
                }
                // `row.fk.id` or `row.scope.id`
                if field.name == "id" {
                    let (src, col_name, col_ty, nullable) = self.row_col(target)?;
                    if nullable {
                        return None;
                    }
                    match col_ty {
                        Ty::Entity(i) => Some((src, col_name, Ty::Id(TableRef::Entity(i)), false)),
                        Ty::Scope(i) => Some((src, col_name, Ty::Id(TableRef::Scope(i)), false)),
                        _ => None,
                    }
                } else {
                    None
                }
            }
            _ => None,
        }
    }

    /// `row.get(Comp)` on the query's own row for a synced component.
    fn get_comp(&self, expr: &ast::Expr) -> Option<usize> {
        if let ast::ExprKind::MethodCall {
            target,
            method,
            args,
            ..
        } = &expr.kind
            && method.name == "get"
            && let ast::ExprKind::Var(v) = &target.kind
            && self.row_of(v) == Some(0)
            && args.len() == 1
            && args[0].name.is_none()
            && let ast::ExprKind::TypeRef(cname) = &args[0].value.kind
            && let Some(&c_idx) = self.tir.component_by_name.get(cname)
            && self.tir.components[c_idx].tier == ast::StorageTier::Synced
        {
            Some(c_idx)
        } else {
            None
        }
    }

    fn predicate(&mut self, expr: &ast::Expr) -> (SqlPredicate, bool) {
        if let Some(rq) = self.tir.relational_queries.get(&expr.span) {
            if rq.is_any {
                return self.exists(rq);
            }
            return (SqlPredicate::True, false);
        }
        match &expr.kind {
            ast::ExprKind::Bool(true) => (SqlPredicate::True, true),
            ast::ExprKind::Bool(false) => (SqlPredicate::False, true),
            ast::ExprKind::Unary {
                op: UnaryOp::Not,
                expr: inner,
            } => {
                let (p, exact) = self.predicate(inner);
                if exact && let Some(neg) = negate_predicate(&p) {
                    (simplify_predicate(neg), true)
                } else {
                    (SqlPredicate::True, false)
                }
            }
            ast::ExprKind::Binary {
                op: BinaryOp::And,
                left,
                right,
            } => {
                let (pl, el) = self.predicate(left);
                let (pr, er) = self.predicate(right);
                (
                    simplify_predicate(SqlPredicate::And(vec![pl, pr])),
                    el && er,
                )
            }
            ast::ExprKind::Binary {
                op: BinaryOp::Or,
                left,
                right,
            } => {
                let (pl, el) = self.predicate(left);
                let (pr, er) = self.predicate(right);
                if pl.is_true() || pr.is_true() {
                    (SqlPredicate::True, false)
                } else {
                    (simplify_predicate(SqlPredicate::Or(vec![pl, pr])), el && er)
                }
            }
            // Bare boolean column: `row.flag` -> `t.flag = 1`
            ast::ExprKind::Field { .. } => {
                if let Some((src, col, ty, false)) = self.row_col(expr)
                    && ty == Ty::Bool
                {
                    return (
                        SqlPredicate::BoolCol {
                            src,
                            col,
                            expected: true,
                        },
                        true,
                    );
                }
                (SqlPredicate::True, false)
            }
            // `row.has?(Tag)` for synced tags on the query's own row
            ast::ExprKind::MethodCall {
                target,
                method,
                args,
                ..
            } if method.name == "has?" => {
                if let ast::ExprKind::Var(v) = &target.kind
                    && self.row_of(v) == Some(0)
                    && args.len() == 1
                    && args[0].name.is_none()
                    && let ast::ExprKind::TypeRef(tname) = &args[0].value.kind
                    && let Some(&t_idx) = self.tir.tag_by_name.get(tname)
                    && self.tir.tags[t_idx].tier == ast::TagTier::Synced
                {
                    return (SqlPredicate::HasTag(t_idx), true);
                }
                (SqlPredicate::True, false)
            }
            ast::ExprKind::Binary { op, left, right } => match op {
                BinaryOp::Eq | BinaryOp::Ne => {
                    let is_eq = *op == BinaryOp::Eq;
                    // `row.get(Comp) == None` / `!= None` (or symmetric)
                    for (a, b) in [(left, right), (right, left)] {
                        if let Some(c_idx) = self.get_comp(a)
                            && is_none_expr(b)
                        {
                            return (
                                if is_eq {
                                    SqlPredicate::WithoutComp(c_idx)
                                } else {
                                    SqlPredicate::HasComp(c_idx)
                                },
                                true,
                            );
                        }
                    }
                    if let Some(p) =
                        self.cmp_cols(left, right, if is_eq { CmpOp::Eq } else { CmpOp::Ne })
                    {
                        return (p, true);
                    }
                    // Try col on LHS, val on RHS; then symmetric col on RHS, val on LHS.
                    if let Some(p) = self.eq_predicate(left, right, is_eq) {
                        return (p, true);
                    }
                    if let Some(p) = self.eq_predicate(right, left, is_eq) {
                        return (p, true);
                    }
                    (SqlPredicate::True, false)
                }
                BinaryOp::Lt | BinaryOp::Le | BinaryOp::Gt | BinaryOp::Ge => {
                    let cmp_op = match op {
                        BinaryOp::Lt => SqlCmpOp::Lt,
                        BinaryOp::Le => SqlCmpOp::Le,
                        BinaryOp::Gt => SqlCmpOp::Gt,
                        BinaryOp::Ge => SqlCmpOp::Ge,
                        _ => unreachable!(),
                    };
                    let col_op = match cmp_op {
                        SqlCmpOp::Lt => CmpOp::Lt,
                        SqlCmpOp::Le => CmpOp::Le,
                        SqlCmpOp::Gt => CmpOp::Gt,
                        SqlCmpOp::Ge => CmpOp::Ge,
                    };
                    if let Some(p) = self.cmp_cols(left, right, col_op) {
                        return (p, true);
                    }
                    if let Some((src, col, _ty, false)) = self.row_col(left)
                        && let Some(val) = self.value(right)
                        && !val.is_option_ty()
                    {
                        return (
                            SqlPredicate::Cmp {
                                src,
                                col,
                                op: cmp_op,
                                val,
                            },
                            true,
                        );
                    }
                    if let Some((src, col, _ty, false)) = self.row_col(right)
                        && let Some(val) = self.value(left)
                        && !val.is_option_ty()
                    {
                        return (
                            SqlPredicate::Cmp {
                                src,
                                col,
                                op: cmp_op.flip(),
                                val,
                            },
                            true,
                        );
                    }
                    (SqlPredicate::True, false)
                }
                _ => (SqlPredicate::True, false),
            },
            _ => (SqlPredicate::True, false),
        }
    }

    /// A comparison of two row columns. Equality and inequality compare with
    /// `IS` / `IS NOT` when either column is `Option<T>`; ordered comparisons
    /// need both columns non-`Option`.
    fn cmp_cols(&self, left: &ast::Expr, right: &ast::Expr, op: CmpOp) -> Option<SqlPredicate> {
        // Only inside an `EXISTS`, where a column of the inner row meets a
        // column of an outer one.
        if self.rows.len() < 2 {
            return None;
        }
        let (lhs_src, lhs_col, _, ln) = self.row_col(left)?;
        let (rhs_src, rhs_col, _, rn) = self.row_col(right)?;
        let nullable = ln || rn;
        let op = match op {
            CmpOp::Eq if nullable => CmpOp::Is,
            CmpOp::Ne if nullable => CmpOp::IsNot,
            CmpOp::Eq | CmpOp::Ne => op,
            _ if nullable => return None,
            _ => op,
        };
        Some(SqlPredicate::CmpCol {
            lhs_src,
            lhs_col,
            op,
            rhs_src,
            rhs_col,
        })
    }

    fn eq_predicate(
        &self,
        col_expr: &ast::Expr,
        val_expr: &ast::Expr,
        is_eq: bool,
    ) -> Option<SqlPredicate> {
        let (src, col, col_ty, nullable) = self.row_col(col_expr)?;
        if nullable {
            if is_none_expr(val_expr) {
                return Some(if is_eq {
                    SqlPredicate::IsNull(src, col)
                } else {
                    SqlPredicate::IsNotNull(src, col)
                });
            }
            if let Some(inner_val_expr) = unwrap_some_expr(val_expr) {
                let val = self.value(inner_val_expr)?;
                if val.is_option_ty() {
                    return None;
                }
                return Some(if is_eq {
                    SqlPredicate::Eq {
                        src,
                        col,
                        val,
                        nullable: true,
                    }
                } else {
                    SqlPredicate::Neq {
                        src,
                        col,
                        val,
                        nullable: true,
                    }
                });
            }
            let val = self.value(val_expr)?;
            if val.is_option_ty() {
                return Some(SqlPredicate::Is {
                    src,
                    col,
                    val,
                    negated: !is_eq,
                });
            }
            return None;
        }

        // Non-nullable column
        if col_ty == Ty::Bool
            && let ast::ExprKind::Bool(b) = val_expr.kind
        {
            return Some(SqlPredicate::BoolCol {
                src,
                col,
                expected: if is_eq { b } else { !b },
            });
        }
        let val = self.value(val_expr)?;
        if val.is_option_ty() {
            return None;
        }
        Some(if is_eq {
            SqlPredicate::Eq {
                src,
                col,
                val,
                nullable: false,
            }
        } else {
            SqlPredicate::Neq {
                src,
                col,
                val,
                nullable: false,
            }
        })
    }

    /// `InnerTable.all().where { inner => ... }.any?()` (or `.in(scope)`) as a
    /// correlated `EXISTS`. The inner `.where` must lower exactly; in a
    /// policy-checked statement the inner table's read question must lower to
    /// SQL. Otherwise the predicate is a residual.
    fn exists(&mut self, rq: &crate::tir::RelationalQuery) -> (SqlPredicate, bool) {
        use crate::tir::{RelSourceKind, RelStage};
        let residual = (SqlPredicate::True, false);
        if self.mode == ExistsMode::Off {
            return residual;
        }
        let tref = match rq.source.kind {
            RelSourceKind::Entity(e) => TableRef::Entity(e),
            RelSourceKind::Scope(s) => TableRef::Scope(s),
            RelSourceKind::Derive { .. } => return residual,
        };
        if !rq.source.with_filters.is_empty() || !rq.source.without_filters.is_empty() {
            return residual;
        }
        let policy = match self.mode {
            ExistsMode::Checked => {
                if let TableRef::Entity(e) = tref
                    && self.tir.entities[e].tier != ast::StorageTier::Synced
                {
                    return residual;
                }
                match crate::policy_sql::Translator::new(self.tir)
                    .question(tref, ast::PolicyAction::Read)
                {
                    Some(b) => Some(crate::sqlterm::B::of(&b, &[])),
                    None => return residual,
                }
            }
            _ => None,
        };
        let src = self.rows.len();
        let mut predicates = Vec::new();
        if let Some(sc) = &rq.source.scope {
            if let Some((s2, c2, _, false)) = self.row_col(sc) {
                predicates.push(SqlPredicate::CmpCol {
                    lhs_src: src,
                    lhs_col: "_scope".into(),
                    op: CmpOp::Eq,
                    rhs_src: s2,
                    rhs_col: c2,
                });
            } else if let Some(val) = self.value(sc)
                && !val.is_option_ty()
            {
                predicates.push(SqlPredicate::Eq {
                    src,
                    col: "_scope".into(),
                    val,
                    nullable: false,
                });
            } else {
                return residual;
            }
        }
        for st in &rq.stages {
            let (params, cond) = match st {
                RelStage::Where { params, cond, .. } => (params, cond),
                RelStage::Any {
                    params,
                    cond: Some(cond),
                    ..
                } => (params, cond),
                RelStage::Any { cond: None, .. } => continue,
                _ => return residual,
            };
            let p = params.first().map(String::as_str).unwrap_or("__r");
            self.rows.push((p.to_string(), tref));
            let (pp, ex) = self.predicate(cond);
            self.rows.pop();
            if !ex {
                return residual;
            }
            predicates.push(pp);
        }
        (
            SqlPredicate::Exists {
                table: tref,
                predicate: Box::new(simplify_predicate(SqlPredicate::And(predicates))),
                policy,
                negated: false,
            },
            true,
        )
    }
}

/// Simplifies a `SqlPredicate`: flattens nested `And`/`Or`, deduplicates, drops identities,
/// factors common `And` prefixes across `Or` branches, and folds same-column equalities
/// in `Or` into `IN (...)`.
pub fn simplify_predicate(predicate: SqlPredicate) -> SqlPredicate {
    match predicate {
        SqlPredicate::In { src, col, vals } => {
            let mut seen = BTreeSet::new();
            let mut deduped = Vec::new();
            for v in vals {
                if seen.insert(v.canon_key()) {
                    deduped.push(v);
                }
            }
            match deduped.len() {
                0 => SqlPredicate::False,
                1 => SqlPredicate::Eq {
                    src,
                    col,
                    val: deduped.pop().unwrap(),
                    nullable: false,
                },
                _ => SqlPredicate::In {
                    src,
                    col,
                    vals: deduped,
                },
            }
        }
        SqlPredicate::And(ps) => {
            let mut flat = Vec::new();
            let mut seen = BTreeSet::new();
            for p in ps {
                let sp = simplify_predicate(p);
                match sp {
                    SqlPredicate::True => continue,
                    SqlPredicate::False => return SqlPredicate::False,
                    SqlPredicate::And(inner) => {
                        for ip in inner {
                            if seen.insert(ip.canon_key()) {
                                flat.push(ip);
                            }
                        }
                    }
                    other => {
                        if seen.insert(other.canon_key()) {
                            flat.push(other);
                        }
                    }
                }
            }
            match flat.len() {
                0 => SqlPredicate::True,
                1 => flat.pop().unwrap(),
                _ => SqlPredicate::And(flat),
            }
        }
        SqlPredicate::Or(ps) => {
            let mut flat = Vec::new();
            let mut seen = BTreeSet::new();
            for p in ps {
                let sp = simplify_predicate(p);
                match sp {
                    SqlPredicate::False => continue,
                    SqlPredicate::True => return SqlPredicate::True,
                    SqlPredicate::Or(inner) => {
                        for ip in inner {
                            if seen.insert(ip.canon_key()) {
                                flat.push(ip);
                            }
                        }
                    }
                    other => {
                        if seen.insert(other.canon_key()) {
                            flat.push(other);
                        }
                    }
                }
            }
            if flat.is_empty() {
                return SqlPredicate::False;
            }
            if flat.len() == 1 {
                return flat.pop().unwrap();
            }

            // Factor common `And` terms across all `Or` branches:
            // `(A && B) || (A && C)` -> `A && (B || C)`.
            let branch_terms: Vec<Vec<SqlPredicate>> = flat
                .iter()
                .map(|p| match p {
                    SqlPredicate::And(xs) => xs.clone(),
                    other => vec![other.clone()],
                })
                .collect();
            let mut common_keys: BTreeSet<String> = branch_terms[0]
                .iter()
                .map(SqlPredicate::canon_key)
                .collect();
            for terms in &branch_terms[1..] {
                let ks: BTreeSet<String> = terms.iter().map(SqlPredicate::canon_key).collect();
                common_keys = common_keys.intersection(&ks).cloned().collect();
            }
            if !common_keys.is_empty() {
                let common: Vec<SqlPredicate> = branch_terms[0]
                    .iter()
                    .filter(|t| common_keys.contains(&t.canon_key()))
                    .cloned()
                    .collect();
                let mut remainders = Vec::new();
                for terms in branch_terms {
                    let rem: Vec<SqlPredicate> = terms
                        .into_iter()
                        .filter(|t| !common_keys.contains(&t.canon_key()))
                        .collect();
                    remainders.push(simplify_predicate(SqlPredicate::And(rem)));
                }
                let mut combined = common;
                combined.push(simplify_predicate(SqlPredicate::Or(remainders)));
                return simplify_predicate(SqlPredicate::And(combined));
            }

            // Fold same-column `Eq` / `In` disjuncts into `In`.
            let mut eq_groups: BTreeMap<(usize, String), Vec<SqlVal>> = BTreeMap::new();
            let mut eq_counts: BTreeMap<(usize, String), usize> = BTreeMap::new();
            for p in &flat {
                match p {
                    SqlPredicate::Eq { src, col, val, .. } => {
                        let k = (*src, col.clone());
                        eq_groups.entry(k.clone()).or_default().push(val.clone());
                        *eq_counts.entry(k).or_insert(0) += 1;
                    }
                    SqlPredicate::In { src, col, vals } => {
                        let k = (*src, col.clone());
                        eq_groups
                            .entry(k.clone())
                            .or_default()
                            .extend(vals.iter().cloned());
                        *eq_counts.entry(k).or_insert(0) += 1;
                    }
                    _ => {}
                }
            }
            let folded_cols: BTreeSet<(usize, String)> = eq_counts
                .into_iter()
                .filter_map(|(c, cnt)| if cnt >= 2 { Some(c) } else { None })
                .collect();
            if !folded_cols.is_empty() {
                let mut out = Vec::new();
                let mut emitted_cols = BTreeSet::new();
                for p in flat {
                    match &p {
                        SqlPredicate::Eq { src, col, .. } | SqlPredicate::In { src, col, .. }
                            if folded_cols.contains(&(*src, col.clone())) =>
                        {
                            let k = (*src, col.clone());
                            if emitted_cols.insert(k.clone()) {
                                let vals = eq_groups.remove(&k).unwrap_or_default();
                                out.push(simplify_predicate(SqlPredicate::In {
                                    src: *src,
                                    col: col.clone(),
                                    vals,
                                }));
                            }
                        }
                        _ => out.push(p),
                    }
                }
                return match out.len() {
                    0 => SqlPredicate::False,
                    1 => out.pop().unwrap(),
                    _ => SqlPredicate::Or(out),
                };
            }

            SqlPredicate::Or(flat)
        }
        other => other,
    }
}

/// Coalesces predicates from multiple consumers of the same table on a route.
pub fn coalesce_predicates(predicates: Vec<SqlPredicate>) -> SqlPredicate {
    if predicates.is_empty() {
        return SqlPredicate::True;
    }
    if predicates.iter().any(SqlPredicate::is_true) {
        return SqlPredicate::True;
    }
    simplify_predicate(SqlPredicate::Or(predicates))
}

/// Returns `true` if a row slice with predicate `slice_predicate` is guaranteed to cover every row
/// matching `target_predicate`.
pub fn predicate_covers(slice_predicate: &SqlPredicate, target_predicate: &SqlPredicate) -> bool {
    if slice_predicate.is_true() || slice_predicate == target_predicate {
        return true;
    }
    // If `target_predicate` is `And(terms)` and `slice_predicate` is one of `terms`, slice covers target.
    if let SqlPredicate::And(terms) = target_predicate
        && terms.iter().any(|t| predicate_covers(slice_predicate, t))
    {
        return true;
    }
    // If `slice_predicate` is `Or(branches)` and any branch covers `target_predicate`.
    if let SqlPredicate::Or(branches) = slice_predicate
        && branches
            .iter()
            .any(|b| predicate_covers(b, target_predicate))
    {
        return true;
    }
    false
}

/// Collects tag and component indices referenced by `HasTag`/`WithoutTag`/`HasComp`/`WithoutComp`.
pub fn collect_predicate_joins(
    predicate: &SqlPredicate,
    tags: &mut BTreeSet<usize>,
    comps: &mut BTreeSet<usize>,
) {
    match predicate {
        SqlPredicate::HasTag(i) | SqlPredicate::WithoutTag(i) => {
            tags.insert(*i);
        }
        SqlPredicate::HasComp(i) | SqlPredicate::WithoutComp(i) => {
            comps.insert(*i);
        }
        SqlPredicate::And(ps) | SqlPredicate::Or(ps) => {
            for p in ps {
                collect_predicate_joins(p, tags, comps);
            }
        }
        _ => {}
    }
}

/// Top-level `AND` constraints extracted from a `SqlPredicate` for SQLite B-tree index analysis.
#[derive(Clone, Debug, Default)]
pub struct IndexConstraints {
    pub eq_cols: BTreeSet<String>,
    pub in_cols: BTreeSet<String>,
    pub range_cols: BTreeSet<String>,
    pub all_filter_cols: BTreeSet<String>,
}

pub fn extract_index_constraints(predicate: &SqlPredicate) -> IndexConstraints {
    let mut out = IndexConstraints::default();
    collect_top_and_constraints(predicate, &mut out);
    collect_all_predicate_cols(predicate, &mut out.all_filter_cols);
    out
}

fn collect_top_and_constraints(predicate: &SqlPredicate, out: &mut IndexConstraints) {
    match predicate {
        SqlPredicate::And(ps) => {
            for p in ps {
                collect_top_and_constraints(p, out);
            }
        }
        SqlPredicate::BoolCol { src: 0, col, .. }
        | SqlPredicate::Eq { src: 0, col, .. }
        | SqlPredicate::IsNull(0, col) => {
            out.eq_cols.insert(col.clone());
        }
        SqlPredicate::Is {
            src: 0,
            col,
            negated: false,
            ..
        } => {
            out.eq_cols.insert(col.clone());
        }
        SqlPredicate::In { src: 0, col, vals } => {
            if vals.len() == 1 {
                out.eq_cols.insert(col.clone());
            } else if vals.len() > 1 {
                out.in_cols.insert(col.clone());
            }
        }
        SqlPredicate::Cmp { src: 0, col, .. } => {
            out.range_cols.insert(col.clone());
        }
        _ => {}
    }
}

fn collect_all_predicate_cols(predicate: &SqlPredicate, out: &mut BTreeSet<String>) {
    match predicate {
        SqlPredicate::BoolCol { src: 0, col, .. }
        | SqlPredicate::Eq { src: 0, col, .. }
        | SqlPredicate::Neq { src: 0, col, .. }
        | SqlPredicate::Is { src: 0, col, .. }
        | SqlPredicate::Cmp { src: 0, col, .. }
        | SqlPredicate::In { src: 0, col, .. }
        | SqlPredicate::IsNull(0, col)
        | SqlPredicate::IsNotNull(0, col) => {
            out.insert(col.clone());
        }
        SqlPredicate::CmpCol {
            lhs_src,
            lhs_col,
            rhs_src,
            rhs_col,
            ..
        } => {
            if *lhs_src == 0 {
                out.insert(lhs_col.clone());
            }
            if *rhs_src == 0 {
                out.insert(rhs_col.clone());
            }
        }
        SqlPredicate::Exists { predicate, .. } => collect_all_predicate_cols(predicate, out),
        SqlPredicate::And(ps) | SqlPredicate::Or(ps) => {
            for p in ps {
                collect_all_predicate_cols(p, out);
            }
        }
        _ => {}
    }
}
