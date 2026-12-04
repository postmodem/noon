//! Typed SQL predicate IR (`SqlVal`, `SqlPred`), call-site parameter substitution,
//! De Morgan NULL-safe normalization, route predicate coalescing, and SQLite rendering.

use std::collections::{BTreeMap, BTreeSet};

use crate::ast::{self, BinaryOp, ColumnModifier, StrPart, UnaryOp};
use crate::rir::sql_table_name;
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
}

impl SqlVal {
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
        }
    }

    pub fn is_option_ty(&self) -> bool {
        match self {
            SqlVal::RouteParam { ty, .. }
            | SqlVal::QueryParam { ty, .. }
            | SqlVal::Const { ty, .. } => matches!(ty, Ty::Option(_)),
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

#[derive(Clone, Debug)]
pub enum SqlPred {
    True,
    False,
    BoolCol {
        col: String,
        expected: bool,
    },
    Eq {
        col: String,
        val: SqlVal,
        nullable: bool,
    },
    Neq {
        col: String,
        val: SqlVal,
        nullable: bool,
    },
    /// `Option<T>` compared against an `Option<T>` runtime value (`IS ?` / `IS NOT ?`).
    Is {
        col: String,
        val: SqlVal,
        negated: bool,
    },
    Cmp {
        col: String,
        op: SqlCmpOp,
        val: SqlVal,
    },
    In {
        col: String,
        vals: Vec<SqlVal>,
    },
    IsNull(String),
    IsNotNull(String),
    HasTag(usize),
    WithoutTag(usize),
    HasComp(usize),
    WithoutComp(usize),
    And(Vec<SqlPred>),
    Or(Vec<SqlPred>),
}

impl SqlPred {
    pub fn canon_key(&self) -> String {
        match self {
            SqlPred::True => "T".to_string(),
            SqlPred::False => "F".to_string(),
            SqlPred::BoolCol { col, expected } => format!("BC:{col}:{expected}"),
            SqlPred::Eq { col, val, nullable } => {
                format!("EQ:{col}:{nullable}:{}", val.canon_key())
            }
            SqlPred::Neq { col, val, nullable } => {
                format!("NEQ:{col}:{nullable}:{}", val.canon_key())
            }
            SqlPred::Is { col, val, negated } => {
                format!("IS:{col}:{negated}:{}", val.canon_key())
            }
            SqlPred::Cmp { col, op, val } => {
                format!("CMP:{col}:{}:{}", op.as_sql(), val.canon_key())
            }
            SqlPred::In { col, vals } => {
                let parts: Vec<String> = vals.iter().map(SqlVal::canon_key).collect();
                format!("IN:{col}:[{}]", parts.join(","))
            }
            SqlPred::IsNull(c) => format!("NULL:{c}"),
            SqlPred::IsNotNull(c) => format!("NNULL:{c}"),
            SqlPred::HasTag(i) => format!("HT:{i}"),
            SqlPred::WithoutTag(i) => format!("WT:{i}"),
            SqlPred::HasComp(i) => format!("HC:{i}"),
            SqlPred::WithoutComp(i) => format!("WC:{i}"),
            SqlPred::And(ps) => {
                let parts: Vec<String> = ps.iter().map(SqlPred::canon_key).collect();
                format!("AND({})", parts.join(","))
            }
            SqlPred::Or(ps) => {
                let parts: Vec<String> = ps.iter().map(SqlPred::canon_key).collect();
                format!("OR({})", parts.join(","))
            }
        }
    }

    pub fn is_true(&self) -> bool {
        matches!(self, SqlPred::True)
    }
}

impl PartialEq for SqlPred {
    fn eq(&self, other: &Self) -> bool {
        self.canon_key() == other.canon_key()
    }
}

impl Eq for SqlPred {}

#[derive(Clone, Debug)]
pub enum SubstVal {
    Sql(SqlVal),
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
/// respecting depth-0/1/2 rules for route/query entity parameters.
pub fn eval_sql_val(tir: &TirProgram, env: &SubstEnv, expr: &ast::Expr) -> Option<SqlVal> {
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
        } => match eval_sql_val(tir, env, inner)? {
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
            Some(SubstVal::Sql(sv)) => Some(sv.clone()),
            _ => None,
        },
        ast::ExprKind::Field { target, field } => {
            let base = eval_sql_val(tir, env, target)?;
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

fn extract_row_col(
    tir: &TirProgram,
    row_param: &str,
    row_tref: TableRef,
    expr: &ast::Expr,
) -> Option<(String, Ty, bool)> {
    match &expr.kind {
        ast::ExprKind::Var(v) if v == row_param => {
            Some(("id".to_string(), Ty::Id(row_tref), false))
        }
        ast::ExprKind::Field { target, field } => {
            if let ast::ExprKind::Var(v) = &target.kind
                && v == row_param
            {
                if field.name == "id" {
                    return Some(("id".to_string(), Ty::Id(row_tref), false));
                }
                if field.name == "scope"
                    && let TableRef::Entity(e_idx) = row_tref
                    && let Some(sc_idx) = tir.entities[e_idx].scope
                {
                    return Some(("_scope".to_string(), Ty::Scope(sc_idx), false));
                }
                let col = tir
                    .table_columns(row_tref)
                    .iter()
                    .find(|c| c.name == field.name)?;
                let nullable = matches!(col.ty, Ty::Option(_));
                return Some((col.name.clone(), col.ty.clone(), nullable));
            }
            // `row.fk.id` or `row.scope.id`
            if field.name == "id" {
                let (col_name, col_ty, nullable) =
                    extract_row_col(tir, row_param, row_tref, target)?;
                if nullable {
                    return None;
                }
                match col_ty {
                    Ty::Entity(i) => Some((col_name, Ty::Id(TableRef::Entity(i)), false)),
                    Ty::Scope(i) => Some((col_name, Ty::Id(TableRef::Scope(i)), false)),
                    _ => None,
                }
            } else {
                None
            }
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

fn extract_get_comp(tir: &TirProgram, row_param: &str, expr: &ast::Expr) -> Option<usize> {
    if let ast::ExprKind::MethodCall {
        target,
        method,
        args,
        ..
    } = &expr.kind
        && method.name == "get"
        && let ast::ExprKind::Var(v) = &target.kind
        && v == row_param
        && args.len() == 1
        && args[0].name.is_none()
        && let ast::ExprKind::TypeRef(cname) = &args[0].value.kind
        && let Some(&c_idx) = tir.component_by_name.get(cname)
        && tir.components[c_idx].tier == ast::StorageTier::Synced
    {
        Some(c_idx)
    } else {
        None
    }
}

/// Negates a `SqlPred` using De Morgan's laws down to NULL-safe SQLite atoms.
/// Returns `None` if negation cannot be expressed soundly without raw `NOT (...)`.
pub fn negate_pred(pred: &SqlPred) -> Option<SqlPred> {
    match pred {
        SqlPred::True => Some(SqlPred::False),
        SqlPred::False => Some(SqlPred::True),
        SqlPred::BoolCol { col, expected } => Some(SqlPred::BoolCol {
            col: col.clone(),
            expected: !expected,
        }),
        SqlPred::Eq { col, val, nullable } => Some(SqlPred::Neq {
            col: col.clone(),
            val: val.clone(),
            nullable: *nullable,
        }),
        SqlPred::Neq { col, val, nullable } => Some(SqlPred::Eq {
            col: col.clone(),
            val: val.clone(),
            nullable: *nullable,
        }),
        SqlPred::Is { col, val, negated } => Some(SqlPred::Is {
            col: col.clone(),
            val: val.clone(),
            negated: !negated,
        }),
        SqlPred::Cmp { col, op, val } => Some(SqlPred::Cmp {
            col: col.clone(),
            op: op.negate(),
            val: val.clone(),
        }),
        SqlPred::IsNull(c) => Some(SqlPred::IsNotNull(c.clone())),
        SqlPred::IsNotNull(c) => Some(SqlPred::IsNull(c.clone())),
        SqlPred::HasTag(i) => Some(SqlPred::WithoutTag(*i)),
        SqlPred::WithoutTag(i) => Some(SqlPred::HasTag(*i)),
        SqlPred::HasComp(i) => Some(SqlPred::WithoutComp(*i)),
        SqlPred::WithoutComp(i) => Some(SqlPred::HasComp(*i)),
        SqlPred::In { .. } => None,
        SqlPred::And(ps) => {
            let mut out = Vec::with_capacity(ps.len());
            for p in ps {
                out.push(negate_pred(p)?);
            }
            Some(simplify_pred(SqlPred::Or(out)))
        }
        SqlPred::Or(ps) => {
            let mut out = Vec::with_capacity(ps.len());
            for p in ps {
                out.push(negate_pred(p)?);
            }
            Some(simplify_pred(SqlPred::And(out)))
        }
    }
}

/// Extracts `(sql_pred, is_exact)` from a `.where` predicate expression.
/// `is_exact == true` guarantees `sql_pred` is 100% semantically equivalent to `expr`.
/// `is_exact == false` guarantees `expr => sql_pred` (a sound over-approximation).
pub fn extract_sql_pred(
    tir: &TirProgram,
    row_param: &str,
    row_tref: TableRef,
    env: &SubstEnv,
    expr: &ast::Expr,
) -> (SqlPred, bool) {
    match &expr.kind {
        ast::ExprKind::Bool(true) => (SqlPred::True, true),
        ast::ExprKind::Bool(false) => (SqlPred::False, true),
        ast::ExprKind::Unary {
            op: UnaryOp::Not,
            expr: inner,
        } => {
            let (p, exact) = extract_sql_pred(tir, row_param, row_tref, env, inner);
            if exact && let Some(neg) = negate_pred(&p) {
                (simplify_pred(neg), true)
            } else {
                (SqlPred::True, false)
            }
        }
        ast::ExprKind::Binary {
            op: BinaryOp::And,
            left,
            right,
        } => {
            let (pl, el) = extract_sql_pred(tir, row_param, row_tref, env, left);
            let (pr, er) = extract_sql_pred(tir, row_param, row_tref, env, right);
            (simplify_pred(SqlPred::And(vec![pl, pr])), el && er)
        }
        ast::ExprKind::Binary {
            op: BinaryOp::Or,
            left,
            right,
        } => {
            let (pl, el) = extract_sql_pred(tir, row_param, row_tref, env, left);
            let (pr, er) = extract_sql_pred(tir, row_param, row_tref, env, right);
            if pl.is_true() || pr.is_true() {
                (SqlPred::True, false)
            } else {
                (simplify_pred(SqlPred::Or(vec![pl, pr])), el && er)
            }
        }
        // Bare boolean column: `row.flag` -> `t.flag = 1`
        ast::ExprKind::Field { .. } => {
            if let Some((col, ty, false)) = extract_row_col(tir, row_param, row_tref, expr)
                && ty == Ty::Bool
            {
                return (
                    SqlPred::BoolCol {
                        col,
                        expected: true,
                    },
                    true,
                );
            }
            (SqlPred::True, false)
        }
        // `row.has?(Tag)` for synced tags
        ast::ExprKind::MethodCall {
            target,
            method,
            args,
            ..
        } if method.name == "has?" => {
            if let ast::ExprKind::Var(v) = &target.kind
                && v == row_param
                && args.len() == 1
                && args[0].name.is_none()
                && let ast::ExprKind::TypeRef(tname) = &args[0].value.kind
                && let Some(&t_idx) = tir.tag_by_name.get(tname)
                && tir.tags[t_idx].tier == ast::TagTier::Synced
            {
                return (SqlPred::HasTag(t_idx), true);
            }
            (SqlPred::True, false)
        }
        ast::ExprKind::Binary { op, left, right } => {
            match op {
                BinaryOp::Eq | BinaryOp::Ne => {
                    let is_eq = *op == BinaryOp::Eq;
                    // `row.get(Comp) == None` / `!= None` (or symmetric)
                    if let Some(c_idx) = extract_get_comp(tir, row_param, left)
                        && is_none_expr(right)
                    {
                        return (
                            if is_eq {
                                SqlPred::WithoutComp(c_idx)
                            } else {
                                SqlPred::HasComp(c_idx)
                            },
                            true,
                        );
                    }
                    if let Some(c_idx) = extract_get_comp(tir, row_param, right)
                        && is_none_expr(left)
                    {
                        return (
                            if is_eq {
                                SqlPred::WithoutComp(c_idx)
                            } else {
                                SqlPred::HasComp(c_idx)
                            },
                            true,
                        );
                    }
                    // Try col on LHS, val on RHS; then symmetric col on RHS, val on LHS.
                    if let Some(p) =
                        extract_eq_pred(tir, row_param, row_tref, env, left, right, is_eq)
                    {
                        return (p, true);
                    }
                    if let Some(p) =
                        extract_eq_pred(tir, row_param, row_tref, env, right, left, is_eq)
                    {
                        return (p, true);
                    }
                    (SqlPred::True, false)
                }
                BinaryOp::Lt | BinaryOp::Le | BinaryOp::Gt | BinaryOp::Ge => {
                    let cmp_op = match op {
                        BinaryOp::Lt => SqlCmpOp::Lt,
                        BinaryOp::Le => SqlCmpOp::Le,
                        BinaryOp::Gt => SqlCmpOp::Gt,
                        BinaryOp::Ge => SqlCmpOp::Ge,
                        _ => unreachable!(),
                    };
                    if let Some((col, _ty, false)) = extract_row_col(tir, row_param, row_tref, left)
                        && let Some(val) = eval_sql_val(tir, env, right)
                        && !val.is_option_ty()
                    {
                        return (
                            SqlPred::Cmp {
                                col,
                                op: cmp_op,
                                val,
                            },
                            true,
                        );
                    }
                    if let Some((col, _ty, false)) =
                        extract_row_col(tir, row_param, row_tref, right)
                        && let Some(val) = eval_sql_val(tir, env, left)
                        && !val.is_option_ty()
                    {
                        return (
                            SqlPred::Cmp {
                                col,
                                op: cmp_op.flip(),
                                val,
                            },
                            true,
                        );
                    }
                    (SqlPred::True, false)
                }
                _ => (SqlPred::True, false),
            }
        }
        _ => (SqlPred::True, false),
    }
}

fn extract_eq_pred(
    tir: &TirProgram,
    row_param: &str,
    row_tref: TableRef,
    env: &SubstEnv,
    col_expr: &ast::Expr,
    val_expr: &ast::Expr,
    is_eq: bool,
) -> Option<SqlPred> {
    let (col, col_ty, nullable) = extract_row_col(tir, row_param, row_tref, col_expr)?;
    if nullable {
        if is_none_expr(val_expr) {
            return Some(if is_eq {
                SqlPred::IsNull(col)
            } else {
                SqlPred::IsNotNull(col)
            });
        }
        if let Some(inner_val_expr) = unwrap_some_expr(val_expr) {
            let val = eval_sql_val(tir, env, inner_val_expr)?;
            if val.is_option_ty() {
                return None;
            }
            return Some(if is_eq {
                SqlPred::Eq {
                    col,
                    val,
                    nullable: true,
                }
            } else {
                SqlPred::Neq {
                    col,
                    val,
                    nullable: true,
                }
            });
        }
        let val = eval_sql_val(tir, env, val_expr)?;
        if val.is_option_ty() {
            return Some(SqlPred::Is {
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
        return Some(SqlPred::BoolCol {
            col,
            expected: if is_eq { b } else { !b },
        });
    }
    let val = eval_sql_val(tir, env, val_expr)?;
    if val.is_option_ty() {
        return None;
    }
    Some(if is_eq {
        SqlPred::Eq {
            col,
            val,
            nullable: false,
        }
    } else {
        SqlPred::Neq {
            col,
            val,
            nullable: false,
        }
    })
}

/// Simplifies a `SqlPred`: flattens nested `And`/`Or`, deduplicates, drops identities,
/// factors common `And` prefixes across `Or` branches, and folds same-column equalities
/// in `Or` into `IN (...)`.
pub fn simplify_pred(pred: SqlPred) -> SqlPred {
    match pred {
        SqlPred::In { col, vals } => {
            let mut seen = BTreeSet::new();
            let mut deduped = Vec::new();
            for v in vals {
                if seen.insert(v.canon_key()) {
                    deduped.push(v);
                }
            }
            match deduped.len() {
                0 => SqlPred::False,
                1 => SqlPred::Eq {
                    col,
                    val: deduped.pop().unwrap(),
                    nullable: false,
                },
                _ => SqlPred::In { col, vals: deduped },
            }
        }
        SqlPred::And(ps) => {
            let mut flat = Vec::new();
            let mut seen = BTreeSet::new();
            for p in ps {
                let sp = simplify_pred(p);
                match sp {
                    SqlPred::True => continue,
                    SqlPred::False => return SqlPred::False,
                    SqlPred::And(inner) => {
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
                0 => SqlPred::True,
                1 => flat.pop().unwrap(),
                _ => SqlPred::And(flat),
            }
        }
        SqlPred::Or(ps) => {
            let mut flat = Vec::new();
            let mut seen = BTreeSet::new();
            for p in ps {
                let sp = simplify_pred(p);
                match sp {
                    SqlPred::False => continue,
                    SqlPred::True => return SqlPred::True,
                    SqlPred::Or(inner) => {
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
                return SqlPred::False;
            }
            if flat.len() == 1 {
                return flat.pop().unwrap();
            }

            // Factor common `And` terms across all `Or` branches:
            // `(A && B) || (A && C)` -> `A && (B || C)`.
            let branch_terms: Vec<Vec<SqlPred>> = flat
                .iter()
                .map(|p| match p {
                    SqlPred::And(xs) => xs.clone(),
                    other => vec![other.clone()],
                })
                .collect();
            let mut common_keys: BTreeSet<String> =
                branch_terms[0].iter().map(SqlPred::canon_key).collect();
            for terms in &branch_terms[1..] {
                let ks: BTreeSet<String> = terms.iter().map(SqlPred::canon_key).collect();
                common_keys = common_keys.intersection(&ks).cloned().collect();
            }
            if !common_keys.is_empty() {
                let common: Vec<SqlPred> = branch_terms[0]
                    .iter()
                    .filter(|t| common_keys.contains(&t.canon_key()))
                    .cloned()
                    .collect();
                let mut remainders = Vec::new();
                for terms in branch_terms {
                    let rem: Vec<SqlPred> = terms
                        .into_iter()
                        .filter(|t| !common_keys.contains(&t.canon_key()))
                        .collect();
                    remainders.push(simplify_pred(SqlPred::And(rem)));
                }
                let mut combined = common;
                combined.push(simplify_pred(SqlPred::Or(remainders)));
                return simplify_pred(SqlPred::And(combined));
            }

            // Fold same-column `Eq` / `In` disjuncts into `In`.
            let mut eq_groups: BTreeMap<String, Vec<SqlVal>> = BTreeMap::new();
            let mut eq_counts: BTreeMap<String, usize> = BTreeMap::new();
            for p in &flat {
                match p {
                    SqlPred::Eq { col, val, .. } => {
                        eq_groups.entry(col.clone()).or_default().push(val.clone());
                        *eq_counts.entry(col.clone()).or_insert(0) += 1;
                    }
                    SqlPred::In { col, vals } => {
                        eq_groups
                            .entry(col.clone())
                            .or_default()
                            .extend(vals.iter().cloned());
                        *eq_counts.entry(col.clone()).or_insert(0) += 1;
                    }
                    _ => {}
                }
            }
            let folded_cols: BTreeSet<String> = eq_counts
                .into_iter()
                .filter_map(|(c, cnt)| if cnt >= 2 { Some(c) } else { None })
                .collect();
            if !folded_cols.is_empty() {
                let mut out = Vec::new();
                let mut emitted_cols = BTreeSet::new();
                for p in flat {
                    match &p {
                        SqlPred::Eq { col, .. } | SqlPred::In { col, .. }
                            if folded_cols.contains(col) =>
                        {
                            if emitted_cols.insert(col.clone()) {
                                let vals = eq_groups.remove(col).unwrap_or_default();
                                out.push(simplify_pred(SqlPred::In {
                                    col: col.clone(),
                                    vals,
                                }));
                            }
                        }
                        _ => out.push(p),
                    }
                }
                return match out.len() {
                    0 => SqlPred::False,
                    1 => out.pop().unwrap(),
                    _ => SqlPred::Or(out),
                };
            }

            SqlPred::Or(flat)
        }
        other => other,
    }
}

/// Coalesces predicates from multiple consumers of the same table on a route.
pub fn coalesce_preds(preds: Vec<SqlPred>) -> SqlPred {
    if preds.is_empty() {
        return SqlPred::True;
    }
    if preds.iter().any(SqlPred::is_true) {
        return SqlPred::True;
    }
    simplify_pred(SqlPred::Or(preds))
}

/// Returns `true` if a row slice with predicate `slice_pred` is guaranteed to cover every row
/// matching `target_pred`.
pub fn pred_covers(slice_pred: &SqlPred, target_pred: &SqlPred) -> bool {
    if slice_pred.is_true() || slice_pred == target_pred {
        return true;
    }
    // If `target_pred` is `And(terms)` and `slice_pred` is one of `terms`, slice covers target.
    if let SqlPred::And(terms) = target_pred
        && terms.iter().any(|t| pred_covers(slice_pred, t))
    {
        return true;
    }
    // If `slice_pred` is `Or(branches)` and any branch covers `target_pred`.
    if let SqlPred::Or(branches) = slice_pred
        && branches.iter().any(|b| pred_covers(b, target_pred))
    {
        return true;
    }
    false
}

/// Collects tag and component indices referenced by `HasTag`/`WithoutTag`/`HasComp`/`WithoutComp`.
pub fn collect_pred_joins(pred: &SqlPred, tags: &mut BTreeSet<usize>, comps: &mut BTreeSet<usize>) {
    match pred {
        SqlPred::HasTag(i) | SqlPred::WithoutTag(i) => {
            tags.insert(*i);
        }
        SqlPred::HasComp(i) | SqlPred::WithoutComp(i) => {
            comps.insert(*i);
        }
        SqlPred::And(ps) | SqlPred::Or(ps) => {
            for p in ps {
                collect_pred_joins(p, tags, comps);
            }
        }
        _ => {}
    }
}

/// Renders a `SqlPred` into a parameterized SQLite `WHERE` fragment and its ordered bind values.
/// Renders `pred` as one SQL boolean that can be joined with `AND`: a
/// top-level `OR` is parenthesized.
pub fn render_sql_pred(tir: &TirProgram, pred: &SqlPred, alias: &str) -> (String, Vec<SqlVal>) {
    let mut binds = Vec::new();
    let sql = render_pred_rec(tir, pred, alias, &mut binds, true);
    (sql, binds)
}

fn render_pred_rec(
    tir: &TirProgram,
    pred: &SqlPred,
    alias: &str,
    binds: &mut Vec<SqlVal>,
    parent_is_and: bool,
) -> String {
    match pred {
        SqlPred::True => "1 = 1".to_string(),
        SqlPred::False => "0 = 1".to_string(),
        SqlPred::BoolCol { col, expected } => {
            format!("{alias}.{col} = {}", if *expected { 1 } else { 0 })
        }
        SqlPred::Eq { col, val, .. } => {
            binds.push(val.clone());
            format!("{alias}.{col} = ?")
        }
        SqlPred::Neq { col, val, nullable } => {
            binds.push(val.clone());
            if *nullable {
                format!("{alias}.{col} IS NOT ?")
            } else {
                format!("{alias}.{col} != ?")
            }
        }
        SqlPred::Is { col, val, negated } => {
            binds.push(val.clone());
            if *negated {
                format!("{alias}.{col} IS NOT ?")
            } else {
                format!("{alias}.{col} IS ?")
            }
        }
        SqlPred::Cmp { col, op, val } => {
            binds.push(val.clone());
            format!("{alias}.{col} {} ?", op.as_sql())
        }
        SqlPred::In { col, vals } => {
            if vals.is_empty() {
                "0 = 1".to_string()
            } else {
                let qs = vec!["?"; vals.len()].join(", ");
                for v in vals {
                    binds.push(v.clone());
                }
                format!("{alias}.{col} IN ({qs})")
            }
        }
        SqlPred::IsNull(col) => format!("{alias}.{col} IS NULL"),
        SqlPred::IsNotNull(col) => format!("{alias}.{col} IS NOT NULL"),
        SqlPred::HasTag(t_idx) => {
            let t_sql = sql_table_name(&tir.tags[*t_idx].name);
            format!("tag_{t_sql}.entity_id IS NOT NULL")
        }
        SqlPred::WithoutTag(t_idx) => {
            let t_sql = sql_table_name(&tir.tags[*t_idx].name);
            format!("tag_{t_sql}.entity_id IS NULL")
        }
        SqlPred::HasComp(c_idx) => {
            let c_sql = sql_table_name(&tir.components[*c_idx].name);
            format!("comp_{c_sql}.entity_id IS NOT NULL")
        }
        SqlPred::WithoutComp(c_idx) => {
            let c_sql = sql_table_name(&tir.components[*c_idx].name);
            format!("comp_{c_sql}.entity_id IS NULL")
        }
        SqlPred::And(ps) => {
            let parts: Vec<String> = ps
                .iter()
                .map(|p| render_pred_rec(tir, p, alias, binds, true))
                .collect();
            parts.join(" AND ")
        }
        SqlPred::Or(ps) => {
            let parts: Vec<String> = ps
                .iter()
                .map(|p| render_pred_rec(tir, p, alias, binds, false))
                .collect();
            let joined = parts.join(" OR ");
            if parent_is_and {
                format!("({joined})")
            } else {
                joined
            }
        }
    }
}

/// Top-level `AND` constraints extracted from a `SqlPred` for SQLite B-tree index analysis.
#[derive(Clone, Debug, Default)]
pub struct IndexConstraints {
    pub eq_cols: BTreeSet<String>,
    pub in_cols: BTreeSet<String>,
    pub range_cols: BTreeSet<String>,
    pub all_filter_cols: BTreeSet<String>,
}

pub fn extract_index_constraints(pred: &SqlPred) -> IndexConstraints {
    let mut out = IndexConstraints::default();
    collect_top_and_constraints(pred, &mut out);
    collect_all_pred_cols(pred, &mut out.all_filter_cols);
    out
}

fn collect_top_and_constraints(pred: &SqlPred, out: &mut IndexConstraints) {
    match pred {
        SqlPred::And(ps) => {
            for p in ps {
                collect_top_and_constraints(p, out);
            }
        }
        SqlPred::BoolCol { col, .. } | SqlPred::Eq { col, .. } | SqlPred::IsNull(col) => {
            out.eq_cols.insert(col.clone());
        }
        SqlPred::Is {
            col,
            negated: false,
            ..
        } => {
            out.eq_cols.insert(col.clone());
        }
        SqlPred::In { col, vals } => {
            if vals.len() == 1 {
                out.eq_cols.insert(col.clone());
            } else if vals.len() > 1 {
                out.in_cols.insert(col.clone());
            }
        }
        SqlPred::Cmp { col, .. } => {
            out.range_cols.insert(col.clone());
        }
        _ => {}
    }
}

fn collect_all_pred_cols(pred: &SqlPred, out: &mut BTreeSet<String>) {
    match pred {
        SqlPred::BoolCol { col, .. }
        | SqlPred::Eq { col, .. }
        | SqlPred::Neq { col, .. }
        | SqlPred::Is { col, .. }
        | SqlPred::Cmp { col, .. }
        | SqlPred::In { col, .. }
        | SqlPred::IsNull(col)
        | SqlPred::IsNotNull(col) => {
            out.insert(col.clone());
        }
        SqlPred::And(ps) | SqlPred::Or(ps) => {
            for p in ps {
                collect_all_pred_cols(p, out);
            }
        }
        _ => {}
    }
}
