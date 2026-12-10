//! Route templates, typed path and query parameters, constant defaults, and
//! the constant evaluator shared by query defaults and route guards.

use std::collections::{HashMap, HashSet};

use crate::ast::{self, BinaryOp, Expr, ExprKind, StrPart, UnaryOp};
use crate::diag::Diagnostic;
use crate::query_codec::{self, QVal, Scalar};
use crate::source::Span;
use crate::tir::{QueryParamInfo, TirProgram, Ty};

/// A route template split at its first `?`.
pub struct Template {
    pub path: String,
    pub query: Vec<String>,
}

/// Splits and validates a route template string.
pub fn split_template(tpl: &str, span: Span, errors: &mut Vec<Diagnostic>) -> Template {
    if tpl.contains('#') {
        errors.push(Diagnostic::new("route path cannot contain `#`", span));
    }
    let Some((path, query_part)) = tpl.split_once('?') else {
        return Template {
            path: tpl.to_string(),
            query: Vec::new(),
        };
    };
    let mut query = Vec::new();
    if query_part.contains('?') {
        errors.push(Diagnostic::new(
            "route path cannot contain more than one `?`",
            span,
        ));
        return Template {
            path: path.to_string(),
            query,
        };
    }
    if query_part.is_empty() {
        errors.push(Diagnostic::new(
            "route query string cannot be empty after `?`",
            span,
        ));
        return Template {
            path: path.to_string(),
            query,
        };
    }
    let path_params: HashSet<&str> = path
        .split('/')
        .filter_map(|s| s.strip_prefix(':'))
        .collect();
    let mut empty_reported = false;
    for seg in query_part.split('&') {
        if seg.is_empty() {
            if !empty_reported {
                errors.push(Diagnostic::new("empty query parameter name in route", span));
                empty_reported = true;
            }
            continue;
        }
        if !is_snake_ident(seg) {
            errors.push(
                Diagnostic::new(format!("invalid query parameter name `{seg}`"), span).label(
                    "query parameter names must be `snake_case` identifiers; write defaults in the parameter list",
                ),
            );
            continue;
        }
        if query.iter().any(|q| q == seg) {
            errors.push(Diagnostic::new(
                format!("duplicate query parameter `{seg}` in route"),
                span,
            ));
            continue;
        }
        if path_params.contains(seg) {
            errors.push(Diagnostic::new(
                format!("query parameter `{seg}` duplicates path parameter `:{seg}`"),
                span,
            ));
            continue;
        }
        query.push(seg.to_string());
    }
    Template {
        path: path.to_string(),
        query,
    }
}

fn is_snake_ident(s: &str) -> bool {
    let b = s.as_bytes();
    !b.is_empty()
        && b[0].is_ascii_lowercase()
        && b[1..]
            .iter()
            .all(|c| c.is_ascii_lowercase() || c.is_ascii_digit() || *c == b'_')
}

/// The segments of a route path: `None` for a `:param`, the text otherwise.
pub fn shape(path: &str) -> Vec<Option<&str>> {
    path.split('/')
        .filter(|s| !s.is_empty())
        .map(|s| if s.starts_with(':') { None } else { Some(s) })
        .collect()
}

/// For two paths with the same segment count and no position where both are
/// static with different text, whether each is more specific than the other.
fn overlap(a: &[Option<&str>], b: &[Option<&str>]) -> Option<(bool, bool)> {
    if a.len() != b.len() {
        return None;
    }
    let mut a_more = true;
    let mut b_more = true;
    for (x, y) in a.iter().zip(b) {
        match (x, y) {
            (Some(x), Some(y)) if x != y => return None,
            (Some(_), None) => b_more = false,
            (None, Some(_)) => a_more = false,
            _ => {}
        }
    }
    Some((a_more, b_more))
}

/// Rejects a route whose path overlaps an earlier one with neither more
/// specific. `earlier` lists the earlier routes' paths and spans.
pub fn check_crossed_overlap(
    path: &str,
    span: Span,
    earlier: &[(String, Span)],
    errors: &mut Vec<Diagnostic>,
) {
    let b = shape(path);
    for (a_path, a_span) in earlier {
        let a = shape(a_path);
        if let Some((false, false)) = overlap(&a, &b) {
            let a_segs: Vec<&str> = a_path.split('/').filter(|s| !s.is_empty()).collect();
            let example: Vec<&str> = a
                .iter()
                .zip(&b)
                .zip(&a_segs)
                .map(|((x, y), a_seg)| x.or(*y).unwrap_or(a_seg))
                .collect();
            errors.push(
                Diagnostic::new(
                    format!(
                        "route paths `{path}` and `{a_path}` overlap with neither more specific"
                    ),
                    span,
                )
                .label(format!(
                    "both match `/{}`; make one path static wherever the other is static",
                    example.join("/")
                ))
                .note("first declared here", *a_span),
            );
            return;
        }
    }
}

/// Whether `ty` may be a query parameter's type.
pub fn query_type_ok(tir: &TirProgram, ty: &Ty) -> bool {
    match ty {
        Ty::String | Ty::Int | Ty::Bool => true,
        Ty::Enum(e) => tir.enums[*e].is_unit,
        Ty::Option(inner) => match inner.as_ref() {
            Ty::String | Ty::Int | Ty::Bool | Ty::Id(_) => true,
            Ty::Enum(e) => tir.enums[*e].is_unit,
            _ => false,
        },
        _ => false,
    }
}

/// Whether `ty` may be a path parameter's type.
pub fn path_type_ok(tir: &TirProgram, ty: &Ty) -> bool {
    match ty {
        Ty::String | Ty::Int | Ty::Bool | Ty::Id(_) | Ty::Entity(_) | Ty::Scope(_) => true,
        Ty::Enum(e) => tir.enums[*e].is_unit,
        _ => false,
    }
}

/// The wire names of a unit `enum`'s variants.
pub fn enum_wires(tir: &TirProgram, e: usize) -> Vec<String> {
    tir.enums[e]
        .variants
        .iter()
        .map(|v| query_codec::to_kebab(&v.name))
        .collect()
}

/// The codec scalar of a route parameter type and whether it is an `Option`.
pub fn scalar_of(tir: &TirProgram, ty: &Ty) -> (Scalar, bool) {
    match ty {
        Ty::Option(inner) => (scalar_of(tir, inner).0, true),
        Ty::Int => (Scalar::Int, false),
        Ty::Bool => (Scalar::Bool, false),
        Ty::Enum(e) => (Scalar::Enum(enum_wires(tir, *e)), false),
        Ty::Id(_) | Ty::Entity(_) | Ty::Scope(_) => (Scalar::Id, false),
        _ => (Scalar::Str, false),
    }
}

/// The codec schema of a route's query parameters.
pub fn query_schema(tir: &TirProgram, query: &[QueryParamInfo]) -> Vec<query_codec::QParam> {
    query
        .iter()
        .map(|q| {
            let (scalar, opt) = scalar_of(tir, &q.ty);
            query_codec::QParam {
                name: q.name.clone(),
                scalar,
                opt,
                default: q.default.clone(),
            }
        })
        .collect()
}

/// Rejects a unit `enum` parameter type whose variants share a wire name.
pub fn check_wire_names(tir: &TirProgram, ty: &Ty, span: Span, errors: &mut Vec<Diagnostic>) {
    let e = match ty {
        Ty::Enum(e) => *e,
        Ty::Option(inner) => match inner.as_ref() {
            Ty::Enum(e) => *e,
            _ => return,
        },
        _ => return,
    };
    if !tir.enums[e].is_unit {
        return;
    }
    let wires = enum_wires(tir, e);
    let mut seen: HashMap<&str, usize> = HashMap::new();
    for (i, w) in wires.iter().enumerate() {
        if let Some(&j) = seen.get(w.as_str()) {
            let info = &tir.enums[e];
            errors.push(
                Diagnostic::new(
                    format!(
                        "enum `{}` variants `{}` and `{}` share URL wire name `{w}`",
                        info.name, info.variants[j].name, info.variants[i].name
                    ),
                    span,
                )
                .label("rename one variant so their kebab-case names differ"),
            );
            return;
        }
        seen.insert(w, i);
    }
}

/// Whether `e` has a form a query parameter default may take: a literal, a
/// unary `-` on an `Int` literal, a unit `enum` variant, `None`, or a
/// top-level `const`.
pub fn is_default_form(e: &Expr) -> bool {
    match &e.kind {
        ExprKind::Int(_) | ExprKind::Bool(_) | ExprKind::Const(_) => true,
        ExprKind::Str(parts) => parts.iter().all(|p| matches!(p, StrPart::Lit(_))),
        ExprKind::Unary {
            op: UnaryOp::Neg,
            expr,
        } => matches!(expr.kind, ExprKind::Int(_)),
        ExprKind::EnumVariant {
            args, empty_parens, ..
        } => args.is_empty() && empty_parens.is_none(),
        ExprKind::TypeRef(n) => n == "None",
        _ => false,
    }
}

/// Evaluates constant and guard expressions at compile time over route
/// parameter values and top-level `const`s.
pub struct ConstEval<'a> {
    pub tir: &'a TirProgram,
    pub consts: &'a HashMap<String, &'a Expr>,
    pub params: HashMap<String, QVal>,
    stack: Vec<String>,
}

impl<'a> ConstEval<'a> {
    pub fn new(tir: &'a TirProgram, consts: &'a HashMap<String, &'a Expr>) -> Self {
        ConstEval {
            tir,
            consts,
            params: HashMap::new(),
            stack: Vec::new(),
        }
    }

    /// The value of `e`, or `None` when it is not a constant this evaluator
    /// computes (or it traps).
    pub fn eval(&mut self, e: &Expr) -> Option<QVal> {
        match &e.kind {
            ExprKind::Int(n) => Some(QVal::Int(*n)),
            ExprKind::Bool(b) => Some(QVal::Bool(*b)),
            ExprKind::Str(parts) => {
                let mut s = String::new();
                for p in parts {
                    match p {
                        StrPart::Lit(t) => s.push_str(t),
                        StrPart::Expr(..) => return None,
                    }
                }
                Some(QVal::Str(s))
            }
            ExprKind::TypeRef(n) if n == "None" => Some(QVal::None),
            ExprKind::Call { callee, args, .. }
                if matches!(&callee.kind, ExprKind::TypeRef(n) if n == "Some")
                    && args.len() == 1 =>
            {
                self.eval(&args[0].value)
            }
            ExprKind::EnumVariant {
                enum_name,
                variant,
                args,
                ..
            } if args.is_empty() => {
                let &e_idx = self.tir.enum_by_name.get(&enum_name.name)?;
                let v = self.tir.enums[e_idx]
                    .variants
                    .iter()
                    .position(|v| v.name == variant.name)?;
                Some(QVal::Enum(v))
            }
            ExprKind::Var(name) => self.params.get(name).cloned(),
            ExprKind::Const(name) => {
                if self.stack.contains(name) {
                    return None;
                }
                let body = *self.consts.get(name)?;
                self.stack.push(name.clone());
                let saved = std::mem::take(&mut self.params);
                let v = self.eval(body);
                self.params = saved;
                self.stack.pop();
                v
            }
            ExprKind::Unary { op, expr } => match (op, self.eval(expr)?) {
                (UnaryOp::Neg, QVal::Int(n)) => Some(QVal::Int(n.checked_neg()?)),
                (UnaryOp::Not, QVal::Bool(b)) => Some(QVal::Bool(!b)),
                _ => None,
            },
            ExprKind::Binary { op, left, right } => {
                let l = self.eval(left)?;
                match op {
                    BinaryOp::And => match l {
                        QVal::Bool(false) => Some(QVal::Bool(false)),
                        QVal::Bool(true) => self.eval(right),
                        _ => None,
                    },
                    BinaryOp::Or => match l {
                        QVal::Bool(true) => Some(QVal::Bool(true)),
                        QVal::Bool(false) => self.eval(right),
                        _ => None,
                    },
                    _ => {
                        let r = self.eval(right)?;
                        binary(*op, l, r)
                    }
                }
            }
            _ => None,
        }
    }
}

fn int_checked(n: i64) -> Option<QVal> {
    (n.abs() <= query_codec::INT_MAX).then_some(QVal::Int(n))
}

fn binary(op: BinaryOp, l: QVal, r: QVal) -> Option<QVal> {
    use std::cmp::Ordering;
    match op {
        BinaryOp::Eq => Some(QVal::Bool(l == r)),
        BinaryOp::Ne => Some(QVal::Bool(l != r)),
        BinaryOp::Lt | BinaryOp::Le | BinaryOp::Gt | BinaryOp::Ge => {
            let ord = match (&l, &r) {
                (QVal::Int(a), QVal::Int(b)) => a.cmp(b),
                (QVal::Str(a), QVal::Str(b)) => a.cmp(b),
                _ => return None,
            };
            Some(QVal::Bool(match op {
                BinaryOp::Lt => ord == Ordering::Less,
                BinaryOp::Le => ord != Ordering::Greater,
                BinaryOp::Gt => ord == Ordering::Greater,
                _ => ord != Ordering::Less,
            }))
        }
        BinaryOp::Add | BinaryOp::Sub | BinaryOp::Mul | BinaryOp::Div | BinaryOp::Rem => {
            let (QVal::Int(a), QVal::Int(b)) = (l, r) else {
                return None;
            };
            match op {
                BinaryOp::Add => int_checked(a.checked_add(b)?),
                BinaryOp::Sub => int_checked(a.checked_sub(b)?),
                BinaryOp::Mul => int_checked(a.checked_mul(b)?),
                BinaryOp::Div if b != 0 => int_checked(a.checked_div(b)?),
                BinaryOp::Rem if b != 0 => int_checked(a.checked_rem(b)?),
                _ => None,
            }
        }
        BinaryOp::And | BinaryOp::Or => None,
    }
}

/// The top-level `const` declarations' value expressions by name.
pub fn const_exprs(items: &[ast::Item]) -> HashMap<String, &Expr> {
    items
        .iter()
        .filter_map(|item| match &item.kind {
            ast::ItemKind::Const(c) => Some((c.name.name.clone(), &c.value)),
            _ => None,
        })
        .collect()
}
