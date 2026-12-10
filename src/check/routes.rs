//! Route templates, typed path and query parameters, constant defaults, and
//! the constant evaluator shared by query defaults and route guards.

use std::collections::{HashMap, HashSet};

use crate::ast::{self, BinaryOp, Expr, ExprKind, StrPart, UnaryOp};
use crate::diag::Diagnostic;
use crate::query_codec::{self, QVal, Scalar};
use crate::source::Span;
use crate::tir::{GuardCmp, GuardExpr, QueryParamInfo, TirProgram, Ty};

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

const GUARD_PURE: &str =
    "route auth guard must be a pure expression over route parameters and constants";

/// Builds the guard term of a gate condition, or reports the first form a
/// guard may not use. `params` are the route's parameters.
fn guard_expr(
    tir: &TirProgram,
    params: &[(String, Ty)],
    e: &Expr,
    errors: &mut Vec<Diagnostic>,
) -> Option<GuardExpr> {
    let sub = |x: &Expr, errors: &mut Vec<Diagnostic>| guard_expr(tir, params, x, errors);
    let pure = |errors: &mut Vec<Diagnostic>| {
        errors.push(Diagnostic::new(GUARD_PURE, e.span));
        None
    };
    match &e.kind {
        ExprKind::Int(n) => Some(GuardExpr::Int(*n)),
        ExprKind::Bool(b) => Some(GuardExpr::Bool(*b)),
        ExprKind::Str(parts) => {
            let mut s = String::new();
            for p in parts {
                match p {
                    StrPart::Lit(t) => s.push_str(t),
                    StrPart::Expr(..) => return pure(errors),
                }
            }
            Some(GuardExpr::Str(s))
        }
        ExprKind::TypeRef(n) if n == "None" => Some(GuardExpr::None),
        ExprKind::Call { callee, args, .. }
            if matches!(&callee.kind, ExprKind::TypeRef(n) if n == "Some")
                && args.len() == 1
                && args[0].name.is_none() =>
        {
            sub(&args[0].value, errors)
        }
        ExprKind::EnumVariant {
            enum_name,
            variant,
            args,
            empty_parens,
        } if args.is_empty() && empty_parens.is_none() => {
            let Some(&ei) = tir.enum_by_name.get(&enum_name.name) else {
                return pure(errors);
            };
            if !tir.enums[ei].is_unit {
                return pure(errors);
            }
            let vi = tir.enums[ei]
                .variants
                .iter()
                .position(|v| v.name == variant.name)?;
            Some(GuardExpr::Variant(ei, vi))
        }
        ExprKind::Field { target, .. }
            if matches!(&target.kind, ExprKind::Var(n)
                if params.iter().any(|(p, t)| p == n && matches!(t, Ty::Entity(_) | Ty::Scope(_)))) =>
        {
            sub(target, errors)
        }
        ExprKind::Var(name) => match params.iter().find(|(n, _)| n == name) {
            Some((_, Ty::Entity(_) | Ty::Scope(_))) => {
                errors.push(
                    Diagnostic::new(
                        format!(
                            "route auth guard cannot reference entity or scope parameter `{name}`"
                        ),
                        e.span,
                    )
                    .label("auth guards run before database queries"),
                );
                None
            }
            Some(_) => Some(GuardExpr::Param(name.clone())),
            None => pure(errors),
        },
        ExprKind::Const(name) => match tir.const_by_name.get(name) {
            Some(&ci) => Some(GuardExpr::Const(ci)),
            None => pure(errors),
        },
        ExprKind::Unary { op, expr } => {
            let x = Box::new(sub(expr, errors)?);
            Some(match op {
                UnaryOp::Neg => GuardExpr::Neg(x),
                UnaryOp::Not => GuardExpr::Not(x),
            })
        }
        ExprKind::Binary { op, left, right } => {
            let cmp = match op {
                BinaryOp::Eq => Some(GuardCmp::Eq),
                BinaryOp::Ne => Some(GuardCmp::Ne),
                BinaryOp::Lt => Some(GuardCmp::Lt),
                BinaryOp::Le => Some(GuardCmp::Le),
                BinaryOp::Gt => Some(GuardCmp::Gt),
                BinaryOp::Ge => Some(GuardCmp::Ge),
                BinaryOp::And | BinaryOp::Or => None,
                _ => return pure(errors),
            };
            let l = sub(left, errors);
            let r = sub(right, errors);
            let (l, r) = (Box::new(l?), Box::new(r?));
            Some(match (op, cmp) {
                (BinaryOp::And, _) => GuardExpr::And(l, r),
                (BinaryOp::Or, _) => GuardExpr::Or(l, r),
                (_, Some(c)) => {
                    let str_ty = |g: &GuardExpr| match g {
                        GuardExpr::Str(_) => true,
                        GuardExpr::Param(p) => params.iter().any(|(n, t)| n == p && is_text(t)),
                        GuardExpr::Const(ci) => is_text(&tir.consts[*ci].ty),
                        _ => false,
                    };
                    let s = str_ty(&l) || str_ty(&r);
                    GuardExpr::Cmp(c, s, l, r)
                }
                _ => return pure(errors),
            })
        }
        _ => pure(errors),
    }
}

/// Whether values of `ty` compare as strings in a guard.
fn is_text(ty: &Ty) -> bool {
    match ty {
        Ty::Option(inner) => is_text(inner),
        Ty::String | Ty::Id(_) => true,
        _ => false,
    }
}

/// A gate's redirect target: the route, its query values, and its URL.
struct GateTarget {
    route: usize,
    vals: Vec<QVal>,
    url: String,
}

/// Resolves a gate's `goto` target: a `Routes::<View>` with no path
/// parameters whose query arguments are constants.
fn gate_target(
    tir: &mut TirProgram,
    consts: &HashMap<String, &Expr>,
    target: &Expr,
    errors: &mut Vec<Diagnostic>,
) -> Option<GateTarget> {
    let shape_err = |errors: &mut Vec<Diagnostic>| {
        errors.push(
            Diagnostic::new(
                "route auth redirect target must be a `Routes::<View>` with no path parameters",
                target.span,
            )
            .label("use `Routes::<View>` targeting a route with no `:param` segments"),
        );
        None
    };
    match &target.kind {
        ExprKind::EnumVariant {
            enum_name,
            variant,
            args,
            empty_parens,
        } if enum_name.name == "Routes" => {
            if let Some(ep) = empty_parens {
                errors.push(crate::diag::empty_parens_variant_diag(
                    &format!("Routes::{}", variant.name),
                    *ep,
                ));
                return None;
            }
            let Some(&tv) = tir.view_by_name.get(&variant.name) else {
                errors.push(Diagnostic::new(
                    format!("unknown route view `Routes::{}`", variant.name),
                    variant.span,
                ));
                return None;
            };
            let Some(&tr) = tir.route_by_view.get(&tv) else {
                errors.push(Diagnostic::new(
                    format!("view `{}` has no `route` declaration", variant.name),
                    variant.span,
                ));
                return None;
            };
            if !tir.routes[tr].path_params.is_empty() {
                return shape_err(errors);
            }
            let query = tir.routes[tr].query.clone();
            let mut vals: Vec<QVal> = query.iter().map(|q| q.default.clone()).collect();
            let mut ok = true;
            for a in args {
                let Some(name) = &a.name else {
                    errors.push(Diagnostic::new(
                        format!("`Routes::{}` requires named arguments", variant.name),
                        a.span,
                    ));
                    ok = false;
                    continue;
                };
                let Some(qi) = query.iter().position(|q| q.name == name.name) else {
                    errors.push(Diagnostic::new(
                        format!(
                            "unknown argument `{}` for `Routes::{}`",
                            name.name, variant.name
                        ),
                        name.span,
                    ));
                    ok = false;
                    continue;
                };
                let qty = query[qi].ty.clone();
                if !is_default_form(&a.value) {
                    errors.push(
                        Diagnostic::new(
                            format!(
                                "route auth redirect argument `{}` must be a compile-time constant",
                                name.name
                            ),
                            a.value.span,
                        )
                        .label("auth redirects go to a fixed URL"),
                    );
                    ok = false;
                    continue;
                }
                let got = {
                    let mut checker =
                        super::expr::ExprChecker::new(tir, super::expr::ContextKind::Const, errors);
                    checker.check_expr(&a.value, Some(&qty))
                };
                if got.is_error() {
                    ok = false;
                    continue;
                }
                if got != qty {
                    errors.push(Diagnostic::new(
                        format!(
                            "argument `{}` has type `{}`, expected `{}`",
                            name.name,
                            got.display(tir),
                            qty.display(tir)
                        ),
                        a.value.span,
                    ));
                    ok = false;
                    continue;
                }
                match ConstEval::new(tir, consts).eval(&a.value) {
                    Some(v) => vals[qi] = v,
                    None => {
                        errors.push(Diagnostic::new(
                            format!(
                                "route auth redirect argument `{}` must be a compile-time constant",
                                name.name
                            ),
                            a.value.span,
                        ));
                        ok = false;
                    }
                }
            }
            if !ok {
                return None;
            }
            let schema = query_schema(tir, &query);
            let url = format!(
                "{}{}",
                if tir.routes[tr].path.is_empty() {
                    "/"
                } else {
                    tir.routes[tr].path.as_str()
                },
                query_codec::format_query(&schema, &vals)
            );
            Some(GateTarget {
                route: tr,
                vals,
                url,
            })
        }
        ExprKind::Field { target: t, field } if matches!(&t.kind, ExprKind::TypeRef(tn) if tn == "Routes") =>
        {
            errors.push(
                Diagnostic::new(
                    format!("`Routes.{}` is not valid route syntax", field.name),
                    target.span,
                )
                .label(format!(
                    "use `Routes::{}` instead of `Routes.{}`",
                    field.name, field.name
                )),
            );
            None
        }
        ExprKind::MethodCall {
            target: t, method, ..
        } if matches!(&t.kind, ExprKind::TypeRef(tn) if tn == "Routes") => {
            errors.push(
                Diagnostic::new(
                    format!("`Routes.{}` is not valid route syntax", method.name),
                    target.span,
                )
                .label(format!(
                    "use `Routes::{}` instead of `Routes.{}`",
                    method.name, method.name
                )),
            );
            None
        }
        _ => shape_err(errors),
    }
}

/// A gate as the redirect walk sees it: its condition and target state.
struct WalkGate {
    cond: Option<Expr>,
    target: GateTarget,
    span: Span,
}

/// Checks every route's `when Route::Unauthenticated` and `when
/// Route::Authenticated` gates (at most one of each kind, their guard
/// conditions, and their targets), records them on the routes, and walks
/// each gate's redirects for a cycle.
pub fn check_gates(
    tir: &mut TirProgram,
    items: &[ast::Item],
    consts: &HashMap<String, &Expr>,
    errors: &mut Vec<Diagnostic>,
) {
    use ast::RouteAuthGateKind as K;
    // Per route: each gate's AST condition and target state, for the walk.
    let mut walk: Vec<[Option<WalkGate>; 2]> =
        (0..tir.routes.len()).map(|_| [None, None]).collect();
    for item in items {
        let ast::ItemKind::Route(r) = &item.kind else {
            continue;
        };
        let Some(&view_idx) = tir.view_by_name.get(&r.view.name) else {
            continue;
        };
        let Some(&r_idx) = tir.route_by_view.get(&view_idx) else {
            continue;
        };
        if tir.routes[r_idx].span != item.span || r.auth_gates.is_empty() {
            continue;
        }
        if tir.auth_user.is_none() {
            errors.push(
                Diagnostic::new(
                    "route auth redirect requires an `auth <UserEntity>` declaration",
                    r.auth_gates[0].span,
                )
                .label("declare `auth <UserEntity>` at top level"),
            );
            continue;
        }
        let mut firsts: [Option<&ast::RouteAuthGate>; 2] = [None, None];
        for g in &r.auth_gates {
            let k = usize::from(g.kind == K::Authenticated);
            if firsts[k].is_some() {
                let label = if k == 0 {
                    "duplicate `when Route::Unauthenticated` overlay on `route`"
                } else {
                    "duplicate `when Route::Authenticated` overlay on `route`"
                };
                errors.push(Diagnostic::new(label, g.span));
            } else {
                firsts[k] = Some(g);
            }
        }
        if let [Some(u), Some(a)] = firsts
            && u.cond.is_none()
            && a.cond.is_none()
        {
            let later = if a.span.start > u.span.start { a } else { u };
            errors.push(
                Diagnostic::new(
                    "route has both unconditional auth gates and can never be reached",
                    later.span,
                )
                .label("add `if <cond>` to at least one gate, or remove one"),
            );
        }
        let params = tir.routes[r_idx].params.clone();
        for (k, g) in firsts.iter().enumerate() {
            let Some(g) = g else {
                continue;
            };
            let cond = match &g.cond {
                Some(c) => {
                    let Some(term) = guard_expr(tir, &params, c, errors) else {
                        continue;
                    };
                    let got = {
                        let mut checker = super::expr::ExprChecker::new(
                            tir,
                            super::expr::ContextKind::Const,
                            errors,
                        );
                        for (pn, pt) in &params {
                            checker.bind_param(pn.clone(), pt.clone(), c.span);
                        }
                        checker.check_expr(c, Some(&Ty::Bool))
                    };
                    if got.is_error() {
                        continue;
                    }
                    if got != Ty::Bool {
                        errors.push(Diagnostic::new(
                            format!(
                                "route auth guard has type `{}`, expected `Bool`",
                                got.display(tir)
                            ),
                            c.span,
                        ));
                        continue;
                    }
                    Some(term)
                }
                None => None,
            };
            let Some(target) = gate_target(tir, consts, &g.target, errors) else {
                continue;
            };
            let info = crate::tir::RouteGateInfo {
                cond,
                target_route_idx: target.route,
                target_url: target.url.clone(),
                span: g.span,
            };
            if k == 0 {
                tir.routes[r_idx].unauth_gate = Some(info);
            } else {
                tir.routes[r_idx].auth_gate = Some(info);
            }
            walk[r_idx][k] = Some(WalkGate {
                cond: g.cond.clone(),
                target,
                span: g.span,
            });
        }
    }

    // Each gate's redirects, from its target state, until a state whose route
    // has no gate of the same kind or whose gate does not fire; a state seen
    // twice is a cycle.
    for (r_idx, gates) in walk.iter().enumerate() {
        for (k, gate) in gates.iter().enumerate() {
            let Some(WalkGate {
                target: start,
                span,
                ..
            }) = gate
            else {
                continue;
            };
            let mut visited: HashSet<(usize, Vec<QVal>)> = HashSet::new();
            let mut cur = (start.route, start.vals.clone());
            visited.insert(cur.clone());
            while let Some(WalkGate {
                cond, target: next, ..
            }) = &walk[cur.0][k]
            {
                if let Some(c) = cond {
                    let mut ev = ConstEval::new(tir, consts);
                    for (q, v) in tir.routes[cur.0].query.iter().zip(&cur.1) {
                        ev.params.insert(q.name.clone(), v.clone());
                    }
                    if ev.eval(c) == Some(QVal::Bool(false)) {
                        break;
                    }
                }
                let s = (next.route, next.vals.clone());
                if !visited.insert(s.clone()) {
                    errors.push(
                        Diagnostic::new(
                            format!(
                                "redirect cycle detected on route `{}`",
                                tir.routes[r_idx].template
                            ),
                            *span,
                        )
                        .label(
                            "break the cycle so auth redirects terminate at an unredirected route",
                        ),
                    );
                    break;
                }
                cur = s;
            }
        }
    }
}
