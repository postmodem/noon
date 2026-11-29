//! View checking: HTML5 nesting, display modes, accessibility, keying, and handlers.

use std::collections::HashSet;

use crate::ast::{self, CallArg, Expr, ExprKind, Stmt, StmtKind};
use crate::diag::{Diagnostic, did_you_mean};
use crate::source::Span;
use crate::style;
use crate::tir::{TirProgram, Ty};

use super::expr::{ContextKind, ExprChecker};

#[derive(Clone, Copy, PartialEq, Eq)]
enum ElemKind {
    Container,
    Text,
    Void,
}

#[derive(Clone, Default)]
pub(crate) struct ViewAncestors {
    pub in_p: bool,
    pub in_span: bool,
    pub in_form: bool,
    pub in_label: bool,
    pub in_interactive: bool,
    pub each_depth: usize,
}

pub(crate) fn check_static_route_block(
    tir: &mut TirProgram,
    block: &ast::Block,
    errors: &mut Vec<Diagnostic>,
) {
    let mut checker = ExprChecker::new(tir, ContextKind::StaticRouteView, errors);
    let ancestors = ViewAncestors::default();
    check_view_block(&mut checker, block, &ancestors);
    checker.finish_scope_checks();
}

pub(crate) fn check_view_decl(
    tir: &mut TirProgram,
    view_idx: usize,
    decl: &ast::ViewDecl,
    errors: &mut Vec<Diagnostic>,
) {
    let params = tir.views[view_idx].params.clone();
    for (pname, pty) in &params {
        if super::is_server_only_type(tir, pty) {
            errors.push(
                Diagnostic::new(
                    format!(
                        "view parameter `{pname}` cannot use server-only type `{}`",
                        pty.display(tir)
                    ),
                    decl.name.span,
                )
                .label("views cannot access server-only tables or columns"),
            );
        }
    }

    let mut checker = ExprChecker::new(tir, ContextKind::View, errors);
    for (name, ty) in params {
        checker.bind_param(name, ty, decl.name.span);
    }
    let ancestors = ViewAncestors::default();
    check_view_block(&mut checker, &decl.body, &ancestors);
    checker.finish_scope_checks();

    let called_views = checker.called_views.clone();
    let called_derives = checker.called_derives.clone();
    let called_queries = checker.called_queries.clone();
    let read_tables = checker.read_tables.clone();
    drop(checker);

    tir.views[view_idx].called_views = called_views;
    tir.views[view_idx].called_derives = called_derives;
    tir.views[view_idx].called_queries = called_queries;
    tir.views[view_idx].read_tables = read_tables;
}

pub(crate) fn check_view_block(
    checker: &mut ExprChecker<'_, '_>,
    block: &ast::Block,
    ancestors: &ViewAncestors,
) {
    for stmt in &block.stmts {
        check_view_stmt(checker, stmt, ancestors);
    }
}

fn check_view_stmt(checker: &mut ExprChecker<'_, '_>, stmt: &Stmt, ancestors: &ViewAncestors) {
    match &stmt.kind {
        StmtKind::Assign {
            target: ast::AssignTarget::Local(ident),
            ..
        } => {
            if elem_kind(&ident.name).is_some() {
                checker.error(
                    format!(
                        "local variable `{}` shadows built-in view element",
                        ident.name
                    ),
                    ident.span,
                    Some("rename the local variable"),
                );
            }
            checker.check_stmt(stmt);
        }
        StmtKind::Element { name, args, body } => {
            check_element(checker, name, args, body.as_ref(), stmt.span, ancestors);
        }
        StmtKind::Each {
            collection,
            key,
            binding,
            body,
        } => {
            if checker.kind == ContextKind::StaticRouteView {
                checker.error(
                    "`each` is not allowed in route `loading` or `not_found` blocks",
                    stmt.span,
                    Some("keep `loading` and `not_found` static"),
                );
            }
            let coll_ty = checker.check_expr(collection, None);
            let elem_ty = match coll_ty {
                Ty::List(inner) => *inner,
                Ty::Error => Ty::Error,
                other => {
                    checker.error(
                        format!(
                            "`each` requires a list `[T]`, found `{}`",
                            other.display(checker.tir)
                        ),
                        collection.span,
                        None,
                    );
                    Ty::Error
                }
            };

            let auto_keyed = matches!(elem_ty, Ty::Scope(_) | Ty::Entity(_) | Ty::Error);
            if let Some(k) = key {
                checker.push_scope();
                checker.bind_loop_var(k.param.name.clone(), elem_ty.clone(), k.param.span);
                let key_ty = checker.check_expr(&k.expr, None);
                checker.pop_scope();
                if !key_ty.is_error() && !key_ty.is_valid_key_type(checker.tir) {
                    checker.error(
                        format!(
                            "`each` key has type `{}`, which cannot be used as a key",
                            key_ty.display(checker.tir)
                        ),
                        k.expr.span,
                        Some("keys must be `Int`, `String`, `Id<T>`, `OrderKey`, or a unit `enum`"),
                    );
                }
            } else if !auto_keyed {
                checker.error(
                    format!(
                        "`each` over `[{}]` in a `view` requires an explicit `key:` clause",
                        elem_ty.display(checker.tir)
                    ),
                    stmt.span,
                    Some("add `, key: |item| item.<field>` before `do`"),
                );
            }

            let mut next_anc = ancestors.clone();
            next_anc.each_depth += 1;
            checker.push_scope();
            checker.in_view_each_depth += 1;
            checker.bind_loop_var(binding.name.clone(), elem_ty, binding.span);
            check_view_block(checker, body, &next_anc);
            checker.in_view_each_depth -= 1;
            checker.pop_scope();
        }
        StmtKind::Expr(expr) => match &expr.kind {
            ExprKind::If {
                cond,
                then_block,
                else_block,
                ..
            } => {
                let cty = checker.check_expr(cond, Some(&Ty::Bool));
                if !cty.is_error() && cty != Ty::Bool {
                    checker.error(
                        format!(
                            "condition has type `{}`, expected `Bool`",
                            cty.display(checker.tir)
                        ),
                        cond.span,
                        None,
                    );
                }
                checker.push_scope();
                check_view_block(checker, then_block, ancestors);
                checker.pop_scope();
                if let Some(eb) = else_block {
                    checker.push_scope();
                    check_view_block(checker, eb, ancestors);
                    checker.pop_scope();
                }
            }
            ExprKind::Case {
                subject,
                arms,
                else_block,
            } => {
                checker.check_view_case(subject, arms, else_block.as_ref(), expr.span, ancestors);
            }
            ExprKind::Call { callee, args } => {
                if let ExprKind::TypeRef(view_name) = &callee.kind
                    && let Some(&target_idx) = checker.tir.view_by_name.get(view_name)
                {
                    check_child_view_call(checker, target_idx, args, expr.span);
                    return;
                }
                let _ = checker.check_expr(expr, None);
            }
            _ => {
                let _ = checker.check_expr(expr, None);
            }
        },
        StmtKind::Spawn { .. }
        | StmtKind::Update { .. }
        | StmtKind::Despawn { .. }
        | StmtKind::SetComponent { .. }
        | StmtKind::Remove { .. }
        | StmtKind::AddTag { .. }
        | StmtKind::ClearTag { .. }
        | StmtKind::RunMutation { .. }
        | StmtKind::Navigate { .. } => {
            checker.error(
                "state mutations are not allowed directly in a `view` body",
                stmt.span,
                Some("move writes into an event handler (`on_click`, `on_input`, `on_submit`)"),
            );
        }
        _ => {
            checker.check_stmt(stmt);
        }
    }
}

fn check_child_view_call(
    checker: &mut ExprChecker<'_, '_>,
    target_idx: usize,
    args: &[CallArg],
    span: Span,
) {
    if checker.kind == ContextKind::StaticRouteView {
        checker.error(
            "child view calls are not allowed in `loading` or `not_found` blocks",
            span,
            Some("use inline HTML5/layout elements in route boundary blocks"),
        );
        return;
    }
    checker.called_views.insert(target_idx);
    let mut regular_args = Vec::new();
    for arg in args {
        if let Some(k) = &arg.name
            && k.name == "when"
        {
            let ty = checker.check_expr(&arg.value, Some(&Ty::Bool));
            if !ty.is_error() && ty != Ty::Bool {
                checker.error(
                    format!(
                        "`when:` guard has type `{}`, expected `Bool`",
                        ty.display(checker.tir)
                    ),
                    arg.value.span,
                    None,
                );
            }
            continue;
        }
        regular_args.push(arg.clone());
    }
    let expected = checker.tir.views[target_idx].params.clone();
    let vname = checker.tir.views[target_idx].name.clone();
    checker.check_call_args_against(&vname, &expected, &regular_args, span);
}

fn check_element(
    checker: &mut ExprChecker<'_, '_>,
    name: &ast::Ident,
    args: &[CallArg],
    body: Option<&ast::Block>,
    span: Span,
    ancestors: &ViewAncestors,
) {
    let Some(kind) = elem_kind(&name.name) else {
        checker.error(
            format!("unknown view element `{}`", name.name),
            name.span,
            Some("use a built-in semantic HTML5 or layout element"),
        );
        return;
    };

    // 1. HTML5 content-model nesting validation.
    let el = name.name.as_str();
    if el == "p" && ancestors.in_p {
        checker.error(
            "`p` cannot be nested inside `p`",
            name.span,
            Some("use `span` inside `p` or sibling `p` elements"),
        );
    } else if is_block_or_layout(el) && (ancestors.in_p || ancestors.in_span) {
        let parent = if ancestors.in_p { "p" } else { "span" };
        checker.error(
            format!("block element `{el}` cannot appear inside `{parent}`"),
            name.span,
            Some("use a container such as `column`, `row`, or `section` instead"),
        );
    }
    if el == "form" && ancestors.in_form {
        checker.error(
            "`form` cannot be nested inside `form`",
            name.span,
            Some("place forms as siblings"),
        );
    }
    if is_interactive(el) && ancestors.in_interactive {
        checker.error(
            format!("interactive element `{el}` cannot be nested inside `button` or `link`"),
            name.span,
            Some("move interactive controls outside the enclosing `button` or `link`"),
        );
    }

    // 2. Void element body check.
    if kind == ElemKind::Void && body.is_some() {
        checker.error(
            format!("void element `{el}` cannot have a `do ... end` body"),
            name.span,
            Some("pass props in `(...)` instead"),
        );
    }

    // 3. Validate arguments & display-mode props.
    let mut has_positional_text = false;
    let mut has_grid = el == "grid";
    let mut has_columns_prop = None;
    let mut has_label_prop = false;
    let mut has_to_prop = false;
    let mut seen_named = HashSet::new();

    for arg in args {
        if let Some(key) = &arg.name {
            if !seen_named.insert(key.name.clone()) {
                checker.error(
                    format!("duplicate argument `{}` on `{el}`", key.name),
                    key.span,
                    None,
                );
            }
            match key.name.as_str() {
                "margin" => {
                    checker.error(
                        "`margin` is banned in Noon layouts",
                        key.span,
                        Some("use parent `gap:` and container `pad:` instead"),
                    );
                }
                "columns" => {
                    has_columns_prop = Some(key.span);
                    if kind != ElemKind::Container {
                        checker.error(
                            format!("layout prop `columns` is not valid on `{el}`"),
                            key.span,
                            Some("only container elements support layout props"),
                        );
                    }
                    match arg.value.kind {
                        ExprKind::Int(n) if n > 0 => {}
                        _ => checker.error(
                            "`columns` requires a positive integer literal",
                            arg.value.span,
                            None,
                        ),
                    }
                }
                "gap" => {
                    if kind != ElemKind::Container {
                        checker.error(
                            format!("layout prop `gap` is not valid on `{el}`"),
                            key.span,
                            Some("only container elements support `gap`"),
                        );
                    } else {
                        style::validate_space_value(checker.tir, &arg.value, checker.errors);
                    }
                }
                "align" => {
                    if kind != ElemKind::Container {
                        checker.error(
                            format!("layout prop `align` is not valid on `{el}`"),
                            key.span,
                            Some("use `align_self` on individual children"),
                        );
                    } else if !matches!(
                        &arg.value.kind,
                        ExprKind::Var(v) if matches!(v.as_str(), "start" | "center" | "end" | "stretch")
                    ) {
                        checker.error(
                            "invalid `align` value",
                            arg.value.span,
                            Some("use `start`, `center`, `end`, or `stretch`"),
                        );
                    }
                }
                "justify" => {
                    if kind != ElemKind::Container {
                        checker.error(
                            format!("layout prop `justify` is not valid on `{el}`"),
                            key.span,
                            None,
                        );
                    } else if !matches!(
                        &arg.value.kind,
                        ExprKind::Var(v) if matches!(v.as_str(), "start" | "center" | "end" | "between")
                    ) {
                        checker.error(
                            "invalid `justify` value",
                            arg.value.span,
                            Some("use `start`, `center`, `end`, or `between`"),
                        );
                    }
                }
                "align_self" => {
                    if !matches!(
                        &arg.value.kind,
                        ExprKind::Var(v) if matches!(v.as_str(), "start" | "center" | "end" | "stretch")
                    ) {
                        checker.error(
                            "invalid `align_self` value",
                            arg.value.span,
                            Some("use `start`, `center`, `end`, or `stretch`"),
                        );
                    }
                }
                "grow" => match arg.value.kind {
                    ExprKind::Int(n) if n >= 0 => {}
                    _ => checker.error(
                        "`grow` requires a non-negative integer literal",
                        arg.value.span,
                        None,
                    ),
                },
                "width" | "height" | "min_height" | "max_width" | "pad" | "size" | "weight"
                | "ink" | "align_text" => {
                    style::validate_prop_value(
                        checker.tir,
                        &key.name,
                        key.span,
                        &arg.value,
                        checker.errors,
                    );
                }
                "style" => {
                    check_style_arg(checker, &arg.value);
                }
                "when" => {
                    let ty = checker.check_expr(&arg.value, Some(&Ty::Bool));
                    if !ty.is_error() && ty != Ty::Bool {
                        checker.error(
                            format!(
                                "`when:` guard has type `{}`, expected `Bool`",
                                ty.display(checker.tir)
                            ),
                            arg.value.span,
                            None,
                        );
                    }
                }
                "value" | "placeholder" => {
                    if !matches!(el, "input" | "textarea") {
                        checker.error(
                            format!("`{}` is only valid on `input` and `textarea`", key.name),
                            key.span,
                            None,
                        );
                    }
                    let ty = checker.check_expr(&arg.value, Some(&Ty::String));
                    if !ty.is_error() && ty != Ty::String {
                        checker.error(
                            format!(
                                "`{}` expects `String`, found `{}`",
                                key.name,
                                ty.display(checker.tir)
                            ),
                            arg.value.span,
                            None,
                        );
                    }
                }
                "label" => {
                    has_label_prop = true;
                    let ty = checker.check_expr(&arg.value, Some(&Ty::String));
                    if !ty.is_error() && ty != Ty::String {
                        checker.error(
                            format!(
                                "`label` expects `String`, found `{}`",
                                ty.display(checker.tir)
                            ),
                            arg.value.span,
                            None,
                        );
                    }
                }
                "disabled" => {
                    let ty = checker.check_expr(&arg.value, Some(&Ty::Bool));
                    if !ty.is_error() && ty != Ty::Bool {
                        checker.error(
                            format!(
                                "`disabled` expects `Bool`, found `{}`",
                                ty.display(checker.tir)
                            ),
                            arg.value.span,
                            None,
                        );
                    }
                }
                "to" => {
                    has_to_prop = true;
                    if el != "link" {
                        checker.error("`to` is only valid on `link`", key.span, None);
                    }
                    let ty = checker.check_expr(&arg.value, Some(&Ty::RouteTarget));
                    if !ty.is_error() && ty != Ty::RouteTarget {
                        checker.error(
                            format!(
                                "`link` `to:` expects `Routes.<View>(...)`, found `{}`",
                                ty.display(checker.tir)
                            ),
                            arg.value.span,
                            Some("pass a typed `Routes.<ViewName>(...)` value"),
                        );
                    }
                }
                "on_click" | "on_focus" | "on_submit" | "on_input" => {
                    if key.name == "on_submit" && el != "form" {
                        checker.error("`on_submit` is only valid on `form`", key.span, None);
                    }
                    if key.name == "on_input" && !matches!(el, "input" | "textarea") {
                        checker.error(
                            "`on_input` is only valid on `input` and `textarea`",
                            key.span,
                            None,
                        );
                    }
                    checker.check_handler_expr(&key.name, &arg.value);
                }
                other => {
                    checker.error(
                        format!("unknown argument `{other}` on `{el}`"),
                        key.span,
                        None,
                    );
                }
            }
        } else {
            // Positional flag or direct text argument.
            if let ExprKind::Var(flag) = &arg.value.kind {
                match flag.as_str() {
                    "row" | "column" | "wrap" | "grid" => {
                        if kind != ElemKind::Container {
                            checker.error(
                                format!("layout mode `{flag}` is not valid on `{el}`"),
                                arg.value.span,
                                Some("only container elements support `row`, `column`, `wrap`, or `grid`"),
                            );
                        }
                        if flag == "grid" {
                            has_grid = true;
                        }
                        continue;
                    }
                    "submit" => {
                        if el != "button" || !ancestors.in_form {
                            checker.error(
                                "`submit` is only valid on `button` inside a `form`",
                                arg.value.span,
                                None,
                            );
                        }
                        continue;
                    }
                    _ => {}
                }
            }

            if accepts_direct_text(el) {
                if has_positional_text {
                    checker.error(
                        format!("`{el}` accepts at most one direct text argument"),
                        arg.value.span,
                        None,
                    );
                }
                has_positional_text = true;
                let ty = checker.check_expr(&arg.value, Some(&Ty::String));
                if !ty.is_error() && ty != Ty::String {
                    checker.error(
                        format!(
                            "direct text argument on `{el}` has type `{}`, expected `String`",
                            ty.display(checker.tir)
                        ),
                        arg.value.span,
                        Some("use string interpolation `\"{val}\"` or `.to_s()`"),
                    );
                }
            } else {
                checker.error(
                    format!("unexpected positional argument on `{el}`"),
                    arg.value.span,
                    None,
                );
            }
        }
    }

    if let Some(cols_span) = has_columns_prop
        && !has_grid
    {
        checker.error(
            "`columns` is only valid with `grid` layout",
            cols_span,
            Some("add `grid` or use `grid(columns: ...)`"),
        );
    }
    if has_positional_text && body.is_some() {
        checker.error(
            format!("`{el}` cannot have both a direct text argument and a `do ... end` body"),
            span,
            Some("keep either the direct text argument or the `do ... end` body"),
        );
    }
    if matches!(el, "input" | "textarea") && !has_label_prop && !ancestors.in_label {
        checker.error(
            format!("`{el}` requires a `label:` prop or an enclosing `label` element"),
            name.span,
            Some("add `label: \"...\"` for accessibility"),
        );
    }
    if el == "link" && !has_to_prop {
        checker.error(
            "`link` requires a `to: Routes.<View>(...)` argument",
            name.span,
            None,
        );
    }

    // 4. Recurse into element body with updated ancestor flags.
    if let Some(blk) = body {
        let mut next = ancestors.clone();
        if el == "p" {
            next.in_p = true;
        }
        if el == "span" {
            next.in_span = true;
        }
        if el == "form" {
            next.in_form = true;
        }
        if el == "label" {
            next.in_label = true;
        }
        if matches!(el, "button" | "link") {
            next.in_interactive = true;
        }
        checker.push_scope();
        check_view_block(checker, blk, &next);
        checker.pop_scope();
    }
}

fn check_style_arg(checker: &mut ExprChecker<'_, '_>, expr: &Expr) {
    match &expr.kind {
        ExprKind::TypeRef(name) => {
            let Some(&idx) = checker.tir.styles.style_by_name.get(name) else {
                let candidates = checker.tir.styles.style_by_name.keys().map(String::as_str);
                let hint =
                    did_you_mean(name, candidates, 2).map(|s| format!("did you mean `{s}`?"));
                checker.error(
                    format!("unknown style `{name}`"),
                    expr.span,
                    hint.as_deref(),
                );
                return;
            };
            let params = &checker.tir.styles.styles[idx].params;
            if !params.is_empty() {
                checker.error(
                    format!("style `{name}` expects {} argument(s)", params.len()),
                    expr.span,
                    Some(&format!("call `{name}(...)` with its parameters")),
                );
            }
        }
        ExprKind::Call { callee, args } => {
            if let ExprKind::TypeRef(name) = &callee.kind {
                let Some(&idx) = checker.tir.styles.style_by_name.get(name) else {
                    checker.error(format!("unknown style `{name}`"), callee.span, None);
                    return;
                };
                let params = checker.tir.styles.styles[idx].params.clone();
                checker.check_call_args_against(name, &params, args, expr.span);
            } else {
                checker.error(
                    "invalid `style:` argument",
                    expr.span,
                    Some("pass a declared `StyleName` or `StyleName(...)`"),
                );
            }
        }
        _ => {
            checker.error(
                "invalid `style:` argument",
                expr.span,
                Some("pass a declared `StyleName` or `StyleName(...)`"),
            );
        }
    }
}

fn elem_kind(name: &str) -> Option<ElemKind> {
    match name {
        "main" | "header" | "nav" | "section" | "article" | "aside" | "footer" | "form"
        | "label" | "button" | "link" | "column" | "row" | "wrap" | "grid" | "box" => {
            Some(ElemKind::Container)
        }
        "h1" | "h2" | "h3" | "h4" | "h5" | "h6" | "p" | "span" => Some(ElemKind::Text),
        "input" | "textarea" | "spacer" => Some(ElemKind::Void),
        _ => None,
    }
}

fn accepts_direct_text(name: &str) -> bool {
    matches!(
        name,
        "h1" | "h2" | "h3" | "h4" | "h5" | "h6" | "p" | "span" | "button" | "link"
    )
}

fn is_interactive(name: &str) -> bool {
    matches!(name, "button" | "link" | "input" | "textarea")
}

fn is_block_or_layout(name: &str) -> bool {
    matches!(
        name,
        "main"
            | "header"
            | "nav"
            | "section"
            | "article"
            | "aside"
            | "footer"
            | "h1"
            | "h2"
            | "h3"
            | "h4"
            | "h5"
            | "h6"
            | "p"
            | "form"
            | "column"
            | "row"
            | "wrap"
            | "grid"
            | "box"
    )
}
