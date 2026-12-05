//! View checking: HTML5 nesting, display modes, accessibility, keying, and handlers.

use std::collections::HashSet;

use crate::ast::{self, CallArg, Expr, ExprKind, Stmt, StmtKind};
use crate::diag::{Diagnostic, did_you_mean, empty_parens_call_diag, empty_parens_variant_diag};
use crate::source::Span;
use crate::style;
use crate::tir::{TirProgram, Ty};

use super::expr::{ContextKind, ExprChecker, is_entity_mutation_expr};

#[derive(Clone, Copy, PartialEq, Eq)]
enum ElemKind {
    Container,
    Control,
    SelectOption,
    Text,
    Table,
    TableWrapper,
    Void,
}

#[derive(Clone, Default)]
pub(crate) struct ViewAncestors {
    pub parent_elem: Option<&'static str>,
    pub in_p: bool,
    pub phrasing_parent: Option<&'static str>,
    pub in_form: bool,
    pub in_label: bool,
    pub in_interactive: bool,
    pub in_dialog: bool,
    pub in_loop: bool,
    pub in_route_fallback: bool,
    pub each_depth: usize,
}

pub(crate) fn check_static_route_block(
    tir: &mut TirProgram,
    block: &ast::Block,
    errors: &mut Vec<Diagnostic>,
) {
    let mut checker = ExprChecker::new(tir, ContextKind::StaticRouteView, errors);
    let ancestors = ViewAncestors {
        in_route_fallback: true,
        ..ViewAncestors::default()
    };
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
    let called_defs = checker.called_defs.clone();
    let read_tables = checker.read_tables.clone();
    let direct_read_tables = checker.direct_read_tables.clone();
    let read_columns = checker.read_columns.clone();
    drop(checker);

    tir.views[view_idx].called_views = called_views;
    tir.views[view_idx].called_derives = called_derives;
    tir.views[view_idx].called_queries = called_queries;
    tir.views[view_idx].called_defs = called_defs;
    tir.views[view_idx].read_tables = read_tables;
    tir.views[view_idx].direct_read_tables = direct_read_tables;
    tir.views[view_idx].read_columns = read_columns;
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
        StmtKind::Assign { .. } => {
            checker.check_stmt(stmt);
        }
        StmtKind::Element {
            name,
            args,
            empty_parens,
            body,
        } => {
            check_element(
                checker,
                name,
                args,
                *empty_parens,
                body.as_ref(),
                stmt.span,
                ancestors,
            );
        }
        StmtKind::OnKey {
            key,
            mods,
            with_span,
            body,
        } => {
            check_on_key(
                checker,
                key,
                mods.as_deref(),
                *with_span,
                body,
                stmt.span,
                ancestors,
            );
        }
        StmtKind::Each {
            collection,
            key,
            empty_parens,
            binding,
            body,
        } => {
            if let Some(ep) = empty_parens {
                checker.errors.push(empty_parens_call_diag(".each", *ep));
            }
            if checker.kind == ContextKind::StaticRouteView {
                checker.error(
                    "`.each` is not allowed in route `Route::Loading` or `Route::NotFound` blocks",
                    stmt.span,
                    Some("keep `when Route::Loading` and `when Route::NotFound` static"),
                );
            }
            let coll_ty = checker.check_expr(collection, None);
            let elem_ty = match coll_ty {
                Ty::List(inner) => *inner,
                Ty::Error => Ty::Error,
                other => {
                    checker.error(
                        format!(
                            "`.each` requires a list `[T]`, found `{}`",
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
                if k.param.name != "_" {
                    checker.bind_loop_var(k.param.name.clone(), elem_ty.clone(), k.param.span);
                }
                let key_ty = checker.check_expr(&k.expr, None);
                checker.pop_scope();
                if !key_ty.is_error() && !key_ty.is_valid_key_type(checker.tir) {
                    checker.error(
                        format!(
                            "`.each` key has type `{}`, which cannot be used as a key",
                            key_ty.display(checker.tir)
                        ),
                        k.expr.span,
                        Some("keys must be `Int`, `String`, `Id<T>`, `OrderKey`, or a unit `enum`"),
                    );
                }
            } else if !auto_keyed {
                checker.error(
                    format!(
                        "`.each` over `[{}]` in a `view` requires an explicit `key:` clause",
                        elem_ty.display(checker.tir)
                    ),
                    stmt.span,
                    Some("write `collection.each(key: { item => item.<field> }) { item => ... }`"),
                );
            }

            let mut next_anc = ancestors.clone();
            next_anc.in_loop = true;
            next_anc.each_depth += 1;
            checker.push_scope();
            checker.in_view_each_depth += 1;
            if binding.name != "_" {
                checker.bind_loop_var(binding.name.clone(), elem_ty, binding.span);
            }
            check_view_block(checker, body, &next_anc);
            checker.in_view_each_depth -= 1;
            checker.pop_scope();
        }
        StmtKind::Expr(expr) => {
            if is_entity_mutation_expr(expr, checker.tir) {
                checker.error(
                    "state mutations are not allowed directly in a `view` body",
                    stmt.span,
                    Some("move writes into an event handler (`on_click`, `on_input`, `on_change`, `on_close`, `on_submit`)"),
                );
                return;
            }
            match &expr.kind {
                ExprKind::If {
                    cond,
                    then_block,
                    else_block,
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
                ExprKind::IfLet {
                    pattern,
                    value,
                    body,
                } => {
                    if matches!(pattern.kind, ast::PatternKind::Wildcard) {
                        checker.error(
                            "irrefutable `_` pattern in `if ... =`",
                            pattern.span,
                            Some("`_` always matches; omit `if _ =`"),
                        );
                        let _ = checker.check_expr(value, None);
                        checker.push_scope();
                        check_view_block(checker, body, ancestors);
                        checker.pop_scope();
                    } else {
                        let arms = [
                            ast::CaseArm {
                                patterns: vec![pattern.clone()],
                                body: body.clone(),
                                span: expr.span,
                            },
                            ast::CaseArm {
                                patterns: vec![ast::Pattern {
                                    kind: ast::PatternKind::Wildcard,
                                    span: expr.span,
                                }],
                                body: ast::Block {
                                    stmts: Vec::new(),
                                    span: expr.span,
                                },
                                span: expr.span,
                            },
                        ];
                        checker.check_view_case(value, &arms, None, expr.span, ancestors);
                    }
                }
                ExprKind::Case {
                    subject,
                    arms,
                    else_block,
                } => {
                    checker.check_view_case(
                        subject,
                        arms,
                        else_block.as_ref(),
                        expr.span,
                        ancestors,
                    );
                }
                ExprKind::TypeRef(view_name) => {
                    if let Some(&target_idx) = checker.tir.view_by_name.get(view_name) {
                        check_child_view_call(checker, target_idx, &[], None, expr.span, ancestors);
                        if checker.tir.views[target_idx].params.is_empty()
                            && checker.kind != ContextKind::StaticRouteView
                        {
                            checker
                                .tir
                                .zero_arg_view_calls
                                .insert(expr.span, target_idx);
                        }
                        return;
                    }
                    check_bare_view_expr(checker, expr, ancestors);
                }
                ExprKind::Call {
                    callee,
                    args,
                    empty_parens,
                } => {
                    if let ExprKind::TypeRef(view_name) = &callee.kind
                        && let Some(&target_idx) = checker.tir.view_by_name.get(view_name)
                    {
                        check_child_view_call(
                            checker,
                            target_idx,
                            args,
                            *empty_parens,
                            expr.span,
                            ancestors,
                        );
                        return;
                    }
                    if let ExprKind::TypeRef(name) = &callee.kind
                        && name == "Image"
                        && !is_declared_pascal_callable(checker.tir, name)
                    {
                        checker.error(
                            "unknown view element `Image`",
                            callee.span,
                            Some("use `Img` instead of `Image`"),
                        );
                        return;
                    }
                    if let ExprKind::TypeRef(name) = &callee.kind
                        && name == "Option"
                        && ancestors.parent_elem == Some("Select")
                    {
                        checker.error(
                            "unknown view element `Option`",
                            callee.span,
                            Some("use `SelectOption` inside `Select`"),
                        );
                        return;
                    }
                    check_bare_view_expr(checker, expr, ancestors);
                }
                _ => {
                    check_bare_view_expr(checker, expr, ancestors);
                }
            }
        }
        StmtKind::While { .. } => {
            checker.error(
                "`while` loops are not allowed in `view` bodies",
                stmt.span,
                Some("use `.each { item => ... }` to render repeated elements"),
            );
        }
        StmtKind::Update { .. }
        | StmtKind::Despawn { .. }
        | StmtKind::SetComponent { .. }
        | StmtKind::Remove { .. }
        | StmtKind::AddTag { .. }
        | StmtKind::ClearTag { .. }
        | StmtKind::Navigate { .. } => {
            checker.error(
                "state mutations are not allowed directly in a `view` body",
                stmt.span,
                Some("move writes into an event handler (`on_click`, `on_input`, `on_change`, `on_close`, `on_submit`)"),
            );
        }
        _ => {
            checker.check_stmt(stmt);
        }
    }
}

fn check_bare_view_expr(checker: &mut ExprChecker<'_, '_>, expr: &Expr, ancestors: &ViewAncestors) {
    let ty = checker.check_expr(expr, None);
    if !ty.is_error()
        && check_structural_parent_child(checker, ancestors.parent_elem, None, expr.span)
    {
        return;
    }
    if !ty.is_error() && ty != Ty::String {
        checker.error(
            format!(
                "view body expression has type `{}`, expected `String`",
                ty.display(checker.tir)
            ),
            expr.span,
            Some("use string interpolation `\"#{val}\"` or `.to_s()`"),
        );
    }
}

fn is_declared_pascal_callable(tir: &TirProgram, name: &str) -> bool {
    tir.derive_by_name.contains_key(name)
        || tir.mutation_by_name.contains_key(name)
        || tir.server_action_by_name.contains_key(name)
        || tir.component_by_name.contains_key(name)
        || tir.struct_by_name.contains_key(name)
        || tir.seed_by_name.contains_key(name)
        || tir.entity_by_name.contains_key(name)
        || tir.scope_by_name.contains_key(name)
        || tir.enum_by_name.contains_key(name)
        || tir.client_resource_by_name.contains_key(name)
        || tir.tag_by_name.contains_key(name)
}

fn check_structural_parent_child(
    checker: &mut ExprChecker<'_, '_>,
    parent_elem: Option<&'static str>,
    child_elem: Option<&str>,
    span: Span,
) -> bool {
    match parent_elem {
        Some("Table") if !matches!(child_elem, Some("Thead" | "Tbody")) => {
            checker.error("`Table` can only contain `Thead` or `Tbody`", span, None);
            true
        }
        Some(p @ ("Thead" | "Tbody")) if child_elem != Some("Tr") => {
            checker.error(format!("`{p}` can only contain `Tr`"), span, None);
            true
        }
        Some("Tr") if !matches!(child_elem, Some("Th" | "Td")) => {
            checker.error("`Tr` can only contain `Th` or `Td`", span, None);
            true
        }
        Some(p @ ("Ul" | "Ol")) if child_elem != Some("Li") => {
            checker.error(
                format!("`{p}` can only contain `Li`"),
                span,
                Some("wrap the content in `Li`"),
            );
            true
        }
        Some("Select") if child_elem != Some("SelectOption") => {
            checker.error("`Select` can only contain `SelectOption`", span, None);
            true
        }
        _ => false,
    }
}

fn check_named_call_args(
    checker: &mut ExprChecker<'_, '_>,
    callee_name: &str,
    params: &[(String, Ty)],
    args: &[CallArg],
    span: Span,
) {
    if params.is_empty() && !args.is_empty() {
        checker.error(
            format!("`{callee_name}` takes no arguments"),
            span,
            Some(&format!("write `{callee_name}` without `(...)`")),
        );
        for arg in args {
            let _ = checker.check_expr(&arg.value, None);
        }
        return;
    }

    let mut assigned: Vec<Option<Span>> = vec![None; params.len()];

    for (i, arg) in args.iter().enumerate() {
        let p_idx = if let Some(key) = &arg.name {
            match params.iter().position(|(n, _)| n == &key.name) {
                Some(idx) => idx,
                None => {
                    let hint = did_you_mean(&key.name, params.iter().map(|(n, _)| n.as_str()), 2)
                        .map(|s| format!("did you mean `{s}`?"));
                    checker.error(
                        format!("unknown argument `{}` for `{callee_name}`", key.name),
                        key.span,
                        hint.as_deref(),
                    );
                    let _ = checker.check_expr(&arg.value, None);
                    continue;
                }
            }
        } else {
            let hint = if i < params.len() {
                format!("pass `{}:` by name", params[i].0)
            } else {
                "pass arguments by name".to_string()
            };
            checker.error(
                format!("positional argument is not allowed on `{callee_name}`"),
                arg.span,
                Some(&hint),
            );
            if i < params.len() && assigned[i].is_none() {
                assigned[i] = Some(arg.span);
                let _ = checker.check_expr(&arg.value, Some(&params[i].1));
            } else {
                let _ = checker.check_expr(&arg.value, None);
            }
            continue;
        };

        if assigned[p_idx].is_some() {
            checker.error(
                format!(
                    "duplicate argument `{}` for `{callee_name}`",
                    params[p_idx].0
                ),
                arg.span,
                None,
            );
            let _ = checker.check_expr(&arg.value, None);
            continue;
        }
        assigned[p_idx] = Some(arg.span);
        let exp_ty = &params[p_idx].1;
        let got = checker.check_expr(&arg.value, Some(exp_ty));
        if !got.is_error() && !exp_ty.is_error() && got != *exp_ty {
            let hint = match (&got, exp_ty) {
                (Ty::Id(tref), expected) if *expected == checker.tir.table_ty(*tref) => {
                    Some(format!(
                        "pass a loaded `{}` row rather than `Id<{}>`",
                        checker.tir.table_name(*tref),
                        checker.tir.table_name(*tref)
                    ))
                }
                _ => None,
            };
            checker.error(
                format!(
                    "argument `{}` has type `{}`, expected `{}`",
                    params[p_idx].0,
                    got.display(checker.tir),
                    exp_ty.display(checker.tir)
                ),
                arg.value.span,
                hint.as_deref(),
            );
        }
    }

    for (idx, slot) in assigned.iter().enumerate() {
        if slot.is_none() {
            checker.error(
                format!("missing argument `{}` for `{callee_name}`", params[idx].0),
                span,
                Some(&format!(
                    "pass `{}: <{}>`",
                    params[idx].0,
                    params[idx].1.display(checker.tir)
                )),
            );
        }
    }
}

fn check_child_view_call(
    checker: &mut ExprChecker<'_, '_>,
    target_idx: usize,
    args: &[CallArg],
    empty_parens: Option<Span>,
    span: Span,
    ancestors: &ViewAncestors,
) {
    if checker.kind == ContextKind::StaticRouteView {
        checker.error(
            "child view calls are not allowed in `Route::Loading` or `Route::NotFound` blocks",
            span,
            Some("use inline HTML5/layout elements in route boundary blocks"),
        );
        return;
    }
    let _ = check_structural_parent_child(checker, ancestors.parent_elem, None, span);
    checker.called_views.insert(target_idx);
    let mut regular_args = Vec::new();
    for arg in args {
        if let Some(k) = &arg.name
            && k.name == "when"
        {
            checker.error(
                "`when:` prop is not supported on view calls",
                k.span,
                Some("wrap the element in `if cond { ... }`"),
            );
            let _ = checker.check_expr(&arg.value, Some(&Ty::Bool));
            continue;
        }
        regular_args.push(arg.clone());
    }
    let expected = checker.tir.views[target_idx].params.clone();
    let vname = checker.tir.views[target_idx].name.clone();
    if expected.is_empty()
        && let Some(ep) = empty_parens
    {
        checker.errors.push(empty_parens_call_diag(&vname, ep));
        return;
    }
    check_named_call_args(checker, &vname, &expected, &regular_args, span);
}

fn check_element(
    checker: &mut ExprChecker<'_, '_>,
    name: &ast::Ident,
    args: &[CallArg],
    empty_parens: Option<Span>,
    body: Option<&ast::Block>,
    span: Span,
    ancestors: &ViewAncestors,
) {
    let Some(kind) = elem_kind(&name.name) else {
        if checker.tir.view_by_name.contains_key(&name.name) {
            checker.error(
                format!("view `{}` does not accept a `{{ ... }}` body", name.name),
                name.span,
                None,
            );
        } else {
            let hint = match name.name.as_str() {
                "THead" => "use `Thead` instead of `THead`",
                "TBody" => "use `Tbody` instead of `TBody`",
                "Image" => "use `Img` instead of `Image`",
                "Textarea" => "use `TextArea` instead of `Textarea`",
                "Option" if ancestors.parent_elem == Some("Select") => {
                    "use `SelectOption` inside `Select`"
                }
                _ => "use a built-in semantic HTML5 or layout element",
            };
            checker.error(
                format!("unknown view element `{}`", name.name),
                name.span,
                Some(hint),
            );
        }
        return;
    };

    // 1. HTML5 content-model and direct parent-child validation.
    let el = name.name.as_str();
    let mut child_placement_failed = false;
    match el {
        "SelectOption" if ancestors.parent_elem != Some("Select") => {
            child_placement_failed = true;
            checker.error(
                "`SelectOption` must be directly inside `Select`",
                name.span,
                None,
            );
        }
        "Th" | "Td" if ancestors.parent_elem != Some("Tr") => {
            child_placement_failed = true;
            checker.error(
                format!("`{el}` must be directly inside `Tr`"),
                name.span,
                None,
            );
        }
        "Tr" if !matches!(ancestors.parent_elem, Some("Thead" | "Tbody")) => {
            child_placement_failed = true;
            checker.error(
                "`Tr` must be directly inside `Thead` or `Tbody`",
                name.span,
                Some("wrap rows in `Tbody { ... }`"),
            );
        }
        "Thead" | "Tbody" if ancestors.parent_elem != Some("Table") => {
            child_placement_failed = true;
            checker.error(
                format!("`{el}` must be directly inside `Table`"),
                name.span,
                Some("wrap in `Table { ... }`"),
            );
        }
        "Li" if !matches!(ancestors.parent_elem, Some("Ul" | "Ol")) => {
            child_placement_failed = true;
            checker.error("`Li` must be directly inside `Ul` or `Ol`", name.span, None);
        }
        _ => {}
    }

    let parent_structure_failed = if !child_placement_failed {
        check_structural_parent_child(checker, ancestors.parent_elem, Some(el), name.span)
    } else {
        false
    };

    if el == "Dialog" {
        if ancestors.in_route_fallback {
            checker.error(
                "`Dialog` cannot appear in a route fallback block",
                name.span,
                None,
            );
        }
        if ancestors.in_loop {
            checker.error(
                "`Dialog` cannot appear inside a loop",
                name.span,
                Some(
                    "move the `Dialog` out of the loop and select the item with a client resource",
                ),
            );
        }
    }

    if !child_placement_failed && !parent_structure_failed {
        if el == "Dialog" && ancestors.in_dialog {
            checker.error(
                "`Dialog` cannot appear inside `Dialog`",
                name.span,
                Some("place the `Dialog` in a view body or block container"),
            );
        } else if el == "Dialog"
            && let Some(parent) = ancestors.phrasing_parent
        {
            checker.error(
                format!("`Dialog` cannot appear inside `{parent}`"),
                name.span,
                Some("place the `Dialog` in a view body or block container"),
            );
        } else if el == "Dialog" && ancestors.in_label {
            checker.error(
                "`Dialog` cannot appear inside `Label`",
                name.span,
                Some("place the `Dialog` in a view body or block container"),
            );
        } else if el == "P" && ancestors.in_p {
            checker.error(
                "`P` cannot be nested inside `P`",
                name.span,
                Some("use `Span` inside `P` or sibling `P` elements"),
            );
        } else if is_block_or_layout(el)
            && let Some(parent) = ancestors.phrasing_parent
        {
            checker.error(
                format!("block element `{el}` cannot appear inside `{parent}`"),
                name.span,
                Some("use a container such as `Column`, `Row`, or `Section` instead"),
            );
        }
    }
    if el == "Form" && ancestors.in_form {
        checker.error(
            "`Form` cannot be nested inside `Form`",
            name.span,
            Some("place forms as siblings"),
        );
    }
    if el == "Label" && ancestors.in_label {
        checker.error(
            "`Label` cannot be nested inside `Label`",
            name.span,
            Some("place labels as siblings instead of nesting them"),
        );
    }
    if is_interactive(el) && ancestors.in_interactive {
        checker.error(
            format!("interactive element `{el}` cannot be nested inside `Button` or `Link`"),
            name.span,
            Some("move interactive controls outside the enclosing `Button` or `Link`"),
        );
    }

    // 2. Void and SelectOption body checks.
    if kind == ElemKind::Void && body.is_some() {
        checker.error(
            format!("void element `{el}` cannot have a `{{ ... }}` body"),
            name.span,
            Some("pass props in `(...)` instead"),
        );
    } else if kind == ElemKind::SelectOption && body.is_some() {
        checker.error(
            "`SelectOption` cannot have a `{ ... }` body",
            name.span,
            Some("pass the option label as a direct `String` argument"),
        );
    }

    // 3. Validate arguments & display-mode props.
    let mut has_positional_text = false;
    let mut seen_named_prop = false;
    let mut has_grid = el == "Grid";
    let mut has_columns_prop = None;
    let mut has_value_prop = false;
    let mut has_aria_label_prop = false;
    let mut has_on_change_prop = false;
    let mut has_on_close_prop = false;
    let mut has_src_prop = false;
    let mut has_alt_prop = false;
    let mut has_to_prop = false;
    let mut has_href_prop = false;
    let mut href_literal: Option<String> = None;
    let mut new_tab_true: Option<Span> = None;
    let mut on_click_span: Option<Span> = None;
    let mut attached_style: Option<usize> = None;
    let mut inline_sizing_props: Vec<(String, Span, &Expr)> = Vec::new();
    let mut seen_named = HashSet::new();

    for arg in args {
        if let Some(key) = &arg.name {
            seen_named_prop = true;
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
                "layout" => {
                    if matches!(el, "Column" | "Row" | "Wrap" | "Grid") {
                        checker.error(
                            format!("`{el}` already sets `Layout::{el}`; remove `layout:`"),
                            key.span,
                            None,
                        );
                    } else if kind == ElemKind::SelectOption {
                        checker.error("`layout` is not valid on `SelectOption`", key.span, None);
                    } else if matches!(kind, ElemKind::Table | ElemKind::TableWrapper) {
                        checker.error(
                            format!("layout props are not valid on `{el}`"),
                            key.span,
                            Some("table elements use table layout"),
                        );
                    } else if kind != ElemKind::Container {
                        checker.error(
                            format!("layout prop `layout` is not valid on `{el}`"),
                            key.span,
                            Some("only container elements support `layout:`"),
                        );
                    } else {
                        match &arg.value.kind {
                            ExprKind::EnumVariant {
                                enum_name,
                                variant,
                                args: v_args,
                                empty_parens: v_ep,
                            } if enum_name.name == "Layout" => {
                                if !matches!(
                                    variant.name.as_str(),
                                    "Row" | "Column" | "Wrap" | "Grid"
                                ) {
                                    checker.error(
                                        format!("unknown layout mode `Layout::{}`", variant.name),
                                        arg.value.span,
                                        Some("use `Layout::Row`, `Layout::Column`, `Layout::Wrap`, or `Layout::Grid`"),
                                    );
                                } else {
                                    if let Some(ep) = v_ep {
                                        checker.errors.push(empty_parens_variant_diag(
                                            &format!("Layout::{}", variant.name),
                                            *ep,
                                        ));
                                    } else if !v_args.is_empty() {
                                        checker.error(
                                            format!(
                                                "`Layout::{}` takes no arguments",
                                                variant.name
                                            ),
                                            arg.value.span,
                                            None,
                                        );
                                    }
                                    if variant.name == "Grid" {
                                        has_grid = true;
                                    }
                                }
                            }
                            ExprKind::Var(v)
                                if matches!(v.as_str(), "row" | "column" | "wrap" | "grid") =>
                            {
                                let variant = match v.as_str() {
                                    "row" => "Layout::Row",
                                    "column" => "Layout::Column",
                                    "wrap" => "Layout::Wrap",
                                    _ => "Layout::Grid",
                                };
                                checker.error(
                                    format!("bare layout mode `{v}` is not supported"),
                                    arg.value.span,
                                    Some(&format!("use `{variant}` instead")),
                                );
                            }
                            _ => {
                                checker.error(
                                    "invalid `layout` value",
                                    arg.value.span,
                                    Some("use `Layout::Row`, `Layout::Column`, `Layout::Wrap`, or `Layout::Grid`"),
                                );
                            }
                        }
                    }
                }
                "columns" => {
                    if kind == ElemKind::SelectOption {
                        checker.error("`columns` is not valid on `SelectOption`", key.span, None);
                    } else if matches!(kind, ElemKind::Table | ElemKind::TableWrapper) {
                        checker.error(
                            format!("layout props are not valid on `{el}`"),
                            key.span,
                            Some("table elements use table layout"),
                        );
                    } else {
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
                }
                "gap" => {
                    if kind == ElemKind::SelectOption {
                        checker.error("`gap` is not valid on `SelectOption`", key.span, None);
                    } else if matches!(kind, ElemKind::Table | ElemKind::TableWrapper) {
                        checker.error(
                            format!("layout props are not valid on `{el}`"),
                            key.span,
                            Some("table elements use table layout"),
                        );
                    } else if kind != ElemKind::Container {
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
                    if kind == ElemKind::SelectOption {
                        checker.error("`align` is not valid on `SelectOption`", key.span, None);
                    } else if matches!(kind, ElemKind::Table | ElemKind::TableWrapper) {
                        checker.error(
                            format!("layout props are not valid on `{el}`"),
                            key.span,
                            Some("table elements use table layout"),
                        );
                    } else if kind != ElemKind::Container {
                        checker.error(
                            format!("layout prop `align` is not valid on `{el}`"),
                            key.span,
                            Some("use `align_self` on individual children"),
                        );
                    } else {
                        validate_align_value(checker, "align", &arg.value);
                    }
                }
                "justify" => {
                    if kind == ElemKind::SelectOption {
                        checker.error("`justify` is not valid on `SelectOption`", key.span, None);
                    } else if matches!(kind, ElemKind::Table | ElemKind::TableWrapper) {
                        checker.error(
                            format!("layout props are not valid on `{el}`"),
                            key.span,
                            Some("table elements use table layout"),
                        );
                    } else if kind != ElemKind::Container {
                        checker.error(
                            format!("layout prop `justify` is not valid on `{el}`"),
                            key.span,
                            None,
                        );
                    } else {
                        validate_justify_value(checker, &arg.value);
                    }
                }
                "align_self" => {
                    if kind == ElemKind::SelectOption {
                        checker.error(
                            "`align_self` is not valid on `SelectOption`",
                            key.span,
                            None,
                        );
                    } else if kind == ElemKind::TableWrapper {
                        checker.error(
                            format!("`align_self` is not valid on `{el}`"),
                            key.span,
                            Some(
                                "apply `pad` or sizing to `Table`, `Th`, or `Td`, or use `style:`",
                            ),
                        );
                    } else {
                        validate_align_value(checker, "align_self", &arg.value);
                    }
                }
                "grow" => {
                    if kind == ElemKind::SelectOption {
                        checker.error("`grow` is not valid on `SelectOption`", key.span, None);
                    } else if kind == ElemKind::TableWrapper {
                        checker.error(
                            format!("`grow` is not valid on `{el}`"),
                            key.span,
                            Some(
                                "apply `pad` or sizing to `Table`, `Th`, or `Td`, or use `style:`",
                            ),
                        );
                    } else {
                        match arg.value.kind {
                            ExprKind::Int(n) if n >= 0 => {}
                            _ => checker.error(
                                "`grow` requires a non-negative integer literal",
                                arg.value.span,
                                None,
                            ),
                        }
                    }
                }
                "width" | "height" | "min_height" | "max_width" | "pad" => {
                    if kind == ElemKind::SelectOption {
                        checker.error(
                            format!("`{}` is not valid on `SelectOption`", key.name),
                            key.span,
                            None,
                        );
                    } else if kind == ElemKind::TableWrapper {
                        checker.error(
                            format!("`{}` is not valid on `{el}`", key.name),
                            key.span,
                            Some(
                                "apply `pad` or sizing to `Table`, `Th`, or `Td`, or use `style:`",
                            ),
                        );
                    } else {
                        style::validate_prop_value(
                            checker.tir,
                            &key.name,
                            key.span,
                            &arg.value,
                            checker.errors,
                        );
                        inline_sizing_props.push((key.name.clone(), key.span, &arg.value));
                    }
                }
                "bg" | "ink" | "font" | "font_size" | "weight" | "line_height" | "text_align"
                | "uppercase" | "border" | "border_top" | "border_right" | "border_bottom"
                | "border_left" | "outline" | "radius" | "opacity" | "hide" | "keep_with_next"
                | "object_fit" | "aspect_ratio" | "overflow" | "white_space" => {
                    checker.error(
                        format!(
                            "visual style property `{}` is not allowed inline on `{el}`",
                            key.name
                        ),
                        key.span,
                        Some(&format!("move `{}:` into a `style` block", key.name)),
                    );
                }
                "size" => {
                    checker.error(
                        format!("visual style property `size` is not allowed inline on `{el}`"),
                        key.span,
                        Some("move `font_size:` into a `style` block"),
                    );
                }
                "align_text" => {
                    checker.error(
                        format!(
                            "visual style property `align_text` is not allowed inline on `{el}`"
                        ),
                        key.span,
                        Some("move `text_align:` into a `style` block"),
                    );
                }
                "style" => {
                    if kind == ElemKind::SelectOption {
                        checker.error("`style` is not valid on `SelectOption`", key.span, None);
                    } else {
                        attached_style = check_style_arg(checker, &arg.value);
                    }
                }
                "when" => {
                    checker.error(
                        "`when:` prop is not supported on view elements",
                        key.span,
                        Some("wrap the element in `if cond { ... }`"),
                    );
                    let _ = checker.check_expr(&arg.value, Some(&Ty::Bool));
                }
                "submit" => {
                    if el != "Button" {
                        checker.error(
                            format!("`submit:` is only valid on `Button`, not `{el}`"),
                            key.span,
                            None,
                        );
                    }
                    match arg.value.kind {
                        ExprKind::Bool(true) => {
                            if !ancestors.in_form {
                                checker.error(
                                    "`submit: true` is only valid on `Button` inside a `Form`",
                                    arg.value.span,
                                    None,
                                );
                            }
                        }
                        ExprKind::Bool(false) => {}
                        _ => {
                            checker.error(
                                "`submit:` requires a static `Bool` literal (`true` or `false`)",
                                arg.value.span,
                                None,
                            );
                        }
                    }
                }
                "kind" => {
                    if el != "Input" {
                        checker.error(
                            "`kind` is only valid on `Input`",
                            key.span,
                            Some("remove `kind:` or use `Input`"),
                        );
                    } else {
                        match &arg.value.kind {
                            ExprKind::EnumVariant {
                                enum_name,
                                variant,
                                args: vargs,
                                empty_parens,
                            } if enum_name.name == "InputKind"
                                && matches!(
                                    variant.name.as_str(),
                                    "Text" | "Email" | "Password"
                                )
                                && vargs.is_empty() =>
                            {
                                if let Some(ep) = empty_parens {
                                    checker.errors.push(crate::diag::empty_parens_variant_diag(
                                        &format!("InputKind::{}", variant.name),
                                        *ep,
                                    ));
                                }
                            }
                            _ => {
                                checker.error(
                                    "invalid `kind` value on `Input`",
                                    arg.value.span,
                                    Some(
                                        "use `InputKind::Text`, `InputKind::Email`, or `InputKind::Password`",
                                    ),
                                );
                            }
                        }
                    }
                }
                "value" => {
                    has_value_prop = true;
                    if !matches!(el, "Input" | "TextArea" | "Select" | "SelectOption") {
                        checker.error(
                            "`value` is only valid on `Input`, `TextArea`, `Select`, and `SelectOption`",
                            key.span,
                            None,
                        );
                    }
                    let ty = checker.check_expr(&arg.value, Some(&Ty::String));
                    if !ty.is_error() && ty != Ty::String {
                        checker.error(
                            format!(
                                "`value` expects `String`, found `{}`",
                                ty.display(checker.tir)
                            ),
                            arg.value.span,
                            None,
                        );
                    }
                }
                "placeholder" => {
                    if !matches!(el, "Input" | "TextArea") {
                        checker.error(
                            "`placeholder` is only valid on `Input` and `TextArea`",
                            key.span,
                            None,
                        );
                    }
                    let ty = checker.check_expr(&arg.value, Some(&Ty::String));
                    if !ty.is_error() && ty != Ty::String {
                        checker.error(
                            format!(
                                "`placeholder` expects `String`, found `{}`",
                                ty.display(checker.tir)
                            ),
                            arg.value.span,
                            None,
                        );
                    }
                }
                "aria_label" => {
                    if !matches!(el, "Input" | "TextArea" | "Select" | "Dialog") {
                        checker.error(
                            format!(
                                "`aria_label:` is only valid on `Input`, `TextArea`, `Select`, and `Dialog`, not `{el}`"
                            ),
                            key.span,
                            None,
                        );
                    }
                    has_aria_label_prop = true;
                    let ty = checker.check_expr(&arg.value, Some(&Ty::String));
                    if !ty.is_error() && ty != Ty::String {
                        checker.error(
                            format!(
                                "`aria_label` expects `String`, found `{}`",
                                ty.display(checker.tir)
                            ),
                            arg.value.span,
                            None,
                        );
                    }
                }
                "label" => {
                    has_aria_label_prop = true;
                    checker.error(
                        "`label:` prop is not supported",
                        key.span,
                        Some(
                            "use `aria_label:` for screen-reader labels or wrap in `Label { ... }`",
                        ),
                    );
                    let _ = checker.check_expr(&arg.value, Some(&Ty::String));
                }
                "disabled" => {
                    if !matches!(
                        el,
                        "Button" | "Input" | "TextArea" | "Select" | "SelectOption"
                    ) {
                        checker.error(
                            format!(
                                "`disabled:` is only valid on `Button`, `Input`, `TextArea`, `Select`, and `SelectOption`, not `{el}`"
                            ),
                            key.span,
                            None,
                        );
                    }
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
                "open" if el == "Dialog" => {
                    checker.error(
                        "`Dialog` does not accept `open:`",
                        key.span,
                        Some("wrap `Dialog` in `if cond { ... }` instead of `open:`"),
                    );
                    let _ = checker.check_expr(&arg.value, None);
                }
                "src" => {
                    has_src_prop = true;
                    if el != "Img" {
                        checker.error("`src` is only valid on `Img`", key.span, None);
                    }
                    let ty = checker.check_expr(&arg.value, Some(&Ty::String));
                    if !ty.is_error() && ty != Ty::String {
                        checker.error(
                            format!(
                                "`src` expects `String`, found `{}`",
                                ty.display(checker.tir)
                            ),
                            arg.value.span,
                            None,
                        );
                    } else if el == "Img"
                        && let Some(lit) = uninterpolated_str_lit(&arg.value)
                        && !crate::safe_url::safe_url(&lit, crate::safe_url::UrlKind::Image)
                    {
                        checker.error(
                            "`Img` `src:` must be an `https:`, `http:`, or root-relative `/` URL",
                            arg.value.span,
                            None,
                        );
                    }
                }
                "alt" => {
                    has_alt_prop = true;
                    if el != "Img" {
                        checker.error("`alt` is only valid on `Img`", key.span, None);
                    }
                    let ty = checker.check_expr(&arg.value, Some(&Ty::String));
                    if !ty.is_error() && ty != Ty::String {
                        checker.error(
                            format!(
                                "`alt` expects `String`, found `{}`",
                                ty.display(checker.tir)
                            ),
                            arg.value.span,
                            None,
                        );
                    }
                }
                "loading" => {
                    if el != "Img" {
                        checker.error(
                            "`loading` is only valid on `Img`",
                            key.span,
                            Some("remove `loading:` or use `Img`"),
                        );
                    } else {
                        match &arg.value.kind {
                            ExprKind::EnumVariant {
                                enum_name,
                                variant,
                                args: vargs,
                                empty_parens,
                            } if enum_name.name == "ImgLoading"
                                && matches!(variant.name.as_str(), "Lazy" | "Eager") =>
                            {
                                if let Some(ep) = empty_parens {
                                    checker.errors.push(empty_parens_variant_diag(
                                        &format!("ImgLoading::{}", variant.name),
                                        *ep,
                                    ));
                                } else if !vargs.is_empty() {
                                    checker.error(
                                        format!(
                                            "`ImgLoading::{}` takes no arguments",
                                            variant.name
                                        ),
                                        arg.value.span,
                                        None,
                                    );
                                }
                            }
                            _ => {
                                checker.error(
                                    "invalid `loading` value on `Img`",
                                    arg.value.span,
                                    Some("use `ImgLoading::Lazy` or `ImgLoading::Eager`"),
                                );
                            }
                        }
                    }
                }
                "to" => {
                    has_to_prop = true;
                    if el != "Link" {
                        checker.error("`to` is only valid on `Link`", key.span, None);
                    }
                    let ty = checker.check_expr(&arg.value, Some(&Ty::RouteTarget));
                    if !ty.is_error() && ty != Ty::RouteTarget {
                        let label = if ty == Ty::String {
                            "use `href:` for an external URL"
                        } else {
                            "pass a typed `Routes::<ViewName>(...)` value"
                        };
                        checker.error(
                            format!(
                                "`Link` `to:` expects `Routes::<View>(...)`, found `{}`",
                                ty.display(checker.tir)
                            ),
                            arg.value.span,
                            Some(label),
                        );
                    }
                }
                "href" => {
                    has_href_prop = true;
                    if el != "Link" {
                        checker.error("`href` is only valid on `Link`", key.span, None);
                    }
                    let ty = checker.check_expr(&arg.value, Some(&Ty::String));
                    if !ty.is_error() && ty != Ty::String {
                        checker.error(
                            format!(
                                "`href` expects `String`, found `{}`",
                                ty.display(checker.tir)
                            ),
                            arg.value.span,
                            None,
                        );
                    } else if el == "Link"
                        && let Some(lit) = uninterpolated_str_lit(&arg.value)
                    {
                        if !crate::safe_url::safe_url(&lit, crate::safe_url::UrlKind::Link) {
                            let label = if lit.starts_with('/') {
                                Some("link to a route with `to: Routes::<View>(...)`")
                            } else {
                                None
                            };
                            checker.error(
                                "`Link` `href:` must be an `https:`, `http:`, or `mailto:` URL",
                                arg.value.span,
                                label,
                            );
                        }
                        href_literal = Some(lit);
                    }
                }
                "new_tab" => {
                    if el != "Link" {
                        checker.error("`new_tab` is only valid on `Link`", key.span, None);
                    }
                    match arg.value.kind {
                        ExprKind::Bool(true) => {
                            new_tab_true = Some(key.span);
                        }
                        ExprKind::Bool(false) => {}
                        _ => {
                            checker.error(
                                "`new_tab:` requires a static `Bool` literal (`true` or `false`)",
                                arg.value.span,
                                None,
                            );
                        }
                    }
                }
                "on_click" | "on_focus" | "on_submit" | "on_input" | "on_change" | "on_close" => {
                    if key.name == "on_click" {
                        on_click_span = Some(key.span);
                        if !matches!(el, "Button" | "Link") {
                            checker.error(
                                "`on_click` is only valid on `Button` and `Link`",
                                key.span,
                                Some(
                                    "put the main action in a `Button` or `Link`, or use `on_key`",
                                ),
                            );
                        }
                    }
                    if key.name == "on_focus"
                        && !matches!(el, "Button" | "Link" | "Input" | "TextArea" | "Select")
                    {
                        checker.error(
                            "`on_focus` is only valid on focusable elements",
                            key.span,
                            None,
                        );
                    }
                    if key.name == "on_submit" && el != "Form" {
                        checker.error("`on_submit` is only valid on `Form`", key.span, None);
                    }
                    if key.name == "on_input" && !matches!(el, "Input" | "TextArea") {
                        let label = if el == "Select" {
                            has_on_change_prop = true;
                            Some("use `on_change:` on `Select`")
                        } else {
                            None
                        };
                        checker.error(
                            "`on_input` is only valid on `Input` and `TextArea`",
                            key.span,
                            label,
                        );
                    }
                    if key.name == "on_change" {
                        has_on_change_prop = true;
                        if el != "Select" {
                            let label = match el {
                                "Input" => Some("use `on_input:` on `Input`"),
                                "TextArea" => Some("use `on_input:` on `TextArea`"),
                                _ => None,
                            };
                            checker.error("`on_change` is only valid on `Select`", key.span, label);
                        }
                    }
                    if key.name == "on_close" {
                        has_on_close_prop = true;
                        if el != "Dialog" {
                            checker.error("`on_close` is only valid on `Dialog`", key.span, None);
                        }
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
            // Positional `Layout::*` is removed in 0.9; emit a targeted teaching hint.
            if let ExprKind::EnumVariant {
                enum_name, variant, ..
            } = &arg.value.kind
                && enum_name.name == "Layout"
            {
                if matches!(el, "Column" | "Row" | "Wrap" | "Grid") {
                    checker.error(
                        format!("`{el}` already sets `Layout::{el}`; remove `layout:`"),
                        arg.value.span,
                        None,
                    );
                } else {
                    if variant.name == "Grid" {
                        has_grid = true;
                    }
                    checker.error(
                        "positional `Layout::*` is not supported",
                        arg.value.span,
                        Some(&format!(
                            "pass `layout:` by name: `layout: Layout::{}`",
                            variant.name
                        )),
                    );
                }
                continue;
            }

            // Teaching hints for removed bareword flags when not referring to a local variable.
            if let ExprKind::Var(flag) = &arg.value.kind {
                let is_local = checker.has_local(flag);
                if matches!(flag.as_str(), "row" | "column" | "wrap" | "grid")
                    && (!accepts_direct_text(el) || !is_local)
                {
                    let variant = match flag.as_str() {
                        "row" => "Layout::Row",
                        "column" => "Layout::Column",
                        "wrap" => "Layout::Wrap",
                        _ => "Layout::Grid",
                    };
                    checker.error(
                        format!("bare layout mode `{flag}` is not supported"),
                        arg.value.span,
                        Some(&format!("use `layout: {variant}` instead")),
                    );
                    continue;
                }
                if flag == "submit" && (!accepts_direct_text(el) || !is_local) {
                    checker.error(
                        "bare positional `submit` is not supported",
                        arg.value.span,
                        Some("use `submit: true` on `Button` inside a `Form`"),
                    );
                    continue;
                }
            }

            if accepts_direct_text(el) {
                if seen_named_prop {
                    checker.error(
                        format!("positional text argument on `{el}` must precede named properties"),
                        arg.value.span,
                        None,
                    );
                }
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
                        Some("use string interpolation `\"#{val}\"` or `.to_s()`"),
                    );
                }
            } else {
                checker.error(
                    format!("unexpected positional argument on `{el}`"),
                    arg.value.span,
                    Some("pass properties by name"),
                );
            }
        }
    }

    // Inline-vs-style collision check for unconditional sizing/`pad` properties.
    if let Some(style_idx) = attached_style {
        let style_name = checker.tir.styles.styles[style_idx].name.clone();
        let uncond = checker.tir.styles.styles[style_idx]
            .unconditional_css_props
            .clone();
        for (prop_name, prop_span, prop_val) in inline_sizing_props {
            let inline_css = style::style_prop_css_names(&prop_name, prop_val);
            if let Some(conflict) = inline_css.iter().find_map(|&ic| {
                uncond
                    .iter()
                    .find(|sc| style::css_props_overlap(ic, sc.as_str()))
            }) {
                checker.error(
                    format!(
                        "inline `{prop_name}:` on `{el}` conflicts with `{conflict}` set unconditionally in style `{style_name}`"
                    ),
                    prop_span,
                    Some(&format!(
                        "remove inline `{prop_name}:` or remove `{conflict}` from style `{style_name}`"
                    )),
                );
            }
        }
    }

    if let Some(cols_span) = has_columns_prop
        && !has_grid
    {
        checker.error(
            "`columns` is only valid with `Layout::Grid`",
            cols_span,
            Some("add `layout: Layout::Grid` or use `Grid(columns: ...)`"),
        );
    }
    if has_positional_text && body.is_some() && kind != ElemKind::SelectOption {
        checker.error(
            format!("`{el}` cannot have both a direct text argument and a `{{ ... }}` body"),
            span,
            Some("keep either the direct text argument or the `{ ... }` body"),
        );
    }
    let missing_label = matches!(el, "Input" | "TextArea" | "Select")
        && !has_aria_label_prop
        && !ancestors.in_label;
    let missing_select_value = el == "Select" && !has_value_prop;
    let missing_select_on_change = el == "Select" && !has_on_change_prop;
    let missing_select_option_text = el == "SelectOption" && !has_positional_text;
    let missing_select_option_value = el == "SelectOption" && !has_value_prop;
    let missing_dialog_aria_label = el == "Dialog" && !has_aria_label_prop;
    let missing_dialog_on_close = el == "Dialog" && !has_on_close_prop;
    let missing_img_src = el == "Img" && !has_src_prop;
    let missing_img_alt = el == "Img" && !has_alt_prop;
    let missing_link_target = el == "Link" && !has_to_prop && !has_href_prop;
    if missing_label {
        checker.error(
            format!("`{el}` requires an `aria_label:` prop or an enclosing `Label` element"),
            name.span,
            Some("add `aria_label: \"...\"` for screen-reader accessibility or wrap in `Label { ... }`"),
        );
    }
    if missing_select_value {
        checker.error("`Select` requires `value:`", name.span, None);
    }
    if missing_select_on_change {
        checker.error("`Select` requires `on_change:`", name.span, None);
    }
    if missing_select_option_text {
        checker.error(
            "`SelectOption` requires a text argument",
            name.span,
            Some("write `SelectOption(\"Label\", value: \"...\")`"),
        );
    }
    if missing_select_option_value {
        checker.error("`SelectOption` requires `value:`", name.span, None);
    }
    if missing_dialog_aria_label {
        checker.error("`Dialog` requires `aria_label:`", name.span, None);
    }
    if missing_dialog_on_close {
        checker.error("`Dialog` requires `on_close:`", name.span, None);
    }
    if missing_img_src {
        checker.error("`Img` requires `src:`", name.span, None);
    }
    if missing_img_alt {
        checker.error(
            "`Img` requires `alt:`",
            name.span,
            Some("describe the image, or write `alt: \"\"` for a decorative image"),
        );
    }
    if el == "Link" && has_to_prop && has_href_prop {
        checker.error("`Link` cannot have both `to:` and `href:`", name.span, None);
    }
    if missing_link_target {
        checker.error(
            "`Link` requires `to:` or `href:`",
            name.span,
            Some("`to: Routes::<View>(...)` for a route, `href:` for an external URL"),
        );
    }
    if el == "Link"
        && let Some(nt_span) = new_tab_true
        && let Some(lit) = href_literal.as_deref()
        && lit
            .as_bytes()
            .get(..7)
            .is_some_and(|p| p.eq_ignore_ascii_case(b"mailto:"))
    {
        checker.error("`new_tab` does not apply to `mailto:` links", nt_span, None);
    }
    if el == "Link"
        && has_href_prop
        && !has_to_prop
        && new_tab_true.is_none()
        && let Some(oc_span) = on_click_span
    {
        checker.error(
            "`on_click` on an external `Link` requires `new_tab: true`",
            oc_span,
            Some("the page unloads before the handler finishes"),
        );
    }
    if let Some(ep) = empty_parens
        && !missing_label
        && !missing_select_value
        && !missing_select_on_change
        && !missing_select_option_text
        && !missing_select_option_value
        && !missing_dialog_aria_label
        && !missing_dialog_on_close
        && !missing_img_src
        && !missing_img_alt
        && !missing_link_target
    {
        checker.errors.push(empty_parens_call_diag(el, ep));
    }

    // 4. Recurse into element body with updated ancestor flags.
    if let Some(blk) = body {
        let next = child_ancestors(ancestors, el);
        checker.push_scope();
        check_view_block(checker, blk, &next);
        checker.pop_scope();
    }
}

fn uninterpolated_str_lit(expr: &Expr) -> Option<String> {
    let ExprKind::Str(parts) = &expr.kind else {
        return None;
    };
    let mut out = String::new();
    for part in parts {
        match part {
            ast::StrPart::Lit(s) => out.push_str(s),
            ast::StrPart::Expr(_, _) => return None,
        }
    }
    Some(out)
}

fn key_unit_variant_ev_key(variant: &str) -> Option<&'static str> {
    Some(match variant {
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
    })
}

fn is_key_unit_variant_ev_key(s: &str) -> bool {
    matches!(
        s,
        "Enter"
            | "Escape"
            | "Tab"
            | "Backspace"
            | "Delete"
            | "ArrowUp"
            | "ArrowDown"
            | "ArrowLeft"
            | "ArrowRight"
            | "Home"
            | "End"
            | "PageUp"
            | "PageDown"
    )
}

fn is_escape_key_expr(key: &Expr) -> bool {
    matches!(
        &key.kind,
        ExprKind::EnumVariant {
            enum_name,
            variant,
            args,
            empty_parens: None,
        } if enum_name.name == "Key" && variant.name == "Escape" && args.is_empty()
    )
}

fn invalid_on_key_parent(ancestors: &ViewAncestors) -> Option<&'static str> {
    if let Some(p) = ancestors.parent_elem
        && matches!(
            p,
            "Table"
                | "Thead"
                | "Tbody"
                | "Tr"
                | "Ul"
                | "Ol"
                | "Select"
                | "SelectOption"
                | "Input"
                | "TextArea"
                | "Spacer"
                | "Img"
        )
    {
        return Some(p);
    }
    if let Some(p) = ancestors.phrasing_parent {
        return Some(p);
    }
    if ancestors.in_label {
        return Some("Label");
    }
    None
}

fn validate_on_key_key(checker: &mut ExprChecker<'_, '_>, key: &Expr) -> Option<(String, bool)> {
    let ExprKind::EnumVariant {
        enum_name,
        variant,
        args,
        empty_parens,
    } = &key.kind
    else {
        checker.error("`on_key` requires a `Key::*` value", key.span, None);
        return None;
    };
    if enum_name.name != "Key" {
        checker.error("`on_key` requires a `Key::*` value", key.span, None);
        return None;
    }
    if variant.name == "Char" {
        if args.len() != 1 || args[0].name.is_some() {
            checker.error(
                "`Key::Char` needs one printable character",
                key.span,
                Some("write one character, e.g. `Key::Char(\"j\")`"),
            );
            return None;
        }
        let arg_span = args[0].value.span;
        let Some(s) = uninterpolated_str_lit(&args[0].value) else {
            checker.error(
                "`Key::Char` needs one printable character",
                arg_span,
                Some("write one character, e.g. `Key::Char(\"j\")`"),
            );
            return None;
        };
        if s == " " {
            checker.error(
                "`Key::Char` needs one printable character",
                arg_span,
                Some("use `Key::Space`"),
            );
            return None;
        }
        if s == "\t" {
            checker.error(
                "`Key::Char` cannot be a control character",
                arg_span,
                Some("use `Key::Tab`"),
            );
            return None;
        }
        if s == "\n" || s == "\r" {
            checker.error(
                "`Key::Char` cannot be a control character",
                arg_span,
                Some("use `Key::Enter`"),
            );
            return None;
        }
        let mut chars = s.chars();
        if let Some(c) = chars.next()
            && chars.next().is_none()
        {
            let code = c as u32;
            if code <= 0x1f || code == 0x7f {
                checker.error("`Key::Char` cannot be a control character", arg_span, None);
                return None;
            }
            return Some((s, true));
        }
        if is_key_unit_variant_ev_key(&s) {
            checker.error(
                "`Key::Char` needs one printable character",
                arg_span,
                Some(&format!("use `Key::{s}`")),
            );
            return None;
        }
        checker.error(
            "`Key::Char` needs one printable character",
            arg_span,
            Some("write one character, e.g. `Key::Char(\"j\")`"),
        );
        return None;
    }
    if let Some(ev_key) = key_unit_variant_ev_key(&variant.name) {
        if let Some(ep) = empty_parens {
            checker.errors.push(empty_parens_variant_diag(
                &format!("Key::{}", variant.name),
                *ep,
            ));
            return None;
        }
        if !args.is_empty() {
            checker.error(
                format!("`Key::{}` takes no arguments", variant.name),
                key.span,
                None,
            );
            return None;
        }
        return Some((ev_key.to_string(), false));
    }
    checker.error("`on_key` requires a `Key::*` value", key.span, None);
    None
}

fn check_on_key(
    checker: &mut ExprChecker<'_, '_>,
    key: &Expr,
    mods: Option<&[Expr]>,
    with_span: Option<Span>,
    body: &Expr,
    span: Span,
    ancestors: &ViewAncestors,
) {
    if ancestors.in_route_fallback {
        checker.error(
            "`on_key` cannot appear in a route fallback block",
            span,
            None,
        );
    }
    if ancestors.in_loop {
        checker.error("`on_key` cannot appear inside a loop", span, None);
    }
    if let Some(parent) = invalid_on_key_parent(ancestors) {
        checker.error(
            format!("`on_key` cannot appear inside `{parent}`"),
            span,
            Some("place `on_key` in a view body or block container"),
        );
    }

    let parsed_key = validate_on_key_key(checker, key);

    let (mut ctrl, mut alt, mut shift, mut meta) = (false, false, false, false);
    let (mut alt_span, mut shift_span) = (None, None);
    if let Some(list) = mods {
        if list.is_empty() {
            checker.error(
                "`with` modifier list cannot be empty",
                with_span.unwrap_or(span),
                Some("omit `with [...]` for an unmodified key"),
            );
        }
        for m in list {
            match &m.kind {
                ExprKind::EnumVariant {
                    enum_name,
                    variant,
                    args,
                    empty_parens,
                } if enum_name.name == "KeyMod"
                    && matches!(variant.name.as_str(), "Ctrl" | "Alt" | "Shift" | "Meta") =>
                {
                    if let Some(ep) = empty_parens {
                        checker.errors.push(empty_parens_variant_diag(
                            &format!("KeyMod::{}", variant.name),
                            *ep,
                        ));
                    } else if !args.is_empty() {
                        checker.error(
                            format!("`KeyMod::{}` takes no arguments", variant.name),
                            m.span,
                            None,
                        );
                    } else {
                        match variant.name.as_str() {
                            "Ctrl" => {
                                if ctrl {
                                    checker.error(
                                        "duplicate modifier `KeyMod::Ctrl`",
                                        m.span,
                                        None,
                                    );
                                } else {
                                    ctrl = true;
                                }
                            }
                            "Alt" => {
                                if alt {
                                    checker.error("duplicate modifier `KeyMod::Alt`", m.span, None);
                                } else {
                                    alt = true;
                                    alt_span = Some(m.span);
                                }
                            }
                            "Shift" => {
                                if shift {
                                    checker.error(
                                        "duplicate modifier `KeyMod::Shift`",
                                        m.span,
                                        None,
                                    );
                                } else {
                                    shift = true;
                                    shift_span = Some(m.span);
                                }
                            }
                            "Meta" => {
                                if meta {
                                    checker.error(
                                        "duplicate modifier `KeyMod::Meta`",
                                        m.span,
                                        None,
                                    );
                                } else {
                                    meta = true;
                                }
                            }
                            _ => unreachable!(),
                        }
                    }
                }
                _ => {
                    checker.error(
                        "`with` expects `KeyMod::Ctrl`, `KeyMod::Alt`, `KeyMod::Shift`, or `KeyMod::Meta`",
                        m.span,
                        None,
                    );
                }
            }
        }
    }

    if let Some((ev_key, is_char)) = parsed_key {
        if is_char && alt {
            checker.error(
                "`KeyMod::Alt` cannot be combined with `Key::Char`",
                alt_span.unwrap_or(key.span),
                Some("`Alt` changes the typed character on some keyboards"),
            );
        }
        if is_char && shift {
            checker.error(
                "`KeyMod::Shift` cannot be combined with `Key::Char`",
                shift_span.unwrap_or(key.span),
                Some("write the shifted character, e.g. `Key::Char(\"J\")`"),
            );
        }
        if !is_char && ev_key == "Tab" && !(ctrl || alt || meta) {
            checker.error(
                "`Key::Tab` requires `KeyMod::Ctrl`, `KeyMod::Alt`, or `KeyMod::Meta`",
                key.span,
                Some("`Tab` moves keyboard focus; add a modifier"),
            );
        }
        if !is_char && ev_key == "Escape" && ancestors.in_dialog {
            checker.error(
                "`on_key` for `Key::Escape` is not allowed inside `Dialog`",
                key.span,
                Some("the dialog's `on_close` handles Escape"),
            );
        }
    }

    checker.check_handler_expr("on_key", body);
}

fn validate_align_value(checker: &mut ExprChecker<'_, '_>, prop: &str, value: &Expr) {
    match &value.kind {
        ExprKind::EnumVariant {
            enum_name,
            variant,
            args,
            empty_parens,
        } if enum_name.name == "Align"
            && matches!(
                variant.name.as_str(),
                "Start" | "Center" | "End" | "Stretch"
            ) =>
        {
            if let Some(ep) = empty_parens {
                checker.errors.push(empty_parens_variant_diag(
                    &format!("Align::{}", variant.name),
                    *ep,
                ));
            } else if !args.is_empty() {
                checker.error(
                    format!("`Align::{}` takes no arguments", variant.name),
                    value.span,
                    None,
                );
            }
        }
        ExprKind::Var(v) => {
            let hint = match v.as_str() {
                "start" => "use `Align::Start` instead",
                "center" => "use `Align::Center` instead",
                "end" => "use `Align::End` instead",
                "stretch" => "use `Align::Stretch` instead",
                _ => "use `Align::Start`, `Align::Center`, `Align::End`, or `Align::Stretch`",
            };
            checker.error(format!("invalid `{prop}` value"), value.span, Some(hint));
        }
        _ => {
            checker.error(
                format!("invalid `{prop}` value"),
                value.span,
                Some("use `Align::Start`, `Align::Center`, `Align::End`, or `Align::Stretch`"),
            );
        }
    }
}

fn validate_justify_value(checker: &mut ExprChecker<'_, '_>, value: &Expr) {
    match &value.kind {
        ExprKind::EnumVariant {
            enum_name,
            variant,
            args,
            empty_parens,
        } if enum_name.name == "Justify"
            && matches!(
                variant.name.as_str(),
                "Start" | "Center" | "End" | "Between"
            ) =>
        {
            if let Some(ep) = empty_parens {
                checker.errors.push(empty_parens_variant_diag(
                    &format!("Justify::{}", variant.name),
                    *ep,
                ));
            } else if !args.is_empty() {
                checker.error(
                    format!("`Justify::{}` takes no arguments", variant.name),
                    value.span,
                    None,
                );
            }
        }
        ExprKind::Var(v) => {
            let hint = match v.as_str() {
                "start" => "use `Justify::Start` instead",
                "center" => "use `Justify::Center` instead",
                "end" => "use `Justify::End` instead",
                "between" => "use `Justify::Between` instead",
                _ => {
                    "use `Justify::Start`, `Justify::Center`, `Justify::End`, or `Justify::Between`"
                }
            };
            checker.error("invalid `justify` value", value.span, Some(hint));
        }
        _ => {
            checker.error(
                "invalid `justify` value",
                value.span,
                Some("use `Justify::Start`, `Justify::Center`, `Justify::End`, or `Justify::Between`"),
            );
        }
    }
}

fn check_style_arg(checker: &mut ExprChecker<'_, '_>, expr: &Expr) -> Option<usize> {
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
                return None;
            };
            let params = &checker.tir.styles.styles[idx].params;
            if !params.is_empty() {
                let first = &params[0].0;
                checker.error(
                    format!("style `{name}` expects {} argument(s)", params.len()),
                    expr.span,
                    Some(&format!("call `{name}({first}: ...)` with named arguments")),
                );
            }
            Some(idx)
        }
        ExprKind::Call {
            callee,
            args,
            empty_parens,
        } => {
            if let ExprKind::TypeRef(name) = &callee.kind {
                let Some(&idx) = checker.tir.styles.style_by_name.get(name) else {
                    let candidates = checker.tir.styles.style_by_name.keys().map(String::as_str);
                    let hint =
                        did_you_mean(name, candidates, 2).map(|s| format!("did you mean `{s}`?"));
                    checker.error(
                        format!("unknown style `{name}`"),
                        callee.span,
                        hint.as_deref(),
                    );
                    return None;
                };
                let params = checker.tir.styles.styles[idx].params.clone();
                if params.is_empty()
                    && let Some(ep) = empty_parens
                {
                    checker.error(
                        format!("empty `()` is not allowed on zero-parameter style `{name}`"),
                        *ep,
                        Some(&format!("remove `()` from zero-parameter style `{name}`")),
                    );
                    return Some(idx);
                }
                check_named_call_args(checker, name, &params, args, expr.span);
                Some(idx)
            } else {
                checker.error(
                    "invalid `style:` argument",
                    expr.span,
                    Some("pass a declared `StyleName` or `StyleName(...)`"),
                );
                None
            }
        }
        _ => {
            checker.error(
                "invalid `style:` argument",
                expr.span,
                Some("pass a declared `StyleName` or `StyleName(...)`"),
            );
            None
        }
    }
}

fn child_ancestors(ancestors: &ViewAncestors, el: &str) -> ViewAncestors {
    let mut next = ancestors.clone();
    next.parent_elem = canonical_elem_name(el);
    if el == "P" {
        next.in_p = true;
    }
    if let Some(canon) = canonical_phrasing_parent(el) {
        next.phrasing_parent = Some(canon);
    }
    if el == "Form" {
        next.in_form = true;
    }
    if el == "Label" {
        next.in_label = true;
    }
    if matches!(el, "Button" | "Link") {
        next.in_interactive = true;
    }
    if el == "Dialog" {
        next.in_dialog = true;
    }
    next
}

fn canonical_elem_name(name: &str) -> Option<&'static str> {
    Some(match name {
        "Main" => "Main",
        "Header" => "Header",
        "Nav" => "Nav",
        "Section" => "Section",
        "Article" => "Article",
        "Aside" => "Aside",
        "Footer" => "Footer",
        "Form" => "Form",
        "Label" => "Label",
        "Button" => "Button",
        "Link" => "Link",
        "Column" => "Column",
        "Row" => "Row",
        "Wrap" => "Wrap",
        "Grid" => "Grid",
        "Box" => "Box",
        "H1" => "H1",
        "H2" => "H2",
        "H3" => "H3",
        "H4" => "H4",
        "H5" => "H5",
        "H6" => "H6",
        "P" => "P",
        "Span" => "Span",
        "Input" => "Input",
        "TextArea" => "TextArea",
        "Spacer" => "Spacer",
        "Img" => "Img",
        "Table" => "Table",
        "Thead" => "Thead",
        "Tbody" => "Tbody",
        "Tr" => "Tr",
        "Th" => "Th",
        "Td" => "Td",
        "Ul" => "Ul",
        "Ol" => "Ol",
        "Li" => "Li",
        "Pre" => "Pre",
        "Kbd" => "Kbd",
        "Strong" => "Strong",
        "Code" => "Code",
        "Select" => "Select",
        "SelectOption" => "SelectOption",
        "Dialog" => "Dialog",
        _ => return None,
    })
}

fn canonical_phrasing_parent(name: &str) -> Option<&'static str> {
    Some(match name {
        "P" => "P",
        "Span" => "Span",
        "H1" => "H1",
        "H2" => "H2",
        "H3" => "H3",
        "H4" => "H4",
        "H5" => "H5",
        "H6" => "H6",
        "Pre" => "Pre",
        "Kbd" => "Kbd",
        "Strong" => "Strong",
        "Code" => "Code",
        "Button" => "Button",
        "Link" => "Link",
        _ => return None,
    })
}

fn elem_kind(name: &str) -> Option<ElemKind> {
    match name {
        "Main" | "Header" | "Nav" | "Section" | "Article" | "Aside" | "Footer" | "Form"
        | "Label" | "Button" | "Link" | "Column" | "Row" | "Wrap" | "Grid" | "Box" | "Ul"
        | "Ol" | "Li" | "Dialog" => Some(ElemKind::Container),
        "Select" => Some(ElemKind::Control),
        "SelectOption" => Some(ElemKind::SelectOption),
        "H1" | "H2" | "H3" | "H4" | "H5" | "H6" | "P" | "Span" | "Pre" | "Kbd" | "Strong"
        | "Code" => Some(ElemKind::Text),
        "Table" | "Th" | "Td" => Some(ElemKind::Table),
        "Thead" | "Tbody" | "Tr" => Some(ElemKind::TableWrapper),
        "Input" | "TextArea" | "Spacer" | "Img" => Some(ElemKind::Void),
        _ => None,
    }
}

fn accepts_direct_text(name: &str) -> bool {
    matches!(
        name,
        "H1" | "H2"
            | "H3"
            | "H4"
            | "H5"
            | "H6"
            | "P"
            | "Span"
            | "Button"
            | "Link"
            | "Th"
            | "Td"
            | "Li"
            | "Pre"
            | "Kbd"
            | "Strong"
            | "Code"
            | "SelectOption"
    )
}

fn is_interactive(name: &str) -> bool {
    matches!(name, "Button" | "Link" | "Input" | "TextArea" | "Select")
}

fn is_block_or_layout(name: &str) -> bool {
    matches!(
        name,
        "Main"
            | "Header"
            | "Nav"
            | "Section"
            | "Article"
            | "Aside"
            | "Footer"
            | "H1"
            | "H2"
            | "H3"
            | "H4"
            | "H5"
            | "H6"
            | "P"
            | "Form"
            | "Column"
            | "Row"
            | "Wrap"
            | "Grid"
            | "Box"
            | "Spacer"
            | "Table"
            | "Ul"
            | "Ol"
            | "Pre"
            | "Dialog"
    )
}

#[derive(Clone, Copy, Default, PartialEq, Eq)]
struct ViewSummary {
    has_p: bool,
    has_block: bool,
    has_form: bool,
    has_label: bool,
    has_interactive: bool,
    has_dialog: bool,
    dialog_span: Option<Span>,
    has_on_key: bool,
    has_on_key_escape: bool,
    has_n_plus_one: bool,
}

impl ViewSummary {
    fn merge(&mut self, other: ViewSummary) -> bool {
        let before = *self;
        self.has_p |= other.has_p;
        self.has_block |= other.has_block;
        self.has_form |= other.has_form;
        self.has_label |= other.has_label;
        self.has_interactive |= other.has_interactive;
        if other.has_dialog && !self.has_dialog {
            self.has_dialog = true;
            self.dialog_span = other.dialog_span;
        }
        self.has_n_plus_one |= other.has_n_plus_one;
        *self != before
    }

    fn merge_on_key(&mut self, other: ViewSummary) -> bool {
        let before = *self;
        self.has_on_key |= other.has_on_key;
        self.has_on_key_escape |= other.has_on_key_escape;
        *self != before
    }
}

struct ChildCallSite {
    target_idx: usize,
    span: Span,
    in_p: bool,
    phrasing_parent: Option<&'static str>,
    in_form: bool,
    in_label: bool,
    in_interactive: bool,
    in_dialog: bool,
    in_each: bool,
    in_route_fallback: bool,
}

fn scan_view_block(
    tir: &TirProgram,
    block: &ast::Block,
    anc: &ViewAncestors,
    summary: &mut ViewSummary,
    calls: &mut Vec<ChildCallSite>,
    non_dialog_callees: &mut Vec<usize>,
) {
    for stmt in &block.stmts {
        match &stmt.kind {
            StmtKind::Element { name, body, .. } => {
                let el = name.name.as_str();
                if el == "P" {
                    summary.has_p = true;
                }
                if is_block_or_layout(el) {
                    summary.has_block = true;
                }
                if el == "Form" {
                    summary.has_form = true;
                }
                if el == "Label" {
                    summary.has_label = true;
                }
                if is_interactive(el) {
                    summary.has_interactive = true;
                }
                if el == "Dialog" {
                    summary.has_dialog = true;
                    if summary.dialog_span.is_none() {
                        summary.dialog_span = Some(name.span);
                    }
                }
                if let Some(b) = body {
                    let next = child_ancestors(anc, el);
                    scan_view_block(tir, b, &next, summary, calls, non_dialog_callees);
                }
            }
            StmtKind::OnKey { key, .. } => {
                if !anc.in_dialog {
                    summary.has_on_key = true;
                    if is_escape_key_expr(key) {
                        summary.has_on_key_escape = true;
                    }
                }
            }
            StmtKind::Each { body, .. } => {
                let mut next = anc.clone();
                next.in_loop = true;
                next.each_depth += 1;
                scan_view_block(tir, body, &next, summary, calls, non_dialog_callees);
            }
            StmtKind::Expr(expr) => match &expr.kind {
                ExprKind::If {
                    then_block,
                    else_block,
                    ..
                } => {
                    scan_view_block(tir, then_block, anc, summary, calls, non_dialog_callees);
                    if let Some(eb) = else_block {
                        scan_view_block(tir, eb, anc, summary, calls, non_dialog_callees);
                    }
                }
                ExprKind::IfLet { body, .. } => {
                    scan_view_block(tir, body, anc, summary, calls, non_dialog_callees);
                }
                ExprKind::Case {
                    arms, else_block, ..
                } => {
                    for arm in arms {
                        scan_view_block(tir, &arm.body, anc, summary, calls, non_dialog_callees);
                    }
                    if let Some(eb) = else_block {
                        scan_view_block(tir, eb, anc, summary, calls, non_dialog_callees);
                    }
                }
                ExprKind::TypeRef(vname) => {
                    if let Some(&target_idx) = tir.view_by_name.get(vname) {
                        if !anc.in_dialog {
                            non_dialog_callees.push(target_idx);
                        }
                        calls.push(ChildCallSite {
                            target_idx,
                            span: expr.span,
                            in_p: anc.in_p,
                            phrasing_parent: anc.phrasing_parent,
                            in_form: anc.in_form,
                            in_label: anc.in_label,
                            in_interactive: anc.in_interactive,
                            in_dialog: anc.in_dialog,
                            in_each: anc.in_loop || anc.each_depth > 0,
                            in_route_fallback: anc.in_route_fallback,
                        });
                    }
                }
                ExprKind::Call { callee, .. } => {
                    if let ExprKind::TypeRef(vname) = &callee.kind
                        && let Some(&target_idx) = tir.view_by_name.get(vname)
                    {
                        if !anc.in_dialog {
                            non_dialog_callees.push(target_idx);
                        }
                        calls.push(ChildCallSite {
                            target_idx,
                            span: expr.span,
                            in_p: anc.in_p,
                            phrasing_parent: anc.phrasing_parent,
                            in_form: anc.in_form,
                            in_label: anc.in_label,
                            in_interactive: anc.in_interactive,
                            in_dialog: anc.in_dialog,
                            in_each: anc.in_loop || anc.each_depth > 0,
                            in_route_fallback: anc.in_route_fallback,
                        });
                    }
                }
                _ => {}
            },
            _ => {}
        }
    }
}

fn collect_uncond_view_keys(
    tir: &TirProgram,
    block: &ast::Block,
    keys: &mut Vec<ast::KeySpec>,
    calls: &mut Vec<usize>,
) {
    for stmt in &block.stmts {
        match &stmt.kind {
            StmtKind::OnKey { key, mods, .. } => {
                if let Some(spec) = ast::parse_key_spec(key, mods.as_deref())
                    && !keys.contains(&spec)
                {
                    keys.push(spec);
                }
            }
            StmtKind::Element {
                name,
                body: Some(b),
                ..
            } if name.name != "Dialog" => {
                collect_uncond_view_keys(tir, b, keys, calls);
            }
            StmtKind::Expr(expr) => match &expr.kind {
                ExprKind::TypeRef(vname) => {
                    if let Some(&target_idx) = tir.view_by_name.get(vname)
                        && !calls.contains(&target_idx)
                    {
                        calls.push(target_idx);
                    }
                }
                ExprKind::Call { callee, .. } => {
                    if let ExprKind::TypeRef(vname) = &callee.kind
                        && let Some(&target_idx) = tir.view_by_name.get(vname)
                        && !calls.contains(&target_idx)
                    {
                        calls.push(target_idx);
                    }
                }
                _ => {}
            },
            _ => {}
        }
    }
}

fn check_on_key_duplicates_block(
    tir: &TirProgram,
    block: &ast::Block,
    uncond_keys: &[Vec<ast::KeySpec>],
    seen: &mut HashSet<ast::KeySpec>,
    errors: &mut Vec<Diagnostic>,
) {
    for stmt in &block.stmts {
        match &stmt.kind {
            StmtKind::OnKey { key, mods, .. } => {
                if let Some(spec) = ast::parse_key_spec(key, mods.as_deref())
                    && !seen.insert(spec.clone())
                {
                    errors.push(Diagnostic::new(
                        format!(
                            "duplicate `on_key` for `{}` in this scope",
                            spec.diag_label()
                        ),
                        stmt.span,
                    ));
                }
            }
            StmtKind::Element {
                name,
                body: Some(b),
                ..
            } => {
                if name.name == "Dialog" {
                    let mut dialog_seen = HashSet::new();
                    check_on_key_duplicates_block(tir, b, uncond_keys, &mut dialog_seen, errors);
                } else {
                    check_on_key_duplicates_block(tir, b, uncond_keys, seen, errors);
                }
            }
            StmtKind::Each { body, .. } => {
                let mut loop_seen = HashSet::new();
                check_on_key_duplicates_block(tir, body, uncond_keys, &mut loop_seen, errors);
            }
            StmtKind::Expr(expr) => match &expr.kind {
                ExprKind::If {
                    then_block,
                    else_block,
                    ..
                } => {
                    let mut then_seen = HashSet::new();
                    check_on_key_duplicates_block(
                        tir,
                        then_block,
                        uncond_keys,
                        &mut then_seen,
                        errors,
                    );
                    if let Some(eb) = else_block {
                        let mut else_seen = HashSet::new();
                        check_on_key_duplicates_block(tir, eb, uncond_keys, &mut else_seen, errors);
                    }
                }
                ExprKind::IfLet { body, .. } => {
                    let mut body_seen = HashSet::new();
                    check_on_key_duplicates_block(tir, body, uncond_keys, &mut body_seen, errors);
                }
                ExprKind::Case {
                    arms, else_block, ..
                } => {
                    for arm in arms {
                        let mut arm_seen = HashSet::new();
                        check_on_key_duplicates_block(
                            tir,
                            &arm.body,
                            uncond_keys,
                            &mut arm_seen,
                            errors,
                        );
                    }
                    if let Some(eb) = else_block {
                        let mut else_seen = HashSet::new();
                        check_on_key_duplicates_block(tir, eb, uncond_keys, &mut else_seen, errors);
                    }
                }
                ExprKind::TypeRef(vname) => {
                    if let Some(&target_idx) = tir.view_by_name.get(vname) {
                        for spec in &uncond_keys[target_idx] {
                            if !seen.insert(spec.clone()) {
                                errors.push(Diagnostic::new(
                                    format!(
                                        "duplicate `on_key` for `{}` in this scope",
                                        spec.diag_label()
                                    ),
                                    expr.span,
                                ));
                            }
                        }
                    }
                }
                ExprKind::Call { callee, .. } => {
                    if let ExprKind::TypeRef(vname) = &callee.kind
                        && let Some(&target_idx) = tir.view_by_name.get(vname)
                    {
                        for spec in &uncond_keys[target_idx] {
                            if !seen.insert(spec.clone()) {
                                errors.push(Diagnostic::new(
                                    format!(
                                        "duplicate `on_key` for `{}` in this scope",
                                        spec.diag_label()
                                    ),
                                    expr.span,
                                ));
                            }
                        }
                    }
                }
                _ => {}
            },
            _ => {}
        }
    }
}

/// Propagates HTML5 nesting, `on_key` placement/duplicates, and N+1 checks across child view calls.
pub(crate) fn check_child_view_nesting(
    tir: &TirProgram,
    items: &[ast::Item],
    errors: &mut Vec<Diagnostic>,
) {
    let n = tir.views.len();
    if n == 0 {
        return;
    }
    let mut summaries = vec![ViewSummary::default(); n];
    let mut non_dialog_callees: Vec<Vec<usize>> = vec![Vec::new(); n];
    let mut uncond_keys: Vec<Vec<ast::KeySpec>> = vec![Vec::new(); n];
    let mut uncond_calls: Vec<Vec<usize>> = vec![Vec::new(); n];
    let mut all_calls: Vec<ChildCallSite> = Vec::new();
    for item in items {
        match &item.kind {
            ast::ItemKind::View(v) => {
                if let Some(&idx) = tir.view_by_name.get(&v.name.name) {
                    let mut sum = ViewSummary {
                        has_n_plus_one: !tir.views[idx].called_queries.is_empty()
                            || tir.views[idx].called_derives.iter().any(|&d| {
                                tir.derives[d].kind == crate::tir::DeriveKind::Relational
                            }),
                        ..ViewSummary::default()
                    };
                    let anc = ViewAncestors::default();
                    scan_view_block(
                        tir,
                        &v.body,
                        &anc,
                        &mut sum,
                        &mut all_calls,
                        &mut non_dialog_callees[idx],
                    );
                    summaries[idx] = sum;
                    collect_uncond_view_keys(
                        tir,
                        &v.body,
                        &mut uncond_keys[idx],
                        &mut uncond_calls[idx],
                    );
                }
            }
            ast::ItemKind::Route(r) => {
                let anc = ViewAncestors {
                    in_route_fallback: true,
                    ..ViewAncestors::default()
                };
                let mut discard = ViewSummary::default();
                let mut discard_callees = Vec::new();
                if let Some(b) = &r.loading {
                    scan_view_block(
                        tir,
                        b,
                        &anc,
                        &mut discard,
                        &mut all_calls,
                        &mut discard_callees,
                    );
                }
                if let Some(b) = &r.not_found {
                    scan_view_block(
                        tir,
                        b,
                        &anc,
                        &mut discard,
                        &mut all_calls,
                        &mut discard_callees,
                    );
                }
            }
            _ => {}
        }
    }
    // Fixed-point propagation across `called_views` (and `non_dialog_callees` for `on_key`).
    loop {
        let mut changed = false;
        for i in 0..n {
            for &callee in &tir.views[i].called_views {
                let sub = summaries[callee];
                if summaries[i].merge(sub) {
                    changed = true;
                }
            }
            for &callee in &non_dialog_callees[i] {
                let sub = summaries[callee];
                if summaries[i].merge_on_key(sub) {
                    changed = true;
                }
            }
            for &callee in &uncond_calls[i] {
                let callee_keys = uncond_keys[callee].clone();
                for k in callee_keys {
                    if !uncond_keys[i].contains(&k) {
                        uncond_keys[i].push(k);
                        changed = true;
                    }
                }
            }
        }
        if !changed {
            break;
        }
    }
    for call in all_calls {
        let s = summaries[call.target_idx];
        let vname = &tir.views[call.target_idx].name;
        let mut reported_dialog_parent = false;
        if s.has_dialog {
            if call.in_route_fallback {
                errors.push(Diagnostic::new(
                    "`Dialog` cannot appear in a route fallback block",
                    call.span,
                ));
            }
            if call.in_each {
                errors.push(
                    Diagnostic::new("`Dialog` cannot appear inside a loop", call.span).label(
                        "move the `Dialog` out of the loop and select the item with a client resource",
                    ),
                );
            }
            if call.in_dialog {
                reported_dialog_parent = true;
                errors.push(
                    Diagnostic::new("`Dialog` cannot appear inside `Dialog`", call.span)
                        .label("place the `Dialog` in a view body or block container"),
                );
            } else if let Some(parent) = call.phrasing_parent {
                reported_dialog_parent = true;
                errors.push(
                    Diagnostic::new(
                        format!("`Dialog` cannot appear inside `{parent}`"),
                        call.span,
                    )
                    .label("place the `Dialog` in a view body or block container"),
                );
            } else if call.in_label {
                reported_dialog_parent = true;
                errors.push(
                    Diagnostic::new("`Dialog` cannot appear inside `Label`", call.span)
                        .label("place the `Dialog` in a view body or block container"),
                );
            }
        }
        if s.has_on_key {
            if call.in_route_fallback {
                errors.push(Diagnostic::new(
                    "`on_key` cannot appear in a route fallback block",
                    call.span,
                ));
            }
            if call.in_each {
                errors.push(Diagnostic::new(
                    "`on_key` cannot appear inside a loop",
                    call.span,
                ));
            }
            if let Some(parent) = call.phrasing_parent {
                errors.push(
                    Diagnostic::new(
                        format!("`on_key` cannot appear inside `{parent}`"),
                        call.span,
                    )
                    .label("place `on_key` in a view body or block container"),
                );
            } else if call.in_label {
                errors.push(
                    Diagnostic::new("`on_key` cannot appear inside `Label`", call.span)
                        .label("place `on_key` in a view body or block container"),
                );
            }
        }
        if s.has_on_key_escape && call.in_dialog {
            errors.push(
                Diagnostic::new(
                    "`on_key` for `Key::Escape` is not allowed inside `Dialog`",
                    call.span,
                )
                .label("the dialog's `on_close` handles Escape"),
            );
        }
        if !reported_dialog_parent {
            if call.in_p && s.has_p {
                errors.push(
                    Diagnostic::new(
                        format!("child view `{vname}` renders `P` inside `P`"),
                        call.span,
                    )
                    .label("use `Span` inside `P` or move the child view outside `P`"),
                );
            } else if let Some(parent) = call.phrasing_parent
                && s.has_block
            {
                errors.push(
                    Diagnostic::new(
                        format!("child view `{vname}` renders a block element inside `{parent}`"),
                        call.span,
                    )
                    .label(
                        "move the child view into a container such as `Column`, `Row`, or `Section`",
                    ),
                );
            }
        }
        if call.in_form && s.has_form {
            errors.push(
                Diagnostic::new(
                    format!("child view `{vname}` renders `Form` inside `Form`"),
                    call.span,
                )
                .label("place forms as siblings"),
            );
        }
        if call.in_label && s.has_label {
            errors.push(
                Diagnostic::new(
                    format!("child view `{vname}` renders `Label` inside `Label`"),
                    call.span,
                )
                .label("place labels as siblings instead of nesting them"),
            );
        }
        if call.in_interactive && s.has_interactive {
            errors.push(
                Diagnostic::new(
                    format!("child view `{vname}` renders an interactive element inside `Button` or `Link`"),
                    call.span,
                )
                .label("move interactive controls outside the enclosing `Button` or `Link`"),
            );
        }
        if call.in_each && s.has_n_plus_one {
            errors.push(
                Diagnostic::new(
                    format!("child view `{vname}` runs a query inside `.each`"),
                    call.span,
                )
                .label("hoist queries outside `.each` to prevent N+1 queries"),
            );
        }
    }

    for item in items {
        if let ast::ItemKind::View(v) = &item.kind {
            let mut seen = HashSet::new();
            check_on_key_duplicates_block(tir, &v.body, &uncond_keys, &mut seen, errors);
        }
    }
}

#[cfg(test)]
mod tests {
    use crate::check::check;
    use crate::diag::Diagnostic;
    use crate::parser::parse;
    use crate::source::FileId;

    fn check_src(src: &str) -> Result<(), Vec<Diagnostic>> {
        let prog = parse(FileId(0), src).unwrap_or_else(|errs| {
            panic!("expected parse success, got errors: {errs:#?}\nfor:\n{src}");
        });
        check(prog).map(|_| ())
    }

    fn assert_err(src: &str, msg_needle: &str, label_needle: Option<&str>) {
        let errs = check_src(src).expect_err(&format!("expected check failure for:\n{src}"));
        let found = errs.iter().any(|d| {
            d.message.contains(msg_needle)
                && label_needle.is_none_or(|l| d.label.as_deref().unwrap_or("").contains(l))
        });
        assert!(
            found,
            "missing expected error ({msg_needle:?}, label={label_needle:?}) in {errs:#?}\nfor:\n{src}"
        );
    }

    #[test]
    fn slice2_valid_elements_namespaces_and_control_flow() {
        let src = r#"
theme T {
  space { sm: 8px }
}

style CellStyle {
  object_fit: ObjectFit::Cover
  aspect_ratio: (width: 16, height: 9)
  overflow: Overflow::Hidden
  white_space: WhiteSpace::NoWrap
}

synced entity Table {
  name: String
}

policy Table {
  allow [Action::Read] for Public
}

struct Code {
  text: String
}

enum CellKind {
  Head
  Data
}

view Loading {
  P("loading")
}

view Image(url: String) {
  Img(src: url, alt: "")
}

view Home(flag: Bool, maybe: Option<String>, kind: CellKind, items: [Table]) {
  c = Code(text: "fn main()")
  Main {
    Img(src: "https://a.example/x.png", alt: "Photo", loading: ImgLoading::Lazy, width: Size::Fill, pad: Theme.space.sm, style: CellStyle)
    Img(src: "/img/deco.png", alt: "", loading: ImgLoading::Eager)
    Image(url: "/img/custom.png")
    Table(width: Size::Fill, pad: Theme.space.sm, style: CellStyle) {
      if Some(h) = maybe {
        Thead(style: CellStyle) {
          Tr(style: CellStyle) {
            Th(h, pad: Theme.space.sm)
          }
        }
      }
      Tbody(style: CellStyle) {
        items.each { row =>
          Tr {
            match kind {
              CellKind::Head { Th(row.name) }
              CellKind::Data { Td { P(row.name) } }
            }
          }
        }
      }
    }
    Ul(layout: Layout::Column, gap: Theme.space.sm) {
      if flag {
        Li("first", pad: Theme.space.sm)
      }
      items.each { row =>
        Li(layout: Layout::Row, gap: Theme.space.sm) {
          P(row.name)
        }
      }
    }
    Ol {
      Li("one")
    }
    Pre {
      Code(c.text)
    }
    P {
      "Press "
      Kbd("j")
      " or "
      Strong("click")
      " "
      Code("cmd")
      Img(src: "/icon.png", alt: "")
    }
    Button(on_click: {}) {
      Img(src: "/icon.png", alt: "")
      Strong("Go")
    }
    Loading
  }
}
"#;
        check_src(src).unwrap_or_else(|errs| panic!("unexpected check errors: {errs:#?}"));
        check_src(
            "enum Loading {\n  Idle\n  Busy\n}\nview V {\n  _ = Loading::Idle\n  P(\"ok\")\n}\n",
        )
        .unwrap_or_else(|errs| panic!("unexpected check errors for enum Loading: {errs:#?}"));
    }

    #[test]
    fn slice2_img_and_image_hint_diagnostics() {
        assert_err(r#"view V { Img(alt: "a") }"#, "`Img` requires `src:`", None);
        assert_err(
            r#"view V { Img(src: "/a.png") }"#,
            "`Img` requires `alt:`",
            Some("describe the image, or write `alt: \"\"` for a decorative image"),
        );
        assert_err(
            r#"view V { Img(src: "javascript:alert(1)", alt: "") }"#,
            "`Img` `src:` must be an `https:`, `http:`, or root-relative `/` URL",
            None,
        );
        assert_err(
            r#"view V { Img(src: "mailto:a@b", alt: "") }"#,
            "`Img` `src:` must be an `https:`, `http:`, or root-relative `/` URL",
            None,
        );
        assert_err(
            r#"view V { Img(src: "/a.png", alt: "", loading: "lazy") }"#,
            "invalid `loading` value on `Img`",
            Some("use `ImgLoading::Lazy` or `ImgLoading::Eager`"),
        );
        assert_err(
            r#"view V { Img(src: "/a.png", alt: "") { P("x") } }"#,
            "void element `Img` cannot have a `{ ... }` body",
            None,
        );
        assert_err(
            r#"view V { Img(src: "/a.png", alt: "", on_click: {}) }"#,
            "`on_click` is only valid on `Button` and `Link`",
            None,
        );
        assert_err(
            r#"view V { Img(src: "/a.png", alt: "", on_focus: {}) }"#,
            "`on_focus` is only valid on focusable elements",
            None,
        );
        assert_err(
            r#"view V { Image(src: "/a.png", alt: "x") }"#,
            "unknown view element `Image`",
            Some("use `Img` instead of `Image`"),
        );
        assert_err(
            r#"view V { P("hi", src: "/a.png", alt: "x", loading: ImgLoading::Lazy) }"#,
            "`src` is only valid on `Img`",
            None,
        );
    }

    #[test]
    fn slice2_table_list_phrasing_and_child_view_diagnostics() {
        // Tie-breaking: child-placement wins over structural parent (`Tr` in `Ul`, `Td` in `Table`, `Tr` in `Table`).
        for (src, msg, label) in [
            (
                r#"view V { Table { Td("x") } }"#,
                "`Td` must be directly inside `Tr`",
                None,
            ),
            (
                r#"view V { Table { Tr { Td("x") } } }"#,
                "`Tr` must be directly inside `Thead` or `Tbody`",
                Some("wrap rows in `Tbody { ... }`"),
            ),
            (
                r#"view V { Ul { Tr { Td("x") } } }"#,
                "`Tr` must be directly inside `Thead` or `Tbody`",
                Some("wrap rows in `Tbody { ... }`"),
            ),
            (
                r#"view V { Box { Thead { Tr { Th("x") } } } }"#,
                "`Thead` must be directly inside `Table`",
                Some("wrap in `Table { ... }`"),
            ),
            (
                r#"view V { Box { Li("x") } }"#,
                "`Li` must be directly inside `Ul` or `Ol`",
                None,
            ),
        ] {
            let errs = check_src(src).unwrap_err();
            assert_eq!(
                errs.len(),
                1,
                "expected exactly 1 diagnostic for {src}, got {errs:#?}"
            );
            assert_eq!(errs[0].message, msg);
            if let Some(l) = label {
                assert_eq!(errs[0].label.as_deref(), Some(l));
            }
        }

        // Structural parent rejects bare text, other elements, and direct child view calls.
        assert_err(
            r#"view V { Table { "bare" } }"#,
            "`Table` can only contain `Thead` or `Tbody`",
            None,
        );
        assert_err(
            r#"view C { P("x") } view V { Table { C } }"#,
            "`Table` can only contain `Thead` or `Tbody`",
            None,
        );
        assert_err(
            r#"view V { Ul { "bare" } }"#,
            "`Ul` can only contain `Li`",
            Some("wrap the content in `Li`"),
        );
        assert_err(
            r#"view C { P("x") } view V { Ul { C } }"#,
            "`Ul` can only contain `Li`",
            Some("wrap the content in `Li`"),
        );
        assert_err(
            r#"view V { Table { Tbody { P("x") } } }"#,
            "`Tbody` can only contain `Tr`",
            None,
        );
        assert_err(
            r#"view V { Table { Tbody { Tr { P("x") } } } }"#,
            "`Tr` can only contain `Th` or `Td`",
            None,
        );

        // Phrasing positions (direct and transitive child views).
        assert_err(
            r#"view V { Pre { P("x") } }"#,
            "block element `P` cannot appear inside `Pre`",
            Some("use a container such as `Column`, `Row`, or `Section` instead"),
        );
        assert_err(
            r#"view V { H1 { Table { Tbody { Tr { Td("x") } } } } }"#,
            "block element `Table` cannot appear inside `H1`",
            Some("use a container such as `Column`, `Row`, or `Section` instead"),
        );
        assert_err(
            r#"view Inner { Table { Tbody { Tr { Td("x") } } } } view Mid { Inner } view V { H1 { Mid } }"#,
            "child view `Mid` renders a block element inside `H1`",
            None,
        );

        // Table layout and wrapper prop rules.
        assert_err(
            r#"view V { Table(layout: Layout::Row) { Tbody { Tr { Td("x") } } } }"#,
            "layout props are not valid on `Table`",
            Some("table elements use table layout"),
        );
        assert_err(
            r#"theme T { space { sm: 8px } } view V { Table { Tbody { Tr { Td("x", gap: Theme.space.sm) } } } }"#,
            "layout props are not valid on `Td`",
            Some("table elements use table layout"),
        );
        assert_err(
            r#"theme T { space { sm: 8px } } view V { Table { Tbody { Tr(pad: Theme.space.sm) { Td("x") } } } }"#,
            "`pad` is not valid on `Tr`",
            Some("apply `pad` or sizing to `Table`, `Th`, or `Td`, or use `style:`"),
        );
        assert_err(
            r#"view V { Table { Thead(width: 100px) { Tr { Th("x") } } } }"#,
            "`width` is not valid on `Thead`",
            Some("apply `pad` or sizing to `Table`, `Th`, or `Td`, or use `style:`"),
        );
    }

    #[test]
    fn slice2_unknown_elements_declared_view_body_inline_style_and_builtins() {
        assert_err(
            r#"view V { Tabel { P("x") } }"#,
            "unknown view element `Tabel`",
            None,
        );
        assert_err(
            r#"view V { Foo(x: 1) { P("x") } }"#,
            "unknown view element `Foo`",
            None,
        );
        assert_err(
            r#"view V { Table { THead { Tr { Th("x") } } } }"#,
            "unknown view element `THead`",
            Some("use `Thead` instead of `THead`"),
        );
        assert_err(
            r#"view V { Table { TBody { Tr { Td("x") } } } }"#,
            "unknown view element `TBody`",
            Some("use `Tbody` instead of `TBody`"),
        );
        assert_err(
            r#"view Child { P("x") } view V { Child { P("y") } }"#,
            "view `Child` does not accept a `{ ... }` body",
            None,
        );
        assert_err(
            r##"view Child(a: Int) { P("#{a}") } view V { Child(a: 1) { P("y") } }"##,
            "view `Child` does not accept a `{ ... }` body",
            None,
        );
        for prop in ["object_fit", "aspect_ratio", "overflow", "white_space"] {
            assert_err(
                &format!(r#"view V {{ Box({prop}: 1) {{ P("x") }} }}"#),
                &format!("visual style property `{prop}` is not allowed inline on `Box`"),
                Some(&format!("move `{prop}:` into a `style` block")),
            );
        }
        for name in ["ImgLoading", "ObjectFit", "Overflow", "WhiteSpace"] {
            assert_err(
                &format!("enum {name} {{\n  A\n}}\n"),
                &format!("cannot redeclare built-in name `{name}`"),
                None,
            );
        }
    }

    #[test]
    fn slice3_select_and_dialog_checks() {
        let valid_src = r#"
theme T {
  space { sm: 8px }
}

style ControlStyle {
  overflow: Overflow::Hidden
}

client resource Ui {
  sort: String = "newest"
  open: Bool = false
}

synced entity Select {
  name: String
}

policy Select {
  allow [Action::Read] for Public
}

struct Dialog {
  title: String
}

enum Kind {
  A
  B
}

view Home(flag: Bool, maybe: Option<String>, kind: Kind, items: [Select]) {
  _ = Dialog(title: "ok")
  Main {
    Label {
      "Sort"
      Select(
        value: Ui.sort,
        on_change: { v => Ui.sort <- v },
        on_focus: { Ui.open <- false },
        disabled: false,
        width: Size::Fill,
        pad: Theme.space.sm,
        style: ControlStyle,
      ) {
        SelectOption("Newest", value: "newest")
        if flag {
          SelectOption("Oldest", value: "oldest", disabled: true)
        }
        if Some(label) = maybe {
          SelectOption(label, value: label)
        }
        match kind {
          Kind::A { SelectOption("A", value: "a") }
          Kind::B { SelectOption("B", value: "b") }
        }
        items.each { row =>
          SelectOption(row.name, value: row.name)
        }
      }
    }
    P {
      "Inline: "
      Select(value: Ui.sort, aria_label: "Inline sort", on_change: { v => Ui.sort <- v }) {
        SelectOption("One", value: "1")
      }
    }
    if Ui.open {
      Box {
        Dialog(
          aria_label: "Details",
          on_close: { Ui.open <- false },
          layout: Layout::Column,
          gap: Theme.space.sm,
          pad: Theme.space.sm,
          style: ControlStyle,
        ) {
          P("Modal body")
          Button("Close", on_click: { Ui.open <- false })
        }
      }
    }
  }
}
"#;
        check_src(valid_src).unwrap_or_else(|errs| panic!("unexpected check errors: {errs:#?}"));

        // Select required props and handler rules.
        assert_err(
            r#"client resource Ui { s: String = "" } view V { Select(aria_label: "S", on_change: { v => Ui.s <- v }) { SelectOption("A", value: "a") } }"#,
            "`Select` requires `value:`",
            None,
        );
        assert_err(
            r#"view V { Select(value: "a", aria_label: "S") { SelectOption("A", value: "a") } }"#,
            "`Select` requires `on_change:`",
            None,
        );
        assert_err(
            r#"client resource Ui { s: String = "" } view V { Select(value: Ui.s, on_change: { v => Ui.s <- v }) { SelectOption("A", value: "a") } }"#,
            "`Select` requires an `aria_label:` prop or an enclosing `Label` element",
            Some("add `aria_label: \"...\"`"),
        );
        assert_err(
            r#"view V { Select(value: "a", aria_label: "S", on_change: {}) { SelectOption("A", value: "a") } }"#,
            "`on_change` requires a value parameter",
            Some("write `on_change: { val => ... }`"),
        );
        assert_err(
            r#"client resource Ui { s: String = "" } view V { Select(value: Ui.s, aria_label: "S", on_input: { v => Ui.s <- v }) { SelectOption("A", value: "a") } }"#,
            "`on_input` is only valid on `Input` and `TextArea`",
            Some("use `on_change:` on `Select`"),
        );
        assert_err(
            r#"client resource Ui { s: String = "" } view V { Input(value: Ui.s, aria_label: "I", on_change: { v => Ui.s <- v }) }"#,
            "`on_change` is only valid on `Select`",
            Some("use `on_input:` on `Input`"),
        );
        assert_err(
            r#"client resource Ui { s: String = "" } view V { TextArea(value: Ui.s, aria_label: "T", on_change: { v => Ui.s <- v }) }"#,
            "`on_change` is only valid on `Select`",
            Some("use `on_input:` on `TextArea`"),
        );
        assert_err(
            r#"view V { Box(on_change: { _ => }) { P("x") } }"#,
            "`on_change` is only valid on `Select`",
            None,
        );
        assert_err(
            r#"view V { Select(value: "a", aria_label: "S", on_change: { _ => }, on_click: {}) { SelectOption("A", value: "a") } }"#,
            "`on_click` is only valid on `Button` and `Link`",
            None,
        );
        assert_err(
            r#"view V { Select(value: "a", aria_label: "S", on_change: { _ => }, layout: Layout::Row) { SelectOption("A", value: "a") } }"#,
            "layout prop `layout` is not valid on `Select`",
            None,
        );

        // Select interactive nesting and content model.
        assert_err(
            r#"view V { Button(on_click: {}) { Select(value: "a", aria_label: "S", on_change: { _ => }) { SelectOption("A", value: "a") } } }"#,
            "interactive element `Select` cannot be nested inside `Button` or `Link`",
            None,
        );
        assert_err(
            r#"view S { Select(value: "a", aria_label: "S", on_change: { _ => }) { SelectOption("A", value: "a") } } view V { Button(on_click: {}) { S } }"#,
            "child view `S` renders an interactive element inside `Button` or `Link`",
            None,
        );
        assert_err(
            r#"view V { Select(value: "a", aria_label: "S", on_change: { _ => }) { "bare" } }"#,
            "`Select` can only contain `SelectOption`",
            None,
        );
        assert_err(
            r#"view V { Select(value: "a", aria_label: "S", on_change: { _ => }) { P("bad") } }"#,
            "`Select` can only contain `SelectOption`",
            None,
        );
        assert_err(
            r#"view Child { P("x") } view V { Select(value: "a", aria_label: "S", on_change: { _ => }) { Child } }"#,
            "`Select` can only contain `SelectOption`",
            None,
        );
        assert_err(
            r#"view V { Select(value: "a", aria_label: "S", on_change: { _ => }) { Option("A", value: "a") } }"#,
            "unknown view element `Option`",
            Some("use `SelectOption` inside `Select`"),
        );
        assert_err(
            r#"view V { Select(value: "a", aria_label: "S", on_change: { _ => }) { Option(value: "a") { "A" } } }"#,
            "unknown view element `Option`",
            Some("use `SelectOption` inside `Select`"),
        );

        // SelectOption placement (including tie-breaking over Ul) and prop restrictions.
        let ul_opt_errs =
            check_src(r#"view V { Ul { SelectOption("A", value: "a") } }"#).unwrap_err();
        assert_eq!(
            ul_opt_errs.len(),
            1,
            "expected 1 error, got {ul_opt_errs:#?}"
        );
        assert_eq!(
            ul_opt_errs[0].message,
            "`SelectOption` must be directly inside `Select`"
        );
        assert_err(
            r#"view Opt { SelectOption("A", value: "a") }"#,
            "`SelectOption` must be directly inside `Select`",
            None,
        );
        assert_err(
            r#"view V { Select(value: "a", aria_label: "S", on_change: { _ => }) { SelectOption(value: "a") } }"#,
            "`SelectOption` requires a text argument",
            None,
        );
        assert_err(
            r#"view V { Select(value: "a", aria_label: "S", on_change: { _ => }) { SelectOption("A") } }"#,
            "`SelectOption` requires `value:`",
            None,
        );
        assert_err(
            r#"view V { Select(value: "a", aria_label: "S", on_change: { _ => }) { SelectOption("A", value: "a") { "B" } } }"#,
            "`SelectOption` cannot have a `{ ... }` body",
            None,
        );
        assert_err(
            r#"style S { opacity: 0.5 } view V { Select(value: "a", aria_label: "S", on_change: { _ => }) { SelectOption("A", value: "a", style: S) } }"#,
            "`style` is not valid on `SelectOption`",
            None,
        );
        assert_err(
            r#"view V { Select(value: "a", aria_label: "S", on_change: { _ => }) { SelectOption("A", value: "a", width: 100px) } }"#,
            "`width` is not valid on `SelectOption`",
            None,
        );
        assert_err(
            r#"view V { Select(value: "a", aria_label: "S", on_change: { _ => }) { SelectOption("A", value: "a", layout: Layout::Row) } }"#,
            "`layout` is not valid on `SelectOption`",
            None,
        );
        assert_err(
            r#"view V { Select(value: "a", aria_label: "S", on_change: { _ => }) { SelectOption("A", value: "a", on_click: {}) } }"#,
            "`on_click` is only valid on `Button` and `Link`",
            None,
        );

        // Dialog required props, open: hint, and handler restrictions.
        assert_err(
            r#"view V { Dialog(on_close: {}) { P("x") } }"#,
            "`Dialog` requires `aria_label:`",
            None,
        );
        assert_err(
            r#"view V { Dialog(aria_label: "D") { P("x") } }"#,
            "`Dialog` requires `on_close:`",
            None,
        );
        assert_err(
            r#"view V { Dialog(aria_label: "D", on_close: { _ => }) { P("x") } }"#,
            "`on_close` does not take a block parameter",
            None,
        );
        assert_err(
            r#"view V { Box(on_close: {}) { P("x") } }"#,
            "`on_close` is only valid on `Dialog`",
            None,
        );
        assert_err(
            r#"view V { Dialog(aria_label: "D", on_close: {}, on_click: {}) { P("x") } }"#,
            "`on_click` is only valid on `Button` and `Link`",
            None,
        );
        assert_err(
            r#"view V { Dialog(aria_label: "D", on_close: {}, on_focus: {}) { P("x") } }"#,
            "`on_focus` is only valid on focusable elements",
            None,
        );
        assert_err(
            r#"view V { Dialog(open: true, aria_label: "D", on_close: {}) { P("x") } }"#,
            "`Dialog` does not accept `open:`",
            Some("wrap `Dialog` in `if cond { ... }` instead of `open:`"),
        );

        // Dialog direct placement checks.
        assert_err(
            r#"view V { Dialog(aria_label: "Outer", on_close: {}) { Dialog(aria_label: "Inner", on_close: {}) { P("x") } } }"#,
            "`Dialog` cannot appear inside `Dialog`",
            Some("place the `Dialog` in a view body or block container"),
        );
        assert_err(
            r#"view V { P { Dialog(aria_label: "D", on_close: {}) { P("x") } } }"#,
            "`Dialog` cannot appear inside `P`",
            Some("place the `Dialog` in a view body or block container"),
        );
        assert_err(
            r#"view V { Button(on_click: {}) { Dialog(aria_label: "D", on_close: {}) { P("x") } } }"#,
            "`Dialog` cannot appear inside `Button`",
            Some("place the `Dialog` in a view body or block container"),
        );
        assert_err(
            r#"view V { Link(href: "https://a.example") { Dialog(aria_label: "D", on_close: {}) { P("x") } } }"#,
            "`Dialog` cannot appear inside `Link`",
            Some("place the `Dialog` in a view body or block container"),
        );
        assert_err(
            r#"view V { H1 { Dialog(aria_label: "D", on_close: {}) { P("x") } } }"#,
            "`Dialog` cannot appear inside `H1`",
            Some("place the `Dialog` in a view body or block container"),
        );
        assert_err(
            r#"view V(xs: [String]) { xs.each(key: { x => x }) { _ => Dialog(aria_label: "D", on_close: {}) { P("x") } } }"#,
            "`Dialog` cannot appear inside a loop",
            Some("move the `Dialog` out of the loop and select the item with a client resource"),
        );
        assert_err(
            r#"view Home { P("hi") } route "/" to Home { when Route::Loading { Dialog(aria_label: "D", on_close: {}) { P("x") } } }"#,
            "`Dialog` cannot appear in a route fallback block",
            None,
        );
        assert_err(
            r#"synced entity Item { name: String } policy Item { allow [Action::Read] for Public } view Detail(item: Item) { P(item.name) } route "/i/:item" to Detail(item: Item) { when Route::NotFound { Dialog(aria_label: "D", on_close: {}) { P("x") } } }"#,
            "`Dialog` cannot appear in a route fallback block",
            None,
        );

        // Dialog transitive placement checks through ViewSummary.
        assert_err(
            r#"view Inner { Dialog(aria_label: "D", on_close: {}) { P("x") } } view Mid { Inner } view V { Dialog(aria_label: "Outer", on_close: {}) { Mid } }"#,
            "`Dialog` cannot appear inside `Dialog`",
            Some("place the `Dialog` in a view body or block container"),
        );
        assert_err(
            r#"view Inner { Dialog(aria_label: "D", on_close: {}) { P("x") } } view Mid { Inner } view V { P { Mid } }"#,
            "`Dialog` cannot appear inside `P`",
            Some("place the `Dialog` in a view body or block container"),
        );
        assert_err(
            r#"view Inner { Dialog(aria_label: "D", on_close: {}) { P("x") } } view Mid { Inner } view V { Button(on_click: {}) { Mid } }"#,
            "`Dialog` cannot appear inside `Button`",
            Some("place the `Dialog` in a view body or block container"),
        );
        assert_err(
            r#"view Inner { Dialog(aria_label: "D", on_close: {}) { P("x") } } view Mid { Inner } view V(xs: [String]) { xs.each(key: { x => x }) { _ => Mid } }"#,
            "`Dialog` cannot appear inside a loop",
            Some("move the `Dialog` out of the loop and select the item with a client resource"),
        );
        assert_err(
            r#"view Inner { Dialog(aria_label: "D", on_close: {}) { P("x") } } view Mid { Inner } view Home { P("hi") } route "/" to Home { when Route::Loading { Mid } }"#,
            "`Dialog` cannot appear in a route fallback block",
            None,
        );
    }

    #[test]
    fn slice4_on_key_checks() {
        use crate::ast::KeySpec;

        // KeySpec label formatting.
        let ctrl_f = KeySpec {
            key: "f".into(),
            is_char: true,
            ctrl: true,
            alt: false,
            shift: false,
            meta: false,
        };
        assert_eq!(ctrl_f.diag_label(), "Ctrl+f");
        assert_eq!(ctrl_f.plan_label(), "Ctrl+\"f\"");

        let shift_down = KeySpec {
            key: "ArrowDown".into(),
            is_char: false,
            ctrl: false,
            alt: false,
            shift: true,
            meta: false,
        };
        assert_eq!(shift_down.diag_label(), "Shift+ArrowDown");
        assert_eq!(shift_down.plan_label(), "Shift+ArrowDown");

        let space = KeySpec {
            key: " ".into(),
            is_char: false,
            ctrl: false,
            alt: false,
            shift: false,
            meta: false,
        };
        assert_eq!(space.diag_label(), "Space");
        assert_eq!(space.plan_label(), "Space");

        let quote = KeySpec {
            key: "\"".into(),
            is_char: true,
            ctrl: false,
            alt: false,
            shift: false,
            meta: true,
        };
        assert_eq!(quote.diag_label(), "Meta+\"");
        assert_eq!(quote.plan_label(), "Meta+\"\\\"\"");

        let slash = KeySpec {
            key: "\\".into(),
            is_char: true,
            ctrl: false,
            alt: false,
            shift: false,
            meta: false,
        };
        assert_eq!(slash.plan_label(), "\"\\\\\"");

        // Valid on_key forms, scopes, branches, child views, and `on_key` identifier preservation.
        let valid_src = r##"
client resource Ui {
  count: Int = 0
  open: Bool = false
}

enum Mode {
  Edit
  Browse
}

function on_key() -> Int {
  42
}

view SharedDialogKeys {
  on_key Key::Char("j") { Ui.count <- Ui.count + 1 }
}

view ModalHelper {
  Dialog(aria_label: "Helper", on_close: { Ui.open <- false }) {
    on_key Key::Char("j") { Ui.count <- 99 }
  }
}

view CondKeys(flag: Bool) {
  if flag {
    on_key Key::Char("j") { Ui.count <- 1 }
  }
}

view Home(on_key: Int, flag: Bool, alt_flag: Bool, maybe: Option<String>, mode: Mode) {
  local_val = on_key
  on_key Key::Char("j") { Ui.count <- Ui.count + 1 }
  on_key Key::Char("J") { Ui.count <- Ui.count + 10 }
  on_key Key::Char("é") { Ui.count <- 2 }
  on_key Key::Char("f") with [KeyMod::Ctrl] { Ui.open <- true }
  on_key Key::Char("k") with [
    KeyMod::Ctrl,
    KeyMod::Meta,
  ] { Ui.count <- 0 }
  on_key Key::Enter { Ui.count <- 1 }
  on_key Key::Escape { Ui.open <- false }
  on_key Key::Tab with [KeyMod::Ctrl] { Ui.count <- 1 }
  on_key Key::Tab with [KeyMod::Alt] { Ui.count <- 1 }
  on_key Key::Tab with [KeyMod::Meta] { Ui.count <- 1 }
  on_key Key::Backspace { Ui.count <- 1 }
  on_key Key::Delete { Ui.count <- 1 }
  on_key Key::Space { Ui.count <- 1 }
  on_key Key::ArrowUp { Ui.count <- 1 }
  on_key Key::ArrowDown with [KeyMod::Shift] { Ui.count <- 1 }
  on_key Key::ArrowLeft { Ui.count <- 1 }
  on_key Key::ArrowRight { Ui.count <- 1 }
  on_key Key::Home { Ui.count <- 1 }
  on_key Key::End { Ui.count <- 1 }
  on_key Key::PageUp { Ui.count <- 1 }
  on_key Key::PageDown { Ui.count <- 1 }

  # Conditional duplicates across branches, separate ifs, and unconditional + conditional are allowed.
  if flag {
    on_key Key::Char("j") { Ui.count <- 5 }
    on_key Key::Char("x") { Ui.count <- 6 }
  } else {
    on_key Key::Char("x") { Ui.count <- 7 }
  }
  if alt_flag {
    on_key Key::Char("x") { Ui.count <- 8 }
  }
  if Some(_) = maybe {
    on_key Key::Char("x") { Ui.count <- 9 }
  }
  match mode {
    Mode::Edit { on_key Key::Char("m") { Ui.count <- 1 } }
    Mode::Browse { on_key Key::Char("m") { Ui.count <- 2 } }
  }

  Main {
    P("#{local_val}")
    Ul {
      Li {
        on_key Key::Char("l") { Ui.count <- 1 }
        P("item")
      }
    }
    Table {
      Tbody {
        Tr {
          Th {
            on_key Key::Char("h") { Ui.count <- 1 }
            P("hdr")
          }
          Td {
            on_key Key::Char("d") { Ui.count <- 1 }
            P("cell")
          }
        }
      }
    }
    CondKeys(flag: flag)
    ModalHelper
    if Ui.open {
      Dialog(aria_label: "Details", on_close: { Ui.open <- false }) {
        SharedDialogKeys
        on_key Key::Char("f") with [KeyMod::Ctrl] { Ui.count <- 3 }
        P("inside")
      }
    }
    if flag {
      Dialog(aria_label: "Other", on_close: { Ui.open <- false }) {
        on_key Key::Char("j") { Ui.count <- 4 }
        P("other")
      }
    }
  }
}

view LocalNamedOnKey {
  on_key = 1
  x = on_key()
  P("#{on_key} #{x}")
}
"##;
        check_src(valid_src).unwrap_or_else(|errs| panic!("unexpected check errors: {errs:#?}"));

        // Compile-time built-in reservations and runtime misuse.
        for name in ["Key", "KeyMod"] {
            assert_err(
                &format!("enum {name} {{\n  A\n}}\n"),
                &format!("cannot redeclare built-in name `{name}`"),
                None,
            );
        }
        assert_err(
            r#"view V { _ = Key::Enter }"#,
            "`Key` values are only valid in `on_key`",
            None,
        );
        assert_err(
            r#"view V { _ = KeyMod::Ctrl }"#,
            "`KeyMod` values are only valid in `on_key` `with [...]`",
            None,
        );

        // Key / Key::Char validation diagnostics.
        assert_err(
            r#"view V { on_key Key::Char(" ") {} }"#,
            "`Key::Char` needs one printable character",
            Some("use `Key::Space`"),
        );
        assert_err(
            r#"view V { on_key Key::Char("\t") {} }"#,
            "`Key::Char` cannot be a control character",
            Some("use `Key::Tab`"),
        );
        assert_err(
            r#"view V { on_key Key::Char("\n") {} }"#,
            "`Key::Char` cannot be a control character",
            Some("use `Key::Enter`"),
        );
        assert_err(
            r#"view V { on_key Key::Char("\r") {} }"#,
            "`Key::Char` cannot be a control character",
            Some("use `Key::Enter`"),
        );
        assert_err(
            &format!("view V {{ on_key Key::Char(\"{}\") {{}} }}", '\x07'),
            "`Key::Char` cannot be a control character",
            None,
        );
        assert_err(
            &format!("view V {{ on_key Key::Char(\"{}\") {{}} }}", '\x7f'),
            "`Key::Char` cannot be a control character",
            None,
        );
        assert_err(
            r#"view V { on_key Key::Char("Escape") {} }"#,
            "`Key::Char` needs one printable character",
            Some("use `Key::Escape`"),
        );
        assert_err(
            r#"view V { on_key Key::Char("ArrowDown") {} }"#,
            "`Key::Char` needs one printable character",
            Some("use `Key::ArrowDown`"),
        );
        assert_err(
            r#"view V { on_key Key::Char("") {} }"#,
            "`Key::Char` needs one printable character",
            Some("write one character, e.g. `Key::Char(\"j\")`"),
        );
        assert_err(
            r#"view V { on_key Key::Char("ab") {} }"#,
            "`Key::Char` needs one printable character",
            Some("write one character, e.g. `Key::Char(\"j\")`"),
        );
        assert_err(
            r#"view V(s: String) { on_key Key::Char(s) {} }"#,
            "`Key::Char` needs one printable character",
            Some("write one character, e.g. `Key::Char(\"j\")`"),
        );
        assert_err(
            r#"view V { on_key Key::Unknown {} }"#,
            "`on_key` requires a `Key::*` value",
            None,
        );
        assert_err(
            r#"enum E { A } view V { on_key E::A {} }"#,
            "`on_key` requires a `Key::*` value",
            None,
        );
        assert_err(
            r#"view V { on_key Key {} }"#,
            "`on_key` requires a `Key::*` value",
            None,
        );

        // Modifier validation and combination diagnostics.
        assert_err(
            r#"view V { on_key Key::Char("j") with [] {} }"#,
            "`with` modifier list cannot be empty",
            Some("omit `with [...]` for an unmodified key"),
        );
        assert_err(
            r#"view V { on_key Key::Char("j") with [Key::Enter] {} }"#,
            "`with` expects `KeyMod::Ctrl`, `KeyMod::Alt`, `KeyMod::Shift`, or `KeyMod::Meta`",
            None,
        );
        assert_err(
            r#"view V { on_key Key::Char("j") with [KeyMod::Ctrl, KeyMod::Ctrl] {} }"#,
            "duplicate modifier `KeyMod::Ctrl`",
            None,
        );
        assert_err(
            r#"view V { on_key Key::Char("j") with [KeyMod::Alt] {} }"#,
            "`KeyMod::Alt` cannot be combined with `Key::Char`",
            Some("`Alt` changes the typed character on some keyboards"),
        );
        assert_err(
            r#"view V { on_key Key::Char("j") with [KeyMod::Shift] {} }"#,
            "`KeyMod::Shift` cannot be combined with `Key::Char`",
            Some("write the shifted character, e.g. `Key::Char(\"J\")`"),
        );
        assert_err(
            r#"view V { on_key Key::Tab {} }"#,
            "`Key::Tab` requires `KeyMod::Ctrl`, `KeyMod::Alt`, or `KeyMod::Meta`",
            Some("`Tab` moves keyboard focus; add a modifier"),
        );
        assert_err(
            r#"view V { on_key Key::Tab with [KeyMod::Shift] {} }"#,
            "`Key::Tab` requires `KeyMod::Ctrl`, `KeyMod::Alt`, or `KeyMod::Meta`",
            Some("`Tab` moves keyboard focus; add a modifier"),
        );
        assert_err(
            r#"view V { on_key Key::Char("j") { _ => } }"#,
            "`on_key` does not take a block parameter",
            None,
        );

        // Direct placement checks.
        for (src, parent) in [
            (r#"view V { P { on_key Key::Char("j") {} } }"#, "P"),
            (r#"view V { Span { on_key Key::Char("j") {} } }"#, "Span"),
            (r#"view V { H1 { on_key Key::Char("j") {} } }"#, "H1"),
            (r#"view V { Pre { on_key Key::Char("j") {} } }"#, "Pre"),
            (r#"view V { Kbd { on_key Key::Char("j") {} } }"#, "Kbd"),
            (
                r#"view V { Strong { on_key Key::Char("j") {} } }"#,
                "Strong",
            ),
            (r#"view V { Code { on_key Key::Char("j") {} } }"#, "Code"),
            (
                r#"view V { Button(on_click: {}) { on_key Key::Char("j") {} } }"#,
                "Button",
            ),
            (
                r#"view V { Link(href: "https://a.example") { on_key Key::Char("j") {} } }"#,
                "Link",
            ),
            (r#"view V { Label { on_key Key::Char("j") {} } }"#, "Label"),
            (
                r#"view V { Select(value: "a", aria_label: "S", on_change: { _ => }) { on_key Key::Char("j") {} } }"#,
                "Select",
            ),
            (r#"view V { Table { on_key Key::Char("j") {} } }"#, "Table"),
            (
                r#"view V { Table { Thead { on_key Key::Char("j") {} } } }"#,
                "Thead",
            ),
            (
                r#"view V { Table { Tbody { on_key Key::Char("j") {} } } }"#,
                "Tbody",
            ),
            (
                r#"view V { Table { Tbody { Tr { on_key Key::Char("j") {} } } } }"#,
                "Tr",
            ),
            (r#"view V { Ul { on_key Key::Char("j") {} } }"#, "Ul"),
            (r#"view V { Ol { on_key Key::Char("j") {} } }"#, "Ol"),
        ] {
            assert_err(
                src,
                &format!("`on_key` cannot appear inside `{parent}`"),
                Some("place `on_key` in a view body or block container"),
            );
        }
        assert_err(
            r#"view V(xs: [String]) { xs.each(key: { x => x }) { _ => on_key Key::Char("j") {} } }"#,
            "`on_key` cannot appear inside a loop",
            None,
        );
        assert_err(
            r#"view Home { P("hi") } route "/" to Home { when Route::Loading { on_key Key::Char("j") {} } }"#,
            "`on_key` cannot appear in a route fallback block",
            None,
        );
        assert_err(
            r#"synced entity Item { name: String } policy Item { allow [Action::Read] for Public } view Detail(item: Item) { P(item.name) } route "/i/:item" to Detail(item: Item) { when Route::NotFound { on_key Key::Char("j") {} } }"#,
            "`on_key` cannot appear in a route fallback block",
            None,
        );
        assert_err(
            r#"view V { Dialog(aria_label: "D", on_close: {}) { on_key Key::Escape {} } }"#,
            "`on_key` for `Key::Escape` is not allowed inside `Dialog`",
            Some("the dialog's `on_close` handles Escape"),
        );
        assert_err(
            r#"view V { Dialog(aria_label: "D", on_close: {}) { on_key Key::Escape with [KeyMod::Ctrl] {} } }"#,
            "`on_key` for `Key::Escape` is not allowed inside `Dialog`",
            Some("the dialog's `on_close` handles Escape"),
        );

        // Transitive placement checks via ViewSummary.
        assert_err(
            r#"view Inner { on_key Key::Char("j") {} } view Mid { Inner } view V { P { Mid } }"#,
            "`on_key` cannot appear inside `P`",
            Some("place `on_key` in a view body or block container"),
        );
        assert_err(
            r#"view Inner { on_key Key::Char("j") {} } view Mid { Inner } view V { Button(on_click: {}) { Mid } }"#,
            "`on_key` cannot appear inside `Button`",
            Some("place `on_key` in a view body or block container"),
        );
        assert_err(
            r#"view Inner { on_key Key::Char("j") {} } view Mid { Inner } view V { Label { Mid } }"#,
            "`on_key` cannot appear inside `Label`",
            Some("place `on_key` in a view body or block container"),
        );
        assert_err(
            r#"view Inner { on_key Key::Char("j") {} } view Mid { Inner } view V(xs: [String]) { xs.each(key: { x => x }) { _ => Mid } }"#,
            "`on_key` cannot appear inside a loop",
            None,
        );
        assert_err(
            r#"view Inner { on_key Key::Char("j") {} } view Mid { Inner } view Home { P("hi") } route "/" to Home { when Route::Loading { Mid } }"#,
            "`on_key` cannot appear in a route fallback block",
            None,
        );
        assert_err(
            r#"view Inner { on_key Key::Escape {} } view Mid { Inner } view V { Dialog(aria_label: "D", on_close: {}) { Mid } }"#,
            "`on_key` for `Key::Escape` is not allowed inside `Dialog`",
            Some("the dialog's `on_close` handles Escape"),
        );

        // Scope & duplicate detection.
        assert_err(
            "view V {\n  on_key Key::Char(\"f\") with [KeyMod::Ctrl] {}\n  on_key Key::Char(\"f\") with [KeyMod::Ctrl] {}\n}",
            "duplicate `on_key` for `Ctrl+f` in this scope",
            None,
        );
        assert_err(
            "view V {\n  on_key Key::ArrowDown with [KeyMod::Shift, KeyMod::Ctrl] {}\n  Box {\n    on_key Key::ArrowDown with [KeyMod::Ctrl, KeyMod::Shift] {}\n  }\n}",
            "duplicate `on_key` for `Ctrl+Shift+ArrowDown` in this scope",
            None,
        );
        assert_err(
            "view V {\n  Dialog(aria_label: \"D\", on_close: {}) {\n    on_key Key::Char(\"j\") {}\n    Box {\n      on_key Key::Char(\"j\") {}\n    }\n  }\n}",
            "duplicate `on_key` for `j` in this scope",
            None,
        );
        assert_err(
            "view V(flag: Bool) {\n  if flag {\n    on_key Key::Char(\"j\") {}\n    on_key Key::Char(\"j\") {}\n  }\n}",
            "duplicate `on_key` for `j` in this scope",
            None,
        );
        assert_err(
            "view V(opt: Option<Int>) {\n  if Some(_) = opt {\n    on_key Key::Char(\"j\") {}\n    on_key Key::Char(\"j\") {}\n  }\n}",
            "duplicate `on_key` for `j` in this scope",
            None,
        );
        assert_err(
            "enum K {\n  A\n  B\n}\nview V(k: K) {\n  match k {\n    K::A {\n      on_key Key::Char(\"j\") {}\n      on_key Key::Char(\"j\") {}\n    }\n    K::B {\n      P(\"b\")\n    }\n  }\n}",
            "duplicate `on_key` for `j` in this scope",
            None,
        );
        assert_err(
            "view K {\n  on_key Key::Char(\"j\") {}\n}\nview V {\n  K\n  K\n}",
            "duplicate `on_key` for `j` in this scope",
            None,
        );
        assert_err(
            "view Inner {\n  on_key Key::Char(\"j\") {}\n}\nview Mid {\n  Box {\n    Inner\n  }\n}\nview V {\n  on_key Key::Char(\"j\") {}\n  Mid\n}",
            "duplicate `on_key` for `j` in this scope",
            None,
        );
        assert_err(
            "view K {\n  on_key Key::Char(\"j\") {}\n}\nview V {\n  Dialog(aria_label: \"D\", on_close: {}) {\n    on_key Key::Char(\"j\") {}\n    K\n  }\n}",
            "duplicate `on_key` for `j` in this scope",
            None,
        );
    }
}
