//! View checking: HTML5 nesting, display modes, accessibility, keying, `every`, and handlers.

use std::collections::HashSet;

use crate::ast::{self, CallArg, Expr, ExprKind, Stmt, StmtKind};
use crate::diag::{Diagnostic, did_you_mean, empty_parens_call_diag, empty_parens_variant_diag};
use crate::source::Span;
use crate::style;
use crate::tir::{TableRef, TirProgram, Ty};

use super::expr::{ContextKind, ExprChecker, is_entity_mutation_expr};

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
    pub view_params: HashSet<String>,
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
    let mut view_param_names = HashSet::new();
    for (pname, pty) in &params {
        view_param_names.insert(pname.clone());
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
    let ancestors = ViewAncestors {
        view_params: view_param_names,
        ..ViewAncestors::default()
    };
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
                    "`.each` is not allowed in route `loading` or `not_found` blocks",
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
                checker.bind_loop_var(k.param.name.clone(), elem_ty.clone(), k.param.span);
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
                    Some("write `collection.each(key: |item| item.<field>) do |item| ... end`"),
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
        StmtKind::Every {
            entity,
            components,
            scope,
            with_filters,
            without_filters,
            order,
            bindings,
            body,
        } => {
            check_every_stmt(
                checker,
                entity,
                components,
                scope.as_ref(),
                with_filters,
                without_filters,
                order.as_ref(),
                bindings,
                body,
                stmt.span,
                ancestors,
            );
        }
        StmtKind::PostfixIf { .. } => {
            checker.error(
                "postfix `if`/`unless` is not allowed in `view` bodies",
                stmt.span,
                Some("use the `when: <Bool>` guard prop on elements and child views"),
            );
        }
        StmtKind::Expr(expr) => {
            if is_entity_mutation_expr(expr, checker.tir) {
                checker.error(
                    "state mutations are not allowed directly in a `view` body",
                    stmt.span,
                    Some("move writes into an event handler (`on_click`, `on_input`, `on_submit`)"),
                );
                return;
            }
            match &expr.kind {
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
                        check_child_view_call(checker, target_idx, &[], None, expr.span);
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
                    let _ = checker.check_expr(expr, None);
                }
                ExprKind::Call {
                    callee,
                    args,
                    empty_parens,
                } => {
                    if let ExprKind::TypeRef(view_name) = &callee.kind
                        && let Some(&target_idx) = checker.tir.view_by_name.get(view_name)
                    {
                        check_child_view_call(checker, target_idx, args, *empty_parens, expr.span);
                        return;
                    }
                    let _ = checker.check_expr(expr, None);
                }
                _ => {
                    let _ = checker.check_expr(expr, None);
                }
            }
        }
        StmtKind::While { .. } => {
            checker.error(
                "`while` loops are not allowed in `view` bodies",
                stmt.span,
                Some("use `.each` or `every` to render repeated elements"),
            );
        }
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

#[allow(clippy::too_many_arguments)]
fn check_every_stmt(
    checker: &mut ExprChecker<'_, '_>,
    entity: &ast::Ident,
    components: &[ast::Ident],
    scope: Option<&Expr>,
    with_filters: &[ast::Ident],
    without_filters: &[ast::Ident],
    order: Option<&ast::EachKey>,
    bindings: &[ast::Ident],
    body: &ast::Block,
    span: Span,
    ancestors: &ViewAncestors,
) {
    if checker.kind == ContextKind::StaticRouteView {
        checker.error(
            "`every` is not allowed in route `loading` or `not_found` blocks",
            span,
            Some("keep `loading` and `not_found` static"),
        );
    }
    if ancestors.each_depth > 0 {
        checker.error(
            "`every` cannot be nested inside `.each` or another `every`",
            span,
            Some("hoist the query or flatten the iteration to prevent N+1 queries"),
        );
    }

    // 1. Resolve entity/scope target.
    let (entity_ty, target_ref, expected_scope) =
        if let Some(&s_idx) = checker.tir.scope_by_name.get(&entity.name) {
            checker.record_direct_table_read(TableRef::Scope(s_idx));
            (Ty::Scope(s_idx), Some(TableRef::Scope(s_idx)), None)
        } else if let Some(&e_idx) = checker.tir.entity_by_name.get(&entity.name) {
            let tier = checker.tir.entities[e_idx].tier;
            let sc = checker.tir.entities[e_idx].scope;
            if tier == ast::StorageTier::Server {
                checker.error(
                    format!("cannot iterate `server entity {}` in a `view`", entity.name),
                    entity.span,
                    Some("server entities are restricted to server-side `policy` and `predicate`"),
                );
            }
            checker.record_direct_table_read(TableRef::Entity(e_idx));
            (Ty::Entity(e_idx), Some(TableRef::Entity(e_idx)), sc)
        } else {
            checker.error(
                format!(
                    "`every` first type `{}` must be a `scope` or `synced entity`",
                    entity.name
                ),
                entity.span,
                None,
            );
            (Ty::Error, None, None)
        };

    // 2. Validate `in: scope_expr`.
    match (expected_scope, scope) {
        (Some(sc_idx), Some(sc_expr)) => {
            if !is_valid_every_scope_expr(sc_expr, &ancestors.view_params) {
                checker.error(
                    "`every` `in:` expression must reference a view parameter, parameter field, or top-level constant",
                    sc_expr.span,
                    Some("pass the view's `Scope` parameter or a constant so queries stay statically shreddable"),
                );
            }
            let sc_ty = checker.check_expr(sc_expr, Some(&Ty::Scope(sc_idx)));
            let ok = sc_ty == Ty::Scope(sc_idx) || sc_ty == Ty::Id(TableRef::Scope(sc_idx));
            if !sc_ty.is_error() && !ok {
                let sc_name = checker.tir.scopes[sc_idx].name.clone();
                checker.error(
                    format!(
                        "`every` `in:` has type `{}`, expected `{sc_name}`",
                        sc_ty.display(checker.tir)
                    ),
                    sc_expr.span,
                    None,
                );
            }
        }
        (Some(sc_idx), None) => {
            let sc_name = checker.tir.scopes[sc_idx].name.clone();
            checker.error(
                format!(
                    "scoped entity `{}` in `every` requires `in: <{sc_name}>`",
                    entity.name
                ),
                span,
                Some(&format!("add `, in: <{sc_name}>` to the `every` header")),
            );
        }
        (None, Some(sc_expr)) if target_ref.is_some() => {
            checker.error(
                format!(
                    "`{}` is not a scoped entity and cannot take `in:` in `every`",
                    entity.name
                ),
                sc_expr.span,
                None,
            );
        }
        _ => {}
    }

    // 3. Validate positional components.
    let mut comp_tys = Vec::new();
    let mut seen_comps = HashSet::new();
    for c in components {
        let Some(&c_idx) = checker.tir.component_by_name.get(&c.name) else {
            checker.error(
                format!(
                    "`every` positional type `{}` must be a `synced component`",
                    c.name
                ),
                c.span,
                Some("use `with:` / `without:` for tags"),
            );
            comp_tys.push(Ty::Error);
            continue;
        };
        if !seen_comps.insert(c_idx) {
            checker.error(
                format!("duplicate component `{}` in `every`", c.name),
                c.span,
                None,
            );
        }
        let (comp_tier, comp_target) = (
            checker.tir.components[c_idx].tier,
            checker.tir.components[c_idx].target,
        );
        if comp_tier == ast::StorageTier::Server {
            checker.error(
                format!("cannot read `server component {}` in `every`", c.name),
                c.span,
                Some("server components cannot cross into client views"),
            );
        }
        if let Some(tref) = target_ref
            && comp_target != tref
        {
            let msg = format!(
                "component `{}` targets `{}`, not `{}`",
                c.name,
                checker.tir.table_name(comp_target),
                checker.tir.table_name(tref)
            );
            checker.error(msg, c.span, None);
        }
        checker.record_direct_table_read(TableRef::Component(c_idx));
        comp_tys.push(Ty::Component(c_idx));
    }

    // 4. Validate `with:` and `without:` filters.
    let mut with_refs = HashSet::new();
    let mut without_refs = HashSet::new();
    for (is_with, filters) in [(true, with_filters), (false, without_filters)] {
        let clause = if is_with { "with" } else { "without" };
        for f in filters {
            let fref = if let Some(&c_idx) = checker.tir.component_by_name.get(&f.name) {
                let (comp_tier, comp_target) = (
                    checker.tir.components[c_idx].tier,
                    checker.tir.components[c_idx].target,
                );
                if comp_tier == ast::StorageTier::Server {
                    checker.error(
                        format!("cannot filter by `server component {}` in `every`", f.name),
                        f.span,
                        Some("server components cannot cross into client views"),
                    );
                }
                if let Some(tref) = target_ref
                    && comp_target != tref
                {
                    let msg = format!(
                        "component `{}` targets `{}`, not `{}`",
                        f.name,
                        checker.tir.table_name(comp_target),
                        checker.tir.table_name(tref)
                    );
                    checker.error(msg, f.span, None);
                }
                if seen_comps.contains(&c_idx) {
                    checker.error(
                        format!(
                            "positional component `{}` cannot also appear in `{clause}:`",
                            f.name
                        ),
                        f.span,
                        None,
                    );
                }
                checker.record_direct_table_read(TableRef::Component(c_idx));
                Some(TableRef::Component(c_idx))
            } else if let Some(&t_idx) = checker.tir.tag_by_name.get(&f.name) {
                let tag_target = checker.tir.tags[t_idx].target;
                if let Some(tref) = target_ref
                    && tag_target != tref
                {
                    let msg = format!(
                        "tag `{}` targets `{}`, not `{}`",
                        f.name,
                        checker.tir.table_name(tag_target),
                        checker.tir.table_name(tref)
                    );
                    checker.error(msg, f.span, None);
                }
                checker.record_direct_table_read(TableRef::Tag(t_idx));
                Some(TableRef::Tag(t_idx))
            } else {
                checker.error(
                    format!("unknown tag or component `{}` in `{clause}:`", f.name),
                    f.span,
                    None,
                );
                None
            };

            if let Some(r) = fref {
                let set = if is_with {
                    &mut with_refs
                } else {
                    &mut without_refs
                };
                if !set.insert(r) {
                    checker.error(
                        format!("duplicate `{}` in `{clause}:`", f.name),
                        f.span,
                        None,
                    );
                }
                let other = if is_with { &without_refs } else { &with_refs };
                if other.contains(&r) {
                    checker.error(
                        format!(
                            "contradictory `with:` and `without:` filter on `{}`",
                            f.name
                        ),
                        f.span,
                        None,
                    );
                }
            }
        }
    }

    // 5. Validate `order: |e| key_expr` in its own scope (popped before `do |e, ...|`).
    if let Some(ord) = order {
        checker.push_scope();
        checker.bind_loop_var(ord.param.name.clone(), entity_ty.clone(), ord.param.span);
        let kty = checker.check_expr(&ord.expr, None);
        checker.pop_scope();
        if !kty.is_sortable_type(checker.tir) {
            checker.error(
                format!(
                    "cannot order `every` by expression of type `{}`",
                    kty.display(checker.tir)
                ),
                ord.expr.span,
                None,
            );
        }
    }

    // 6. Validate binding count and check body.
    let expected_bindings = 1 + components.len();
    if bindings.len() != expected_bindings {
        checker.error(
            format!(
                "`every` expects {expected_bindings} block parameter(s), found {}",
                bindings.len()
            ),
            span,
            Some("bind the entity followed by one parameter per positional component"),
        );
    }

    let mut next_anc = ancestors.clone();
    next_anc.each_depth += 1;
    checker.push_scope();
    checker.in_view_each_depth += 1;
    if let Some(first) = bindings.first() {
        checker.bind_loop_var(first.name.clone(), entity_ty, first.span);
    }
    for (b, cty) in bindings.iter().skip(1).zip(comp_tys) {
        checker.bind_loop_var(b.name.clone(), cty, b.span);
    }
    check_view_block(checker, body, &next_anc);
    checker.in_view_each_depth -= 1;
    checker.pop_scope();
}

fn is_valid_every_scope_expr(expr: &Expr, view_params: &HashSet<String>) -> bool {
    match &expr.kind {
        ExprKind::Var(name) => view_params.contains(name),
        ExprKind::Const(_) => true,
        ExprKind::Field { target, .. } => is_valid_every_scope_expr(target, view_params),
        _ => false,
    }
}

fn check_child_view_call(
    checker: &mut ExprChecker<'_, '_>,
    target_idx: usize,
    args: &[CallArg],
    empty_parens: Option<Span>,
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
    if expected.is_empty()
        && let Some(ep) = empty_parens
    {
        checker.errors.push(empty_parens_call_diag(&vname, ep));
        return;
    }
    checker.check_call_args_against(&vname, &expected, &regular_args, span);
    checker.check_no_handle_args(&vname, &regular_args);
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
        checker.error(
            format!("unknown view element `{}`", name.name),
            name.span,
            Some("use a built-in semantic HTML5 or layout element"),
        );
        return;
    };

    // 1. HTML5 content-model nesting validation.
    let el = name.name.as_str();
    if el == "P" && ancestors.in_p {
        checker.error(
            "`P` cannot be nested inside `P`",
            name.span,
            Some("use `Span` inside `P` or sibling `P` elements"),
        );
    } else if is_block_or_layout(el) && (ancestors.in_p || ancestors.in_span) {
        let parent = if ancestors.in_p { "P" } else { "Span" };
        checker.error(
            format!("block element `{el}` cannot appear inside `{parent}`"),
            name.span,
            Some("use a container such as `Column`, `Row`, or `Section` instead"),
        );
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
    let mut has_grid = el == "Grid";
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
                    } else {
                        validate_align_value(checker, "align", &arg.value);
                    }
                }
                "justify" => {
                    if kind != ElemKind::Container {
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
                    validate_align_value(checker, "align_self", &arg.value);
                }
                "grow" => match arg.value.kind {
                    ExprKind::Int(n) if n >= 0 => {}
                    _ => checker.error(
                        "`grow` requires a non-negative integer literal",
                        arg.value.span,
                        None,
                    ),
                },
                "width" | "height" | "min_height" | "max_width" | "pad" | "font_size" | "size"
                | "weight" | "ink" | "text_align" | "align_text" => {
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
                "value" | "placeholder" => {
                    if !matches!(el, "Input" | "TextArea") {
                        checker.error(
                            format!("`{}` is only valid on `Input` and `TextArea`", key.name),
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
                    if el != "Link" {
                        checker.error("`to` is only valid on `Link`", key.span, None);
                    }
                    let ty = checker.check_expr(&arg.value, Some(&Ty::RouteTarget));
                    if !ty.is_error() && ty != Ty::RouteTarget {
                        checker.error(
                            format!(
                                "`Link` `to:` expects `Routes.<View>(...)`, found `{}`",
                                ty.display(checker.tir)
                            ),
                            arg.value.span,
                            Some("pass a typed `Routes.<ViewName>(...)` value"),
                        );
                    }
                }
                "on_click" | "on_focus" | "on_submit" | "on_input" => {
                    if key.name == "on_submit" && el != "Form" {
                        checker.error("`on_submit` is only valid on `Form`", key.span, None);
                    }
                    if key.name == "on_input" && !matches!(el, "Input" | "TextArea") {
                        checker.error(
                            "`on_input` is only valid on `Input` and `TextArea`",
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
            // Positional `Layout::*` enum or direct text argument.
            if let ExprKind::EnumVariant {
                enum_name,
                variant,
                args: v_args,
                empty_parens: v_ep,
            } = &arg.value.kind
                && enum_name.name == "Layout"
            {
                if !matches!(variant.name.as_str(), "Row" | "Column" | "Wrap" | "Grid") {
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
                            format!("`Layout::{}` takes no arguments", variant.name),
                            arg.value.span,
                            None,
                        );
                    }
                    if kind != ElemKind::Container {
                        checker.error(
                            format!("layout mode `Layout::{}` is not valid on `{el}`", variant.name),
                            arg.value.span,
                            Some("only container elements support `Layout::Row`, `Layout::Column`, `Layout::Wrap`, or `Layout::Grid`"),
                        );
                    } else if variant.name == "Grid" {
                        has_grid = true;
                    }
                }
                continue;
            }

            // Teaching hints for removed 0.1 bareword flags when not referring to a local variable.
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
                        Some(&format!("use `{variant}` instead")),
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
                        Some("use string interpolation `\"#{val}\"` or `.to_s`"),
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
            "`columns` is only valid with `Layout::Grid`",
            cols_span,
            Some("add `Layout::Grid` or use `Grid(columns: ...)`"),
        );
    }
    if has_positional_text && body.is_some() {
        checker.error(
            format!("`{el}` cannot have both a direct text argument and a `do ... end` body"),
            span,
            Some("keep either the direct text argument or the `do ... end` body"),
        );
    }
    let missing_label =
        matches!(el, "Input" | "TextArea") && !has_label_prop && !ancestors.in_label;
    let missing_to = el == "Link" && !has_to_prop;
    if missing_label {
        checker.error(
            format!("`{el}` requires a `label:` prop or an enclosing `Label` element"),
            name.span,
            Some("add `label: \"...\"` for accessibility"),
        );
    }
    if missing_to {
        checker.error(
            "`Link` requires a `to: Routes.<View>(...)` argument",
            name.span,
            None,
        );
    }
    if let Some(ep) = empty_parens
        && !missing_label
        && !missing_to
    {
        checker.errors.push(empty_parens_call_diag(el, ep));
    }

    // 4. Recurse into element body with updated ancestor flags.
    if let Some(blk) = body {
        let mut next = ancestors.clone();
        if el == "P" {
            next.in_p = true;
        }
        if el == "Span" {
            next.in_span = true;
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
        checker.push_scope();
        check_view_block(checker, blk, &next);
        checker.pop_scope();
    }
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
        ExprKind::Call {
            callee,
            args,
            empty_parens,
        } => {
            if let ExprKind::TypeRef(name) = &callee.kind {
                let Some(&idx) = checker.tir.styles.style_by_name.get(name) else {
                    checker.error(format!("unknown style `{name}`"), callee.span, None);
                    return;
                };
                let params = checker.tir.styles.styles[idx].params.clone();
                if params.is_empty()
                    && let Some(ep) = empty_parens
                {
                    checker.errors.push(empty_parens_call_diag(name, *ep));
                    return;
                }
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
        "Main" | "Header" | "Nav" | "Section" | "Article" | "Aside" | "Footer" | "Form"
        | "Label" | "Button" | "Link" | "Column" | "Row" | "Wrap" | "Grid" | "Box" => {
            Some(ElemKind::Container)
        }
        "H1" | "H2" | "H3" | "H4" | "H5" | "H6" | "P" | "Span" => Some(ElemKind::Text),
        "Input" | "TextArea" | "Spacer" => Some(ElemKind::Void),
        _ => None,
    }
}

fn accepts_direct_text(name: &str) -> bool {
    matches!(
        name,
        "H1" | "H2" | "H3" | "H4" | "H5" | "H6" | "P" | "Span" | "Button" | "Link"
    )
}

fn is_interactive(name: &str) -> bool {
    matches!(name, "Button" | "Link" | "Input" | "TextArea")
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
    )
}

#[derive(Clone, Copy, Default, PartialEq, Eq)]
struct ViewSummary {
    has_p: bool,
    has_block: bool,
    has_form: bool,
    has_label: bool,
    has_interactive: bool,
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
        self.has_n_plus_one |= other.has_n_plus_one;
        *self != before
    }
}

struct ChildCallSite {
    target_idx: usize,
    span: Span,
    in_p: bool,
    in_span: bool,
    in_form: bool,
    in_label: bool,
    in_interactive: bool,
    in_each: bool,
}

fn scan_view_block(
    tir: &TirProgram,
    block: &ast::Block,
    anc: &ViewAncestors,
    summary: &mut ViewSummary,
    calls: &mut Vec<ChildCallSite>,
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
                if let Some(b) = body {
                    let mut next = anc.clone();
                    if el == "P" {
                        next.in_p = true;
                    }
                    if el == "Span" {
                        next.in_span = true;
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
                    scan_view_block(tir, b, &next, summary, calls);
                }
            }
            StmtKind::Each { body, .. } => {
                let mut next = anc.clone();
                next.each_depth += 1;
                scan_view_block(tir, body, &next, summary, calls);
            }
            StmtKind::Every { body, .. } => {
                summary.has_n_plus_one = true;
                let mut next = anc.clone();
                next.each_depth += 1;
                scan_view_block(tir, body, &next, summary, calls);
            }
            StmtKind::Expr(expr) => match &expr.kind {
                ExprKind::If {
                    then_block,
                    else_block,
                    ..
                } => {
                    scan_view_block(tir, then_block, anc, summary, calls);
                    if let Some(eb) = else_block {
                        scan_view_block(tir, eb, anc, summary, calls);
                    }
                }
                ExprKind::Case {
                    arms, else_block, ..
                } => {
                    for arm in arms {
                        scan_view_block(tir, &arm.body, anc, summary, calls);
                    }
                    if let Some(eb) = else_block {
                        scan_view_block(tir, eb, anc, summary, calls);
                    }
                }
                ExprKind::TypeRef(vname) => {
                    if let Some(&target_idx) = tir.view_by_name.get(vname) {
                        calls.push(ChildCallSite {
                            target_idx,
                            span: expr.span,
                            in_p: anc.in_p,
                            in_span: anc.in_span,
                            in_form: anc.in_form,
                            in_label: anc.in_label,
                            in_interactive: anc.in_interactive,
                            in_each: anc.each_depth > 0,
                        });
                    }
                }
                ExprKind::Call { callee, .. } => {
                    if let ExprKind::TypeRef(vname) = &callee.kind
                        && let Some(&target_idx) = tir.view_by_name.get(vname)
                    {
                        calls.push(ChildCallSite {
                            target_idx,
                            span: expr.span,
                            in_p: anc.in_p,
                            in_span: anc.in_span,
                            in_form: anc.in_form,
                            in_label: anc.in_label,
                            in_interactive: anc.in_interactive,
                            in_each: anc.each_depth > 0,
                        });
                    }
                }
                _ => {}
            },
            _ => {}
        }
    }
}

/// Propagates HTML5 nesting and N+1 checks across child view calls.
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
    let mut all_calls: Vec<ChildCallSite> = Vec::new();
    for item in items {
        if let ast::ItemKind::View(v) = &item.kind
            && let Some(&idx) = tir.view_by_name.get(&v.name.name)
        {
            let mut sum = ViewSummary {
                has_n_plus_one: !tir.views[idx].called_queries.is_empty()
                    || tir.views[idx]
                        .called_derives
                        .iter()
                        .any(|&d| tir.derives[d].kind == crate::tir::DeriveKind::Relational),
                ..ViewSummary::default()
            };
            let anc = ViewAncestors::default();
            scan_view_block(tir, &v.body, &anc, &mut sum, &mut all_calls);
            summaries[idx] = sum;
        }
    }
    // Fixed-point propagation across `called_views`.
    loop {
        let mut changed = false;
        for i in 0..n {
            for &callee in &tir.views[i].called_views {
                let sub = summaries[callee];
                if summaries[i].merge(sub) {
                    changed = true;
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
        if call.in_p && s.has_p {
            errors.push(
                Diagnostic::new(
                    format!("child view `{vname}` renders `P` inside `P`"),
                    call.span,
                )
                .label("use `Span` inside `P` or move the child view outside `P`"),
            );
        } else if (call.in_p || call.in_span) && s.has_block {
            let parent = if call.in_p { "P" } else { "Span" };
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
                    format!("child view `{vname}` runs a query, relational derive, or `every` inside `.each` or `every`"),
                    call.span,
                )
                .label("hoist queries and relational derives outside `.each`/`every` to prevent N+1 queries"),
            );
        }
    }
}
