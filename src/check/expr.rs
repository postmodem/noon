//! Expression, statement, query, and pattern checker with visibility and purity enforcement.

use std::collections::{HashMap, HashSet};

use crate::ast::{
    self, AssignOp, AssignTarget, BinaryOp, CallArg, Expr, ExprKind, Pattern, PatternBinding,
    PatternKind, QueryExpr, QueryStage, Stmt, StmtKind, UnaryOp,
};
use crate::diag::{Diagnostic, did_you_mean};
use crate::source::Span;
use crate::tir::*;

use super::view::{ViewAncestors, check_view_block};

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum ContextKind {
    Const,
    Predicate,
    Policy,
    DeriveRelational,
    DeriveCompute,
    Query,
    Def,
    LocalDef,
    Mutation,
    View,
    StaticRouteView,
    Handler,
}

impl ContextKind {
    fn allows_server_reads(self) -> bool {
        matches!(self, ContextKind::Policy | ContextKind::Predicate)
    }

    fn allows_local_reads(self) -> bool {
        matches!(
            self,
            ContextKind::LocalDef
                | ContextKind::DeriveCompute
                | ContextKind::DeriveRelational
                | ContextKind::View
                | ContextKind::StaticRouteView
                | ContextKind::Handler
        )
    }

    fn allows_local_writes(self) -> bool {
        matches!(self, ContextKind::LocalDef | ContextKind::Handler)
    }

    fn allows_db_reads(self) -> bool {
        matches!(
            self,
            ContextKind::Predicate
                | ContextKind::Policy
                | ContextKind::DeriveRelational
                | ContextKind::DeriveCompute
                | ContextKind::Query
                | ContextKind::Mutation
                | ContextKind::View
        )
    }

    fn allows_db_writes(self) -> bool {
        matches!(self, ContextKind::Mutation)
    }

    fn allows_boundary_constructors(self) -> bool {
        matches!(self, ContextKind::Handler)
    }

    fn stamped_as_server_field(self) -> bool {
        matches!(
            self,
            ContextKind::View | ContextKind::DeriveCompute | ContextKind::Handler
        )
    }
}

#[derive(Clone, Debug)]
struct LocalBinding {
    ty: Ty,
    span: Span,
    read_only: bool,
    is_param: bool,
    used: bool,
    mutated: bool,
}

pub(crate) struct ExprChecker<'a, 'e> {
    pub tir: &'a mut TirProgram,
    pub kind: ContextKind,
    pub errors: &'e mut Vec<Diagnostic>,
    scopes: Vec<HashMap<String, LocalBinding>>,
    pub expected_return: Option<Ty>,
    in_loop: bool,
    pub in_view_each_depth: usize,
    pub read_tables: HashSet<TableRef>,
    pub called_predicates: Vec<(usize, Span)>,
    pub called_views: HashSet<usize>,
    pub called_derives: HashSet<usize>,
    pub called_queries: HashSet<usize>,
}

impl<'a, 'e> ExprChecker<'a, 'e> {
    pub fn new(
        tir: &'a mut TirProgram,
        kind: ContextKind,
        errors: &'e mut Vec<Diagnostic>,
    ) -> ExprChecker<'a, 'e> {
        ExprChecker {
            tir,
            kind,
            errors,
            scopes: vec![HashMap::new()],
            expected_return: None,
            in_loop: false,
            in_view_each_depth: 0,
            read_tables: HashSet::new(),
            called_predicates: Vec::new(),
            called_views: HashSet::new(),
            called_derives: HashSet::new(),
            called_queries: HashSet::new(),
        }
    }

    pub fn error(&mut self, msg: impl Into<String>, span: Span, label: Option<&str>) {
        let mut d = Diagnostic::new(msg, span);
        if let Some(l) = label {
            d = d.label(l);
        }
        self.errors.push(d);
    }

    pub fn push_scope(&mut self) {
        self.scopes.push(HashMap::new());
    }

    pub fn pop_scope(&mut self) {
        if let Some(scope) = self.scopes.pop() {
            let live: Vec<String> = self
                .scopes
                .iter()
                .flat_map(|s| s.keys().cloned())
                .chain(scope.iter().filter(|(_, b)| b.used).map(|(k, _)| k.clone()))
                .collect();
            for (name, binding) in &scope {
                if !binding.is_param {
                    self.tir.local_mutated.insert(binding.span, binding.mutated);
                    if !binding.used && !name.starts_with('_') {
                        let hint = did_you_mean(name, live.iter().map(String::as_str), 2)
                            .map(|s| format!("did you mean `{s}`?"));
                        let mut d =
                            Diagnostic::new(format!("unused variable `{name}`"), binding.span);
                        if let Some(h) = hint {
                            d = d.label(h);
                        } else {
                            d = d.label("prefix with `_` if intentionally unused");
                        }
                        self.errors.push(d);
                    }
                }
            }
        }
    }

    pub fn finish_scope_checks(&mut self) {
        while !self.scopes.is_empty() {
            self.pop_scope();
        }
    }

    pub fn bind_param(&mut self, name: String, ty: Ty, span: Span) {
        self.scopes.last_mut().unwrap().insert(
            name,
            LocalBinding {
                ty,
                span,
                read_only: true,
                is_param: true,
                used: true,
                mutated: false,
            },
        );
    }

    pub fn bind_loop_var(&mut self, name: String, ty: Ty, span: Span) {
        if self.lookup_any(&name).is_some() {
            self.error(
                format!("cannot shadow `{name}`"),
                span,
                Some("choose a distinct binding name"),
            );
            return;
        }
        self.scopes.last_mut().unwrap().insert(
            name,
            LocalBinding {
                ty,
                span,
                read_only: true,
                is_param: true,
                used: true,
                mutated: false,
            },
        );
    }

    fn bind_pattern_var(&mut self, name: String, ty: Ty, span: Span) {
        if self.lookup_any(&name).is_some() {
            self.error(
                format!("cannot shadow `{name}`"),
                span,
                Some("choose a distinct binding name"),
            );
            return;
        }
        self.scopes.last_mut().unwrap().insert(
            name,
            LocalBinding {
                ty,
                span,
                read_only: true,
                is_param: false,
                used: false,
                mutated: false,
            },
        );
    }

    fn lookup_any(&self, name: &str) -> Option<(usize, &LocalBinding)> {
        for (i, scope) in self.scopes.iter().enumerate().rev() {
            if let Some(b) = scope.get(name) {
                return Some((i, b));
            }
        }
        None
    }

    fn lookup_mut(&mut self, name: &str) -> Option<&mut LocalBinding> {
        for scope in self.scopes.iter_mut().rev() {
            if let Some(b) = scope.get_mut(name) {
                return Some(b);
            }
        }
        None
    }

    fn all_visible_names(&self) -> Vec<String> {
        self.scopes.iter().flat_map(|s| s.keys().cloned()).collect()
    }

    pub fn check_block(&mut self, block: &ast::Block, expected: Option<&Ty>) -> Ty {
        let mut last_ty = Ty::Unit;
        let len = block.stmts.len();
        for (i, stmt) in block.stmts.iter().enumerate() {
            let is_last = i + 1 == len;
            last_ty = if is_last {
                self.check_stmt_with_expected(stmt, expected)
            } else {
                self.check_stmt(stmt)
            };
        }
        last_ty
    }

    pub fn check_stmt(&mut self, stmt: &Stmt) -> Ty {
        self.check_stmt_with_expected(stmt, None)
    }

    fn check_stmt_with_expected(&mut self, stmt: &Stmt, expected: Option<&Ty>) -> Ty {
        match &stmt.kind {
            StmtKind::Assign {
                target,
                ty,
                op,
                value,
            } => {
                self.check_assign(target, ty.as_ref(), *op, value, stmt.span);
                Ty::Unit
            }
            StmtKind::Return(opt) => {
                if matches!(
                    self.kind,
                    ContextKind::View | ContextKind::StaticRouteView | ContextKind::Policy
                ) {
                    self.error("`return` is not allowed here", stmt.span, None);
                    return Ty::Unit;
                }
                let exp = self.expected_return.clone();
                let got = match opt {
                    Some(e) => self.check_expr(e, exp.as_ref()),
                    None => Ty::Unit,
                };
                if let Some(e) = exp
                    && !e.is_error()
                    && !got.is_error()
                    && got != e
                {
                    self.error(
                        format!(
                            "`return` value has type `{}`, expected `{}`",
                            got.display(self.tir),
                            e.display(self.tir)
                        ),
                        stmt.span,
                        None,
                    );
                }
                Ty::Unit
            }
            StmtKind::Break | StmtKind::Continue => {
                if !self.in_loop {
                    self.error("`break`/`continue` outside loop", stmt.span, None);
                }
                Ty::Unit
            }
            StmtKind::While { cond, body } => {
                if self.kind == ContextKind::Mutation {
                    self.error(
                        "`while` loops are not allowed in `mutation`",
                        stmt.span,
                        Some("use bounded `each` over a finite list instead"),
                    );
                }
                let cty = self.check_expr(cond, Some(&Ty::Bool));
                if !cty.is_error() && cty != Ty::Bool {
                    self.error(
                        format!(
                            "`while` condition has type `{}`, expected `Bool`",
                            cty.display(self.tir)
                        ),
                        cond.span,
                        None,
                    );
                }
                let prev = self.in_loop;
                self.in_loop = true;
                self.push_scope();
                self.check_block(body, None);
                self.pop_scope();
                self.in_loop = prev;
                Ty::Unit
            }
            StmtKind::Each {
                collection,
                key,
                binding,
                body,
            } => {
                if let Some(k) = key {
                    self.error(
                        "`key:` on `each` is only valid inside a `view`",
                        k.span,
                        Some("remove the `key:` clause outside views"),
                    );
                }
                let coll_ty = self.check_expr(collection, None);
                let elem_ty = match coll_ty {
                    Ty::List(inner) => *inner,
                    Ty::Error => Ty::Error,
                    other => {
                        self.error(
                            format!(
                                "`each` requires a list `[T]`, found `{}`",
                                other.display(self.tir)
                            ),
                            collection.span,
                            None,
                        );
                        Ty::Error
                    }
                };
                let prev = self.in_loop;
                self.in_loop = true;
                self.push_scope();
                self.bind_loop_var(binding.name.clone(), elem_ty, binding.span);
                self.check_block(body, None);
                self.pop_scope();
                self.in_loop = prev;
                Ty::Unit
            }
            StmtKind::Spawn {
                target,
                args,
                scope,
            } => {
                self.check_spawn(target, args, scope.as_ref(), stmt.span);
                Ty::Unit
            }
            StmtKind::Update { target, args } => {
                self.check_update(target, args, stmt.span);
                Ty::Unit
            }
            StmtKind::Despawn { target } => {
                self.check_despawn(target, stmt.span);
                Ty::Unit
            }
            StmtKind::SetComponent {
                component,
                target,
                args,
            } => {
                self.check_set_component(component, target, args, stmt.span);
                Ty::Unit
            }
            StmtKind::Remove { item, target } => {
                self.check_remove(item, target, stmt.span);
                Ty::Unit
            }
            StmtKind::AddTag { tag, target } => {
                self.check_add_tag(tag, target, stmt.span);
                Ty::Unit
            }
            StmtKind::ClearTag { tag } => {
                self.check_clear_tag(tag, stmt.span);
                Ty::Unit
            }
            StmtKind::RunMutation { name, args } => {
                self.check_run_mutation(name, args, stmt.span);
                Ty::Unit
            }
            StmtKind::Navigate { target } => {
                if !self.kind.allows_local_writes() {
                    self.error(
                        "`navigate` is only allowed in event handlers and `local def`",
                        stmt.span,
                        None,
                    );
                }
                let ty = self.check_expr(target, Some(&Ty::RouteTarget));
                if !ty.is_error() && ty != Ty::RouteTarget {
                    self.error(
                        format!(
                            "`navigate` expects `Routes.<View>(...)`, found `{}`",
                            ty.display(self.tir)
                        ),
                        target.span,
                        None,
                    );
                }
                Ty::Unit
            }
            StmtKind::Element { .. } => {
                self.error(
                    "view element is only valid inside a `view`",
                    stmt.span,
                    None,
                );
                Ty::Unit
            }
            StmtKind::Expr(e) => self.check_expr(e, expected),
            StmtKind::Next | StmtKind::Every { .. } | StmtKind::PostfixIf { .. } => Ty::Unit,
        }
    }

    fn check_assign(
        &mut self,
        target: &AssignTarget,
        ann: Option<&ast::TypeExpr>,
        op: AssignOp,
        value: &Expr,
        span: Span,
    ) {
        match target {
            AssignTarget::Local(ident) => {
                let existing = self
                    .lookup_any(&ident.name)
                    .map(|(depth, b)| (depth, b.ty.clone(), b.read_only));
                let current_depth = self.scopes.len() - 1;

                if let Some((depth, existing_ty, read_only)) = existing {
                    if ann.is_some() {
                        self.error(
                            format!("cannot shadow `{}`", ident.name),
                            ident.span,
                            Some("omit the type annotation to reassign, or choose a new name"),
                        );
                        return;
                    }
                    if read_only {
                        self.error(
                            format!("cannot reassign read-only binding `{}`", ident.name),
                            ident.span,
                            Some("parameters and `each` loop bindings are read-only"),
                        );
                        return;
                    }
                    if depth < current_depth && op == AssignOp::Assign {
                        // Reassigning an outer mutable local is allowed; mark mutated.
                    }
                    let val_ty = self.check_expr(value, Some(&existing_ty));
                    if op != AssignOp::Assign {
                        self.check_compound_op(op, &existing_ty, &val_ty, span);
                    } else if !val_ty.is_error() && !existing_ty.is_error() && val_ty != existing_ty
                    {
                        self.error(
                            format!(
                                "cannot assign `{}` to `{}` of type `{}`",
                                val_ty.display(self.tir),
                                ident.name,
                                existing_ty.display(self.tir)
                            ),
                            value.span,
                            None,
                        );
                    }
                    if let Some(b) = self.lookup_mut(&ident.name) {
                        b.mutated = true;
                        b.used = true;
                    }
                } else {
                    if op != AssignOp::Assign {
                        self.error(
                            format!(
                                "cannot use compound assignment on undeclared variable `{}`",
                                ident.name
                            ),
                            ident.span,
                            Some("initialize it first with `=`"),
                        );
                        let _ = self.check_expr(value, None);
                        return;
                    }
                    let expected = ann.map(|t| super::resolve_type(self.tir, t, self.errors));
                    let val_ty = self.check_expr(value, expected.as_ref());
                    let final_ty = if let Some(exp) = expected {
                        if !exp.is_error() && !val_ty.is_error() && exp != val_ty {
                            self.error(
                                format!(
                                    "initializer for `{}` has type `{}`, expected `{}`",
                                    ident.name,
                                    val_ty.display(self.tir),
                                    exp.display(self.tir)
                                ),
                                value.span,
                                None,
                            );
                        }
                        exp
                    } else {
                        val_ty
                    };
                    self.scopes.last_mut().unwrap().insert(
                        ident.name.clone(),
                        LocalBinding {
                            ty: final_ty,
                            span: ident.span,
                            read_only: false,
                            is_param: false,
                            used: false,
                            mutated: false,
                        },
                    );
                }
            }
            AssignTarget::ResourceField { resource, field } => {
                if !self.kind.allows_local_writes() {
                    self.error(
                        format!(
                            "cannot mutate `local resource {}` outside an event handler or `local def`",
                            resource.name
                        ),
                        span,
                        Some("local resources are client-only and read-only during rendering"),
                    );
                }
                let Some(&idx) = self.tir.local_resource_by_name.get(&resource.name) else {
                    self.error(
                        format!("unknown `local resource` `{}`", resource.name),
                        resource.span,
                        None,
                    );
                    let _ = self.check_expr(value, None);
                    return;
                };
                let fty = self.tir.local_resources[idx]
                    .fields
                    .iter()
                    .find(|(n, _)| n == &field.name)
                    .map(|(_, t)| t.clone());
                let Some(fty) = fty else {
                    self.error(
                        format!("unknown field `{}.{}`", resource.name, field.name),
                        field.span,
                        None,
                    );
                    let _ = self.check_expr(value, None);
                    return;
                };
                let val_ty = self.check_expr(value, Some(&fty));
                if op != AssignOp::Assign {
                    self.check_compound_op(op, &fty, &val_ty, span);
                } else if !val_ty.is_error() && !fty.is_error() && val_ty != fty {
                    self.error(
                        format!(
                            "cannot assign `{}` to `{}.{}` of type `{}`",
                            val_ty.display(self.tir),
                            resource.name,
                            field.name,
                            fty.display(self.tir)
                        ),
                        value.span,
                        None,
                    );
                }
            }
        }
    }

    fn check_compound_op(&mut self, _op: AssignOp, lhs: &Ty, rhs: &Ty, span: Span) {
        if lhs.is_error() || rhs.is_error() {
            return;
        }
        if !matches!(lhs, Ty::Int | Ty::Float) || lhs != rhs {
            self.error(
                format!(
                    "compound arithmetic requires matching `Int` or `Float` operands, found `{}` and `{}`",
                    lhs.display(self.tir),
                    rhs.display(self.tir)
                ),
                span,
                None,
            );
        }
    }

    fn check_spawn(
        &mut self,
        target: &ast::Ident,
        args: &[CallArg],
        scope_expr: Option<&Expr>,
        span: Span,
    ) {
        if !self.kind.allows_db_writes() {
            self.error("`spawn` is only allowed inside a `mutation`", span, None);
            return;
        }
        let (table_ref, cols, expected_scope) =
            if let Some(&s_idx) = self.tir.scope_by_name.get(&target.name) {
                (
                    TableRef::Scope(s_idx),
                    self.tir.scopes[s_idx].columns.clone(),
                    None,
                )
            } else if let Some(&e_idx) = self.tir.entity_by_name.get(&target.name) {
                let ent = &self.tir.entities[e_idx];
                if ent.tier == ast::StorageTier::Server {
                    self.error(
                        format!(
                            "cannot `spawn` `server entity {}` inside a synced `mutation`",
                            ent.name
                        ),
                        target.span,
                        Some("synced mutations cannot touch server-only tables"),
                    );
                    return;
                }
                (TableRef::Entity(e_idx), ent.columns.clone(), ent.scope)
            } else {
                self.error(
                    format!("unknown `scope` or `entity` `{}` in `spawn`", target.name),
                    target.span,
                    None,
                );
                return;
            };

        match (expected_scope, scope_expr) {
            (Some(sc_idx), Some(sc_e)) => {
                let sc_ty = self.check_expr(sc_e, Some(&Ty::Scope(sc_idx)));
                let ok = sc_ty == Ty::Scope(sc_idx) || sc_ty == Ty::Id(TableRef::Scope(sc_idx));
                if !sc_ty.is_error() && !ok {
                    self.error(
                        format!(
                            "`in` scope has type `{}`, expected `{}`",
                            sc_ty.display(self.tir),
                            self.tir.scopes[sc_idx].name
                        ),
                        sc_e.span,
                        None,
                    );
                }
            }
            (Some(sc_idx), None) => {
                self.error(
                    format!(
                        "`spawn {}` requires `in <{}>`",
                        target.name, self.tir.scopes[sc_idx].name
                    ),
                    span,
                    Some("pass the parent scope with `in <scope>`"),
                );
            }
            (None, Some(sc_e)) => {
                self.error(
                    format!(
                        "`{}` is not a scoped entity and cannot take `in`",
                        target.name
                    ),
                    sc_e.span,
                    None,
                );
            }
            (None, None) => {}
        }

        let mut provided = HashSet::new();
        let expected_id_ty = Ty::Id(table_ref);
        for arg in args {
            let Some(key) = &arg.name else {
                self.error(
                    "`spawn` requires named arguments",
                    arg.span,
                    Some("write `field: value`"),
                );
                continue;
            };
            if !provided.insert(key.name.clone()) {
                self.error(
                    format!("duplicate field `{}` in `spawn`", key.name),
                    key.span,
                    None,
                );
                continue;
            }
            if key.name == "id" {
                let ty = self.check_expr(&arg.value, Some(&expected_id_ty));
                if !ty.is_error() && ty != expected_id_ty {
                    self.error(
                        format!(
                            "`id` has type `{}`, expected `{}`",
                            ty.display(self.tir),
                            expected_id_ty.display(self.tir)
                        ),
                        arg.value.span,
                        None,
                    );
                }
                continue;
            }
            let Some(col) = cols.iter().find(|c| c.name == key.name) else {
                self.error(
                    format!("unknown column `{}` on `{}`", key.name, target.name),
                    key.span,
                    None,
                );
                continue;
            };
            match col.modifier {
                ast::ColumnModifier::Stamped => {
                    self.error(
                        format!("cannot assign `stamped` column `{}` in `spawn`", col.name),
                        key.span,
                        Some("stamped columns are set automatically by the server"),
                    );
                    continue;
                }
                ast::ColumnModifier::Server => {
                    self.error(
                        format!(
                            "cannot assign `server` column `{}` in a synced `mutation`",
                            col.name
                        ),
                        key.span,
                        Some("server columns are inaccessible to synced mutations"),
                    );
                    continue;
                }
                ast::ColumnModifier::None => {}
            }
            let got = self.check_expr(&arg.value, Some(&col.ty));
            self.check_fk_compatible(&got, &col.ty, arg.value.span, &col.name);
        }

        if !provided.contains("id") {
            self.error(
                format!("`spawn {}` requires an explicit `id:` argument", target.name),
                span,
                Some("pass an explicit `Id<T>` argument generated in the event handler via `Id.new()`"),
            );
        }
        for col in &cols {
            let required = col.modifier == ast::ColumnModifier::None
                && !col.has_default
                && !matches!(col.ty, Ty::Option(_));
            if required && !provided.contains(&col.name) {
                self.error(
                    format!(
                        "missing required column `{}` in `spawn {}`",
                        col.name, target.name
                    ),
                    span,
                    None,
                );
            }
        }
    }

    fn check_update(&mut self, target: &Expr, args: &[CallArg], span: Span) {
        if !self.kind.allows_db_writes() {
            self.error("`update` is only allowed inside a `mutation`", span, None);
            return;
        }
        let target_ty = self.check_expr(target, None);
        let Some(tref) = self.extract_synced_table_ref(&target_ty, target.span, "`update`") else {
            return;
        };
        if args.is_empty() {
            self.error(
                "`update` requires at least one field assignment",
                span,
                None,
            );
            return;
        }
        let cols = self.tir.table_columns(tref).to_vec();
        let tname = self.tir.table_name(tref).to_string();
        let mut seen = HashSet::new();
        for arg in args {
            let Some(key) = &arg.name else {
                self.error("`update` requires named field arguments", arg.span, None);
                continue;
            };
            if !seen.insert(key.name.clone()) {
                self.error(
                    format!("duplicate field `{}` in `update`", key.name),
                    key.span,
                    None,
                );
                continue;
            }
            if matches!(key.name.as_str(), "id" | "scope") {
                self.error(
                    format!("cannot modify `{}` in `update`", key.name),
                    key.span,
                    Some("entity ids and scopes are immutable"),
                );
                continue;
            }
            let Some(col) = cols.iter().find(|c| c.name == key.name) else {
                self.error(
                    format!("unknown column `{}` on `{tname}`", key.name),
                    key.span,
                    None,
                );
                continue;
            };
            match col.modifier {
                ast::ColumnModifier::Stamped => {
                    self.error(
                        format!(
                            "cannot modify `stamped` column `{}` in `mutation`",
                            col.name
                        ),
                        key.span,
                        Some("stamped columns are updated automatically by the server"),
                    );
                    continue;
                }
                ast::ColumnModifier::Server => {
                    self.error(
                        format!(
                            "cannot modify `server` column `{}` in a synced `mutation`",
                            col.name
                        ),
                        key.span,
                        None,
                    );
                    continue;
                }
                ast::ColumnModifier::None => {}
            }
            let got = self.check_expr(&arg.value, Some(&col.ty));
            self.check_fk_compatible(&got, &col.ty, arg.value.span, &col.name);
        }
    }

    fn check_despawn(&mut self, target: &Expr, span: Span) {
        if !self.kind.allows_db_writes() {
            self.error("`despawn` is only allowed inside a `mutation`", span, None);
            return;
        }
        let ty = self.check_expr(target, None);
        let _ = self.extract_synced_table_ref(&ty, target.span, "`despawn`");
    }

    fn check_set_component(
        &mut self,
        comp: &ast::Ident,
        target: &Expr,
        args: &[CallArg],
        span: Span,
    ) {
        if !self.kind.allows_db_writes() {
            self.error("`set` is only allowed inside a `mutation`", span, None);
            return;
        }
        let Some(&c_idx) = self.tir.component_by_name.get(&comp.name) else {
            self.error(
                format!("unknown component `{}`", comp.name),
                comp.span,
                None,
            );
            return;
        };
        if self.tir.components[c_idx].tier == ast::StorageTier::Server {
            self.error(
                format!(
                    "cannot set `server component {}` inside a synced `mutation`",
                    comp.name
                ),
                comp.span,
                None,
            );
            return;
        }
        let expected_target = self.tir.components[c_idx].target;
        let target_ty = self.check_expr(target, None);
        self.check_attachment_match(&target_ty, expected_target, target.span, &comp.name);

        let cols = self.tir.components[c_idx].columns.clone();
        let mut seen = HashSet::new();
        for arg in args {
            let Some(key) = &arg.name else {
                self.error("`set` requires named field arguments", arg.span, None);
                continue;
            };
            if !seen.insert(key.name.clone()) {
                self.error(format!("duplicate field `{}`", key.name), key.span, None);
                continue;
            }
            let Some(col) = cols.iter().find(|c| c.name == key.name) else {
                self.error(
                    format!("unknown column `{}` on `{}`", key.name, comp.name),
                    key.span,
                    None,
                );
                continue;
            };
            if col.modifier != ast::ColumnModifier::None {
                self.error(
                    format!(
                        "cannot set server/stamped column `{}` in a synced `mutation`",
                        col.name
                    ),
                    key.span,
                    None,
                );
                continue;
            }
            let got = self.check_expr(&arg.value, Some(&col.ty));
            self.check_fk_compatible(&got, &col.ty, arg.value.span, &col.name);
        }
        for col in &cols {
            let required = col.modifier == ast::ColumnModifier::None
                && !col.has_default
                && !matches!(col.ty, Ty::Option(_));
            if required && !seen.contains(&col.name) {
                self.error(
                    format!(
                        "missing required column `{}` in `set {}`",
                        col.name, comp.name
                    ),
                    span,
                    None,
                );
            }
        }
    }

    fn check_remove(&mut self, item: &ast::Ident, target: &Expr, span: Span) {
        if let Some(&c_idx) = self.tir.component_by_name.get(&item.name) {
            if !self.kind.allows_db_writes() {
                self.error(
                    "removing a `synced component` is only allowed in `mutation`",
                    span,
                    None,
                );
                return;
            }
            if self.tir.components[c_idx].tier == ast::StorageTier::Server {
                self.error(
                    format!(
                        "cannot remove `server component {}` in a synced `mutation`",
                        item.name
                    ),
                    item.span,
                    None,
                );
                return;
            }
            let expected = self.tir.components[c_idx].target;
            let ty = self.check_expr(target, None);
            self.check_attachment_match(&ty, expected, target.span, &item.name);
        } else if let Some(&t_idx) = self.tir.tag_by_name.get(&item.name) {
            let tier = self.tir.tags[t_idx].tier;
            match tier {
                ast::TagTier::Synced if !self.kind.allows_db_writes() => {
                    self.error(
                        format!(
                            "removing `synced tag {}` is only allowed in a `mutation`",
                            item.name
                        ),
                        span,
                        None,
                    );
                }
                ast::TagTier::Local if !self.kind.allows_local_writes() => {
                    self.error(
                        format!("removing `local tag {}` is only allowed in event handlers and `local def`", item.name),
                        span,
                        Some("local tags cannot be touched inside a synced `mutation`"),
                    );
                }
                _ => {}
            }
            let expected = self.tir.tags[t_idx].target;
            let ty = self.check_expr(target, None);
            self.check_attachment_match(&ty, expected, target.span, &item.name);
        } else {
            self.error(
                format!("unknown component or tag `{}`", item.name),
                item.span,
                None,
            );
        }
    }

    fn check_add_tag(&mut self, tag: &ast::Ident, target: &Expr, span: Span) {
        let Some(&t_idx) = self.tir.tag_by_name.get(&tag.name) else {
            self.error(format!("unknown tag `{}`", tag.name), tag.span, None);
            return;
        };
        let tier = self.tir.tags[t_idx].tier;
        match tier {
            ast::TagTier::Synced if !self.kind.allows_db_writes() => {
                self.error(
                    format!(
                        "adding `synced tag {}` is only allowed in a `mutation`",
                        tag.name
                    ),
                    span,
                    None,
                );
            }
            ast::TagTier::Local if !self.kind.allows_local_writes() => {
                self.error(
                    format!(
                        "adding `local tag {}` is only allowed in event handlers and `local def`",
                        tag.name
                    ),
                    span,
                    Some("local tags cannot be touched inside a synced `mutation`"),
                );
            }
            _ => {}
        }
        let expected = self.tir.tags[t_idx].target;
        let ty = self.check_expr(target, None);
        self.check_attachment_match(&ty, expected, target.span, &tag.name);
    }

    fn check_clear_tag(&mut self, tag: &ast::Ident, span: Span) {
        let Some(&t_idx) = self.tir.tag_by_name.get(&tag.name) else {
            self.error(format!("unknown tag `{}`", tag.name), tag.span, None);
            return;
        };
        if self.tir.tags[t_idx].tier != ast::TagTier::Local {
            self.error(
                format!(
                    "`clear` is only valid on `local tag` (`{}` is synced)",
                    tag.name
                ),
                tag.span,
                Some("use `remove Tag from target` in a `mutation` for synced tags"),
            );
            return;
        }
        if !self.kind.allows_local_writes() {
            self.error(
                format!(
                    "`clear {}` is only allowed in event handlers and `local def`",
                    tag.name
                ),
                span,
                Some("local tags cannot be touched inside a synced `mutation`"),
            );
        }
    }

    fn check_run_mutation(&mut self, name: &ast::Ident, args: &[CallArg], span: Span) {
        if !self.kind.allows_local_writes() {
            self.error(
                "`run` is only allowed in event handlers and `local def`",
                span,
                None,
            );
            return;
        }
        let Some(&m_idx) = self.tir.mutation_by_name.get(&name.name) else {
            let candidates = self.tir.mutation_by_name.keys().map(String::as_str);
            let hint =
                did_you_mean(&name.name, candidates, 2).map(|s| format!("did you mean `{s}`?"));
            self.error(
                format!("unknown mutation `{}`", name.name),
                name.span,
                hint.as_deref(),
            );
            return;
        };
        let params = self.tir.mutations[m_idx].params.clone();
        self.check_call_args_against(&name.name, &params, args, span);
    }

    fn extract_synced_table_ref(&mut self, ty: &Ty, span: Span, op: &str) -> Option<TableRef> {
        match ty {
            Ty::Scope(i) => Some(TableRef::Scope(*i)),
            Ty::Entity(i) => {
                if self.tir.entities[*i].tier == ast::StorageTier::Server {
                    self.error(
                        format!(
                            "cannot {op} `server entity {}` in a synced `mutation`",
                            self.tir.entities[*i].name
                        ),
                        span,
                        None,
                    );
                    None
                } else {
                    Some(TableRef::Entity(*i))
                }
            }
            Ty::Id(t @ (TableRef::Scope(_) | TableRef::Entity(_))) => {
                if self.tir.table_visibility(*t) == Visibility::ServerOnly {
                    self.error(
                        format!(
                            "cannot {op} server-only table `{}` in a synced `mutation`",
                            self.tir.table_name(*t)
                        ),
                        span,
                        None,
                    );
                    None
                } else {
                    Some(*t)
                }
            }
            Ty::Error => None,
            other => {
                self.error(
                    format!(
                        "{op} target must be a synced `scope`, `entity`, or `Id<T>`, found `{}`",
                        other.display(self.tir)
                    ),
                    span,
                    None,
                );
                None
            }
        }
    }

    fn check_attachment_match(&mut self, got: &Ty, expected: TableRef, span: Span, member: &str) {
        if got.is_error() {
            return;
        }
        let matches = match (got, expected) {
            (Ty::Scope(a), TableRef::Scope(b)) => a == &b,
            (Ty::Entity(a), TableRef::Entity(b)) => a == &b,
            (Ty::Id(t), exp) => *t == exp,
            _ => false,
        };
        if !matches {
            self.error(
                format!(
                    "`{member}` targets `{}`, found `{}`",
                    self.tir.table_name(expected),
                    got.display(self.tir)
                ),
                span,
                None,
            );
        }
    }

    fn check_fk_compatible(&mut self, got: &Ty, expected: &Ty, span: Span, field: &str) {
        if got.is_error() || expected.is_error() || got == expected {
            return;
        }
        // Allow passing `Id<T>` where a `<T>` FK column is expected and vice versa.
        let fk_ok = match (got, expected) {
            (Ty::Id(TableRef::Scope(a)), Ty::Scope(b))
            | (Ty::Scope(b), Ty::Id(TableRef::Scope(a))) => a == b,
            (Ty::Id(TableRef::Entity(a)), Ty::Entity(b))
            | (Ty::Entity(b), Ty::Id(TableRef::Entity(a))) => a == b,
            _ => false,
        };
        if !fk_ok {
            self.error(
                format!(
                    "field `{field}` has type `{}`, expected `{}`",
                    got.display(self.tir),
                    expected.display(self.tir)
                ),
                span,
                None,
            );
        }
    }

    pub fn check_expr(&mut self, expr: &Expr, expected: Option<&Ty>) -> Ty {
        match &expr.kind {
            ExprKind::Int(_) => Ty::Int,
            ExprKind::Float(_) => Ty::Float,
            ExprKind::Bool(_) => Ty::Bool,
            ExprKind::Dim(_) | ExprKind::Color(_) => {
                self.error(
                    "dimension and color literals are only valid in `theme`, `page`, `style`, and view props",
                    expr.span,
                    None,
                );
                Ty::Error
            }
            ExprKind::Str(parts) => {
                for p in parts {
                    if let ast::StrPart::Expr(sub) = p {
                        let ty = self.check_expr(sub, None);
                        if !ty.is_error() && !supports_to_s(self.tir, &ty) {
                            self.error(
                                format!(
                                    "cannot interpolate value of type `{}` into string",
                                    ty.display(self.tir)
                                ),
                                sub.span,
                                Some("`.to_s()` is defined on primitives, `Instant`, `Id<T>`, `OrderKey`, and unit `enum`s"),
                            );
                        }
                    }
                }
                Ty::String
            }
            ExprKind::List(items) => {
                let expected_elem = match expected {
                    Some(Ty::List(inner)) => Some(inner.as_ref()),
                    _ => None,
                };
                if items.is_empty() {
                    if let Some(elem) = expected_elem {
                        return Ty::List(Box::new(elem.clone()));
                    }
                    self.error(
                        "cannot infer element type of empty list `[]`",
                        expr.span,
                        Some("add a type annotation such as `xs: [Int] = []`"),
                    );
                    return Ty::Error;
                }
                let first_ty = self.check_expr(&items[0], expected_elem);
                for item in &items[1..] {
                    let ty = self.check_expr(item, Some(&first_ty));
                    if !ty.is_error() && !first_ty.is_error() && ty != first_ty {
                        self.error(
                            format!(
                                "list element has type `{}`, expected `{}`",
                                ty.display(self.tir),
                                first_ty.display(self.tir)
                            ),
                            item.span,
                            None,
                        );
                    }
                }
                Ty::List(Box::new(first_ty))
            }
            ExprKind::Tuple(_) => {
                self.error(
                    "positional tuples are only valid for `border`/`outline` style properties",
                    expr.span,
                    Some("use a named tuple `(a: ..., b: ...)` for values"),
                );
                Ty::Error
            }
            ExprKind::NamedTuple(fields) => {
                if fields.len() < 2 {
                    self.error("named tuple requires at least 2 fields", expr.span, None);
                }
                let mut seen = HashSet::new();
                let mut out = Vec::new();
                for (name, val) in fields {
                    if !seen.insert(name.name.clone()) {
                        self.error(
                            format!("duplicate tuple field `{}`", name.name),
                            name.span,
                            None,
                        );
                    }
                    let ty = self.check_expr(val, None);
                    out.push((name.name.clone(), ty));
                }
                Ty::NamedTuple(out)
            }
            ExprKind::Var(name) => {
                if let Some(b) = self.lookup_mut(name) {
                    b.used = true;
                    b.ty.clone()
                } else {
                    let live = self.all_visible_names();
                    let hint = did_you_mean(name, live.iter().map(String::as_str), 2)
                        .map(|s| format!("did you mean `{s}`?"));
                    let fallback = if self.kind == ContextKind::Policy {
                        Some("in policies, qualify columns as `row.<col>` or `scope.<col>`")
                    } else {
                        None
                    };
                    self.error(
                        format!("unknown variable `{name}`"),
                        expr.span,
                        hint.as_deref().or(fallback),
                    );
                    Ty::Error
                }
            }
            ExprKind::Const(name) => {
                if let Some(&idx) = self.tir.const_by_name.get(name) {
                    self.tir.consts[idx].ty.clone()
                } else {
                    self.error(format!("unknown constant `{name}`"), expr.span, None);
                    Ty::Error
                }
            }
            ExprKind::TypeRef(name) => match name.as_str() {
                "None" => match expected {
                    Some(Ty::Option(inner)) => Ty::Option(inner.clone()),
                    _ => {
                        self.error(
                            "cannot infer type of `None`",
                            expr.span,
                            Some("add a type annotation such as `x: Option<Int> = None`"),
                        );
                        Ty::Error
                    }
                },
                "Pending" => match expected {
                    Some(Ty::ServerField(inner)) => Ty::ServerField(inner.clone()),
                    _ => {
                        self.error("cannot infer type of `Pending`", expr.span, None);
                        Ty::Error
                    }
                },
                _ => {
                    if let Some(&idx) = self.tir.tag_by_name.get(name) {
                        Ty::TagRef(idx)
                    } else if let Some(&idx) = self.tir.component_by_name.get(name) {
                        Ty::ComponentRef(idx)
                    } else if let Some(&idx) = self.tir.local_resource_by_name.get(name) {
                        if !self.kind.allows_local_reads() {
                            self.error(
                                format!("cannot access `local resource {name}` in this context"),
                                expr.span,
                                Some("local resources are client-only"),
                            );
                        }
                        Ty::LocalResource(idx)
                    } else {
                        self.error(
                            format!("unexpected type name `{name}` used as a value"),
                            expr.span,
                            Some("qualify enum variants as `Enum.Variant`, or construct structs as `Name(...)`"),
                        );
                        Ty::Error
                    }
                }
            },
            ExprKind::Unary { op, expr: inner } => {
                let ty = self.check_expr(inner, None);
                if ty.is_error() {
                    return Ty::Error;
                }
                match op {
                    UnaryOp::Not => {
                        if ty != Ty::Bool {
                            self.error(
                                format!("`!` requires `Bool`, found `{}`", ty.display(self.tir)),
                                inner.span,
                                None,
                            );
                            Ty::Error
                        } else {
                            Ty::Bool
                        }
                    }
                    UnaryOp::Neg => {
                        if matches!(ty, Ty::Int | Ty::Float) {
                            ty
                        } else {
                            self.error(
                                format!(
                                    "unary `-` requires `Int` or `Float`, found `{}`",
                                    ty.display(self.tir)
                                ),
                                inner.span,
                                None,
                            );
                            Ty::Error
                        }
                    }
                }
            }
            ExprKind::Binary { op, left, right } => self.check_binary(*op, left, right, expr.span),
            ExprKind::Field { target, field } => self.check_field(target, field, expr.span),
            ExprKind::MethodCall {
                target,
                method,
                args,
            } => self.check_method_call(target, method, args, expr.span, expected),
            ExprKind::Call { callee, args } => self.check_call(callee, args, expr.span, expected),
            ExprKind::Index { target, index } => {
                let t_ty = self.check_expr(target, None);
                let i_ty = self.check_expr(index, Some(&Ty::Int));
                if !i_ty.is_error() && i_ty != Ty::Int {
                    self.error(
                        format!(
                            "list index must be `Int`, found `{}`",
                            i_ty.display(self.tir)
                        ),
                        index.span,
                        None,
                    );
                }
                match t_ty {
                    Ty::List(inner) => *inner,
                    Ty::Error => Ty::Error,
                    other => {
                        self.error(
                            format!("cannot index into `{}`", other.display(self.tir)),
                            target.span,
                            None,
                        );
                        Ty::Error
                    }
                }
            }
            ExprKind::Get { bang, entity, id } => self.check_get(*bang, entity, id, expr.span),
            ExprKind::Exists(q) => {
                if !matches!(
                    self.kind,
                    ContextKind::Policy
                        | ContextKind::Predicate
                        | ContextKind::DeriveRelational
                        | ContextKind::Query
                ) {
                    self.error(
                        "`exists(...)` is only valid in `policy`, `predicate`, and query `where` clauses",
                        expr.span,
                        None,
                    );
                }
                let _ = self.check_query(q);
                Ty::Bool
            }
            ExprKind::Query(q) => self.check_query(q),
            ExprKind::If {
                cond,
                then_block,
                else_block,
                ..
            } => self.check_if(cond, then_block, else_block.as_ref(), expr.span, expected),
            ExprKind::Case {
                subject,
                arms,
                else_block,
            } => self.check_case(subject, arms, else_block.as_ref(), expr.span, expected),
            ExprKind::HandlerBlock { .. } | ExprKind::HandlerStmt(_) => {
                self.error(
                    "event handler is only valid on view `on_*` props",
                    expr.span,
                    None,
                );
                Ty::Error
            }
            ExprKind::MethodBlock { .. }
            | ExprKind::Each { .. }
            | ExprKind::EnumVariant { .. }
            | ExprKind::Ternary { .. } => Ty::Error,
        }
    }

    fn check_binary(&mut self, op: BinaryOp, left: &Expr, right: &Expr, span: Span) -> Ty {
        let lt = self.check_expr(left, None);
        let rt = self.check_expr(right, if lt.is_error() { None } else { Some(&lt) });
        if lt.is_error() || rt.is_error() {
            return Ty::Error;
        }
        match op {
            BinaryOp::And | BinaryOp::Or => {
                if lt != Ty::Bool || rt != Ty::Bool {
                    self.error(
                        format!(
                            "logical operator requires `Bool` operands, found `{}` and `{}`",
                            lt.display(self.tir),
                            rt.display(self.tir)
                        ),
                        span,
                        None,
                    );
                    return Ty::Error;
                }
                Ty::Bool
            }
            BinaryOp::Add | BinaryOp::Sub | BinaryOp::Mul | BinaryOp::Div | BinaryOp::Rem => {
                if op == BinaryOp::Add && lt == Ty::String && rt == Ty::String {
                    self.error(
                        "`+` is numeric-only and cannot concatenate `String`",
                        span,
                        Some("use string interpolation `\"{a}{b}\"` instead"),
                    );
                    return Ty::Error;
                }
                if (lt == Ty::Int && rt == Ty::Float) || (lt == Ty::Float && rt == Ty::Int) {
                    self.error(
                        "cannot mix `Int` and `Float` without explicit conversion",
                        span,
                        Some("convert explicitly with `.to_float()` or `.to_int()`"),
                    );
                    return Ty::Error;
                }
                if matches!(lt, Ty::Int | Ty::Float) && lt == rt {
                    lt
                } else {
                    self.error(
                        format!(
                            "arithmetic requires matching `Int` or `Float` operands, found `{}` and `{}`",
                            lt.display(self.tir),
                            rt.display(self.tir)
                        ),
                        span,
                        None,
                    );
                    Ty::Error
                }
            }
            BinaryOp::Lt | BinaryOp::Le | BinaryOp::Gt | BinaryOp::Ge => {
                let comparable = matches!(
                    (&lt, &rt),
                    (Ty::Int, Ty::Int)
                        | (Ty::Float, Ty::Float)
                        | (Ty::String, Ty::String)
                        | (Ty::Instant, Ty::Instant)
                        | (Ty::OrderKey, Ty::OrderKey)
                );
                if !comparable {
                    self.error(
                        format!(
                            "cannot order `{}` and `{}`",
                            lt.display(self.tir),
                            rt.display(self.tir)
                        ),
                        span,
                        None,
                    );
                    return Ty::Error;
                }
                Ty::Bool
            }
            BinaryOp::Eq | BinaryOp::Ne => {
                let eq_ok = lt == rt
                    || matches!(
                        (&lt, &rt),
                        (Ty::Scope(a), Ty::Id(TableRef::Scope(b)))
                            | (Ty::Id(TableRef::Scope(b)), Ty::Scope(a))
                            | (Ty::Entity(a), Ty::Id(TableRef::Entity(b)))
                            | (Ty::Id(TableRef::Entity(b)), Ty::Entity(a)) if a == b
                    );
                if !eq_ok {
                    self.error(
                        format!(
                            "cannot compare `{}` and `{}` for equality",
                            lt.display(self.tir),
                            rt.display(self.tir)
                        ),
                        span,
                        None,
                    );
                    return Ty::Error;
                }
                Ty::Bool
            }
        }
    }

    fn check_field(&mut self, target: &Expr, field: &ast::Ident, span: Span) -> Ty {
        // Qualified enum unit variant: `EnumName.Variant`
        if let ExprKind::TypeRef(type_name) = &target.kind {
            if let Some(&e_idx) = self.tir.enum_by_name.get(type_name) {
                let info = &self.tir.enums[e_idx];
                if let Some(var) = info.variants.iter().find(|v| v.name == field.name) {
                    if !var.fields.is_empty() {
                        self.error(
                            format!(
                                "variant `{}.{}` requires payload arguments",
                                type_name, field.name
                            ),
                            span,
                            Some("call it with named fields `Enum.Variant(field: val)`"),
                        );
                    }
                    return Ty::Enum(e_idx);
                }
                self.error(
                    format!("unknown variant `{}.{}`", type_name, field.name),
                    field.span,
                    None,
                );
                return Ty::Error;
            }
            if let Some(&r_idx) = self.tir.local_resource_by_name.get(type_name) {
                if !self.kind.allows_local_reads() {
                    self.error(
                        format!("cannot read `local resource {type_name}` in this context"),
                        span,
                        Some("local resources are client-only"),
                    );
                    return Ty::Error;
                }
                if let Some((_, ty)) = self.tir.local_resources[r_idx]
                    .fields
                    .iter()
                    .find(|(n, _)| n == &field.name)
                {
                    return ty.clone();
                }
                self.error(
                    format!("unknown field `{}.{}`", type_name, field.name),
                    field.span,
                    None,
                );
                return Ty::Error;
            }
        }

        let t_ty = self.check_expr(target, None);
        if t_ty.is_error() {
            return Ty::Error;
        }
        match &t_ty {
            Ty::String | Ty::List(_) if field.name == "len" => Ty::Int,
            Ty::Viewer if field.name == "id" => {
                if let Some(u_idx) = self.tir.auth_user {
                    Ty::Id(TableRef::Entity(u_idx))
                } else {
                    self.error(
                        "`Viewer.id` requires an `auth <UserEntity>` declaration",
                        span,
                        None,
                    );
                    Ty::Error
                }
            }
            Ty::Scope(idx) => {
                if field.name == "id" {
                    return Ty::Id(TableRef::Scope(*idx));
                }
                let cols = self.tir.scopes[*idx].columns.clone();
                let name = self.tir.scopes[*idx].name.clone();
                self.check_column_read(&name, &cols, field)
            }
            Ty::Entity(idx) => {
                if field.name == "id" {
                    return Ty::Id(TableRef::Entity(*idx));
                }
                if field.name == "scope" {
                    if let Some(sc) = self.tir.entities[*idx].scope {
                        return Ty::Scope(sc);
                    }
                    self.error(
                        format!(
                            "global entity `{}` has no `.scope`",
                            self.tir.entities[*idx].name
                        ),
                        field.span,
                        None,
                    );
                    return Ty::Error;
                }
                let cols = self.tir.entities[*idx].columns.clone();
                let name = self.tir.entities[*idx].name.clone();
                self.check_column_read(&name, &cols, field)
            }
            Ty::Component(idx) => {
                if field.name == "entity" {
                    return self.tir.table_ty(self.tir.components[*idx].target);
                }
                let cols = self.tir.components[*idx].columns.clone();
                let name = self.tir.components[*idx].name.clone();
                self.check_column_read(&name, &cols, field)
            }
            Ty::Struct(idx) => {
                if let Some((_, ty, _)) = self.tir.structs[*idx]
                    .fields
                    .iter()
                    .find(|(n, _, _)| n == &field.name)
                {
                    ty.clone()
                } else {
                    self.error(
                        format!(
                            "unknown field `{}` on struct `{}`",
                            field.name, self.tir.structs[*idx].name
                        ),
                        field.span,
                        None,
                    );
                    Ty::Error
                }
            }
            Ty::NamedTuple(fields) => {
                if let Some((_, ty)) = fields.iter().find(|(n, _)| n == &field.name) {
                    ty.clone()
                } else {
                    self.error(
                        format!("unknown tuple field `{}`", field.name),
                        field.span,
                        None,
                    );
                    Ty::Error
                }
            }
            other => {
                self.error(
                    format!(
                        "type `{}` has no field `{}`",
                        other.display(self.tir),
                        field.name
                    ),
                    field.span,
                    None,
                );
                Ty::Error
            }
        }
    }

    fn check_column_read(
        &mut self,
        table_name: &str,
        cols: &[ColumnInfo],
        field: &ast::Ident,
    ) -> Ty {
        let Some(col) = cols.iter().find(|c| c.name == field.name) else {
            let candidates = cols.iter().map(|c| c.name.as_str());
            let hint =
                did_you_mean(&field.name, candidates, 2).map(|s| format!("did you mean `{s}`?"));
            self.error(
                format!("unknown column `{}` on `{table_name}`", field.name),
                field.span,
                hint.as_deref(),
            );
            return Ty::Error;
        };
        match col.modifier {
            ast::ColumnModifier::Server if !self.kind.allows_server_reads() => {
                self.error(
                    format!(
                        "cannot read `server` column `{}.{}` in this context",
                        table_name, col.name
                    ),
                    field.span,
                    Some("`server` columns cannot cross into client views, derives, or synced mutations"),
                );
                Ty::Error
            }
            ast::ColumnModifier::Stamped if self.kind == ContextKind::Mutation => {
                self.error(
                    format!(
                        "cannot read `stamped` column `{}.{}` in a `mutation`",
                        table_name, col.name
                    ),
                    field.span,
                    Some(
                        "stamped columns are server-assigned and read as `ServerField<T>` in views",
                    ),
                );
                Ty::Error
            }
            ast::ColumnModifier::Stamped if self.kind.stamped_as_server_field() => {
                Ty::ServerField(Box::new(col.ty.clone()))
            }
            _ => col.ty.clone(),
        }
    }

    fn check_method_call(
        &mut self,
        target: &Expr,
        method: &ast::Ident,
        args: &[CallArg],
        span: Span,
        expected: Option<&Ty>,
    ) -> Ty {
        // Static type methods: `Id.new()`, `Instant.now()`, `OrderKey.*`, `Routes.*`, `Enum.Variant(...)`.
        if let ExprKind::TypeRef(type_name) = &target.kind {
            match (type_name.as_str(), method.name.as_str()) {
                ("Id", "new") => {
                    if !self.kind.allows_boundary_constructors() {
                        self.error(
                            "`Id.new()` is only allowed inside client view event handlers",
                            span,
                            Some("pass an explicit `Id<T>` argument into the mutation or function"),
                        );
                    }
                    if !args.is_empty() {
                        self.error("`Id.new()` takes no arguments", span, None);
                    }
                    match expected {
                        Some(Ty::Id(t)) => return Ty::Id(*t),
                        _ => {
                            self.error(
                                "cannot infer entity type for `Id.new()`",
                                span,
                                Some(
                                    "add a type annotation such as `new_id: Id<Block> = Id.new()`",
                                ),
                            );
                            return Ty::Error;
                        }
                    }
                }
                ("Instant", "now") => {
                    if !self.kind.allows_boundary_constructors() {
                        self.error(
                            "`Instant.now()` is only allowed inside client view event handlers",
                            span,
                            Some("pass an explicit `Instant` argument or use a `stamped` column"),
                        );
                    }
                    if !args.is_empty() {
                        self.error("`Instant.now()` takes no arguments", span, None);
                    }
                    return Ty::Instant;
                }
                ("OrderKey", "first") => {
                    if !args.is_empty() {
                        self.error("`OrderKey.first()` takes no arguments", span, None);
                    }
                    return Ty::OrderKey;
                }
                ("OrderKey", "after" | "before") => {
                    let params = vec![("key".into(), Ty::OrderKey)];
                    self.check_call_args_against(
                        &format!("OrderKey.{}", method.name),
                        &params,
                        args,
                        span,
                    );
                    return Ty::OrderKey;
                }
                ("OrderKey", "between") => {
                    let params = vec![("a".into(), Ty::OrderKey), ("b".into(), Ty::OrderKey)];
                    self.check_call_args_against("OrderKey.between", &params, args, span);
                    return Ty::OrderKey;
                }
                ("Routes", view_name) => {
                    let Some(&v_idx) = self.tir.view_by_name.get(view_name) else {
                        self.error(
                            format!("unknown route view `Routes.{view_name}`"),
                            method.span,
                            None,
                        );
                        return Ty::Error;
                    };
                    let Some(&r_idx) = self.tir.route_by_view.get(&v_idx) else {
                        self.error(
                            format!("view `{view_name}` has no `route` declaration"),
                            method.span,
                            None,
                        );
                        return Ty::Error;
                    };
                    let params = self.tir.routes[r_idx].params.clone();
                    self.check_call_args_against(
                        &format!("Routes.{view_name}"),
                        &params,
                        args,
                        span,
                    );
                    return Ty::RouteTarget;
                }
                _ => {
                    // Payload-carrying enum variant constructor: `Enum.Variant(field: val)`
                    if let Some(&e_idx) = self.tir.enum_by_name.get(type_name) {
                        let var_fields = self.tir.enums[e_idx]
                            .variants
                            .iter()
                            .find(|v| v.name == method.name)
                            .map(|v| v.fields.clone());
                        if let Some(fields) = var_fields {
                            self.check_named_record_args(
                                &format!("{type_name}.{}", method.name),
                                &fields,
                                args,
                                span,
                            );
                            return Ty::Enum(e_idx);
                        }
                        self.error(
                            format!("unknown variant `{}.{}`", type_name, method.name),
                            method.span,
                            None,
                        );
                        return Ty::Error;
                    }
                }
            }
        }

        let t_ty = self.check_expr(target, None);
        if t_ty.is_error() {
            return Ty::Error;
        }

        match (&t_ty, method.name.as_str()) {
            (Ty::Int, "to_float") => {
                if !args.is_empty() {
                    self.error("`.to_float()` takes no arguments", span, None);
                }
                Ty::Float
            }
            (Ty::Float, "to_int" | "floor" | "ceil" | "round") => {
                if !args.is_empty() {
                    self.error(
                        format!("`.{}()` takes no arguments", method.name),
                        span,
                        None,
                    );
                }
                Ty::Int
            }
            (Ty::Instant, "to_ms") => {
                if !args.is_empty() {
                    self.error("`.to_ms()` takes no arguments", span, None);
                }
                Ty::Int
            }
            (_, "to_s") => {
                if !args.is_empty() {
                    self.error("`.to_s()` takes no arguments", span, None);
                }
                if !supports_to_s(self.tir, &t_ty) {
                    self.error(
                        format!("`.to_s()` is not defined on `{}`", t_ty.display(self.tir)),
                        span,
                        None,
                    );
                }
                Ty::String
            }
            (Ty::String, "slice") => {
                let params = vec![("start".into(), Ty::Int), ("end".into(), Ty::Int)];
                self.check_call_args_against("String.slice", &params, args, span);
                Ty::String
            }
            (Ty::List(inner), "slice") => {
                let params = vec![("start".into(), Ty::Int), ("end".into(), Ty::Int)];
                self.check_call_args_against("List.slice", &params, args, span);
                Ty::List(inner.clone())
            }
            (Ty::List(inner), "push") => {
                if let ExprKind::Var(vname) = &target.kind {
                    if let Some(b) = self.lookup_mut(vname) {
                        if b.read_only {
                            self.error(
                                format!("cannot call `.push()` on read-only binding `{vname}`"),
                                span,
                                None,
                            );
                        } else {
                            b.mutated = true;
                        }
                    }
                } else {
                    self.error(
                        "`.push()` requires a mutable local list variable",
                        span,
                        None,
                    );
                }
                let params = vec![("item".into(), (**inner).clone())];
                self.check_call_args_against("List.push", &params, args, span);
                Ty::Unit
            }
            (Ty::Scope(s_idx), "has?") => self.check_has_tag(TableRef::Scope(*s_idx), args, span),
            (Ty::Entity(e_idx), "has?") => self.check_has_tag(TableRef::Entity(*e_idx), args, span),
            (Ty::Scope(s_idx), "get") => self.check_get_comp(TableRef::Scope(*s_idx), args, span),
            (Ty::Entity(e_idx), "get") => self.check_get_comp(TableRef::Entity(*e_idx), args, span),
            _ => {
                self.error(
                    format!(
                        "type `{}` has no method `{}`",
                        t_ty.display(self.tir),
                        method.name
                    ),
                    method.span,
                    None,
                );
                Ty::Error
            }
        }
    }

    fn check_has_tag(&mut self, target: TableRef, args: &[CallArg], span: Span) -> Ty {
        if args.len() != 1 || args[0].name.is_some() {
            self.error("`.has?(Tag)` expects 1 positional tag argument", span, None);
            return Ty::Bool;
        }
        let ExprKind::TypeRef(tag_name) = &args[0].value.kind else {
            self.error(
                "expected `PascalCase` tag name in `.has?(Tag)`",
                args[0].span,
                None,
            );
            return Ty::Bool;
        };
        let Some(&t_idx) = self.tir.tag_by_name.get(tag_name) else {
            self.error(format!("unknown tag `{tag_name}`"), args[0].span, None);
            return Ty::Bool;
        };
        let (tag_target, tag_tier) = (self.tir.tags[t_idx].target, self.tir.tags[t_idx].tier);
        if tag_target != target {
            let msg = format!(
                "tag `{tag_name}` is attached to `{}`, not `{}`",
                self.tir.table_name(tag_target),
                self.tir.table_name(target)
            );
            self.error(msg, args[0].span, None);
        }
        if tag_tier == ast::TagTier::Local && !self.kind.allows_local_reads() {
            self.error(
                format!("cannot read `local tag {tag_name}` in this context"),
                args[0].span,
                Some("local tags are client-only"),
            );
        }
        self.read_tables.insert(TableRef::Tag(t_idx));
        Ty::Bool
    }

    fn check_get_comp(&mut self, target: TableRef, args: &[CallArg], span: Span) -> Ty {
        if args.len() != 1 || args[0].name.is_some() {
            self.error(
                "`.get(Component)` expects 1 positional component argument",
                span,
                None,
            );
            return Ty::Error;
        }
        let ExprKind::TypeRef(comp_name) = &args[0].value.kind else {
            self.error(
                "expected `PascalCase` component name in `.get(Component)`",
                args[0].span,
                None,
            );
            return Ty::Error;
        };
        let Some(&c_idx) = self.tir.component_by_name.get(comp_name) else {
            self.error(
                format!("unknown component `{comp_name}`"),
                args[0].span,
                None,
            );
            return Ty::Error;
        };
        let (comp_target, comp_tier) = (
            self.tir.components[c_idx].target,
            self.tir.components[c_idx].tier,
        );
        if comp_target != target {
            let msg = format!(
                "component `{comp_name}` is attached to `{}`, not `{}`",
                self.tir.table_name(comp_target),
                self.tir.table_name(target)
            );
            self.error(msg, args[0].span, None);
        }
        if comp_tier == ast::StorageTier::Server && !self.kind.allows_server_reads() {
            self.error(
                format!("cannot read `server component {comp_name}` in this context"),
                args[0].span,
                Some("server components cannot cross into client views, derives, or synced mutations"),
            );
            return Ty::Error;
        }
        self.read_tables.insert(TableRef::Component(c_idx));
        Ty::Option(Box::new(Ty::Component(c_idx)))
    }

    fn check_call(
        &mut self,
        callee: &Expr,
        args: &[CallArg],
        span: Span,
        expected: Option<&Ty>,
    ) -> Ty {
        match &callee.kind {
            ExprKind::TypeRef(name) => {
                // Built-in prelude constructors: `Some(v)`, `Ok(v)`, `Err(e)`, `Confirmed(v)`.
                match name.as_str() {
                    "Some" => {
                        if args.len() != 1 || args[0].name.is_some() {
                            self.error("`Some(v)` takes 1 positional argument", span, None);
                            return Ty::Error;
                        }
                        let inner_exp = match expected {
                            Some(Ty::Option(inner)) => Some(inner.as_ref()),
                            _ => None,
                        };
                        let ty = self.check_expr(&args[0].value, inner_exp);
                        return Ty::Option(Box::new(ty));
                    }
                    "Ok" => {
                        if args.len() != 1 || args[0].name.is_some() {
                            self.error("`Ok(v)` takes 1 positional argument", span, None);
                            return Ty::Error;
                        }
                        let (ok_exp, err_ty) = match expected {
                            Some(Ty::Result(ok, err)) => (Some(ok.as_ref()), (**err).clone()),
                            _ => {
                                self.error("cannot infer error type of `Ok(...)`", span, None);
                                return Ty::Error;
                            }
                        };
                        let ty = self.check_expr(&args[0].value, ok_exp);
                        return Ty::Result(Box::new(ty), Box::new(err_ty));
                    }
                    "Err" => {
                        if args.len() != 1 || args[0].name.is_some() {
                            self.error("`Err(e)` takes 1 positional argument", span, None);
                            return Ty::Error;
                        }
                        let (ok_ty, err_exp) = match expected {
                            Some(Ty::Result(ok, err)) => ((**ok).clone(), Some(err.as_ref())),
                            _ => {
                                self.error("cannot infer ok type of `Err(...)`", span, None);
                                return Ty::Error;
                            }
                        };
                        let ty = self.check_expr(&args[0].value, err_exp);
                        return Ty::Result(Box::new(ok_ty), Box::new(ty));
                    }
                    "Confirmed" => {
                        if args.len() != 1 || args[0].name.is_some() {
                            self.error("`Confirmed(v)` takes 1 positional argument", span, None);
                            return Ty::Error;
                        }
                        let inner_exp = match expected {
                            Some(Ty::ServerField(inner)) => Some(inner.as_ref()),
                            _ => None,
                        };
                        let ty = self.check_expr(&args[0].value, inner_exp);
                        return Ty::ServerField(Box::new(ty));
                    }
                    _ => {}
                }

                // Derive call: `OrderedBlocks(script)`
                if let Some(&d_idx) = self.tir.derive_by_name.get(name) {
                    if !matches!(
                        self.kind,
                        ContextKind::View
                            | ContextKind::DeriveCompute
                            | ContextKind::DeriveRelational
                    ) {
                        self.error(
                            format!("cannot call `derive {name}` in this context"),
                            span,
                            Some(
                                "derives can be called from `view` and other `derive` declarations",
                            ),
                        );
                    }
                    if self.kind == ContextKind::View
                        && self.in_view_each_depth > 0
                        && self.tir.derives[d_idx].kind == DeriveKind::Relational
                    {
                        self.error(
                            format!("relational `derive {name}` cannot be called inside `each` in a `view`"),
                            span,
                            Some("hoist the derive outside `each` to prevent N+1 queries"),
                        );
                    }
                    self.called_derives.insert(d_idx);
                    let params = self.tir.derives[d_idx].params.clone();
                    let ret = self.tir.derives[d_idx].ret.clone();
                    let tables = self.tir.derives[d_idx].reads_tables.clone();
                    self.read_tables.extend(tables);
                    self.check_call_args_against(name, &params, args, span);
                    return ret;
                }

                // Struct constructor: `Name(field: val, ...)`
                if let Some(&s_idx) = self.tir.struct_by_name.get(name) {
                    let fields = self.tir.structs[s_idx].fields.clone();
                    self.check_named_record_args(name, &fields, args, span);
                    return Ty::Struct(s_idx);
                }

                self.error(format!("unknown callable `{name}`"), callee.span, None);
                Ty::Error
            }
            ExprKind::Var(name) => {
                // Ambient clock/RNG teaching errors.
                if name == "now" {
                    self.error(
                        "ambient `now()` is not supported",
                        callee.span,
                        Some("use `Instant.now()` inside an event handler or a `stamped` column"),
                    );
                    return Ty::Error;
                }
                if name == "random" {
                    self.error(
                        "ambient `random()` is not supported",
                        callee.span,
                        Some("Noon mutations and views are deterministic; generate IDs with `Id.new()` in event handlers"),
                    );
                    return Ty::Error;
                }

                // Predicate call
                if let Some(&p_idx) = self.tir.predicate_by_name.get(name) {
                    if !matches!(self.kind, ContextKind::Policy | ContextKind::Predicate) {
                        self.error(
                            format!(
                                "`predicate {name}` can only be called from `policy` or `predicate`"
                            ),
                            span,
                            None,
                        );
                    }
                    self.called_predicates.push((p_idx, span));
                    let params = self.tir.predicates[p_idx].params.clone();
                    let reads = self.tir.predicates[p_idx].read_tables.clone();
                    self.read_tables.extend(reads);
                    self.check_call_args_against(name, &params, args, span);
                    return Ty::Bool;
                }

                // Query call
                if let Some(&q_idx) = self.tir.query_by_name.get(name) {
                    if !matches!(
                        self.kind,
                        ContextKind::View
                            | ContextKind::DeriveCompute
                            | ContextKind::DeriveRelational
                    ) {
                        self.error(
                            format!("`query {name}` can only be called from `view` or `derive`"),
                            span,
                            Some("mutations use bounded PK reads (`get`/`get!`) to stay Stage-3 ready"),
                        );
                    }
                    if self.kind == ContextKind::View && self.in_view_each_depth > 0 {
                        self.error(
                            format!("`query {name}` cannot be called inside `each` in a `view`"),
                            span,
                            Some("hoist the query outside `each` to prevent N+1 queries"),
                        );
                    }
                    self.called_queries.insert(q_idx);
                    let params = self.tir.queries[q_idx].params.clone();
                    let ret = self.tir.queries[q_idx].ret.clone();
                    let reads = self.tir.queries[q_idx].reads_tables.clone();
                    self.read_tables.extend(reads);
                    self.check_call_args_against(name, &params, args, span);
                    return ret;
                }

                // Def / Local def call
                if let Some(&d_idx) = self.tir.def_by_name.get(name) {
                    let is_local = self.tir.defs[d_idx].local;
                    if is_local && !self.kind.allows_local_writes() {
                        self.error(
                            format!("`local def {name}` can only be called from event handlers or another `local def`"),
                            span,
                            Some("views, derives, policies, and synced mutations cannot call `local def`"),
                        );
                    }
                    let params = self.tir.defs[d_idx].params.clone();
                    let ret = self.tir.defs[d_idx].ret.clone();
                    self.check_call_args_against(name, &params, args, span);
                    return ret;
                }

                // Mutation called without `run`
                if self.tir.mutation_by_name.contains_key(name) {
                    self.error(
                        format!("mutation `{name}` must be dispatched with `run`"),
                        span,
                        Some(&format!("write `run {name}(...)` inside an event handler")),
                    );
                    return Ty::Error;
                }

                self.error(format!("unknown function `{name}`"), callee.span, None);
                Ty::Error
            }
            _ => {
                self.error("expression is not callable", callee.span, None);
                Ty::Error
            }
        }
    }

    pub fn check_call_args_against(
        &mut self,
        callee_name: &str,
        params: &[(String, Ty)],
        args: &[CallArg],
        span: Span,
    ) {
        let mut assigned: Vec<Option<Span>> = vec![None; params.len()];
        let mut seen_named = false;

        for (i, arg) in args.iter().enumerate() {
            let p_idx = if let Some(key) = &arg.name {
                seen_named = true;
                match params.iter().position(|(n, _)| n == &key.name) {
                    Some(idx) => idx,
                    None => {
                        let hint =
                            did_you_mean(&key.name, params.iter().map(|(n, _)| n.as_str()), 2)
                                .map(|s| format!("did you mean `{s}`?"));
                        self.error(
                            format!("unknown argument `{}` for `{callee_name}`", key.name),
                            key.span,
                            hint.as_deref(),
                        );
                        let _ = self.check_expr(&arg.value, None);
                        continue;
                    }
                }
            } else {
                if seen_named {
                    self.error(
                        "positional argument cannot follow a named argument",
                        arg.span,
                        None,
                    );
                }
                if i >= params.len() {
                    self.error(
                        format!(
                            "`{callee_name}` takes {} argument(s), found {}",
                            params.len(),
                            args.len()
                        ),
                        arg.span,
                        None,
                    );
                    let _ = self.check_expr(&arg.value, None);
                    continue;
                }
                i
            };

            if assigned[p_idx].is_some() {
                self.error(
                    format!(
                        "duplicate argument `{}` for `{callee_name}`",
                        params[p_idx].0
                    ),
                    arg.span,
                    None,
                );
                continue;
            }
            assigned[p_idx] = Some(arg.span);
            let exp_ty = &params[p_idx].1;
            let got = self.check_expr(&arg.value, Some(exp_ty));
            self.check_fk_compatible(&got, exp_ty, arg.value.span, &params[p_idx].0);
        }

        for (idx, slot) in assigned.iter().enumerate() {
            if slot.is_none() {
                self.error(
                    format!("missing argument `{}` for `{callee_name}`", params[idx].0),
                    span,
                    None,
                );
            }
        }
    }

    fn check_named_record_args(
        &mut self,
        type_name: &str,
        fields: &[(String, Ty, bool)],
        args: &[CallArg],
        span: Span,
    ) {
        let mut seen = HashSet::new();
        for arg in args {
            let Some(key) = &arg.name else {
                self.error(
                    format!("`{type_name}(...)` requires named field arguments"),
                    arg.span,
                    None,
                );
                continue;
            };
            if !seen.insert(key.name.clone()) {
                self.error(format!("duplicate field `{}`", key.name), key.span, None);
                continue;
            }
            let Some((_, fty, _)) = fields.iter().find(|(n, _, _)| n == &key.name) else {
                self.error(
                    format!("unknown field `{}` on `{type_name}`", key.name),
                    key.span,
                    None,
                );
                let _ = self.check_expr(&arg.value, None);
                continue;
            };
            let got = self.check_expr(&arg.value, Some(fty));
            self.check_fk_compatible(&got, fty, arg.value.span, &key.name);
        }
        for (fname, _, has_default) in fields {
            if !has_default && !seen.contains(fname) {
                self.error(
                    format!("missing required field `{fname}` in `{type_name}`"),
                    span,
                    None,
                );
            }
        }
    }

    fn check_get(&mut self, bang: bool, entity: &ast::Ident, id: &Expr, span: Span) -> Ty {
        if !self.kind.allows_db_reads() {
            self.error("`get`/`get!` is not allowed in this context", span, None);
            return Ty::Error;
        }
        if self.kind == ContextKind::View && self.in_view_each_depth > 0 {
            self.error(
                "`get`/`get!` cannot be called inside `each` in a `view`",
                span,
                Some("lift lookups outside `each` to prevent N+1 queries"),
            );
        }
        let tref = if let Some(&idx) = self.tir.scope_by_name.get(&entity.name) {
            TableRef::Scope(idx)
        } else if let Some(&idx) = self.tir.entity_by_name.get(&entity.name) {
            if self.tir.entities[idx].tier == ast::StorageTier::Server
                && !self.kind.allows_server_reads()
            {
                self.error(
                    format!("cannot read `server entity {}` in this context", entity.name),
                    entity.span,
                    Some("server entities cannot cross into client views, derives, or synced mutations"),
                );
                return Ty::Error;
            }
            TableRef::Entity(idx)
        } else {
            self.error(
                format!("unknown `scope` or `entity` `{}` in `get`", entity.name),
                entity.span,
                None,
            );
            return Ty::Error;
        };

        self.read_tables.insert(tref);
        let id_ty = self.check_expr(id, Some(&Ty::Id(tref)));
        if !id_ty.is_error() && id_ty != Ty::Id(tref) {
            self.error(
                format!(
                    "`get` id has type `{}`, expected `Id<{}>`",
                    id_ty.display(self.tir),
                    entity.name
                ),
                id.span,
                None,
            );
        }
        let row_ty = self.tir.table_ty(tref);
        if bang {
            row_ty
        } else {
            Ty::Option(Box::new(row_ty))
        }
    }

    fn check_query(&mut self, q: &QueryExpr) -> Ty {
        if !matches!(
            self.kind,
            ContextKind::Policy
                | ContextKind::Predicate
                | ContextKind::DeriveRelational
                | ContextKind::Query
        ) {
            self.error(
                "relational `from` queries are only valid in `derive`, `query`, `policy`, and `predicate`",
                q.span,
                Some("declare a top-level `derive` or `query` and call it from your `view`"),
            );
        }

        // Resolve source table or upstream derive.
        let target_name = &q.source.target.name;
        let (row_ty, target_ref) = if let Some(&s_idx) = self.tir.scope_by_name.get(target_name) {
            if q.source.target_args.is_some() {
                self.error(
                    "table source does not accept arguments",
                    q.source.target.span,
                    None,
                );
            }
            self.read_tables.insert(TableRef::Scope(s_idx));
            (Ty::Scope(s_idx), Some(TableRef::Scope(s_idx)))
        } else if let Some(&e_idx) = self.tir.entity_by_name.get(target_name) {
            if q.source.target_args.is_some() {
                self.error(
                    "table source does not accept arguments",
                    q.source.target.span,
                    None,
                );
            }
            if self.tir.entities[e_idx].tier == ast::StorageTier::Server
                && !self.kind.allows_server_reads()
            {
                self.error(
                    format!("cannot query `server entity {target_name}` in a client-visible derive or query"),
                    q.source.target.span,
                    Some("server entities are restricted to server-side `policy` and `predicate`"),
                );
            }
            // Check `in scope` clause if present.
            if let Some(sc_expr) = &q.source.scope {
                if let Some(sc_idx) = self.tir.entities[e_idx].scope {
                    let sc_ty = self.check_expr(sc_expr, Some(&Ty::Scope(sc_idx)));
                    let ok = sc_ty == Ty::Scope(sc_idx) || sc_ty == Ty::Id(TableRef::Scope(sc_idx));
                    if !sc_ty.is_error() && !ok {
                        self.error(
                            format!(
                                "`in` scope has type `{}`, expected `{}`",
                                sc_ty.display(self.tir),
                                self.tir.scopes[sc_idx].name
                            ),
                            sc_expr.span,
                            None,
                        );
                    }
                } else {
                    self.error(
                        format!("`{target_name}` is a global entity and cannot use `in <scope>`"),
                        sc_expr.span,
                        None,
                    );
                }
            }
            self.read_tables.insert(TableRef::Entity(e_idx));
            (Ty::Entity(e_idx), Some(TableRef::Entity(e_idx)))
        } else if let Some(&d_idx) = self.tir.derive_by_name.get(target_name) {
            let params = self.tir.derives[d_idx].params.clone();
            let args = q.source.target_args.clone().unwrap_or_default();
            self.check_call_args_against(target_name, &params, &args, q.source.span);
            let tables = self.tir.derives[d_idx].reads_tables.clone();
            self.read_tables.extend(tables);
            let ret = self.tir.derives[d_idx].ret.clone();
            match ret {
                Ty::List(inner) => {
                    let tref = match inner.as_ref() {
                        Ty::Scope(i) => Some(TableRef::Scope(*i)),
                        Ty::Entity(i) => Some(TableRef::Entity(*i)),
                        _ => None,
                    };
                    (*inner, tref)
                }
                Ty::Error => (Ty::Error, None),
                other => {
                    self.error(
                        format!(
                            "upstream derive `{target_name}` returns `{}`, expected a list `[Row]`",
                            other.display(self.tir)
                        ),
                        q.source.target.span,
                        None,
                    );
                    (Ty::Error, None)
                }
            }
        } else {
            self.error(
                format!("unknown query source `{target_name}`"),
                q.source.target.span,
                None,
            );
            (Ty::Error, None)
        };

        // Validate `with:` and `without:` member filters.
        for f in q
            .source
            .with_filters
            .iter()
            .chain(q.source.without_filters.iter())
        {
            if let Some(&c_idx) = self.tir.component_by_name.get(&f.name) {
                let (comp_tier, comp_target) = (
                    self.tir.components[c_idx].tier,
                    self.tir.components[c_idx].target,
                );
                if comp_tier == ast::StorageTier::Server && !self.kind.allows_server_reads() {
                    self.error(
                        format!(
                            "cannot filter by `server component {}` in a client-visible derive",
                            f.name
                        ),
                        f.span,
                        None,
                    );
                }
                if let Some(tref) = target_ref
                    && comp_target != tref
                {
                    let msg = format!(
                        "component `{}` targets `{}`, not `{}`",
                        f.name,
                        self.tir.table_name(comp_target),
                        self.tir.table_name(tref)
                    );
                    self.error(msg, f.span, None);
                }
                self.read_tables.insert(TableRef::Component(c_idx));
            } else if let Some(&t_idx) = self.tir.tag_by_name.get(&f.name) {
                let (tag_tier, tag_target) =
                    (self.tir.tags[t_idx].tier, self.tir.tags[t_idx].target);
                if tag_tier == ast::TagTier::Local && !self.kind.allows_local_reads() {
                    self.error(
                        format!("cannot filter by `local tag {}` in this context", f.name),
                        f.span,
                        None,
                    );
                }
                if let Some(tref) = target_ref
                    && tag_target != tref
                {
                    let msg = format!(
                        "tag `{}` targets `{}`, not `{}`",
                        f.name,
                        self.tir.table_name(tag_target),
                        self.tir.table_name(tref)
                    );
                    self.error(msg, f.span, None);
                }
                self.read_tables.insert(TableRef::Tag(t_idx));
            } else {
                self.error(
                    format!(
                        "unknown tag or component `{}` in `with:`/`without:`",
                        f.name
                    ),
                    f.span,
                    None,
                );
            }
        }

        // Bind query alias in a nested scope for pipe stages.
        self.push_scope();
        self.bind_loop_var(
            q.source.alias.name.clone(),
            row_ty.clone(),
            q.source.alias.span,
        );

        let mut out_row = row_ty;
        let mut is_first = false;

        for stage in &q.stages {
            match stage {
                QueryStage::Where { cond, .. } => {
                    let cty = self.check_expr(cond, Some(&Ty::Bool));
                    if !cty.is_error() && cty != Ty::Bool {
                        self.error(
                            format!(
                                "`where` condition has type `{}`, expected `Bool`",
                                cty.display(self.tir)
                            ),
                            cond.span,
                            None,
                        );
                    }
                }
                QueryStage::Join {
                    target, alias, on, ..
                } => {
                    let jty = if let Some(&s_idx) = self.tir.scope_by_name.get(&target.name) {
                        self.read_tables.insert(TableRef::Scope(s_idx));
                        Ty::Scope(s_idx)
                    } else if let Some(&e_idx) = self.tir.entity_by_name.get(&target.name) {
                        if self.tir.entities[e_idx].tier == ast::StorageTier::Server
                            && !self.kind.allows_server_reads()
                        {
                            self.error(
                                format!("cannot join `server entity {}` here", target.name),
                                target.span,
                                None,
                            );
                        }
                        self.read_tables.insert(TableRef::Entity(e_idx));
                        Ty::Entity(e_idx)
                    } else if let Some(&c_idx) = self.tir.component_by_name.get(&target.name) {
                        if self.tir.components[c_idx].tier == ast::StorageTier::Server
                            && !self.kind.allows_server_reads()
                        {
                            self.error(
                                format!("cannot join `server component {}` here", target.name),
                                target.span,
                                None,
                            );
                        }
                        self.read_tables.insert(TableRef::Component(c_idx));
                        Ty::Component(c_idx)
                    } else {
                        self.error(
                            format!("unknown join table `{}`", target.name),
                            target.span,
                            None,
                        );
                        Ty::Error
                    };
                    self.bind_loop_var(alias.name.clone(), jty, alias.span);
                    let on_ty = self.check_expr(on, Some(&Ty::Bool));
                    if !on_ty.is_error() && on_ty != Ty::Bool {
                        self.error(
                            format!(
                                "`join ... on` has type `{}`, expected `Bool`",
                                on_ty.display(self.tir)
                            ),
                            on.span,
                            None,
                        );
                    }
                }
                QueryStage::OrderBy { keys, .. } => {
                    for k in keys {
                        let kty = self.check_expr(&k.expr, None);
                        let inner = match &kty {
                            Ty::Option(i) => i.as_ref(),
                            other => other,
                        };
                        let ok = inner.is_error()
                            || matches!(
                                inner,
                                Ty::Int
                                    | Ty::Float
                                    | Ty::Bool
                                    | Ty::String
                                    | Ty::Instant
                                    | Ty::OrderKey
                                    | Ty::Id(_)
                            )
                            || matches!(inner, Ty::Enum(idx) if self.tir.enums[*idx].is_unit);
                        if !ok {
                            self.error(
                                format!(
                                    "cannot `order by` expression of type `{}`",
                                    kty.display(self.tir)
                                ),
                                k.expr.span,
                                None,
                            );
                        }
                    }
                }
                QueryStage::Limit { count, .. } => {
                    let cty = self.check_expr(count, Some(&Ty::Int));
                    if !cty.is_error() && cty != Ty::Int {
                        self.error(
                            format!("`limit` requires `Int`, found `{}`", cty.display(self.tir)),
                            count.span,
                            None,
                        );
                    }
                }
                QueryStage::Select { fields, span } => {
                    if fields.is_empty() {
                        self.error("`select` requires at least 1 field", *span, None);
                    }
                    let mut out_fields = Vec::new();
                    for (fname, fexpr) in fields {
                        let fty = self.check_expr(fexpr, None);
                        out_fields.push((fname.name.clone(), fty));
                    }
                    out_row = Ty::NamedTuple(out_fields);
                }
                QueryStage::First { .. } => {
                    is_first = true;
                }
            }
        }

        self.pop_scope();
        if is_first {
            Ty::Option(Box::new(out_row))
        } else {
            Ty::List(Box::new(out_row))
        }
    }

    fn check_if(
        &mut self,
        cond: &Expr,
        then_block: &ast::Block,
        else_block: Option<&ast::Block>,
        span: Span,
        expected: Option<&Ty>,
    ) -> Ty {
        let cty = self.check_expr(cond, Some(&Ty::Bool));
        if !cty.is_error() && cty != Ty::Bool {
            self.error(
                format!(
                    "condition has type `{}`, expected `Bool`",
                    cty.display(self.tir)
                ),
                cond.span,
                None,
            );
        }
        self.push_scope();
        let t_ty = self.check_block(then_block, expected);
        self.pop_scope();

        if let Some(eb) = else_block {
            self.push_scope();
            let e_ty = self.check_block(
                eb,
                expected.or(if t_ty.is_error() { None } else { Some(&t_ty) }),
            );
            self.pop_scope();
            if t_ty.is_error() {
                e_ty
            } else if e_ty.is_error() || t_ty == e_ty {
                t_ty
            } else {
                self.error(
                    format!(
                        "`if` branches have incompatible types `{}` and `{}`",
                        t_ty.display(self.tir),
                        e_ty.display(self.tir)
                    ),
                    span,
                    None,
                );
                Ty::Error
            }
        } else {
            if let Some(exp) = expected
                && *exp != Ty::Unit
                && !exp.is_error()
            {
                self.error(
                    format!(
                        "`if`/`unless` yielding `{}` requires an `else` branch",
                        exp.display(self.tir)
                    ),
                    span,
                    Some("add an `else` branch"),
                );
                return Ty::Error;
            }
            Ty::Unit
        }
    }

    fn check_case(
        &mut self,
        subject: &Expr,
        arms: &[ast::CaseArm],
        else_block: Option<&ast::Block>,
        span: Span,
        expected: Option<&Ty>,
    ) -> Ty {
        let subj_ty = self.check_expr(subject, None);
        let mut tracker = Exhaustiveness::new(&subj_ty, self.tir);
        let mut arm_ty: Option<Ty> = expected.cloned();

        for arm in arms {
            self.push_scope();
            for pat in &arm.patterns {
                let bindings = self.check_pattern(pat, &subj_ty, &mut tracker);
                if arm.patterns.len() == 1 {
                    for (bname, bty, bspan) in bindings {
                        self.bind_pattern_var(bname, bty, bspan);
                    }
                } else if !bindings.is_empty() {
                    self.error(
                        "multi-pattern `when` arm cannot bind payload variables",
                        pat.span,
                        None,
                    );
                }
            }
            let ty = self.check_block(&arm.body, arm_ty.as_ref());
            self.pop_scope();
            if let Some(prev) = &arm_ty {
                if !prev.is_error() && !ty.is_error() && prev != &ty {
                    self.error(
                        format!(
                            "`case` arm has type `{}`, expected `{}`",
                            ty.display(self.tir),
                            prev.display(self.tir)
                        ),
                        arm.span,
                        None,
                    );
                }
            } else if !ty.is_error() {
                arm_ty = Some(ty);
            }
        }

        if let Some(eb) = else_block {
            if tracker.is_exhaustive() {
                self.error("unreachable `else` arm in `case`", eb.span, None);
            }
            self.push_scope();
            let ty = self.check_block(eb, arm_ty.as_ref());
            self.pop_scope();
            if let Some(prev) = &arm_ty {
                if !prev.is_error() && !ty.is_error() && prev != &ty {
                    self.error(
                        format!(
                            "`else` arm has type `{}`, expected `{}`",
                            ty.display(self.tir),
                            prev.display(self.tir)
                        ),
                        eb.span,
                        None,
                    );
                }
            } else {
                arm_ty = Some(ty);
            }
        } else {
            tracker.report_missing(&subj_ty, self.tir, span, self.errors);
        }

        arm_ty.unwrap_or(Ty::Unit)
    }

    pub fn check_view_case(
        &mut self,
        subject: &Expr,
        arms: &[ast::CaseArm],
        else_block: Option<&ast::Block>,
        span: Span,
        ancestors: &ViewAncestors,
    ) {
        let subj_ty = self.check_expr(subject, None);
        let mut tracker = Exhaustiveness::new(&subj_ty, self.tir);

        for arm in arms {
            self.push_scope();
            for pat in &arm.patterns {
                let bindings = self.check_pattern(pat, &subj_ty, &mut tracker);
                if arm.patterns.len() == 1 {
                    for (bname, bty, bspan) in bindings {
                        self.bind_pattern_var(bname, bty, bspan);
                    }
                }
            }
            check_view_block(self, &arm.body, ancestors);
            self.pop_scope();
        }

        if let Some(eb) = else_block {
            if tracker.is_exhaustive() {
                self.error("unreachable `else` arm in `case`", eb.span, None);
            }
            self.push_scope();
            check_view_block(self, eb, ancestors);
            self.pop_scope();
        } else {
            tracker.report_missing(&subj_ty, self.tir, span, self.errors);
        }
    }

    fn check_pattern(
        &mut self,
        pat: &Pattern,
        subj_ty: &Ty,
        tracker: &mut Exhaustiveness,
    ) -> Vec<(String, Ty, Span)> {
        let mut bindings = Vec::new();
        if subj_ty.is_error() {
            match &pat.kind {
                PatternKind::PreludePayload {
                    binding: PatternBinding::Ident(id),
                    ..
                } => {
                    bindings.push((id.name.clone(), Ty::Error, id.span));
                }
                PatternKind::EnumVariant { fields, .. } => {
                    for (_, bind) in fields {
                        if let PatternBinding::Ident(id) = bind {
                            bindings.push((id.name.clone(), Ty::Error, id.span));
                        }
                    }
                }
                _ => {}
            }
            return bindings;
        }
        match &pat.kind {
            PatternKind::Wildcard => {
                tracker.mark_wildcard(pat.span, self.errors);
            }
            PatternKind::Bool(b) => {
                if *subj_ty != Ty::Bool {
                    self.error(
                        format!(
                            "bool pattern does not match `{}`",
                            subj_ty.display(self.tir)
                        ),
                        pat.span,
                        None,
                    );
                } else {
                    tracker.mark_key(if *b { "true" } else { "false" }, pat.span, self.errors);
                }
            }
            PatternKind::Int(n) => {
                if *subj_ty != Ty::Int {
                    self.error(
                        format!(
                            "integer pattern does not match `{}`",
                            subj_ty.display(self.tir)
                        ),
                        pat.span,
                        None,
                    );
                } else {
                    tracker.mark_key(&n.to_string(), pat.span, self.errors);
                }
            }
            PatternKind::Str(s) => {
                if *subj_ty != Ty::String {
                    self.error(
                        format!(
                            "string pattern does not match `{}`",
                            subj_ty.display(self.tir)
                        ),
                        pat.span,
                        None,
                    );
                } else {
                    tracker.mark_key(s, pat.span, self.errors);
                }
            }
            PatternKind::PreludeUnit(name) => match (name.as_str(), subj_ty) {
                ("None", Ty::Option(_)) => tracker.mark_key("None", pat.span, self.errors),
                ("Pending", Ty::ServerField(_)) => {
                    tracker.mark_key("Pending", pat.span, self.errors)
                }
                _ => {
                    self.error(
                        format!(
                            "pattern `{name}` does not match `{}`",
                            subj_ty.display(self.tir)
                        ),
                        pat.span,
                        Some("qualify user enum variants as `EnumName.Variant`"),
                    );
                }
            },
            PatternKind::PreludePayload { variant, binding } => match (variant.as_str(), subj_ty) {
                ("Some", Ty::Option(inner)) => {
                    tracker.mark_key("Some", pat.span, self.errors);
                    if let PatternBinding::Ident(id) = binding {
                        bindings.push((id.name.clone(), (**inner).clone(), id.span));
                    }
                }
                ("Ok", Ty::Result(ok, _)) => {
                    tracker.mark_key("Ok", pat.span, self.errors);
                    if let PatternBinding::Ident(id) = binding {
                        bindings.push((id.name.clone(), (**ok).clone(), id.span));
                    }
                }
                ("Err", Ty::Result(_, err)) => {
                    tracker.mark_key("Err", pat.span, self.errors);
                    if let PatternBinding::Ident(id) = binding {
                        bindings.push((id.name.clone(), (**err).clone(), id.span));
                    }
                }
                ("Confirmed", Ty::ServerField(inner)) => {
                    tracker.mark_key("Confirmed", pat.span, self.errors);
                    if let PatternBinding::Ident(id) = binding {
                        bindings.push((id.name.clone(), (**inner).clone(), id.span));
                    }
                }
                _ => {
                    self.error(
                        format!(
                            "pattern `{variant}(...)` does not match `{}`",
                            subj_ty.display(self.tir)
                        ),
                        pat.span,
                        None,
                    );
                }
            },
            PatternKind::EnumVariant {
                enum_name,
                variant,
                fields,
            } => {
                let Ty::Enum(e_idx) = subj_ty else {
                    self.error(
                        format!(
                            "enum pattern `{}.{}` does not match `{}`",
                            enum_name.name,
                            variant.name,
                            subj_ty.display(self.tir)
                        ),
                        pat.span,
                        None,
                    );
                    return bindings;
                };
                let enum_info_name = self.tir.enums[*e_idx].name.clone();
                if enum_info_name != enum_name.name {
                    self.error(
                        format!(
                            "pattern uses enum `{}`, expected `{}`",
                            enum_name.name, enum_info_name
                        ),
                        enum_name.span,
                        None,
                    );
                    return bindings;
                }
                let Some(vinfo) = self.tir.enums[*e_idx]
                    .variants
                    .iter()
                    .find(|v| v.name == variant.name)
                    .cloned()
                else {
                    self.error(
                        format!("unknown variant `{}.{}`", enum_info_name, variant.name),
                        variant.span,
                        None,
                    );
                    return bindings;
                };
                tracker.mark_key(&variant.name, pat.span, self.errors);
                let mut seen_f = HashSet::new();
                for (fname, bind) in fields {
                    if !seen_f.insert(fname.name.clone()) {
                        self.error(
                            format!("duplicate field `{}` in pattern", fname.name),
                            fname.span,
                            None,
                        );
                    }
                    let Some((_, fty, _)) = vinfo.fields.iter().find(|(n, _, _)| n == &fname.name)
                    else {
                        self.error(
                            format!(
                                "unknown field `{}` on `{}.{}`",
                                fname.name, enum_info_name, variant.name
                            ),
                            fname.span,
                            None,
                        );
                        continue;
                    };
                    if let PatternBinding::Ident(id) = bind {
                        bindings.push((id.name.clone(), fty.clone(), id.span));
                    }
                }
            }
        }
        bindings
    }

    pub fn check_handler_expr(&mut self, event_name: &str, expr: &Expr) {
        let prev_kind = self.kind;
        self.kind = ContextKind::Handler;

        match &expr.kind {
            ExprKind::HandlerBlock { param, body } => {
                if event_name == "on_input" && param.is_none() {
                    self.error(
                        "`on_input` requires a `|value|` parameter",
                        expr.span,
                        Some("write `on_input: do |val| ... end`"),
                    );
                } else if event_name != "on_input" && param.is_some() {
                    self.error(
                        format!("`{event_name}` does not take a block parameter"),
                        expr.span,
                        None,
                    );
                }
                self.push_scope();
                if let Some(p) = param {
                    self.bind_loop_var(p.name.clone(), Ty::String, p.span);
                }
                self.check_block(body, None);
                self.pop_scope();
            }
            ExprKind::HandlerStmt(stmt) => {
                if event_name == "on_input" {
                    self.error("`on_input` requires `do |value| ... end`", expr.span, None);
                }
                self.check_stmt(stmt);
            }
            _ => {
                if event_name == "on_input" {
                    self.error("`on_input` requires `do |value| ... end`", expr.span, None);
                }
                let _ = self.check_expr(expr, None);
            }
        }

        self.kind = prev_kind;
    }
}

fn supports_to_s(tir: &TirProgram, ty: &Ty) -> bool {
    match ty {
        Ty::Int | Ty::Float | Ty::Bool | Ty::String | Ty::Instant | Ty::Id(_) | Ty::OrderKey => {
            true
        }
        Ty::Enum(idx) => tir.enums[*idx].is_unit,
        _ => false,
    }
}

struct Exhaustiveness {
    expected: Option<Vec<String>>,
    covered: HashSet<String>,
    has_wildcard: bool,
}

impl Exhaustiveness {
    fn new(ty: &Ty, tir: &TirProgram) -> Exhaustiveness {
        let expected = match ty {
            Ty::Bool => Some(vec!["true".into(), "false".into()]),
            Ty::Option(_) => Some(vec!["Some".into(), "None".into()]),
            Ty::Result(_, _) => Some(vec!["Ok".into(), "Err".into()]),
            Ty::ServerField(_) => Some(vec!["Pending".into(), "Confirmed".into()]),
            Ty::Enum(idx) => Some(
                tir.enums[*idx]
                    .variants
                    .iter()
                    .map(|v| v.name.clone())
                    .collect(),
            ),
            _ => None,
        };
        Exhaustiveness {
            expected,
            covered: HashSet::new(),
            has_wildcard: false,
        }
    }

    fn is_exhaustive(&self) -> bool {
        if self.has_wildcard {
            return true;
        }
        if let Some(exp) = &self.expected {
            exp.iter().all(|k| self.covered.contains(k))
        } else {
            false
        }
    }

    fn mark_wildcard(&mut self, span: Span, errors: &mut Vec<Diagnostic>) {
        if self.is_exhaustive() {
            errors.push(Diagnostic::new("unreachable `_` pattern in `case`", span));
        }
        self.has_wildcard = true;
    }

    fn mark_key(&mut self, key: &str, span: Span, errors: &mut Vec<Diagnostic>) {
        if self.has_wildcard || !self.covered.insert(key.to_string()) {
            errors.push(Diagnostic::new(
                format!("duplicate or unreachable `when` pattern `{key}`"),
                span,
            ));
        }
    }

    fn report_missing(&self, ty: &Ty, tir: &TirProgram, span: Span, errors: &mut Vec<Diagnostic>) {
        if ty.is_error() || self.is_exhaustive() {
            return;
        }
        if let Some(exp) = &self.expected {
            let missing: Vec<&str> = exp
                .iter()
                .filter(|k| !self.covered.contains(k.as_str()))
                .map(String::as_str)
                .collect();
            errors.push(
                Diagnostic::new(
                    format!(
                        "non-exhaustive `case` on `{}`: missing {}",
                        ty.display(tir),
                        missing
                            .iter()
                            .map(|m| format!("`{m}`"))
                            .collect::<Vec<_>>()
                            .join(", ")
                    ),
                    span,
                )
                .label("cover all variants or add an `else` arm"),
            );
        } else {
            errors.push(
                Diagnostic::new(
                    format!("`case` on `{}` requires an `else` arm", ty.display(tir)),
                    span,
                )
                .label("add `else ...` to handle remaining values"),
            );
        }
    }
}
