//! Expression, statement, query, and pattern checker with visibility and purity enforcement.

use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet};

use crate::ast::{
    self, AssignOp, AssignTarget, BinaryOp, CallArg, Expr, ExprKind, Pattern, PatternBinding,
    PatternKind, Stmt, StmtKind, UnaryOp,
};
use crate::diag::{Diagnostic, did_you_mean, empty_parens_call_diag, empty_parens_variant_diag};
use crate::source::Span;
use crate::tir::*;

use super::view::{ViewAncestors, check_view_block};

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum ContextKind {
    Const,
    Predicate,
    Policy,
    DeriveCompute,
    Query,
    Def,
    LocalDef,
    ServerDef,
    Mutation,
    ServerAction,
    Seed { is_bootstrap: bool },
    MigrationBackfill,
    View,
    StaticRouteView,
    Handler,
}

impl ContextKind {
    fn allows_server_reads(self) -> bool {
        matches!(
            self,
            ContextKind::Policy
                | ContextKind::Predicate
                | ContextKind::ServerAction
                | ContextKind::ServerDef
                | ContextKind::Seed { .. }
                | ContextKind::MigrationBackfill
        )
    }

    fn allows_server_writes(self) -> bool {
        matches!(
            self,
            ContextKind::ServerAction
                | ContextKind::ServerDef
                | ContextKind::Seed { .. }
                | ContextKind::MigrationBackfill
        )
    }

    fn allows_local_reads(self) -> bool {
        matches!(
            self,
            ContextKind::LocalDef
                | ContextKind::DeriveCompute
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
                | ContextKind::DeriveCompute
                | ContextKind::Query
                | ContextKind::Mutation
                | ContextKind::ServerAction
                | ContextKind::ServerDef
                | ContextKind::Seed { .. }
                | ContextKind::MigrationBackfill
                | ContextKind::View
        )
    }

    fn allows_db_writes(self) -> bool {
        matches!(
            self,
            ContextKind::Mutation
                | ContextKind::ServerAction
                | ContextKind::ServerDef
                | ContextKind::Seed { .. }
                | ContextKind::MigrationBackfill
        )
    }

    fn allows_boundary_constructors(self) -> bool {
        matches!(
            self,
            ContextKind::Handler
                | ContextKind::ServerAction
                | ContextKind::ServerDef
                | ContextKind::Seed { .. }
                | ContextKind::MigrationBackfill
        )
    }

    fn allows_ensure_and_named_id(self) -> bool {
        matches!(
            self,
            ContextKind::Seed { .. } | ContextKind::MigrationBackfill
        )
    }

    fn is_seed(self) -> bool {
        matches!(self, ContextKind::Seed { .. })
    }

    fn allows_pending_check(self) -> bool {
        matches!(
            self,
            ContextKind::View
                | ContextKind::DeriveCompute
                | ContextKind::LocalDef
                | ContextKind::Handler
        )
    }

    fn stamped_as_server_field(self) -> bool {
        matches!(
            self,
            ContextKind::View | ContextKind::DeriveCompute | ContextKind::Handler
        )
    }

    fn forbids_stamped_reads(self) -> bool {
        matches!(
            self,
            ContextKind::Mutation | ContextKind::Def | ContextKind::LocalDef
        )
    }

    fn allows_relational_chains(self) -> bool {
        matches!(
            self,
            ContextKind::Policy
                | ContextKind::Predicate
                | ContextKind::Query
                | ContextKind::ServerAction
                | ContextKind::ServerDef
                | ContextKind::Seed { .. }
                | ContextKind::MigrationBackfill
        )
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum BindingKind {
    Local,
    Param,
    LoopVar,
}

impl BindingKind {
    fn label(self) -> &'static str {
        match self {
            BindingKind::Local => "local variable",
            BindingKind::Param => "parameter",
            BindingKind::LoopVar => "loop variable",
        }
    }
}

#[derive(Clone, Debug)]
struct LocalBinding {
    ty: Ty,
    span: Span,
    read_only: bool,
    declared_mut: bool,
    kind: BindingKind,
    check_unused: bool,
    used: bool,
    mutated: bool,
}

pub(crate) struct ExprChecker<'a, 'e> {
    pub tir: &'a mut TirProgram,
    pub kind: ContextKind,
    pub errors: &'e mut Vec<Diagnostic>,
    scopes: Vec<HashMap<String, LocalBinding>>,
    pub expected_return: Option<Ty>,
    pub current_server_action: Option<usize>,
    in_loop: bool,
    in_rel_where: bool,
    pub in_view_each_depth: usize,
    pub read_tables: HashSet<TableRef>,
    pub direct_read_tables: HashSet<TableRef>,
    pub read_columns: BTreeMap<TableRef, BTreeSet<String>>,
    pub written_tables: BTreeSet<TableRef>,
    pub applied_seeds: Vec<(usize, Span)>,
    pub called_predicates: Vec<(usize, Span)>,
    pub called_views: HashSet<usize>,
    pub called_derives: HashSet<usize>,
    pub called_queries: BTreeSet<usize>,
    pub called_defs: BTreeSet<usize>,
    pub uses_viewer: bool,
    pub uses_client: bool,
    pub uses_password: bool,
    pub uses_password_hash: bool,
    pub uses_password_verify: bool,
    pub uses_session: bool,
    pub uses_despawn: bool,
    pub mutates_non_local: bool,
    pub forbidden_schema_deps: HashSet<String>,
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
            current_server_action: None,
            in_loop: false,
            in_rel_where: false,
            in_view_each_depth: 0,
            read_tables: HashSet::new(),
            direct_read_tables: HashSet::new(),
            read_columns: BTreeMap::new(),
            written_tables: BTreeSet::new(),
            applied_seeds: Vec::new(),
            called_predicates: Vec::new(),
            called_views: HashSet::new(),
            called_derives: HashSet::new(),
            called_queries: BTreeSet::new(),
            called_defs: BTreeSet::new(),
            uses_viewer: false,
            uses_client: false,
            uses_password: false,
            uses_password_hash: false,
            uses_password_verify: false,
            uses_session: false,
            uses_despawn: false,
            mutates_non_local: false,
            forbidden_schema_deps: HashSet::new(),
        }
    }

    pub fn record_direct_table_read(&mut self, tref: TableRef) {
        self.read_tables.insert(tref);
        self.direct_read_tables.insert(tref);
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
            let mut entries: Vec<(&String, &LocalBinding)> = scope.iter().collect();
            entries.sort_by_key(|(name, b)| (b.span.start, *name));
            for (name, binding) in entries {
                if binding.check_unused {
                    self.tir
                        .local_mutated
                        .insert(binding.span, binding.declared_mut);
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
                    } else if binding.declared_mut && !binding.mutated && !name.starts_with('_') {
                        self.errors.push(
                            Diagnostic::new(
                                format!("mutable local `{name}` is never mutated"),
                                binding.span,
                            )
                            .label(format!("use `{name} = ...` for immutable local `{name}`")),
                        );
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
                declared_mut: false,
                kind: BindingKind::Param,
                check_unused: false,
                used: true,
                mutated: false,
            },
        );
    }

    pub fn bind_policy_param(&mut self, name: String, ty: Ty, span: Span) {
        self.scopes.last_mut().unwrap().insert(
            name,
            LocalBinding {
                ty,
                span,
                read_only: true,
                declared_mut: false,
                kind: BindingKind::Param,
                check_unused: true,
                used: false,
                mutated: false,
            },
        );
    }

    pub fn has_local(&self, name: &str) -> bool {
        self.lookup_any(name).is_some()
    }

    pub fn bind_loop_var(&mut self, name: String, ty: Ty, span: Span) {
        if name == "_" {
            return;
        }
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
                declared_mut: false,
                kind: BindingKind::LoopVar,
                check_unused: false,
                used: true,
                mutated: false,
            },
        );
    }

    fn bind_pattern_var(&mut self, name: String, ty: Ty, span: Span) {
        if name == "_" {
            return;
        }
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
                declared_mut: false,
                kind: BindingKind::Local,
                check_unused: true,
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
        let mut diverged = false;
        let len = block.stmts.len();
        for (i, stmt) in block.stmts.iter().enumerate() {
            if diverged {
                self.error(
                    "unreachable statement",
                    stmt.span,
                    Some("remove statements after `return`, `break`, or `next`"),
                );
                break;
            }
            let is_last = i + 1 == len;
            last_ty = if is_last {
                self.check_stmt_with_expected(stmt, expected)
            } else {
                let ty = self.check_stmt(stmt);
                if !ty.is_error()
                    && ty != Ty::Unit
                    && ty != Ty::Never
                    && let StmtKind::Expr(e) = &stmt.kind
                    && !matches!(
                        &e.kind,
                        ExprKind::Spawn { .. }
                            | ExprKind::Ensure { .. }
                            | ExprKind::CallAction { .. }
                            | ExprKind::Run { .. }
                    )
                {
                    self.error(
                        "unused expression value",
                        e.span,
                        Some("bind it to a local, prefix with `_ =`, or combine with the previous line"),
                    );
                }
                ty
            };
            if matches!(
                stmt.kind,
                StmtKind::Return { .. } | StmtKind::Break | StmtKind::Next
            ) || last_ty == Ty::Never
            {
                diverged = true;
            }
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
            StmtKind::Return { commit, value: opt } => {
                if matches!(
                    self.kind,
                    ContextKind::View | ContextKind::StaticRouteView | ContextKind::Policy
                ) {
                    self.error("`return` is not allowed here", stmt.span, None);
                    return Ty::Unit;
                }
                if *commit {
                    let is_result_action = self.kind == ContextKind::ServerAction
                        && matches!(self.expected_return, Some(Ty::Result(_, _)));
                    if !is_result_action {
                        self.error(
                            "`return commit` is only valid in a `Result`-returning `server action`",
                            stmt.span,
                            Some("use `return ...` instead"),
                        );
                    }
                    let is_direct_error = matches!(
                        opt,
                        Some(Expr {
                            kind: ExprKind::Call { callee, .. },
                            ..
                        }) if matches!(&callee.kind, ExprKind::TypeRef(n) if n == "Error")
                    );
                    if !is_direct_error {
                        self.error(
                            "`return commit` requires an `Error(...)` expression directly",
                            stmt.span,
                            Some("write `return commit Error(...)`"),
                        );
                    }
                }
                let exp = self.expected_return.clone();
                let got = match opt {
                    Some(e) => self.check_expr(e, exp.as_ref()),
                    None => Ty::Unit,
                };
                if let Some(e) = exp
                    && !e.is_error()
                    && !got.is_error()
                    && got != Ty::Never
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
                Ty::Never
            }
            StmtKind::Break | StmtKind::Next => {
                if !self.in_loop {
                    self.error("`break`/`next` outside loop", stmt.span, None);
                }
                Ty::Unit
            }
            StmtKind::While { cond, body } => {
                if self.kind == ContextKind::Mutation {
                    self.error(
                        "`while` loops are not allowed in `mutation`",
                        stmt.span,
                        Some("use bounded `.each { x => ... }` over a finite list instead"),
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
                empty_parens,
                binding,
                body,
            } => {
                if let Some(ep) = empty_parens {
                    self.errors.push(empty_parens_call_diag(".each", *ep));
                }
                if let Some(k) = key {
                    self.error(
                        "`key:` on `.each` is only valid inside a `view`",
                        k.span,
                        Some("remove the `key:` clause outside views"),
                    );
                }
                if binding.name != "_" {
                    super::reject_effect_suffix(binding, "loop variable", self.errors);
                }
                let coll_ty = self.check_expr(collection, None);
                let elem_ty = match coll_ty {
                    Ty::List(inner) => *inner,
                    Ty::Error => Ty::Error,
                    other => {
                        self.error(
                            format!(
                                "`.each` requires a list `[T]`, found `{}`",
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
            StmtKind::Navigate { target } => {
                self.mutates_non_local = true;
                if !self.kind.allows_local_writes() {
                    self.error(
                        "`goto` is only allowed in event handlers and `client function`",
                        stmt.span,
                        None,
                    );
                }
                let ty = self.check_expr(target, Some(&Ty::RouteTarget));
                if !ty.is_error() && ty != Ty::RouteTarget {
                    self.error(
                        format!(
                            "`goto` expects `Routes::<View>(...)`, found `{}`",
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
            StmtKind::OnKey { .. } => {
                self.error("`on_key` is only valid inside a `view`", stmt.span, None);
                Ty::Unit
            }
            StmtKind::Expr(e) => {
                if self.try_check_entity_op_stmt(e) {
                    Ty::Unit
                } else if let ExprKind::IfLet {
                    pattern,
                    value,
                    body,
                } = &e.kind
                {
                    self.check_if_let(pattern, value, body, e.span);
                    self.tir.expr_types.insert(e.span, Ty::Unit);
                    Ty::Unit
                } else if let ExprKind::Run {
                    name,
                    args,
                    empty_parens,
                } = &e.kind
                    && self.tir.mutation_by_name.contains_key(&name.name)
                {
                    if let Some(ep) = empty_parens {
                        let _ = ep; // zero-arg `run Mut()` requires `()` in 0.9
                    }
                    self.check_run_mutation(name, args, e.span);
                    self.tir.expr_types.insert(e.span, Ty::Unit);
                    Ty::Unit
                } else {
                    let ty = self.check_expr(e, expected);
                    if let ExprKind::CallAction { name, .. } = &e.kind
                        && matches!(ty, Ty::Result(_, _))
                        && matches!(expected, None | Some(Ty::Unit))
                    {
                        self.error(
                            format!("result of `server action {}` must be handled", name.name),
                            e.span,
                            Some("bind the `Result` or match it with `match`"),
                        );
                    }
                    if matches!(&e.kind, ExprKind::Spawn { .. } | ExprKind::Ensure { .. })
                        && matches!(expected, Some(Ty::Unit))
                    {
                        Ty::Unit
                    } else {
                        ty
                    }
                }
            }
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
            AssignTarget::Local(ident) if ident.name == "_" => {
                if op == AssignOp::MutAssign {
                    self.error(
                        "cannot use `<-` with discard target `_`",
                        span,
                        Some("use `_ = ...` to discard a value"),
                    );
                }
                let expected = ann.map(|t| super::resolve_type(self.tir, t, self.errors));
                let val_ty = self.check_expr(value, expected.as_ref());
                if let Some(exp) = expected
                    && !exp.is_error()
                    && !val_ty.is_error()
                    && exp != val_ty
                {
                    self.error(
                        format!(
                            "discarded value has type `{}`, expected `{}`",
                            val_ty.display(self.tir),
                            exp.display(self.tir)
                        ),
                        value.span,
                        None,
                    );
                }
            }
            AssignTarget::Local(ident) => {
                super::reject_effect_suffix(ident, "local variable", self.errors);
                let existing = self
                    .lookup_any(&ident.name)
                    .map(|(_, b)| (b.ty.clone(), b.read_only, b.declared_mut, b.kind));

                if let Some((existing_ty, read_only, declared_mut, bkind)) = existing {
                    if ann.is_some() {
                        self.error(
                            format!("cannot shadow `{}`", ident.name),
                            ident.span,
                            Some("omit the type annotation to reassign, or choose a new name"),
                        );
                        return;
                    }
                    if read_only {
                        if bkind == BindingKind::Local && !declared_mut {
                            self.error(
                                format!("cannot reassign immutable local `{}`", ident.name),
                                ident.span,
                                Some(&format!(
                                    "declare `{}` with `{} <- ...` to mutate it",
                                    ident.name, ident.name
                                )),
                            );
                        } else {
                            self.error(
                                format!(
                                    "cannot reassign read-only {} `{}`",
                                    bkind.label(),
                                    ident.name
                                ),
                                ident.span,
                                Some("parameters, loop variables, and pattern bindings are read-only"),
                            );
                        }
                        return;
                    }
                    if op == AssignOp::Assign {
                        self.error(
                            format!("cannot reassign mutable local `{}` with `=`", ident.name),
                            ident.span,
                            Some(&format!(
                                "use `{} <- ...` to reassign mutable local `{}`",
                                ident.name, ident.name
                            )),
                        );
                        return;
                    }
                    let val_ty = self.check_expr(value, Some(&existing_ty));
                    if !val_ty.is_error() && !existing_ty.is_error() && val_ty != existing_ty {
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
                    let declared_mut = op == AssignOp::MutAssign;
                    self.scopes.last_mut().unwrap().insert(
                        ident.name.clone(),
                        LocalBinding {
                            ty: final_ty,
                            span: ident.span,
                            read_only: !declared_mut,
                            declared_mut,
                            kind: BindingKind::Local,
                            check_unused: true,
                            used: false,
                            mutated: false,
                        },
                    );
                }
            }
            AssignTarget::ResourceField { resource, field } => {
                self.mutates_non_local = true;
                if op == AssignOp::Assign {
                    self.error(
                        format!(
                            "cannot mutate `client resource` field `{}.{}` with `=`",
                            resource.name, field.name
                        ),
                        span,
                        Some(&format!(
                            "use `<-` to mutate `{}.{}`",
                            resource.name, field.name
                        )),
                    );
                }
                if !self.kind.allows_local_writes() {
                    self.error(
                        format!(
                            "cannot mutate `client resource {}` outside an event handler or `client function`",
                            resource.name
                        ),
                        span,
                        Some("client resources are client-only and read-only during rendering"),
                    );
                }
                let Some(&idx) = self.tir.client_resource_by_name.get(&resource.name) else {
                    self.error(
                        format!("unknown `client resource` `{}`", resource.name),
                        resource.span,
                        None,
                    );
                    let _ = self.check_expr(value, None);
                    return;
                };
                let fty = self.tir.client_resources[idx]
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
                if !val_ty.is_error() && !fty.is_error() && val_ty != fty {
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

    fn check_spawn(&mut self, target: &ast::Ident, args: &[CallArg], span: Span) -> Ty {
        self.mutates_non_local = true;
        if !self.kind.allows_db_writes() {
            self.error(
                "`spawn` is only allowed inside a `mutation`, `server action`, `server function`, `seed`, or `backfill`",
                span,
                None,
            );
            return Ty::Error;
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
                if ent.tier == ast::StorageTier::Server && !self.kind.allows_server_writes() {
                    self.error(
                        format!(
                            "cannot `spawn` `server entity {}` inside a synced `mutation`",
                            ent.name
                        ),
                        target.span,
                        Some("synced mutations cannot touch server-only tables"),
                    );
                    return Ty::Error;
                }
                (TableRef::Entity(e_idx), ent.columns.clone(), ent.scope)
            } else {
                self.error(
                    format!("unknown `scope` or `entity` `{}` in `spawn`", target.name),
                    target.span,
                    None,
                );
                return Ty::Error;
            };
        self.written_tables.insert(table_ref);

        let mut provided = HashSet::new();
        let expected_id_ty = Ty::Id(table_ref);
        let mut provided_scope = false;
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
            if key.name == "scope" {
                provided_scope = true;
                if let Some(sc_idx) = expected_scope {
                    let sc_ty = self.check_expr(&arg.value, Some(&Ty::Scope(sc_idx)));
                    let ok = sc_ty == Ty::Scope(sc_idx) || sc_ty == Ty::Id(TableRef::Scope(sc_idx));
                    if !sc_ty.is_error() && !ok {
                        self.error(
                            format!(
                                "`scope:` has type `{}`, expected `{}`",
                                sc_ty.display(self.tir),
                                self.tir.scopes[sc_idx].name
                            ),
                            arg.value.span,
                            None,
                        );
                    }
                } else {
                    self.error(
                        format!(
                            "`{}` is not a scoped entity and cannot take `scope:`",
                            target.name
                        ),
                        key.span,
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
                ast::ColumnModifier::Server if !self.kind.allows_server_writes() => {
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
                ast::ColumnModifier::Server | ast::ColumnModifier::None => {}
            }
            let got = self.check_expr(&arg.value, Some(&col.ty));
            self.check_fk_compatible(&got, &col.ty, arg.value.span, &col.name);
        }

        if let Some(sc_idx) = expected_scope
            && !provided_scope
        {
            self.error(
                format!(
                    "`spawn {}` requires `scope: <{}>`",
                    target.name, self.tir.scopes[sc_idx].name
                ),
                span,
                Some("pass the parent scope with `scope: <expr>` inside `spawn Entity(...)`"),
            );
        }

        if !provided.contains("id") {
            self.error(
                format!(
                    "`spawn {}` requires an explicit `id:` argument",
                    target.name
                ),
                span,
                Some("pass an explicit `Id<T>` argument (for example `Id.new()`)"),
            );
        }
        for col in &cols {
            let required = match col.modifier {
                ast::ColumnModifier::None => true,
                ast::ColumnModifier::Server => self.kind.allows_server_writes(),
                ast::ColumnModifier::Stamped => false,
            } && !col.has_default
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
        self.tir.table_ty(table_ref)
    }

    fn try_check_entity_op_stmt(&mut self, expr: &Expr) -> bool {
        match &expr.kind {
            ExprKind::MethodCall {
                target,
                method,
                args,
                ..
            } => match method.name.as_str() {
                "update" => {
                    self.error(
                        "`.update` is not supported",
                        method.span,
                        Some("add trailing `!` to state-mutating method: `.update!(...)`"),
                    );
                    true
                }
                "update!" => {
                    if let Some(tref) = self.check_update_ret(target, args, expr.span) {
                        self.tir
                            .entity_ops
                            .insert(expr.span, EntityOp::Update { target_table: tref });
                    }
                    true
                }
                "add" => {
                    self.error(
                        "`.add` is not supported",
                        method.span,
                        Some("add trailing `!` to state-mutating method: `.add!(...)`"),
                    );
                    true
                }
                "add!" => {
                    if args.len() != 1 || args[0].name.is_some() {
                        self.error(
                            "`.add!(...)` expects 1 positional `Tag` or `Component(...)` argument",
                            expr.span,
                            None,
                        );
                        return true;
                    }
                    match &args[0].value.kind {
                        ExprKind::TypeRef(name) => {
                            if let Some(&t_idx) = self.tir.tag_by_name.get(name) {
                                let ident = ast::Ident {
                                    name: name.clone(),
                                    span: args[0].value.span,
                                };
                                self.check_add_tag(&ident, target, expr.span);
                                self.tir
                                    .entity_ops
                                    .insert(expr.span, EntityOp::AddTag { tag_idx: t_idx });
                            } else if self.tir.component_by_name.contains_key(name) {
                                self.error(
                                    format!(
                                        "`entity.add!({name})` requires `(...)` for components"
                                    ),
                                    args[0].value.span,
                                    Some(&format!("write `entity.add!({name}(...))`")),
                                );
                            } else {
                                self.error(
                                    format!("unknown tag or component `{name}`"),
                                    args[0].value.span,
                                    None,
                                );
                            }
                        }
                        ExprKind::Call {
                            callee,
                            args: comp_args,
                            ..
                        } => {
                            if let ExprKind::TypeRef(comp_name) = &callee.kind
                                && let Some(&c_idx) = self.tir.component_by_name.get(comp_name)
                            {
                                let ident = ast::Ident {
                                    name: comp_name.clone(),
                                    span: callee.span,
                                };
                                self.check_set_component(&ident, target, comp_args, expr.span);
                                self.tir
                                    .entity_ops
                                    .insert(expr.span, EntityOp::AddComponent { comp_idx: c_idx });
                            } else {
                                self.error(
                                    "`.add!(...)` expects a `Tag` or `Component(...)` argument",
                                    args[0].value.span,
                                    None,
                                );
                            }
                        }
                        _ => {
                            self.error(
                                "`.add!(...)` expects a `Tag` or `Component(...)` argument",
                                args[0].value.span,
                                None,
                            );
                        }
                    }
                    true
                }
                "push" => {
                    self.error(
                        "`.push` is not supported",
                        method.span,
                        Some("add trailing `!` to state-mutating method: `.push!(...)`"),
                    );
                    true
                }
                "push!" => {
                    self.check_list_push_op(target, args, expr.span);
                    true
                }
                "set" => {
                    self.error(
                        "`.set` is not supported",
                        method.span,
                        Some("add trailing `!` to state-mutating method: `.set!(...)`"),
                    );
                    true
                }
                "set!" => {
                    self.check_map_mut_op(MapMutOp::Set, target, args, expr.span);
                    true
                }
                "remove" => {
                    self.error(
                        "`.remove` is not supported",
                        method.span,
                        Some("add trailing `!` to state-mutating method: `.remove!(...)`"),
                    );
                    true
                }
                "remove!" => {
                    // Distinguish `map.remove!(k)` from `entity.remove!(Tag|Component)`.
                    let is_map_target = match &target.kind {
                        ExprKind::Var(vname) => self
                            .lookup_any(vname)
                            .is_some_and(|(_, b)| matches!(b.ty, Ty::Map(_, _))),
                        ExprKind::Const(cname) => self
                            .tir
                            .const_by_name
                            .get(cname)
                            .is_some_and(|&i| matches!(self.tir.consts[i].ty, Ty::Map(_, _))),
                        _ => args
                            .first()
                            .is_some_and(|a| !matches!(a.value.kind, ExprKind::TypeRef(_))),
                    };
                    if is_map_target {
                        self.check_map_mut_op(MapMutOp::Remove, target, args, expr.span);
                        return true;
                    }
                    if args.len() != 1 || args[0].name.is_some() {
                        self.error(
                            "`.remove!(...)` expects 1 positional `Component` or `Tag` argument",
                            expr.span,
                            None,
                        );
                        return true;
                    }
                    let ExprKind::TypeRef(name) = &args[0].value.kind else {
                        self.error(
                            "`.remove!(...)` expects a `PascalCase` component or tag name",
                            args[0].value.span,
                            None,
                        );
                        return true;
                    };
                    let ident = ast::Ident {
                        name: name.clone(),
                        span: args[0].value.span,
                    };
                    self.check_remove(&ident, target, expr.span);
                    if let Some(&c_idx) = self.tir.component_by_name.get(name) {
                        self.tir
                            .entity_ops
                            .insert(expr.span, EntityOp::RemoveComponent { comp_idx: c_idx });
                    } else if let Some(&t_idx) = self.tir.tag_by_name.get(name) {
                        self.tir
                            .entity_ops
                            .insert(expr.span, EntityOp::RemoveTag { tag_idx: t_idx });
                    }
                    true
                }
                "despawn" => {
                    self.error(
                        "`.despawn` is not supported",
                        method.span,
                        Some("add trailing `!` to state-mutating method: `.despawn!()`"),
                    );
                    true
                }
                "despawn!" => {
                    if !args.is_empty() {
                        self.error("`.despawn!()` takes no arguments", expr.span, None);
                    }
                    if let Some(tref) = self.check_despawn_ret(target, expr.span) {
                        self.tir
                            .entity_ops
                            .insert(expr.span, EntityOp::Despawn { target_table: tref });
                    }
                    true
                }
                "clear" => {
                    if let ExprKind::TypeRef(tag_name) = &target.kind
                        && self.tir.tag_by_name.contains_key(tag_name)
                    {
                        self.error(
                            "`.clear` is not supported",
                            method.span,
                            Some(&format!("add trailing `!`: `{tag_name}.clear!()`")),
                        );
                        return true;
                    }
                    false
                }
                "clear!" => {
                    if let ExprKind::TypeRef(tag_name) = &target.kind
                        && let Some(&t_idx) = self.tir.tag_by_name.get(tag_name)
                    {
                        if !args.is_empty() {
                            self.error("`.clear!()` takes no arguments", expr.span, None);
                        }
                        let ident = ast::Ident {
                            name: tag_name.clone(),
                            span: target.span,
                        };
                        self.check_clear_tag(&ident, expr.span);
                        self.tir
                            .entity_ops
                            .insert(expr.span, EntityOp::ClearClientTag { tag_idx: t_idx });
                        return true;
                    }
                    false
                }
                _ => false,
            },
            ExprKind::Field { target, field } => match field.name.as_str() {
                "despawn" | "despawn!" => {
                    self.error(
                        format!("missing `()` on call to `.{}`", field.name),
                        field.span,
                        Some("write `.despawn!()` with `()`"),
                    );
                    true
                }
                "clear" | "clear!" => {
                    if let ExprKind::TypeRef(tag_name) = &target.kind
                        && self.tir.tag_by_name.contains_key(tag_name)
                    {
                        self.error(
                            format!("missing `()` on call to `{tag_name}.{}`", field.name),
                            field.span,
                            Some(&format!("write `{tag_name}.clear!()` with `()`")),
                        );
                        return true;
                    }
                    false
                }
                _ => false,
            },
            _ => false,
        }
    }

    fn check_list_push_op(&mut self, target: &Expr, args: &[CallArg], span: Span) {
        if matches!(
            self.kind,
            ContextKind::View
                | ContextKind::StaticRouteView
                | ContextKind::Policy
                | ContextKind::Predicate
                | ContextKind::Query
                | ContextKind::Const
        ) {
            self.error(
                "list mutation `.push!` is not allowed in this context",
                span,
                Some("mutate local list variables inside `function`, `client function`, `server function`, `derive`, `mutation`, `server action`, `seed`, `backfill`, or event handlers"),
            );
            return;
        }
        let elem_ty = match &target.kind {
            ExprKind::Var(vname) => {
                if let Some(b) = self.lookup_mut(vname) {
                    b.used = true;
                    if b.read_only {
                        let hint = if b.kind == BindingKind::Local && !b.declared_mut {
                            format!("declare `{vname}` with `{vname} <- ...` to mutate it")
                        } else {
                            format!("copy `{vname}` into a mutable local with `next <- ...` first")
                        };
                        let kind_label = b.kind.label();
                        self.error(
                            format!("cannot call `.push!` on immutable {kind_label} `{vname}`"),
                            span,
                            Some(&hint),
                        );
                        return;
                    }
                    b.mutated = true;
                    let b_ty = b.ty.clone();
                    match b_ty {
                        Ty::List(inner) => *inner,
                        Ty::Error => return,
                        other => {
                            let disp = other.display(self.tir);
                            self.error(
                                format!("`.push!` requires a list `[T]`, found `{disp}`"),
                                target.span,
                                None,
                            );
                            return;
                        }
                    }
                } else {
                    self.error(format!("unknown variable `{vname}`"), target.span, None);
                    return;
                }
            }
            _ => {
                let _ = self.check_expr(target, None);
                self.error(
                    "`.push!` requires a `<-`-declared mutable local list variable",
                    target.span,
                    Some("declare a mutable local list with `xs <- [...]` first"),
                );
                return;
            }
        };
        self.tir
            .expr_types
            .insert(target.span, Ty::List(Box::new(elem_ty.clone())));
        let params = vec![("value".into(), elem_ty)];
        self.check_positional_args("List.push!", &params, args, span);
        self.tir.expr_types.insert(span, Ty::Unit);
    }

    fn check_map_mut_op(&mut self, op: MapMutOp, target: &Expr, args: &[CallArg], span: Span) {
        let op_name = match op {
            MapMutOp::Set => ".set!",
            MapMutOp::Remove => ".remove!",
        };
        if matches!(
            self.kind,
            ContextKind::View
                | ContextKind::StaticRouteView
                | ContextKind::Policy
                | ContextKind::Predicate
                | ContextKind::Query
                | ContextKind::Const
        ) {
            self.error(
                format!("map mutation `{op_name}` is not allowed in this context"),
                span,
                Some("mutate local `Map` variables inside `function`, `client function`, `server function`, `derive`, `mutation`, `server action`, `seed`, `backfill`, or event handlers"),
            );
            return;
        }
        let (k_ty, v_ty) = match &target.kind {
            ExprKind::Var(vname) => {
                if let Some(b) = self.lookup_mut(vname) {
                    b.used = true;
                    if b.read_only {
                        let hint = if b.kind == BindingKind::Local && !b.declared_mut {
                            format!("declare `{vname}` with `{vname} <- ...` to mutate it")
                        } else {
                            format!("assign `{vname}` to a mutable local with `next <- ...` first")
                        };
                        let kind_label = b.kind.label();
                        self.error(
                            format!("cannot call `{op_name}` on immutable {kind_label} `{vname}`"),
                            span,
                            Some(&hint),
                        );
                        return;
                    }
                    b.mutated = true;
                    let b_ty = b.ty.clone();
                    match b_ty {
                        Ty::Map(k, v) => (*k, *v),
                        Ty::Error => return,
                        other => {
                            let disp = other.display(self.tir);
                            self.error(
                                format!("`{op_name}` requires a `Map<K, V>`, found `{disp}`"),
                                target.span,
                                None,
                            );
                            return;
                        }
                    }
                } else {
                    self.error(format!("unknown variable `{vname}`"), target.span, None);
                    return;
                }
            }
            _ => {
                let _ = self.check_expr(target, None);
                self.error(
                    format!("`{op_name}` requires a `<-`-declared mutable local `Map` variable"),
                    target.span,
                    Some("declare a mutable local map with `m <- Map.empty()` first"),
                );
                return;
            }
        };

        self.tir.expr_types.insert(
            target.span,
            Ty::Map(Box::new(k_ty.clone()), Box::new(v_ty.clone())),
        );
        match op {
            MapMutOp::Set => {
                let params = vec![("key".into(), k_ty), ("value".into(), v_ty)];
                self.check_positional_args("Map.set!", &params, args, span);
            }
            MapMutOp::Remove => {
                let params = vec![("key".into(), k_ty)];
                self.check_positional_args("Map.remove!", &params, args, span);
            }
        }
        self.tir.map_mut_ops.insert(span, op);
        self.tir.expr_types.insert(span, Ty::Unit);
    }

    #[allow(clippy::too_many_arguments)]
    fn check_list_method_block(
        &mut self,
        target: &Expr,
        method: &ast::Ident,
        args: &[CallArg],
        empty_parens: Option<Span>,
        params: &[ast::Ident],
        body: &Expr,
        span: Span,
        expected: Option<&Ty>,
    ) -> Ty {
        match method.name.as_str() {
            "any?" | "all?" | "filter" | "map" => {
                let t_ty = self.check_expr(target, None);
                if method.name == "map"
                    && let Ty::Option(inner) = t_ty
                {
                    if matches!(
                        self.kind,
                        ContextKind::Policy | ContextKind::Predicate | ContextKind::Query
                    ) {
                        self.error(
                            "`Option.map` cannot be lowered to SQL in `policy`, `predicate`, or `query`",
                            span,
                            Some("use `match` or `if Some(x) = ...` in imperative code instead"),
                        );
                    }
                    if let Some(ep) = empty_parens {
                        self.errors.push(empty_parens_call_diag(".map", ep));
                    } else if !args.is_empty() {
                        self.error("`.map` takes no parenthesized arguments", span, None);
                    }
                    if params.len() != 1 {
                        self.error(
                            format!("`.map` block expects 1 parameter, found {}", params.len()),
                            span,
                            None,
                        );
                        return Ty::Error;
                    }
                    if params[0].name != "_" {
                        super::reject_effect_suffix(&params[0], "closure parameter", self.errors);
                    }
                    self.push_scope();
                    let in_view = self.kind == ContextKind::View;
                    if in_view {
                        self.in_view_each_depth += 1;
                    }
                    self.bind_loop_var(params[0].name.clone(), *inner, params[0].span);
                    let expected_body = match expected {
                        Some(Ty::Option(u)) => Some(u.as_ref()),
                        _ => None,
                    };
                    let body_ty = self.check_expr(body, expected_body);
                    if in_view {
                        self.in_view_each_depth -= 1;
                    }
                    self.pop_scope();
                    return match body_ty {
                        Ty::Error => Ty::Error,
                        Ty::Option(_) => {
                            self.error(
                                format!(
                                    "`Option.map` cannot produce nested `{}`",
                                    Ty::Option(Box::new(body_ty)).display(self.tir)
                                ),
                                body.span,
                                Some("use `match` instead of returning `Option<T>` inside `Option.map`"),
                            );
                            Ty::Error
                        }
                        Ty::Unit => {
                            self.error(
                                "`Option.map` cannot produce `Option<Unit>`",
                                body.span,
                                Some("use `if Some(x) = ...` for side effects on an `Option`"),
                            );
                            Ty::Error
                        }
                        other => Ty::Option(Box::new(other)),
                    };
                }
                let elem_ty = match t_ty {
                    Ty::List(inner) => *inner,
                    Ty::Error => Ty::Error,
                    other => {
                        let expected_desc = if method.name == "map" {
                            "a list `[T]` or `Option<T>`"
                        } else {
                            "a list `[T]`"
                        };
                        self.error(
                            format!(
                                "`.{}` requires {expected_desc}, found `{}`",
                                method.name,
                                other.display(self.tir)
                            ),
                            target.span,
                            None,
                        );
                        Ty::Error
                    }
                };
                if let Some(ep) = empty_parens {
                    self.errors
                        .push(empty_parens_call_diag(&format!(".{}", method.name), ep));
                } else if !args.is_empty() {
                    self.error(
                        format!("`.{}` takes no parenthesized arguments", method.name),
                        span,
                        None,
                    );
                }
                if params.len() != 1 {
                    self.error(
                        format!(
                            "`.{}` block expects 1 parameter, found {}",
                            method.name,
                            params.len()
                        ),
                        span,
                        None,
                    );
                    return Ty::Error;
                }
                if params[0].name != "_" {
                    super::reject_effect_suffix(&params[0], "closure parameter", self.errors);
                }
                self.push_scope();
                let in_view = self.kind == ContextKind::View;
                if in_view {
                    self.in_view_each_depth += 1;
                }
                self.bind_loop_var(params[0].name.clone(), elem_ty.clone(), params[0].span);
                let expected_body = match method.name.as_str() {
                    "any?" | "all?" | "filter" => Some(&Ty::Bool),
                    "map" => match expected {
                        Some(Ty::List(u)) => Some(u.as_ref()),
                        _ => None,
                    },
                    _ => None,
                };
                let body_ty = self.check_expr(body, expected_body);
                if in_view {
                    self.in_view_each_depth -= 1;
                }
                self.pop_scope();
                match method.name.as_str() {
                    "any?" | "all?" => {
                        if !body_ty.is_error() && body_ty != Ty::Bool {
                            self.error(
                                format!(
                                    "`.{}` block has type `{}`, expected `Bool`",
                                    method.name,
                                    body_ty.display(self.tir)
                                ),
                                body.span,
                                None,
                            );
                        }
                        Ty::Bool
                    }
                    "filter" => {
                        if !body_ty.is_error() && body_ty != Ty::Bool {
                            self.error(
                                format!(
                                    "`.filter` block has type `{}`, expected `Bool`",
                                    body_ty.display(self.tir)
                                ),
                                body.span,
                                None,
                            );
                        }
                        if elem_ty.is_error() {
                            Ty::Error
                        } else {
                            Ty::List(Box::new(elem_ty))
                        }
                    }
                    "map" => {
                        if body_ty.is_error() {
                            Ty::Error
                        } else {
                            Ty::List(Box::new(body_ty))
                        }
                    }
                    _ => unreachable!(),
                }
            }
            "group_by" => {
                let t_ty = self.check_expr(target, None);
                let elem_ty = match t_ty {
                    Ty::List(inner) => *inner,
                    Ty::Error => Ty::Error,
                    other => {
                        self.error(
                            format!(
                                "`.group_by` requires a list `[T]`, found `{}`",
                                other.display(self.tir)
                            ),
                            target.span,
                            None,
                        );
                        Ty::Error
                    }
                };
                if let Some(ep) = empty_parens {
                    self.errors.push(empty_parens_call_diag(".group_by", ep));
                } else if !args.is_empty() {
                    self.error("`.group_by` takes no parenthesized arguments", span, None);
                }
                if params.len() != 1 {
                    self.error(
                        format!(
                            "`.group_by` block expects 1 parameter, found {}",
                            params.len()
                        ),
                        span,
                        None,
                    );
                    return Ty::Error;
                }
                self.push_scope();
                let in_view = self.kind == ContextKind::View;
                if in_view {
                    self.in_view_each_depth += 1;
                }
                self.bind_loop_var(params[0].name.clone(), elem_ty.clone(), params[0].span);
                let key_ty = self.check_expr(body, None);
                if in_view {
                    self.in_view_each_depth -= 1;
                }
                self.pop_scope();
                if key_ty.is_error() || elem_ty.is_error() {
                    return Ty::Error;
                }
                if !key_ty.is_valid_map_key_type(self.tir) {
                    let hint = match &key_ty {
                        Ty::Entity(i) => format!(
                            "use `Id<{}>` via `.id` as the `Map` key",
                            self.tir.entities[*i].name
                        ),
                        Ty::Scope(i) => format!(
                            "use `Id<{}>` via `.id` as the `Map` key",
                            self.tir.scopes[*i].name
                        ),
                        _ => "map keys must be `Int`, `Bool`, `String`, `Instant`, `Id<T>`, `OrderKey`, or a unit `enum`".to_string(),
                    };
                    self.error(
                        format!(
                            "`.group_by` key has type `{}`, which cannot be used as a `Map` key",
                            key_ty.display(self.tir)
                        ),
                        body.span,
                        Some(&hint),
                    );
                    return Ty::Error;
                }
                self.tir.map_key_kinds.insert(span, key_ty.map_key_kind());
                Ty::Map(Box::new(key_ty), Box::new(Ty::List(Box::new(elem_ty))))
            }
            "sort_by" => {
                let t_ty = self.check_expr(target, None);
                let elem_ty = match t_ty {
                    Ty::List(inner) => *inner,
                    Ty::Error => Ty::Error,
                    other => {
                        self.error(
                            format!(
                                "`.sort_by` requires a list `[T]`, found `{}`",
                                other.display(self.tir)
                            ),
                            target.span,
                            None,
                        );
                        Ty::Error
                    }
                };
                if let Some(ep) = empty_parens {
                    self.errors.push(empty_parens_call_diag(".sort_by", ep));
                }
                let mut seen_desc = false;
                let mut seen_nulls = false;
                for arg in args {
                    let Some(k) = &arg.name else {
                        self.error(
                            "`.sort_by` only accepts named `desc:` and `nulls:` options",
                            arg.span,
                            None,
                        );
                        continue;
                    };
                    match k.name.as_str() {
                        "desc" => {
                            if seen_desc {
                                self.error("duplicate `desc:` option", k.span, None);
                            }
                            seen_desc = true;
                            let dty = self.check_expr(&arg.value, Some(&Ty::Bool));
                            if !dty.is_error() && dty != Ty::Bool {
                                self.error(
                                    format!(
                                        "`desc:` has type `{}`, expected `Bool`",
                                        dty.display(self.tir)
                                    ),
                                    arg.value.span,
                                    None,
                                );
                            }
                        }
                        "nulls" => {
                            if seen_nulls {
                                self.error("duplicate `nulls:` option", k.span, None);
                            }
                            seen_nulls = true;
                            match &arg.value.kind {
                                ExprKind::EnumVariant {
                                    enum_name,
                                    variant,
                                    args: vargs,
                                    empty_parens: vep,
                                } if enum_name.name == "Nulls"
                                    && matches!(variant.name.as_str(), "First" | "Last") =>
                                {
                                    if let Some(ep) = vep {
                                        self.errors.push(empty_parens_variant_diag(
                                            &format!("Nulls::{}", variant.name),
                                            *ep,
                                        ));
                                    } else if !vargs.is_empty() {
                                        self.error(
                                            format!("`Nulls::{}` takes no arguments", variant.name),
                                            arg.value.span,
                                            None,
                                        );
                                    }
                                }
                                _ => self.error(
                                    "`nulls:` requires `Nulls::First` or `Nulls::Last`",
                                    arg.value.span,
                                    None,
                                ),
                            }
                        }
                        other => self.error(
                            format!("unknown `.sort_by` option `{other}`"),
                            k.span,
                            Some("valid options are `desc:` and `nulls:`"),
                        ),
                    }
                }
                if params.len() != 1 {
                    self.error(
                        format!(
                            "`.sort_by` block expects 1 parameter, found {}",
                            params.len()
                        ),
                        span,
                        None,
                    );
                    return Ty::Error;
                }
                self.push_scope();
                let in_view = self.kind == ContextKind::View;
                if in_view {
                    self.in_view_each_depth += 1;
                }
                self.bind_loop_var(params[0].name.clone(), elem_ty.clone(), params[0].span);
                let key_ty = self.check_expr(body, None);
                if in_view {
                    self.in_view_each_depth -= 1;
                }
                self.pop_scope();
                if !key_ty.is_sortable_type(self.tir) {
                    self.error(
                        format!(
                            "cannot sort by expression of type `{}`",
                            key_ty.display(self.tir)
                        ),
                        body.span,
                        None,
                    );
                }
                if elem_ty.is_error() {
                    Ty::Error
                } else {
                    Ty::List(Box::new(elem_ty))
                }
            }
            _ => {
                self.error(
                    format!(
                        "relational combinator `.{}` requires a table or `query` source",
                        method.name
                    ),
                    span,
                    Some("start a query chain from `Table.in(scope)`, `Table.all()`, or an upstream `query`"),
                );
                Ty::Error
            }
        }
    }

    fn check_update(&mut self, target: &Expr, args: &[CallArg], span: Span) {
        let _ = self.check_update_ret(target, args, span);
    }

    fn check_update_ret(
        &mut self,
        target: &Expr,
        args: &[CallArg],
        span: Span,
    ) -> Option<TableRef> {
        self.mutates_non_local = true;
        if !self.kind.allows_db_writes() {
            self.error(
                "`.update!` is only allowed inside a `mutation`, `server action`, `server function`, `seed`, or `backfill`",
                span,
                None,
            );
            return None;
        }
        let target_ty = self.check_expr(target, None);
        let tref = self.extract_synced_table_ref(&target_ty, target.span, "`.update!`")?;
        self.written_tables.insert(tref);
        if args.is_empty() {
            self.error(
                "`.update!` requires at least one field assignment",
                span,
                None,
            );
            return Some(tref);
        }
        let cols = self.tir.table_columns(tref).to_vec();
        let tname = self.tir.table_name(tref).to_string();
        let mut seen = HashSet::new();
        for arg in args {
            let Some(key) = &arg.name else {
                self.error("`.update!` requires named field arguments", arg.span, None);
                continue;
            };
            if !seen.insert(key.name.clone()) {
                self.error(
                    format!("duplicate field `{}` in `.update!`", key.name),
                    key.span,
                    None,
                );
                continue;
            }
            if matches!(key.name.as_str(), "id" | "scope") {
                self.error(
                    format!("cannot modify `{}` in `.update!`", key.name),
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
                            "cannot modify `stamped` column `{}` in `.update!`",
                            col.name
                        ),
                        key.span,
                        Some("stamped columns are updated automatically by the server"),
                    );
                    continue;
                }
                ast::ColumnModifier::Server if !self.kind.allows_server_writes() => {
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
                ast::ColumnModifier::Server | ast::ColumnModifier::None => {}
            }
            let got = self.check_expr(&arg.value, Some(&col.ty));
            self.check_fk_compatible(&got, &col.ty, arg.value.span, &col.name);
        }
        Some(tref)
    }

    fn check_despawn(&mut self, target: &Expr, span: Span) {
        let _ = self.check_despawn_ret(target, span);
    }

    fn check_despawn_ret(&mut self, target: &Expr, span: Span) -> Option<TableRef> {
        self.mutates_non_local = true;
        if matches!(self.kind, ContextKind::Seed { is_bootstrap: true }) {
            self.error(
                "cannot call `.despawn!()` inside `bootstrap seed`",
                span,
                Some("bootstrap seeds must be non-destructive"),
            );
            let _ = self.check_expr(target, None);
            return None;
        }
        if !self.kind.allows_db_writes() {
            self.error(
                "`.despawn!()` is only allowed inside a `mutation`, `server action`, `server function`, `seed`, or `backfill`",
                span,
                None,
            );
            return None;
        }
        let ty = self.check_expr(target, None);
        let tref = self.extract_synced_table_ref(&ty, target.span, "`.despawn!()`")?;
        self.written_tables.insert(tref);
        self.uses_despawn = true;
        Some(tref)
    }

    fn check_set_component(
        &mut self,
        comp: &ast::Ident,
        target: &Expr,
        args: &[CallArg],
        span: Span,
    ) {
        self.mutates_non_local = true;
        if !self.kind.allows_db_writes() {
            self.error(
                "`.add!(Component(...))` is only allowed inside a `mutation`, `server action`, `server function`, `seed`, or `backfill`",
                span,
                None,
            );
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
        if self.tir.components[c_idx].tier == ast::StorageTier::Server
            && !self.kind.allows_server_writes()
        {
            self.error(
                format!(
                    "cannot add `server component {}` inside a synced `mutation`",
                    comp.name
                ),
                comp.span,
                None,
            );
            return;
        }
        let expected_target = self.tir.components[c_idx].target;
        self.written_tables.insert(TableRef::Component(c_idx));
        let target_ty = self.check_expr(target, None);
        self.check_attachment_match(&target_ty, expected_target, target.span, &comp.name);

        let cols = self.tir.components[c_idx].columns.clone();
        let mut seen = HashSet::new();
        for arg in args {
            let Some(key) = &arg.name else {
                self.error(
                    format!("`{}(...)` requires named field arguments", comp.name),
                    arg.span,
                    None,
                );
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
            match col.modifier {
                ast::ColumnModifier::Stamped => {
                    self.error(
                        format!("cannot set `stamped` column `{}` in `.add!`", col.name),
                        key.span,
                        Some("stamped columns are set automatically by the server"),
                    );
                    continue;
                }
                ast::ColumnModifier::Server if !self.kind.allows_server_writes() => {
                    self.error(
                        format!(
                            "cannot set `server` column `{}` in a synced `mutation`",
                            col.name
                        ),
                        key.span,
                        None,
                    );
                    continue;
                }
                ast::ColumnModifier::Server | ast::ColumnModifier::None => {}
            }
            let got = self.check_expr(&arg.value, Some(&col.ty));
            self.check_fk_compatible(&got, &col.ty, arg.value.span, &col.name);
        }
        for col in &cols {
            let required = match col.modifier {
                ast::ColumnModifier::None => true,
                ast::ColumnModifier::Server => self.kind.allows_server_writes(),
                ast::ColumnModifier::Stamped => false,
            } && !col.has_default
                && !matches!(col.ty, Ty::Option(_));
            if required && !seen.contains(&col.name) {
                self.error(
                    format!(
                        "missing required column `{}` in `{}(...)`",
                        col.name, comp.name
                    ),
                    span,
                    None,
                );
            }
        }
    }

    fn check_remove(&mut self, item: &ast::Ident, target: &Expr, span: Span) {
        self.mutates_non_local = true;
        if let Some(&c_idx) = self.tir.component_by_name.get(&item.name) {
            if !self.kind.allows_db_writes() {
                self.error(
                    "removing a component is only allowed inside a `mutation`, `server action`, `server function`, `seed`, or `backfill`",
                    span,
                    None,
                );
                return;
            }
            if self.tir.components[c_idx].tier == ast::StorageTier::Server
                && !self.kind.allows_server_writes()
            {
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
            self.written_tables.insert(TableRef::Component(c_idx));
            let ty = self.check_expr(target, None);
            self.check_attachment_match(&ty, expected, target.span, &item.name);
        } else if let Some(&t_idx) = self.tir.tag_by_name.get(&item.name) {
            let tier = self.tir.tags[t_idx].tier;
            match tier {
                ast::TagTier::Synced if !self.kind.allows_db_writes() => {
                    self.error(
                        format!(
                            "removing `synced tag {}` is only allowed inside a `mutation`, `server action`, `server function`, `seed`, or `backfill`",
                            item.name
                        ),
                        span,
                        None,
                    );
                }
                ast::TagTier::Client if !self.kind.allows_local_writes() => {
                    self.error(
                        format!("removing `client tag {}` is only allowed in event handlers and `client function`", item.name),
                        span,
                        Some("client tags cannot be touched inside a synced `mutation`"),
                    );
                }
                _ => {}
            }
            if tier == ast::TagTier::Synced {
                self.written_tables.insert(TableRef::Tag(t_idx));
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
        self.mutates_non_local = true;
        let Some(&t_idx) = self.tir.tag_by_name.get(&tag.name) else {
            self.error(format!("unknown tag `{}`", tag.name), tag.span, None);
            return;
        };
        let tier = self.tir.tags[t_idx].tier;
        match tier {
            ast::TagTier::Synced if !self.kind.allows_db_writes() => {
                self.error(
                    format!(
                        "adding `synced tag {}` is only allowed inside a `mutation`, `server action`, `server function`, `seed`, or `backfill`",
                        tag.name
                    ),
                    span,
                    None,
                );
            }
            ast::TagTier::Client if !self.kind.allows_local_writes() => {
                self.error(
                    format!(
                        "adding `client tag {}` is only allowed in event handlers and `client function`",
                        tag.name
                    ),
                    span,
                    Some("client tags cannot be touched inside a synced `mutation`"),
                );
            }
            _ => {}
        }
        if tier == ast::TagTier::Synced {
            self.written_tables.insert(TableRef::Tag(t_idx));
        }
        let expected = self.tir.tags[t_idx].target;
        let ty = self.check_expr(target, None);
        self.check_attachment_match(&ty, expected, target.span, &tag.name);
    }

    fn check_clear_tag(&mut self, tag: &ast::Ident, span: Span) {
        self.mutates_non_local = true;
        let Some(&t_idx) = self.tir.tag_by_name.get(&tag.name) else {
            self.error(format!("unknown tag `{}`", tag.name), tag.span, None);
            return;
        };
        if self.tir.tags[t_idx].tier != ast::TagTier::Client {
            self.error(
                format!(
                    "`.clear!()` is only valid on `client tag` (`{}` is synced)",
                    tag.name
                ),
                tag.span,
                Some("use `entity.remove!(Tag)` in a `mutation` for synced tags"),
            );
            return;
        }
        if !self.kind.allows_local_writes() {
            self.error(
                format!(
                    "`{}.clear!()` is only allowed in event handlers and `client function`",
                    tag.name
                ),
                span,
                Some("client tags cannot be touched inside a synced `mutation`"),
            );
        }
    }

    fn check_run_mutation(&mut self, name: &ast::Ident, args: &[CallArg], span: Span) {
        self.mutates_non_local = true;
        if !self.kind.allows_local_writes() {
            self.error(
                "`run` on a `mutation` is only allowed in event handlers and `client function`",
                span,
                None,
            );
            return;
        }
        let Some(&m_idx) = self.tir.mutation_by_name.get(&name.name) else {
            if self.tir.server_action_by_name.contains_key(&name.name) {
                self.error(
                    format!("`{}` is a `server action`, not a `mutation`", name.name),
                    name.span,
                    Some(&format!("use `call {}(...)` instead", name.name)),
                );
                return;
            }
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
        self.check_named_call_args(&name.name, &params, args, span, true);
    }

    fn check_call_action(&mut self, name: &ast::Ident, args: &[CallArg], span: Span) -> Ty {
        self.mutates_non_local = true;
        if self.tir.seed_by_name.contains_key(&name.name) {
            self.error(
                format!("`{}` is a `seed`, not a `server action`", name.name),
                name.span,
                Some(&format!("use `run {}()` inside a `seed`", name.name)),
            );
            return Ty::Error;
        }
        if !self.kind.allows_local_writes() {
            self.error(
                "`call` is only allowed in event handlers and `client function`",
                span,
                Some("move `call` into an event handler or `client function`"),
            );
            return Ty::Error;
        }
        let Some(&a_idx) = self.tir.server_action_by_name.get(&name.name) else {
            if self.tir.mutation_by_name.contains_key(&name.name) {
                self.error(
                    format!("`{}` is a `mutation`, not a `server action`", name.name),
                    name.span,
                    Some(&format!("use `run {}(...)` instead", name.name)),
                );
                return Ty::Error;
            }
            let candidates = self.tir.server_action_by_name.keys().map(String::as_str);
            let hint =
                did_you_mean(&name.name, candidates, 2).map(|s| format!("did you mean `{s}`?"));
            self.error(
                format!("unknown server action `{}`", name.name),
                name.span,
                hint.as_deref(),
            );
            return Ty::Error;
        };
        let params = self.tir.server_actions[a_idx].params.clone();
        let ret = self.tir.server_actions[a_idx].ret.clone();
        self.check_named_call_args(&name.name, &params, args, span, true);
        ret
    }

    fn check_ensure(
        &mut self,
        target: &ast::Ident,
        by: &[ast::Ident],
        by_span: Span,
        args: &[CallArg],
        span: Span,
    ) -> Ty {
        self.mutates_non_local = true;
        if !self.kind.allows_ensure_and_named_id() {
            self.error(
                "`ensure` is only allowed inside `seed`, `bootstrap seed`, or migration `backfill`",
                span,
                None,
            );
            return Ty::Error;
        }
        if self.tir.component_by_name.contains_key(&target.name) {
            self.error(
                format!("cannot use `ensure` on `component {}`", target.name),
                target.span,
                Some(&format!("use `entity.add!({}(...))` instead", target.name)),
            );
            return Ty::Error;
        }
        if self.tir.tag_by_name.contains_key(&target.name) {
            self.error(
                format!("cannot use `ensure` on `tag {}`", target.name),
                target.span,
                Some(&format!("use `entity.add!({})` instead", target.name)),
            );
            return Ty::Error;
        }
        let (table_ref, cols, indexes, expected_scope) =
            if let Some(&s_idx) = self.tir.scope_by_name.get(&target.name) {
                (
                    TableRef::Scope(s_idx),
                    self.tir.scopes[s_idx].columns.clone(),
                    self.tir.scopes[s_idx].indexes.clone(),
                    None,
                )
            } else if let Some(&e_idx) = self.tir.entity_by_name.get(&target.name) {
                let ent = &self.tir.entities[e_idx];
                (
                    TableRef::Entity(e_idx),
                    ent.columns.clone(),
                    ent.indexes.clone(),
                    ent.scope,
                )
            } else {
                self.error(
                    format!("unknown `scope` or `entity` `{}` in `ensure`", target.name),
                    target.span,
                    None,
                );
                return Ty::Error;
            };

        if by.is_empty() {
            self.error(
                format!(
                    "`ensure {}` requires `by [id]` or `by [col, ...]`",
                    target.name
                ),
                by_span,
                None,
            );
            return self.tir.table_ty(table_ref);
        }
        let by_name = by
            .iter()
            .map(|i| i.name.as_str())
            .collect::<Vec<_>>()
            .join(", ");

        let lookup = if by.len() == 1 && by[0].name == "id" {
            Some(EnsureLookup::Id)
        } else {
            let matched = indexes.iter().find(|idx| {
                idx.unique
                    && idx.columns.len() == by.len()
                    && idx.columns.iter().zip(by.iter()).all(|(c, b)| c == &b.name)
            });
            match matched {
                Some(idx) => {
                    let mut key_cols = Vec::new();
                    let mut has_scope = false;
                    if let Some(sc_idx) = expected_scope
                        && !idx.columns.iter().any(|c| c == "scope" || c == "_scope")
                    {
                        has_scope = true;
                        key_cols.push((
                            "scope".to_string(),
                            "_scope".to_string(),
                            Ty::Id(TableRef::Scope(sc_idx)),
                        ));
                    }
                    let mut nullable_err = false;
                    for col_name in &idx.columns {
                        if col_name == "scope" || col_name == "_scope" {
                            if let Some(sc_idx) = expected_scope
                                && !has_scope
                            {
                                has_scope = true;
                                key_cols.push((
                                    "scope".to_string(),
                                    "_scope".to_string(),
                                    Ty::Id(TableRef::Scope(sc_idx)),
                                ));
                            }
                        } else if col_name == "id" {
                            key_cols.push(("id".to_string(), "id".to_string(), Ty::Id(table_ref)));
                        } else if let Some(col) = cols.iter().find(|c| &c.name == col_name) {
                            if matches!(col.ty, Ty::Option(_)) {
                                self.error(
                                    format!(
                                        "`ensure` index `[{by_name}]` contains nullable column `{}`",
                                        col.name
                                    ),
                                    by_span,
                                    Some(
                                        "use `by [id]` with `Id.named(...)` or a `unique index [...]` over non-`Option` columns",
                                    ),
                                );
                                nullable_err = true;
                            } else {
                                key_cols.push((col.name.clone(), col.name.clone(), col.ty.clone()));
                            }
                        }
                    }
                    if nullable_err {
                        None
                    } else {
                        Some(EnsureLookup::UniqueIndex {
                            index_name: idx.name.clone(),
                            key_cols,
                        })
                    }
                }
                _ => {
                    self.error(
                        format!(
                            "`ensure {}` requires `by [id]` or a declared `unique index [{by_name}]` on `{}`",
                            target.name, target.name
                        ),
                        by_span,
                        None,
                    );
                    None
                }
            }
        };

        let field_args = args;
        let mut provided = HashSet::new();
        let expected_id_ty = Ty::Id(table_ref);
        let mut provided_scope = false;
        for arg in field_args {
            let Some(key) = &arg.name else {
                self.error(
                    "`ensure` requires named arguments",
                    arg.span,
                    Some("write `field: value`"),
                );
                continue;
            };
            if !provided.insert(key.name.clone()) {
                self.error(
                    format!("duplicate field `{}` in `ensure`", key.name),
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
            if key.name == "scope" {
                provided_scope = true;
                if let Some(sc_idx) = expected_scope {
                    let sc_ty = self.check_expr(&arg.value, Some(&Ty::Scope(sc_idx)));
                    let ok = sc_ty == Ty::Scope(sc_idx) || sc_ty == Ty::Id(TableRef::Scope(sc_idx));
                    if !sc_ty.is_error() && !ok {
                        self.error(
                            format!(
                                "`scope:` has type `{}`, expected `{}`",
                                sc_ty.display(self.tir),
                                self.tir.scopes[sc_idx].name
                            ),
                            arg.value.span,
                            None,
                        );
                    }
                } else {
                    self.error(
                        format!(
                            "`{}` is not a scoped entity and cannot take `scope:`",
                            target.name
                        ),
                        key.span,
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
            if col.modifier == ast::ColumnModifier::Stamped {
                self.error(
                    format!("cannot assign `stamped` column `{}` in `ensure`", col.name),
                    key.span,
                    Some("stamped columns are set automatically by the server"),
                );
                continue;
            }
            let got = self.check_expr(&arg.value, Some(&col.ty));
            self.check_fk_compatible(&got, &col.ty, arg.value.span, &col.name);
        }

        if let Some(sc_idx) = expected_scope
            && !provided_scope
        {
            self.error(
                format!(
                    "`ensure {}` requires `scope: <{}>`",
                    target.name, self.tir.scopes[sc_idx].name
                ),
                span,
                Some("pass the parent scope with `scope: <expr>` inside `ensure Entity(...)`"),
            );
        }

        match &lookup {
            Some(EnsureLookup::Id) if !provided.contains("id") => {
                self.error(
                    format!(
                        "`ensure {}` with `by [id]` requires an explicit `id:` argument",
                        target.name
                    ),
                    span,
                    Some("pass `id: Id.named(\"...\")` or `id: Id.new()`"),
                );
            }
            Some(EnsureLookup::UniqueIndex { key_cols, .. }) => {
                for (arg_name, _, _) in key_cols {
                    if !provided.contains(arg_name) {
                        self.error(
                            format!(
                                "missing index key `{arg_name}` required by `by [{by_name}]` in `ensure {}`",
                                target.name
                            ),
                            span,
                            None,
                        );
                    }
                }
            }
            _ => {}
        }

        for col in &cols {
            let required = col.modifier != ast::ColumnModifier::Stamped
                && !col.has_default
                && !matches!(col.ty, Ty::Option(_));
            if required && !provided.contains(&col.name) {
                self.error(
                    format!(
                        "missing required column `{}` in `ensure {}`",
                        col.name, target.name
                    ),
                    span,
                    None,
                );
            }
        }

        self.written_tables.insert(table_ref);
        if let Some(lookup) = lookup {
            self.tir.ensure_ops.insert(
                span,
                EnsureOp {
                    target: table_ref,
                    lookup,
                },
            );
        }
        self.tir.table_ty(table_ref)
    }

    fn check_run_seed(&mut self, name: &ast::Ident, args: &[CallArg], span: Span) -> Ty {
        if self.tir.server_action_by_name.contains_key(&name.name) {
            self.error(
                format!(
                    "`{}` is a `server action`, not a {}",
                    name.name,
                    if self.kind.is_seed() {
                        "`seed`"
                    } else {
                        "`mutation`"
                    }
                ),
                name.span,
                Some(&format!("use `call {}(...)` instead", name.name)),
            );
            return Ty::Error;
        }
        if !self.kind.is_seed() {
            self.error(
                "`run` on a `seed` is only allowed inside a `seed` or `bootstrap seed`",
                span,
                None,
            );
            return Ty::Error;
        }
        let Some(&s_idx) = self.tir.seed_by_name.get(&name.name) else {
            if self.tir.mutation_by_name.contains_key(&name.name) {
                self.error(
                    format!("`{}` is a `mutation`, not a `seed`", name.name),
                    name.span,
                    Some(&format!("use `run {}(...)` in an event handler", name.name)),
                );
                return Ty::Error;
            }
            if self.tir.server_action_by_name.contains_key(&name.name) {
                self.error(
                    format!("`{}` is a `server action`, not a `seed`", name.name),
                    name.span,
                    Some(&format!(
                        "use `call {}(...)` in an event handler",
                        name.name
                    )),
                );
                return Ty::Error;
            }
            let candidates = self.tir.seed_by_name.keys().map(String::as_str);
            let hint =
                did_you_mean(&name.name, candidates, 2).map(|s| format!("did you mean `{s}`?"));
            self.error(
                format!("unknown seed `{}`", name.name),
                name.span,
                hint.as_deref(),
            );
            return Ty::Error;
        };

        let target_is_bootstrap = self.tir.seeds[s_idx].is_bootstrap;
        if matches!(self.kind, ContextKind::Seed { is_bootstrap: true }) && !target_is_bootstrap {
            self.error(
                format!(
                    "cannot run dev/test seed `{}` from `bootstrap seed`",
                    name.name
                ),
                name.span,
                Some("bootstrap seeds may only run other `bootstrap seed` declarations"),
            );
        }

        let params: Vec<(String, Ty)> = self.tir.seeds[s_idx]
            .params
            .iter()
            .map(|(n, t, _)| (n.clone(), t.clone()))
            .collect();
        let ret = self.tir.seeds[s_idx].ret.clone();
        self.check_named_call_args(&name.name, &params, args, span, false);
        self.applied_seeds.push((s_idx, span));
        ret
    }

    fn extract_synced_table_ref(&mut self, ty: &Ty, span: Span, op: &str) -> Option<TableRef> {
        match ty {
            Ty::Scope(i) => Some(TableRef::Scope(*i)),
            Ty::Entity(i) => {
                if self.tir.entities[*i].tier == ast::StorageTier::Server
                    && !self.kind.allows_server_writes()
                {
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
                if self.tir.table_visibility(*t) == Visibility::ServerOnly
                    && !self.kind.allows_server_writes()
                {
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
        // Allow passing `Id<T>` or loaded `<T>` row at FK write and wire boundaries.
        let fk_ok = match (got, expected) {
            (Ty::Id(TableRef::Scope(a)), Ty::Scope(b))
            | (Ty::Scope(b), Ty::Id(TableRef::Scope(a))) => a == b,
            (Ty::Id(TableRef::Entity(a)), Ty::Entity(b))
            | (Ty::Entity(b), Ty::Id(TableRef::Entity(a))) => a == b,
            (Ty::Option(ga), Ty::Option(ea)) => match (ga.as_ref(), ea.as_ref()) {
                (Ty::Id(TableRef::Scope(a)), Ty::Scope(b))
                | (Ty::Scope(b), Ty::Id(TableRef::Scope(a))) => a == b,
                (Ty::Id(TableRef::Entity(a)), Ty::Entity(b))
                | (Ty::Entity(b), Ty::Id(TableRef::Entity(a))) => a == b,
                _ => false,
            },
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

    /// Checks `expr` and records its type in `tir.expr_types`.
    pub fn check_expr(&mut self, expr: &Expr, expected: Option<&Ty>) -> Ty {
        let ty = self.check_expr_kind(expr, expected);
        self.tir.expr_types.insert(expr.span, ty.clone());
        ty
    }

    fn check_expr_kind(&mut self, expr: &Expr, expected: Option<&Ty>) -> Ty {
        // Check Noon-native relational combinator chains before general method/field dispatch.
        if self.looks_like_relational_chain(expr) {
            return self.check_relational_chain(expr);
        }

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
                    if let ast::StrPart::Expr(sub, _) = p {
                        let ty = self.check_expr(sub, None);
                        if !ty.is_error() && !supports_to_s(self.tir, &ty) {
                            self.error(
                                format!(
                                    "cannot interpolate value of type `{}` into string",
                                    ty.display(self.tir)
                                ),
                                sub.span,
                                Some("`.to_s` is defined on primitives, `Instant`, `Id<T>`, `OrderKey`, and unit `enum`s"),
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
            ExprKind::NamedTuple(fields) => {
                if fields.is_empty() {
                    self.error("named tuple requires at least 1 field", expr.span, None);
                }
                let mut seen = HashSet::new();
                let mut out = Vec::new();
                for (name, val) in fields {
                    super::reject_effect_suffix(name, "tuple field", self.errors);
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
                } else if name == "continue" && self.in_loop {
                    self.error(
                        "`continue` is not supported",
                        expr.span,
                        Some("use `next` instead of `continue`"),
                    );
                    Ty::Error
                } else if let Some(&d_idx) = self.tir.def_by_name.get(name) {
                    let params = &self.tir.defs[d_idx].params;
                    let hint = if params.is_empty() {
                        format!("add `()` to call `{name}()`")
                    } else {
                        format!("call `{name}(...)` with its arguments")
                    };
                    self.error(
                        format!("missing `()` on call to function `{name}`"),
                        expr.span,
                        Some(&hint),
                    );
                    Ty::Error
                } else if let Some(&p_idx) = self.tir.predicate_by_name.get(name) {
                    let params = &self.tir.predicates[p_idx].params;
                    let hint = if params.is_empty() {
                        format!("add `()` to call `{name}()`")
                    } else {
                        format!("call `{name}(...)` with its arguments")
                    };
                    self.error(
                        format!("missing `()` on call to predicate `{name}`"),
                        expr.span,
                        Some(&hint),
                    );
                    Ty::Error
                } else if self.forbidden_schema_deps.contains(name) {
                    self.error(
                        format!(
                            "cannot reference schema-dependent `function` `{name}` inside `backfill`"
                        ),
                        expr.span,
                        Some("inline the logic directly against the intermediate schema in `backfill`"),
                    );
                    Ty::Error
                } else {
                    let live = self.all_visible_names();
                    let hint = did_you_mean(name, live.iter().map(String::as_str), 2)
                        .map(|s| format!("did you mean `{s}`?"));
                    self.error(
                        format!("unknown variable `{name}`"),
                        expr.span,
                        hint.as_deref(),
                    );
                    Ty::Error
                }
            }
            ExprKind::Const(name) => {
                if let Some(&idx) = self.tir.const_by_name.get(name) {
                    self.tir.consts[idx].ty.clone()
                } else if self.forbidden_schema_deps.contains(name) {
                    self.error(
                        format!(
                            "cannot reference schema-dependent constant `{name}` inside `backfill`"
                        ),
                        expr.span,
                        Some("inline the value directly in `backfill`"),
                    );
                    Ty::Error
                } else {
                    self.error(format!("unknown constant `{name}`"), expr.span, None);
                    Ty::Error
                }
            }
            ExprKind::TypeRef(name) => match name.as_str() {
                "Unit" => Ty::Unit,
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
                _ => {
                    if let Some(&idx) = self.tir.tag_by_name.get(name) {
                        if self.tir.tags[idx].tier == ast::TagTier::Client {
                            self.uses_client = true;
                        }
                        Ty::TagRef(idx)
                    } else if let Some(&idx) = self.tir.component_by_name.get(name) {
                        Ty::ComponentRef(idx)
                    } else if let Some(&idx) = self.tir.client_resource_by_name.get(name) {
                        self.uses_client = true;
                        if !self.kind.allows_local_reads() {
                            self.error(
                                format!("cannot access `client resource {name}` in this context"),
                                expr.span,
                                Some("client resources are client-only"),
                            );
                        }
                        Ty::ClientResource(idx)
                    } else if let Some(&d_idx) = self.tir.derive_by_name.get(name) {
                        let kind_word = if self.tir.derives[d_idx].kind == DeriveKind::Relational {
                            "query"
                        } else {
                            "derive"
                        };
                        let hint = if self.tir.derives[d_idx].params.is_empty() {
                            format!("add `()` to call `{name}()`")
                        } else {
                            format!("call `{name}(...)` with named arguments")
                        };
                        self.error(
                            format!("missing `()` on call to `{kind_word} {name}`"),
                            expr.span,
                            Some(&hint),
                        );
                        Ty::Error
                    } else if self.tir.mutation_by_name.contains_key(name) {
                        self.error(
                            format!("mutation `{name}` must be dispatched with `run`"),
                            expr.span,
                            Some(&format!("write `run {name}(...)` inside an event handler")),
                        );
                        Ty::Error
                    } else if self.tir.seed_by_name.contains_key(name) {
                        self.error(
                            format!("seed `{name}` must be invoked with `run`"),
                            expr.span,
                            Some(&format!("write `run {name}()` inside a `seed`")),
                        );
                        Ty::Error
                    } else {
                        let is_user_type = self.tir.enum_by_name.contains_key(name)
                            || self.tir.struct_by_name.contains_key(name)
                            || self.tir.scope_by_name.contains_key(name)
                            || self.tir.entity_by_name.contains_key(name)
                            || self.tir.view_by_name.contains_key(name);
                        if !is_user_type && name == "Pending" {
                            self.error(
                                "bare `Pending` is not supported",
                                expr.span,
                                Some("use `Stamped::Pending` instead"),
                            );
                        } else if !is_user_type && name == "Confirmed" {
                            self.error(
                                "bare `Confirmed` is not supported",
                                expr.span,
                                Some("use `Stamped::Confirmed(value)` instead"),
                            );
                        } else {
                            self.error(
                                format!("unexpected type name `{name}` used as a value"),
                                expr.span,
                                Some("qualify enum variants as `Enum::Variant`, or construct structs as `Name(...)`"),
                            );
                        }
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
            ExprKind::Field { target, field } => {
                self.check_field(target, field, expr.span, expected)
            }
            ExprKind::MethodCall {
                target,
                method,
                args,
                empty_parens,
            } => self.check_method_call(target, method, args, *empty_parens, expr.span, expected),
            ExprKind::Call {
                callee,
                args,
                empty_parens,
            } => self.check_call(callee, args, *empty_parens, expr.span, expected),
            ExprKind::CallAction { name, args, .. } => {
                self.check_call_action(name, args, expr.span)
            }
            ExprKind::Ensure {
                target,
                by,
                by_span,
                args,
            } => self.check_ensure(target, by, *by_span, args, expr.span),
            ExprKind::Run { name, args, .. } => {
                if self.tir.mutation_by_name.contains_key(&name.name) {
                    self.error(
                        format!(
                            "`run {}` is statement-only and does not return a value",
                            name.name
                        ),
                        expr.span,
                        Some(&format!(
                            "call `run {}(...)` as a standalone statement",
                            name.name
                        )),
                    );
                    Ty::Error
                } else {
                    self.check_run_seed(name, args, expr.span)
                }
            }
            ExprKind::Spawn { target, args } => self.check_spawn(target, args, expr.span),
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
            ExprKind::If {
                cond,
                then_block,
                else_block,
            } => self.check_if(cond, then_block, else_block.as_ref(), expr.span, expected),
            ExprKind::IfLet { .. } => {
                self.error(
                    "`if Pat = expr` is statement-only and cannot be used as a value",
                    expr.span,
                    Some("use `match` or `Option.map` for value-returning pattern matching"),
                );
                Ty::Error
            }
            ExprKind::Case {
                subject,
                arms,
                else_block,
            } => self.check_case(subject, arms, else_block.as_ref(), expr.span, expected),
            ExprKind::HandlerBlock { .. } => {
                self.error(
                    "event handler is only valid on view `on_*` props",
                    expr.span,
                    None,
                );
                Ty::Error
            }
            ExprKind::EnumVariant {
                enum_name,
                variant,
                args,
                empty_parens,
            } => self.check_enum_variant(
                enum_name,
                variant,
                args,
                *empty_parens,
                expr.span,
                expected,
            ),
            ExprKind::Ternary {
                cond,
                then_expr,
                else_expr,
            } => self.check_ternary(cond, then_expr, else_expr, expr.span, expected),
            ExprKind::Each { .. } => {
                self.error(
                    "`.each` yields `Unit` and cannot be used inside a value expression",
                    expr.span,
                    Some("use `.each { item => ... }` as a standalone statement"),
                );
                Ty::Error
            }
            ExprKind::MethodBlock {
                target,
                method,
                args,
                empty_parens,
                params,
                body,
            } => self.check_list_method_block(
                target,
                method,
                args,
                *empty_parens,
                params,
                body,
                expr.span,
                expected,
            ),
        }
    }

    fn check_enum_variant(
        &mut self,
        enum_name: &ast::Ident,
        variant: &ast::Ident,
        args: &[CallArg],
        empty_parens: Option<Span>,
        span: Span,
        expected: Option<&Ty>,
    ) -> Ty {
        if enum_name.name == "Color" {
            self.error(
                "`Color` values are only valid in `theme` and `style`",
                span,
                None,
            );
            return Ty::Error;
        }
        if enum_name.name == "Key" {
            self.error("`Key` values are only valid in `on_key`", span, None);
            return Ty::Error;
        }
        if enum_name.name == "KeyMod" {
            self.error(
                "`KeyMod` values are only valid in `on_key` `with [...]`",
                span,
                None,
            );
            return Ty::Error;
        }
        if enum_name.name == "Routes" {
            let view_name = &variant.name;
            let Some(&v_idx) = self.tir.view_by_name.get(view_name) else {
                self.error(
                    format!("unknown route view `Routes::{view_name}`"),
                    variant.span,
                    None,
                );
                return Ty::Error;
            };
            let Some(&r_idx) = self.tir.route_by_view.get(&v_idx) else {
                self.error(
                    format!("view `{view_name}` has no `route` declaration"),
                    variant.span,
                    None,
                );
                return Ty::Error;
            };
            let route = &self.tir.routes[r_idx];
            let params = route.params.clone();
            let required: Vec<bool> = params
                .iter()
                .map(|(n, _)| route.path_params.contains(n))
                .collect();
            let n_path = required.iter().filter(|r| **r).count();
            if n_path == 0 {
                if let Some(ep) = empty_parens {
                    self.errors.push(empty_parens_variant_diag(
                        &format!("Routes::{view_name}"),
                        ep,
                    ));
                } else if args.is_empty() {
                    self.tir.zero_arg_route_calls.insert(span, r_idx);
                } else if params.is_empty() {
                    self.error(
                        format!("route `Routes::{view_name}` takes no arguments"),
                        span,
                        Some(&format!("write `Routes::{view_name}` without `()`")),
                    );
                } else {
                    self.check_named_call_args_opt(
                        &format!("Routes::{view_name}"),
                        &params,
                        Some(&required),
                        args,
                        span,
                        true,
                    );
                }
                return Ty::RouteTarget;
            }
            if args.is_empty() && empty_parens.is_none() {
                self.error(
                    format!("route `Routes::{view_name}` requires {n_path} argument(s)"),
                    span,
                    Some(&format!(
                        "call `Routes::{view_name}(...)` with named arguments"
                    )),
                );
                return Ty::Error;
            }
            self.check_named_call_args_opt(
                &format!("Routes::{view_name}"),
                &params,
                Some(&required),
                args,
                span,
                true,
            );
            return Ty::RouteTarget;
        }
        if is_compile_time_builtin(&enum_name.name) {
            self.error(
                format!(
                    "`{}::{}` is a compile-time-only built-in and cannot be used as a runtime value",
                    enum_name.name, variant.name
                ),
                span,
                None,
            );
            return Ty::Error;
        }
        if enum_name.name == "Stamped" {
            match variant.name.as_str() {
                "Pending" => {
                    if let Some(ep) = empty_parens {
                        self.errors
                            .push(empty_parens_variant_diag("Stamped::Pending", ep));
                    } else if !args.is_empty() {
                        self.error("`Stamped::Pending` takes no arguments", span, None);
                    }
                    return match expected {
                        Some(Ty::Stamped(inner)) => Ty::Stamped(inner.clone()),
                        _ => {
                            self.error(
                                "cannot infer type of `Stamped::Pending`",
                                span,
                                Some("add a type annotation such as `x: Stamped<Instant> = Stamped::Pending`"),
                            );
                            Ty::Error
                        }
                    };
                }
                "Confirmed" => {
                    if args.is_empty() && empty_parens.is_none() {
                        self.error(
                            "`Stamped::Confirmed` requires a payload argument",
                            span,
                            Some("write `Stamped::Confirmed(value)`"),
                        );
                        return Ty::Error;
                    }
                    if args.len() != 1 || args[0].name.is_some() {
                        self.error(
                            "`Stamped::Confirmed(v)` takes 1 positional argument",
                            span,
                            Some("write `Stamped::Confirmed(value)`"),
                        );
                        return Ty::Error;
                    }
                    let inner_exp = match expected {
                        Some(Ty::Stamped(inner)) => Some(inner.as_ref()),
                        _ => None,
                    };
                    let ty = self.check_expr(&args[0].value, inner_exp);
                    return Ty::Stamped(Box::new(ty));
                }
                other => {
                    self.error(
                        format!("unknown `Stamped` variant `Stamped::{other}`"),
                        variant.span,
                        Some(
                            "valid variants are `Stamped::Pending` and `Stamped::Confirmed(value)`",
                        ),
                    );
                    return Ty::Error;
                }
            }
        }
        let Some(&e_idx) = self.tir.enum_by_name.get(&enum_name.name) else {
            self.error(
                format!("unknown enum `{}`", enum_name.name),
                enum_name.span,
                None,
            );
            return Ty::Error;
        };
        let var_fields = self.tir.enums[e_idx]
            .variants
            .iter()
            .find(|v| v.name == variant.name)
            .map(|v| v.fields.clone());
        let Some(fields) = var_fields else {
            self.error(
                format!("unknown variant `{}::{}`", enum_name.name, variant.name),
                variant.span,
                None,
            );
            return Ty::Error;
        };
        let has_parens = !args.is_empty() || empty_parens.is_some();
        if fields.is_empty() {
            if let Some(ep) = empty_parens {
                self.errors.push(empty_parens_variant_diag(
                    &format!("{}::{}", enum_name.name, variant.name),
                    ep,
                ));
            } else if !args.is_empty() {
                self.error(
                    format!(
                        "unit variant `{}::{}` does not take arguments",
                        enum_name.name, variant.name
                    ),
                    span,
                    Some(&format!(
                        "write `{}::{}` without `()`",
                        enum_name.name, variant.name
                    )),
                );
            }
            Ty::Enum(e_idx)
        } else {
            if !has_parens {
                self.error(
                    format!(
                        "variant `{}::{}` requires payload arguments",
                        enum_name.name, variant.name
                    ),
                    span,
                    Some(&format!(
                        "call it with named fields `{}::{}(field: val)`",
                        enum_name.name, variant.name
                    )),
                );
                return Ty::Enum(e_idx);
            }
            self.check_named_record_args(
                &format!("{}::{}", enum_name.name, variant.name),
                &fields,
                args,
                span,
            );
            Ty::Enum(e_idx)
        }
    }

    fn check_ternary(
        &mut self,
        cond: &Expr,
        then_expr: &Expr,
        else_expr: &Expr,
        span: Span,
        expected: Option<&Ty>,
    ) -> Ty {
        let cty = self.check_expr(cond, Some(&Ty::Bool));
        if !cty.is_error() && cty != Ty::Bool {
            self.error(
                format!(
                    "ternary condition has type `{}`, expected `Bool`",
                    cty.display(self.tir)
                ),
                cond.span,
                None,
            );
        }
        let t_ty = self.check_expr(then_expr, expected);
        let e_ty = self.check_expr(
            else_expr,
            expected.or(if t_ty.is_error() { None } else { Some(&t_ty) }),
        );
        if t_ty.is_error() {
            e_ty
        } else if e_ty.is_error() || t_ty == e_ty {
            t_ty
        } else {
            self.error(
                format!(
                    "ternary branches have incompatible types `{}` and `{}`",
                    t_ty.display(self.tir),
                    e_ty.display(self.tir)
                ),
                span,
                None,
            );
            Ty::Error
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
                        Some("use string interpolation `\"#{a}#{b}\"` instead"),
                    );
                    return Ty::Error;
                }
                if (lt == Ty::Int && rt == Ty::Float) || (lt == Ty::Float && rt == Ty::Int) {
                    self.error(
                        "cannot mix `Int` and `Float` without explicit conversion",
                        span,
                        Some("convert explicitly with `.to_f` or `.to_i`"),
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
                if super::contains_regex_type(self.tir, &lt)
                    || super::contains_regex_type(self.tir, &rt)
                {
                    self.error(
                        "`Regex` does not support `==` or `!=`",
                        span,
                        Some("compare source strings or match results instead"),
                    );
                    return Ty::Error;
                }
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

    fn check_field(
        &mut self,
        target: &Expr,
        field: &ast::Ident,
        span: Span,
        _expected: Option<&Ty>,
    ) -> Ty {
        if let ExprKind::TypeRef(type_name) = &target.kind {
            if type_name == "Routes" {
                self.error(
                    format!("`Routes.{}` is not valid route syntax", field.name),
                    span,
                    Some(&format!(
                        "use `Routes::{}` instead of `Routes.{}`",
                        field.name, field.name
                    )),
                );
                return Ty::Error;
            }
            if type_name == "Theme" {
                self.error(
                    "`Theme.*` tokens are only valid in `style` and view layout props",
                    span,
                    None,
                );
                return Ty::Error;
            }
            // Teaching hint for `EnumName.Variant` dot syntax (and `Stamped.Pending`).
            if type_name == "Stamped"
                || self.tir.enum_by_name.contains_key(type_name)
                || (is_compile_time_builtin(type_name)
                    && type_name != "Color"
                    && type_name != "Public"
                    && type_name != "Any")
            {
                self.error(
                    format!("use `::` for enum variant `{type_name}::{}`", field.name),
                    span,
                    Some(&format!(
                        "write `{type_name}::{}` instead of `{type_name}.{}`",
                        field.name, field.name
                    )),
                );
                return Ty::Error;
            }
            match (type_name.as_str(), field.name.as_str()) {
                ("Id", "new")
                | ("Instant", "now")
                | ("OrderKey", "first")
                | ("Map", "empty")
                | ("Viewer", "current")
                | ("Viewer", "required") => {
                    self.error(
                        format!("missing `()` on call to `{type_name}.{}`", field.name),
                        span,
                        Some(&format!("add `()` to call `{type_name}.{}()`", field.name)),
                    );
                    return Ty::Error;
                }
                ("Session", "revoke" | "revoke!") => {
                    self.error(
                        format!("missing `()` on call to `Session.{}`", field.name),
                        span,
                        Some("write `Session.revoke!()` with `()`"),
                    );
                    return Ty::Error;
                }
                _ => {}
            }
            if field.name == "all"
                && (self.tir.scope_by_name.contains_key(type_name)
                    || self.tir.entity_by_name.contains_key(type_name))
            {
                self.error(
                    format!("missing `()` on call to `{type_name}.all`"),
                    span,
                    Some(&format!("add `()` to call `{type_name}.all()`")),
                );
                return Ty::Error;
            }
            if (field.name == "pending?" || field.name == "pending")
                && self.tir.server_action_by_name.contains_key(type_name)
            {
                self.error(
                    format!("missing `()` on call to `{type_name}.{}`", field.name),
                    span,
                    Some(&format!("add `()` to call `{type_name}.pending?()`")),
                );
                return Ty::Error;
            }
            if (field.name == "clear" || field.name == "clear!")
                && self.tir.tag_by_name.contains_key(type_name)
            {
                self.error(
                    format!("`{type_name}.clear!()` cannot be used as a value"),
                    span,
                    Some(&format!(
                        "call `{type_name}.clear!()` as a standalone statement"
                    )),
                );
                return Ty::Error;
            }
            if let Some(&r_idx) = self.tir.client_resource_by_name.get(type_name) {
                self.uses_client = true;
                if !self.kind.allows_local_reads() {
                    self.error(
                        format!("cannot read `client resource {type_name}` in this context"),
                        span,
                        Some("client resources are client-only"),
                    );
                    return Ty::Error;
                }
                if let Some((_, ty)) = self.tir.client_resources[r_idx]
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
        match (&t_ty, field.name.as_str()) {
            (Ty::String | Ty::List(_) | Ty::Map(_, _), "length")
            | (Ty::Map(_, _), "keys" | "values" | "entries")
            | (Ty::String, "trim" | "to_lower" | "to_upper" | "parse_int" | "parse_float")
            | (Ty::List(_), "first" | "last")
            | (Ty::Int, "abs" | "to_f")
            | (Ty::Float, "abs" | "to_i" | "floor" | "ceil" | "round")
            | (Ty::Instant, "to_ms")
            | (_, "to_s") => {
                self.error(
                    format!("missing `()` on method call `.{}`", field.name),
                    field.span,
                    Some(&format!("add `()` to call `.{}()`", field.name)),
                );
                Ty::Error
            }
            (Ty::String | Ty::List(_), "len") => {
                self.error(
                    "`.len` is not supported",
                    field.span,
                    Some("use `.length()` instead"),
                );
                Ty::Int
            }
            (Ty::List(_), "any?") => {
                self.error(
                    "`.any?` on a list requires a predicate block",
                    field.span,
                    Some("add `{ x => <Bool> }`, or use `.length() > 0`"),
                );
                Ty::Error
            }
            (Ty::Int, "to_float") => {
                self.error(
                    "`.to_float` is not supported",
                    field.span,
                    Some("use `.to_f()` instead"),
                );
                Ty::Float
            }
            (Ty::Float, "to_int") => {
                self.error(
                    "`.to_int` is not supported",
                    field.span,
                    Some("use `.to_i()` instead"),
                );
                Ty::Int
            }
            (Ty::RegexMatch, "text") => Ty::String,
            (Ty::RegexMatch, "start" | "end") => Ty::Int,
            (_, "despawn" | "despawn!") => {
                self.error(
                    "entity mutation `.despawn!()` cannot be used as a value",
                    span,
                    Some("call `entity.despawn!()` as a standalone statement"),
                );
                Ty::Error
            }
            (Ty::Viewer, "id") => {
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
            (Ty::Viewer, _) => {
                if let Some(u_idx) = self.tir.auth_user {
                    let cols = self.tir.entities[u_idx].columns.clone();
                    let name = self.tir.entities[u_idx].name.clone();
                    if let Some(col) = cols.iter().find(|c| c.name == field.name)
                        && col.modifier == ast::ColumnModifier::Server
                    {
                        self.error(
                            format!(
                                "cannot read `server` column `{}.{}` on `Viewer`",
                                name, col.name
                            ),
                            field.span,
                            Some("`server` columns are not exposed on `Viewer` in `policy` or `predicate`"),
                        );
                        return Ty::Error;
                    }
                    self.check_column_read(TableRef::Entity(u_idx), &name, &cols, field)
                } else {
                    self.error(
                        "`Viewer` requires an `auth <UserEntity>` declaration",
                        span,
                        None,
                    );
                    Ty::Error
                }
            }
            (Ty::Scope(idx), _) => {
                if field.name == "id" {
                    return Ty::Id(TableRef::Scope(*idx));
                }
                let cols = self.tir.scopes[*idx].columns.clone();
                let name = self.tir.scopes[*idx].name.clone();
                self.check_column_read(TableRef::Scope(*idx), &name, &cols, field)
            }
            (Ty::Entity(idx), _) => {
                if field.name == "id" {
                    return Ty::Id(TableRef::Entity(*idx));
                }
                if field.name == "scope" {
                    if let Some(sc) = self.tir.entities[*idx].scope {
                        self.read_columns
                            .entry(TableRef::Entity(*idx))
                            .or_default()
                            .insert("_scope".to_string());
                        return Ty::Id(TableRef::Scope(sc));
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
                self.check_column_read(TableRef::Entity(*idx), &name, &cols, field)
            }
            (Ty::Component(idx), _) => {
                if field.name == "entity" {
                    return Ty::Id(self.tir.components[*idx].target);
                }
                let cols = self.tir.components[*idx].columns.clone();
                let name = self.tir.components[*idx].name.clone();
                self.check_column_read(TableRef::Component(*idx), &name, &cols, field)
            }
            (Ty::Struct(idx), _) => {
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
            (Ty::NamedTuple(fields), _) => {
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
            (other, _) => {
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
        tref: TableRef,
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
        self.read_columns
            .entry(tref)
            .or_default()
            .insert(col.name.clone());
        if self.tir.auth_user.map(TableRef::Entity) == Some(tref) {
            self.tir.auth_read_columns.insert(col.name.clone());
        }
        if self.tir.table_visibility(tref) == Visibility::ServerOnly
            && !self.kind.allows_server_reads()
        {
            self.error(
                format!(
                    "cannot read column `{}.{}` of `server` table `{table_name}` in this context",
                    table_name, col.name
                ),
                field.span,
                Some("`server` tables cannot be read outside `policy`, `predicate`, `server action`, `server function`, `seed`, or `backfill`"),
            );
            return Ty::Error;
        }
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
            ast::ColumnModifier::Stamped if self.kind.forbids_stamped_reads() => {
                if self.kind == ContextKind::Mutation {
                    self.error(
                        format!(
                            "cannot read `stamped` column `{}.{}` in a `mutation`",
                            table_name, col.name
                        ),
                        field.span,
                        Some(
                            "stamped columns are server-assigned and read as `Stamped<T>` in views",
                        ),
                    );
                } else {
                    self.error(
                        format!(
                            "cannot read `stamped` column `{}.{}` directly inside `function`/`client function`",
                            table_name, col.name
                        ),
                        field.span,
                        Some("pass the `Stamped<T>` or confirmed `T` value as a parameter instead of reading a `stamped` column inside `function`/`client function`"),
                    );
                }
                Ty::Error
            }
            ast::ColumnModifier::Stamped if self.kind.stamped_as_server_field() => {
                Ty::Stamped(Box::new(col.ty.clone()))
            }
            _ => col.ty.clone(),
        }
    }

    fn check_method_call(
        &mut self,
        target: &Expr,
        method: &ast::Ident,
        args: &[CallArg],
        empty_parens: Option<Span>,
        span: Span,
        expected: Option<&Ty>,
    ) -> Ty {
        // Static type methods: `Id.new()`, `Instant.now()`, `OrderKey.*`, `Viewer.*`, `Password.*`, `Session.*!`, `Table.get`/`must_get`.
        if let ExprKind::TypeRef(type_name) = &target.kind {
            match (type_name.as_str(), method.name.as_str()) {
                ("Id", "new") => {
                    if !self.kind.allows_boundary_constructors() {
                        self.error(
                            "`Id.new()` is only allowed inside event handlers, `server action`, `server function`, `seed`, or `backfill`",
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
                ("Id", "named") => {
                    if !self.kind.allows_ensure_and_named_id() {
                        self.error(
                            "`Id.named` is only allowed inside `seed`, `bootstrap seed`, or migration `backfill`",
                            span,
                            None,
                        );
                    }
                    let params = vec![("label".into(), Ty::String)];
                    self.check_positional_args("Id.named", &params, args, span);
                    match expected {
                        Some(Ty::Id(t)) => {
                            self.tir.named_id_targets.insert(span, *t);
                            return Ty::Id(*t);
                        }
                        _ => {
                            self.error(
                                "cannot infer type of `Id.named`",
                                span,
                                Some(
                                    "add a type annotation such as `id: Id<Screenplay> = Id.named(\"...\")`",
                                ),
                            );
                            return Ty::Error;
                        }
                    }
                }
                ("Instant", "now") => {
                    if !self.kind.allows_boundary_constructors() {
                        self.error(
                            "`Instant.now()` is only allowed inside event handlers, `server action`, `server function`, `seed`, or `backfill`",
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
                    self.check_positional_args(
                        &format!("OrderKey.{}", method.name),
                        &params,
                        args,
                        span,
                    );
                    return Ty::OrderKey;
                }
                ("OrderKey", "between") => {
                    let params = vec![("a".into(), Ty::OrderKey), ("b".into(), Ty::OrderKey)];
                    self.check_positional_args("OrderKey.between", &params, args, span);
                    return Ty::OrderKey;
                }
                ("Regex", "compile") => {
                    return self.check_regex_compile(args, empty_parens, span);
                }
                ("Viewer", "current") => {
                    if !args.is_empty() {
                        self.error("`Viewer.current()` takes no arguments", span, None);
                    }
                    return self.check_viewer_current(span);
                }
                ("Viewer", "required") => {
                    if !args.is_empty() {
                        self.error("`Viewer.required()` takes no arguments", span, None);
                    }
                    return self.check_viewer_required(span);
                }
                ("Password", "hash") => {
                    match self.kind {
                        ContextKind::ServerAction
                        | ContextKind::ServerDef
                        | ContextKind::Seed {
                            is_bootstrap: false,
                        }
                        | ContextKind::MigrationBackfill => {}
                        ContextKind::Seed { is_bootstrap: true } => {
                            self.error(
                                "cannot call `Password.hash` inside `bootstrap seed`",
                                span,
                                Some(
                                    "bootstrap seeds populate reference data, not hardcoded credentials",
                                ),
                            );
                        }
                        _ => {
                            self.error(
                                "`Password.hash` is only allowed inside `server action`, `server function`, or dev/test `seed`",
                                span,
                                Some("move password and session operations into a `server action` or `server function`"),
                            );
                        }
                    }
                    self.uses_password = true;
                    self.uses_password_hash = true;
                    let params = vec![("plaintext".into(), Ty::String)];
                    self.check_positional_args("Password.hash", &params, args, span);
                    return Ty::String;
                }
                ("Password", "verify") => {
                    self.error(
                        "`Password.verify` is not supported",
                        method.span,
                        Some("add trailing `?` to read-only `Bool`-returning method: `Password.verify?(...)`"),
                    );
                    return Ty::Bool;
                }
                ("Password", "verify?") => {
                    if !matches!(
                        self.kind,
                        ContextKind::ServerAction | ContextKind::ServerDef
                    ) {
                        self.error(
                            "`Password.verify?` is only allowed inside `server action` or `server function`",
                            span,
                            Some("move password and session operations into a `server action` or `server function`"),
                        );
                    }
                    self.uses_password = true;
                    self.uses_password_verify = true;
                    let params = vec![
                        ("plaintext".into(), Ty::String),
                        ("hash".into(), Ty::Option(Box::new(Ty::String))),
                    ];
                    self.check_positional_args("Password.verify?", &params, args, span);
                    return Ty::Bool;
                }
                ("Session", "create") => {
                    self.error(
                        "`Session.create` is not supported",
                        method.span,
                        Some("add trailing `!` to state-mutating method: `Session.create!(...)`"),
                    );
                    return Ty::Unit;
                }
                ("Session", "create!") => {
                    self.mutates_non_local = true;
                    if !matches!(
                        self.kind,
                        ContextKind::ServerAction | ContextKind::ServerDef
                    ) {
                        self.error(
                            "`Session.create!` is only allowed inside `server action` or `server function`",
                            span,
                            Some("move password and session operations into a `server action` or `server function`"),
                        );
                    }
                    self.uses_session = true;
                    let Some(u_idx) = self.tir.auth_user else {
                        self.error(
                            "`Session.create!` requires an `auth <UserEntity>` declaration",
                            span,
                            Some("declare `auth <UserEntity>` at top level"),
                        );
                        return Ty::Unit;
                    };
                    let params = vec![("user".into(), Ty::Entity(u_idx))];
                    self.check_positional_args_with_fk(
                        "Session.create!",
                        &params,
                        args,
                        span,
                        true,
                    );
                    return Ty::Unit;
                }
                ("Session", "revoke") => {
                    self.error(
                        "`Session.revoke` is not supported",
                        method.span,
                        Some("add trailing `!` to state-mutating method: `Session.revoke!()`"),
                    );
                    return Ty::Unit;
                }
                ("Session", "revoke!") => {
                    if !args.is_empty() {
                        self.error("`Session.revoke!()` takes no arguments", span, None);
                    }
                    return self.check_session_revoke(span);
                }
                ("Session", "revoke_all") => {
                    self.error(
                        "`Session.revoke_all` is not supported",
                        method.span,
                        Some(
                            "add trailing `!` to state-mutating method: `Session.revoke_all!(...)`",
                        ),
                    );
                    return Ty::Unit;
                }
                ("Session", "revoke_all!") => {
                    self.mutates_non_local = true;
                    if !matches!(
                        self.kind,
                        ContextKind::ServerAction | ContextKind::ServerDef
                    ) {
                        self.error(
                            "`Session.revoke_all!` is only allowed inside `server action` or `server function`",
                            span,
                            Some("move password and session operations into a `server action` or `server function`"),
                        );
                    }
                    self.uses_session = true;
                    let Some(u_idx) = self.tir.auth_user else {
                        self.error(
                            "`Session.revoke_all!` requires an `auth <UserEntity>` declaration",
                            span,
                            Some("declare `auth <UserEntity>` at top level"),
                        );
                        return Ty::Unit;
                    };
                    let params = vec![("user".into(), Ty::Entity(u_idx))];
                    self.check_positional_args_with_fk(
                        "Session.revoke_all!",
                        &params,
                        args,
                        span,
                        true,
                    );
                    return Ty::Unit;
                }
                ("Routes", view_name) => {
                    self.error(
                        format!("`Routes.{view_name}` is not valid route syntax"),
                        span,
                        Some(&format!(
                            "use `Routes::{view_name}(...)` instead of `Routes.{view_name}(...)`"
                        )),
                    );
                    return Ty::Error;
                }
                ("Map", "empty") => {
                    if !args.is_empty() {
                        self.error("`Map.empty()` takes no arguments", span, None);
                    }
                    return match expected {
                        Some(Ty::Map(k, v)) => {
                            let mty = Ty::Map(k.clone(), v.clone());
                            self.tir.map_key_kinds.insert(span, k.map_key_kind());
                            self.tir.map_empty_tys.insert(span, mty.clone());
                            mty
                        }
                        _ => {
                            self.error(
                                "cannot infer key and value types for `Map.empty()`",
                                span,
                                Some("add a type annotation such as `m: Map<String, Int> = Map.empty()`"),
                            );
                            Ty::Error
                        }
                    };
                }
                _ => {
                    // `Table.get(id)` / `Table.must_get(id)` point lookup (`Table.get!` rejected with hint).
                    if method.name == "get!"
                        && (self.tir.scope_by_name.contains_key(type_name)
                            || self.tir.entity_by_name.contains_key(type_name))
                    {
                        self.error(
                            format!("`{type_name}.get!` is not supported"),
                            method.span,
                            Some(&format!("use `{type_name}.must_get(id)` instead of `get!`")),
                        );
                        return Ty::Error;
                    }
                    if matches!(method.name.as_str(), "get" | "must_get")
                        && (self.tir.scope_by_name.contains_key(type_name)
                            || self.tir.entity_by_name.contains_key(type_name))
                    {
                        if args.len() != 1 || args[0].name.is_some() {
                            self.error(
                                format!(
                                    "`{type_name}.{}(id)` expects 1 positional `Id<{type_name}>` argument",
                                    method.name
                                ),
                                span,
                                None,
                            );
                            return Ty::Error;
                        }
                        let ident = ast::Ident {
                            name: type_name.clone(),
                            span: target.span,
                        };
                        return self.check_get(
                            method.name == "must_get",
                            &ident,
                            &args[0].value,
                            span,
                        );
                    }
                    // `ActionName.pending?()` (and hint for missing `?`).
                    if method.name == "pending"
                        && self.tir.server_action_by_name.contains_key(type_name)
                    {
                        self.error(
                            format!("`{type_name}.pending` is not supported"),
                            method.span,
                            Some(&format!("add trailing `?`: `{type_name}.pending?()`")),
                        );
                        return Ty::Bool;
                    }
                    if method.name == "pending?"
                        && self.tir.server_action_by_name.contains_key(type_name)
                    {
                        if !args.is_empty() {
                            self.error(
                                format!("`{type_name}.pending?()` takes no arguments"),
                                span,
                                None,
                            );
                        }
                        if !self.kind.allows_pending_check() {
                            self.error(
                                format!(
                                    "`{type_name}.pending?()` is only allowed in `view`, `derive`, `client function`, and event handlers"
                                ),
                                span,
                                Some("remove `.pending?()` from server or pure declarations"),
                            );
                        }
                        self.uses_client = true;
                        return Ty::Bool;
                    }
                    // `ClientTag.clear!()` in value expression position.
                    if matches!(method.name.as_str(), "clear" | "clear!")
                        && self.tir.tag_by_name.contains_key(type_name)
                    {
                        self.error(
                            format!("`{type_name}.clear!()` cannot be used as a value"),
                            span,
                            Some("call it as a standalone statement"),
                        );
                        return Ty::Error;
                    }
                    // Teaching hint for `Enum.Variant(...)` dot syntax (and `Stamped.Confirmed(...)`).
                    if type_name == "Stamped" || self.tir.enum_by_name.contains_key(type_name) {
                        self.error(
                            format!("use `::` for enum variant `{type_name}::{}`", method.name),
                            span,
                            Some(&format!(
                                "write `{type_name}::{}(...)` instead of `{type_name}.{}(...)`",
                                method.name, method.name
                            )),
                        );
                        return Ty::Error;
                    }
                    if type_name == "Color" {
                        self.error(
                            "`Color` values are only valid in `theme` and `style`",
                            span,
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
            (Ty::String | Ty::List(_) | Ty::Map(_, _), "length") => {
                if !args.is_empty() {
                    self.error("`.length()` takes no arguments", span, None);
                }
                Ty::Int
            }
            (Ty::String | Ty::List(_), "len") => {
                self.error(
                    "`.len` is not supported",
                    method.span,
                    Some("use `.length()` instead"),
                );
                Ty::Int
            }
            (Ty::List(inner), "first" | "last") => {
                if !args.is_empty() {
                    self.error(
                        format!("`.{}()` takes no arguments", method.name),
                        span,
                        None,
                    );
                }
                match inner.as_ref() {
                    Ty::Option(_) => {
                        self.error(
                            format!(
                                "cannot call `.{}()` on `[{}]` because nested `Option<Option<T>>` is not allowed",
                                method.name,
                                inner.display(self.tir)
                            ),
                            method.span,
                            Some("use an explicit `enum` instead of nested `Option<Option<T>>`"),
                        );
                        Ty::Error
                    }
                    Ty::Unit => {
                        self.error(
                            format!(
                                "cannot call `.{}()` on `[Unit]` because `Option<Unit>` is not allowed",
                                method.name
                            ),
                            method.span,
                            Some("use a `Bool` or `enum` instead of `Option<Unit>`"),
                        );
                        Ty::Error
                    }
                    _ => Ty::Option(inner.clone()),
                }
            }
            (Ty::List(_), "contains") => {
                self.error(
                    "`.contains` is not supported",
                    method.span,
                    Some(
                        "add trailing `?` to read-only `Bool`-returning method: `.contains?(...)`",
                    ),
                );
                Ty::Bool
            }
            (Ty::List(inner), "contains?") => {
                if super::contains_regex_type(self.tir, inner) {
                    self.error(
                        format!(
                            "cannot call `.contains?` on `[{}]` because `Regex` does not support `==`",
                            inner.display(self.tir)
                        ),
                        method.span,
                        Some("compare source strings or match results instead"),
                    );
                }
                let params = vec![("item".into(), (**inner).clone())];
                self.check_positional_args("List.contains?", &params, args, span);
                Ty::Bool
            }
            (Ty::List(inner), "join") => {
                if !inner.is_error() && **inner != Ty::String {
                    self.error(
                        format!(
                            "`.join` requires `[String]`, found `[{}]`",
                            inner.display(self.tir)
                        ),
                        method.span,
                        Some("convert elements to `String` with `.map { x => x.to_s() }` before `.join`"),
                    );
                }
                let params = vec![("sep".into(), Ty::String)];
                self.check_positional_args("List.join", &params, args, span);
                Ty::String
            }
            (Ty::Int, "abs") => {
                if !args.is_empty() {
                    self.error("`.abs()` takes no arguments", span, None);
                }
                Ty::Int
            }
            (Ty::Int, "min" | "max") => {
                let params = vec![("other".into(), Ty::Int)];
                self.check_positional_args(&format!("Int.{}", method.name), &params, args, span);
                Ty::Int
            }
            (Ty::Int, "to_f") => {
                if !args.is_empty() {
                    self.error("`.to_f()` takes no arguments", span, None);
                }
                Ty::Float
            }
            (Ty::Int, "to_float") => {
                self.error(
                    "`.to_float()` is not supported",
                    method.span,
                    Some("use `.to_f()` instead"),
                );
                Ty::Float
            }
            (Ty::Float, "abs") => {
                if !args.is_empty() {
                    self.error("`.abs()` takes no arguments", span, None);
                }
                Ty::Float
            }
            (Ty::Float, "min" | "max") => {
                let params = vec![("other".into(), Ty::Float)];
                self.check_positional_args(&format!("Float.{}", method.name), &params, args, span);
                Ty::Float
            }
            (Ty::Float, "to_i" | "floor" | "ceil" | "round") => {
                if !args.is_empty() {
                    self.error(
                        format!("`.{}()` takes no arguments", method.name),
                        span,
                        None,
                    );
                }
                Ty::Int
            }
            (Ty::Float, "to_int") => {
                self.error(
                    "`.to_int()` is not supported",
                    method.span,
                    Some("use `.to_i()` instead"),
                );
                Ty::Int
            }
            (Ty::Instant, "to_ms") => {
                if !args.is_empty() {
                    self.error("`.to_ms()` takes no arguments", span, None);
                }
                Ty::Int
            }
            (Ty::Option(inner), "unwrap_or") => {
                if args.len() != 1 || args[0].name.is_some() {
                    self.error(
                        "`.unwrap_or(default)` expects 1 positional argument",
                        span,
                        None,
                    );
                    for a in args {
                        self.check_expr(&a.value, None);
                    }
                    return (**inner).clone();
                }
                let def_ty = self.check_expr(&args[0].value, Some(inner.as_ref()));
                if !def_ty.is_error() && !inner.is_error() && def_ty != **inner {
                    self.error(
                        format!(
                            "`.unwrap_or` default has type `{}`, expected `{}`",
                            def_ty.display(self.tir),
                            inner.display(self.tir)
                        ),
                        args[0].value.span,
                        None,
                    );
                }
                (**inner).clone()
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
            (Ty::String, "trim" | "to_lower" | "to_upper") => {
                if !args.is_empty() {
                    self.error(
                        format!("`.{}()` takes no arguments", method.name),
                        span,
                        None,
                    );
                }
                Ty::String
            }
            (Ty::String, "parse_int") => {
                if !args.is_empty() {
                    self.error("`.parse_int()` takes no arguments", span, None);
                }
                Ty::Option(Box::new(Ty::Int))
            }
            (Ty::String, "parse_float") => {
                if !args.is_empty() {
                    self.error("`.parse_float()` takes no arguments", span, None);
                }
                Ty::Option(Box::new(Ty::Float))
            }
            (Ty::String, "contains" | "starts_with" | "ends_with") => {
                self.error(
                    format!("`.{}` is not supported", method.name),
                    method.span,
                    Some(&format!(
                        "add trailing `?` to read-only `Bool`-returning method: `.{}?(...)`",
                        method.name
                    )),
                );
                Ty::Bool
            }
            (Ty::String, "contains?" | "starts_with?" | "ends_with?") => {
                let param_name = match method.name.as_str() {
                    "contains?" => "sub",
                    "starts_with?" => "prefix",
                    _ => "suffix",
                };
                let params = vec![(param_name.into(), Ty::String)];
                self.check_positional_args(&format!("String.{}", method.name), &params, args, span);
                Ty::Bool
            }
            (Ty::String, "index_of") => {
                let params = vec![("sub".into(), Ty::String)];
                self.check_positional_args("String.index_of", &params, args, span);
                Ty::Option(Box::new(Ty::Int))
            }
            (Ty::String, "split") => {
                let params = vec![("sep".into(), Ty::String)];
                self.check_positional_args("String.split", &params, args, span);
                Ty::List(Box::new(Ty::String))
            }
            (Ty::String, "replace") => {
                let params = vec![("from".into(), Ty::String), ("to".into(), Ty::String)];
                self.check_positional_args("String.replace", &params, args, span);
                Ty::String
            }
            (Ty::Regex, "match") => {
                self.error(
                    "`.match` is not supported",
                    method.span,
                    Some("add trailing `?` to read-only `Bool`-returning method: `.match?(...)`"),
                );
                Ty::Bool
            }
            (Ty::Regex, "match?") => {
                let params = vec![("text".into(), Ty::String)];
                self.check_positional_args("Regex.match?", &params, args, span);
                Ty::Bool
            }
            (Ty::Regex, "find") => {
                let params = vec![("text".into(), Ty::String)];
                self.check_positional_args("Regex.find", &params, args, span);
                Ty::Option(Box::new(Ty::RegexMatch))
            }
            (Ty::Regex, "find_all") => {
                let params = vec![("text".into(), Ty::String)];
                self.check_positional_args("Regex.find_all", &params, args, span);
                Ty::List(Box::new(Ty::RegexMatch))
            }
            (Ty::Regex, "replace") => {
                let params = vec![("text".into(), Ty::String), ("with".into(), Ty::String)];
                self.check_positional_args("Regex.replace", &params, args, span);
                Ty::String
            }
            (Ty::RegexMatch, "text") => {
                if let Some(ep) = empty_parens {
                    self.errors.push(empty_parens_call_diag(".text", ep));
                } else {
                    self.error(
                        "`.text` is a field, not a method",
                        span,
                        Some("write `.text` without `()`"),
                    );
                }
                Ty::String
            }
            (Ty::RegexMatch, "start" | "end") => {
                if let Some(ep) = empty_parens {
                    self.errors
                        .push(empty_parens_call_diag(&format!(".{}", method.name), ep));
                } else {
                    self.error(
                        format!("`.{}` is a field, not a method", method.name),
                        span,
                        Some(&format!("write `.{}` without `()`", method.name)),
                    );
                }
                Ty::Int
            }
            (Ty::RegexMatch, "group") => {
                let params = vec![("index".into(), Ty::Int)];
                self.check_positional_args("RegexMatch.group", &params, args, span);
                Ty::Option(Box::new(Ty::String))
            }
            (Ty::String, "slice") => {
                let params = vec![("start".into(), Ty::Int), ("end".into(), Ty::Int)];
                self.check_positional_args("String.slice", &params, args, span);
                Ty::String
            }
            (Ty::List(inner), "slice") => {
                let params = vec![("start".into(), Ty::Int), ("end".into(), Ty::Int)];
                self.check_positional_args("List.slice", &params, args, span);
                Ty::List(inner.clone())
            }
            (Ty::List(_), "push" | "push!") => {
                self.error(
                    format!("list mutation `.{}` cannot be used as a value", method.name),
                    span,
                    Some("call `xs.push!(val)` as a standalone statement on a `<-`-declared mutable local list"),
                );
                Ty::Error
            }
            (Ty::Map(k, v), "get") => {
                let params = vec![("key".into(), (**k).clone())];
                self.check_positional_args("Map.get", &params, args, span);
                Ty::Option(v.clone())
            }
            (Ty::Map(_, _), "has") => {
                self.error(
                    "`.has` is not supported",
                    method.span,
                    Some("add trailing `?` to read-only `Bool`-returning method: `.has?(...)`"),
                );
                Ty::Bool
            }
            (Ty::Map(k, _), "has?") => {
                let params = vec![("key".into(), (**k).clone())];
                self.check_positional_args("Map.has?", &params, args, span);
                Ty::Bool
            }
            (Ty::Map(k, _), "keys") => {
                if !args.is_empty() {
                    self.error("`.keys()` takes no arguments", span, None);
                }
                Ty::List(k.clone())
            }
            (Ty::Map(_, v), "values") => {
                if !args.is_empty() {
                    self.error("`.values()` takes no arguments", span, None);
                }
                Ty::List(v.clone())
            }
            (Ty::Map(k, v), "entries") => {
                if !args.is_empty() {
                    self.error("`.entries()` takes no arguments", span, None);
                }
                Ty::List(Box::new(Ty::NamedTuple(vec![
                    ("key".to_string(), (**k).clone()),
                    ("value".to_string(), (**v).clone()),
                ])))
            }
            (Ty::Map(_, _), "set" | "remove" | "set!" | "remove!") => {
                self.error(
                    format!("map mutation `.{}` cannot be used as a value", method.name),
                    span,
                    Some("call it as a standalone statement on a `<-`-declared mutable local `Map` variable"),
                );
                Ty::Error
            }
            (Ty::Scope(_) | Ty::Entity(_), "has") => {
                self.error(
                    "`.has` is not supported",
                    method.span,
                    Some("add trailing `?` to read-only `Bool`-returning method: `.has?(Tag)`"),
                );
                Ty::Bool
            }
            (Ty::Scope(s_idx), "has?") => self.check_has_tag(TableRef::Scope(*s_idx), args, span),
            (Ty::Entity(e_idx), "has?") => self.check_has_tag(TableRef::Entity(*e_idx), args, span),
            (Ty::Scope(s_idx), "get") => self.check_get_comp(TableRef::Scope(*s_idx), args, span),
            (Ty::Entity(e_idx), "get") => self.check_get_comp(TableRef::Entity(*e_idx), args, span),
            (Ty::Scope(_) | Ty::Entity(_), "get!") => {
                self.error(
                    "`entity.get!` is not supported",
                    method.span,
                    Some("use `entity.get(Component)` which returns `Option<Component>`"),
                );
                Ty::Error
            }
            (
                Ty::Scope(_) | Ty::Entity(_) | Ty::Id(_),
                "update" | "add" | "remove" | "despawn" | "update!" | "add!" | "remove!"
                | "despawn!",
            ) => {
                self.error(
                    format!(
                        "entity mutation `.{}` cannot be used as a value",
                        method.name
                    ),
                    span,
                    Some("call it as a standalone statement"),
                );
                Ty::Error
            }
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

    fn check_regex_compile(
        &mut self,
        args: &[CallArg],
        empty_parens: Option<Span>,
        span: Span,
    ) -> Ty {
        if empty_parens.is_some() || args.is_empty() {
            self.error(
                "`Regex.compile` requires a constant string literal pattern",
                span,
                Some("write `Regex.compile(\"pattern\")`"),
            );
            return Ty::Error;
        }
        let mut pat_expr: Option<&Expr> = None;
        let mut ignore_case = false;
        let mut seen_ignore_case = false;
        let mut ok = true;

        for (i, arg) in args.iter().enumerate() {
            match &arg.name {
                None => {
                    if i == 0 && pat_expr.is_none() {
                        pat_expr = Some(&arg.value);
                    } else {
                        self.error(
                            "`Regex.compile` takes 1 positional pattern and optional `ignore_case:`",
                            arg.span,
                            None,
                        );
                        ok = false;
                    }
                }
                Some(k) if k.name == "pattern" => {
                    self.error(
                        "`Regex.compile` takes the pattern positionally, not as `pattern:`",
                        k.span,
                        Some("write `Regex.compile(\"pattern\", ignore_case: true)`"),
                    );
                    ok = false;
                }
                Some(k) if k.name == "ignore_case" => {
                    if seen_ignore_case {
                        self.error(
                            "duplicate `ignore_case:` option in `Regex.compile`",
                            k.span,
                            None,
                        );
                        ok = false;
                    }
                    seen_ignore_case = true;
                    match &arg.value.kind {
                        ExprKind::Bool(b) => ignore_case = *b,
                        _ => {
                            let _ = self.check_expr(&arg.value, Some(&Ty::Bool));
                            self.error(
                                "`Regex.compile` `ignore_case:` requires a constant `Bool` literal",
                                arg.value.span,
                                Some("pass `ignore_case: true` or `ignore_case: false`"),
                            );
                            ok = false;
                        }
                    }
                }
                Some(k) => {
                    self.error(
                        format!("unknown `Regex.compile` option `{}`", k.name),
                        k.span,
                        Some("only `ignore_case: true` / `false` is supported"),
                    );
                    ok = false;
                }
            }
        }

        let Some(pat_expr) = pat_expr else {
            self.error(
                "`Regex.compile` requires a constant string literal pattern",
                span,
                Some("write `Regex.compile(\"pattern\")`"),
            );
            return Ty::Error;
        };

        let mut static_pat = None;
        if let ExprKind::Str(parts) = &pat_expr.kind {
            let mut s = String::new();
            let mut has_interp = false;
            for p in parts {
                match p {
                    ast::StrPart::Lit(lit) => s.push_str(lit),
                    ast::StrPart::Expr(..) => {
                        has_interp = true;
                        break;
                    }
                }
            }
            if !has_interp {
                static_pat = Some(s);
            }
        }

        let Some(pat) = static_pat else {
            let _ = self.check_expr(pat_expr, Some(&Ty::String));
            self.error(
                "`Regex.compile` requires a compile-time constant string literal",
                pat_expr.span,
                Some("pass a literal string without `#{...}` interpolation"),
            );
            return Ty::Error;
        };

        if !ok {
            return Ty::Error;
        }

        match crate::regex_vm::compile_regex(&pat, ignore_case) {
            Ok(compiled) => {
                let key = (pat, ignore_case);
                self.tir
                    .compiled_regexes
                    .entry(key.clone())
                    .or_insert(compiled);
                self.tir.regex_compile_keys.insert(span, key);
                Ty::Regex
            }
            Err(err) => {
                self.error(err.message, pat_expr.span, err.hint.as_deref());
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
        if tag_tier == ast::TagTier::Client {
            self.uses_client = true;
            if !self.kind.allows_local_reads() {
                self.error(
                    format!("cannot read `client tag {tag_name}` in this context"),
                    args[0].span,
                    Some("client tags are client-only"),
                );
            }
        }
        self.record_direct_table_read(TableRef::Tag(t_idx));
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
        self.record_direct_table_read(TableRef::Component(c_idx));
        Ty::Option(Box::new(Ty::Component(c_idx)))
    }

    fn check_call(
        &mut self,
        callee: &Expr,
        args: &[CallArg],
        empty_parens: Option<Span>,
        span: Span,
        expected: Option<&Ty>,
    ) -> Ty {
        match &callee.kind {
            ExprKind::TypeRef(name) => {
                // Built-in prelude constructors: `Some(v)`, `Ok(v)`, `Err(e)`.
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
                        match &ty {
                            Ty::Option(_) => {
                                self.error(
                                    format!(
                                        "nested `Option<{}>` is not allowed",
                                        ty.display(self.tir)
                                    ),
                                    span,
                                    Some("use an explicit `enum` instead of nested `Option<Option<T>>`"),
                                );
                                return Ty::Error;
                            }
                            Ty::Unit => {
                                self.error(
                                    "`Option<Unit>` is not allowed",
                                    span,
                                    Some("use a `Bool` or `enum` instead of `Option<Unit>`"),
                                );
                                return Ty::Error;
                            }
                            _ => {}
                        }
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
                    "Unit" => {
                        if let Some(ep) = empty_parens {
                            self.errors.push(empty_parens_call_diag("Unit", ep));
                        } else {
                            self.error(
                                "`Unit` takes no arguments",
                                span,
                                Some("write `Unit` without `()`"),
                            );
                        }
                        return Ty::Unit;
                    }
                    "Error" => {
                        if args.len() != 1 || args[0].name.is_some() {
                            self.error("`Error(e)` takes 1 positional argument", span, None);
                            return Ty::Error;
                        }
                        let (ok_ty, err_exp) = match expected {
                            Some(Ty::Result(ok, err)) => ((**ok).clone(), Some(err.as_ref())),
                            _ => {
                                self.error("cannot infer ok type of `Error(...)`", span, None);
                                return Ty::Error;
                            }
                        };
                        let ty = self.check_expr(&args[0].value, err_exp);
                        return Ty::Result(Box::new(ok_ty), Box::new(ty));
                    }
                    "Err" => {
                        self.error(
                            "`Err(...)` is not supported",
                            callee.span,
                            Some("use `Error(...)` instead of `Err(...)`"),
                        );
                        return Ty::Error;
                    }
                    _ => {}
                }

                // Query or Derive call: `OrderedBlocks(script: script)` / `ScriptMetrics(script: script)`
                if let Some(&d_idx) = self.tir.derive_by_name.get(name) {
                    let is_query = self.tir.derives[d_idx].kind == DeriveKind::Relational;
                    if is_query {
                        if !matches!(
                            self.kind,
                            ContextKind::View
                                | ContextKind::DeriveCompute
                                | ContextKind::Query
                                | ContextKind::ServerAction
                                | ContextKind::ServerDef
                                | ContextKind::Seed { .. }
                        ) {
                            self.error(
                                format!(
                                    "`query {name}` can only be called from `view`, `derive`, `query`, `server action`, `server function`, or `seed`"
                                ),
                                span,
                                Some("mutations use bounded PK reads (`Table.get`/`Table.must_get`)"),
                            );
                        } else if self.kind.is_seed() && self.tir.derives[d_idx].uses_viewer {
                            self.error(
                                format!(
                                    "cannot call `query {name}` in a seed because it reads `Viewer.current()`"
                                ),
                                span,
                                None,
                            );
                        }
                        if self.kind == ContextKind::View && self.in_view_each_depth > 0 {
                            self.error(
                                format!(
                                    "`query {name}` cannot be called inside `.each` in a `view`"
                                ),
                                span,
                                Some("hoist the query outside `.each` to prevent N+1 queries"),
                            );
                        }
                    } else if !matches!(self.kind, ContextKind::View | ContextKind::DeriveCompute) {
                        self.error(
                            format!("cannot call `derive {name}` in this context"),
                            span,
                            Some("derives are pure client/SSR reactive computations callable from `view` and other `derive`s only"),
                        );
                    }
                    self.called_derives.insert(d_idx);
                    let params = self.tir.derives[d_idx].params.clone();
                    let ret = self.tir.derives[d_idx].ret.clone();
                    let tables = self.tir.derives[d_idx].reads_tables.clone();
                    self.read_tables.extend(tables);
                    self.check_named_call_args(name, &params, args, span, false);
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

                // Server action called without `call`
                if self.tir.server_action_by_name.contains_key(name) {
                    self.error(
                        format!("`server action {name}` must be invoked with `call`"),
                        span,
                        Some(&format!(
                            "write `call {name}(...)` inside an event handler or `client function`"
                        )),
                    );
                    return Ty::Error;
                }

                // Component constructor outside `entity.add!(...)`
                if self.tir.component_by_name.contains_key(name) {
                    self.error(
                        format!(
                            "component constructor `{name}(...)` is only valid directly inside `entity.add!(...)`"
                        ),
                        span,
                        Some(&format!("write `entity.add!({name}(...))` inside a `mutation`")),
                    );
                    return Ty::Error;
                }

                // Compile-time-only built-ins like `Color(...)` used as runtime values
                if is_compile_time_builtin(name) {
                    let hint = if name == "Color" {
                        Some(
                            "use `Color.rgb(r, g, b)` or `Color.rgba(r, g, b, a)` inside `theme` or `style`",
                        )
                    } else {
                        None
                    };
                    self.error(
                        format!(
                            "`{name}(...)` is a compile-time-only built-in and cannot be used as a runtime value"
                        ),
                        span,
                        hint,
                    );
                    return Ty::Error;
                }

                // Struct constructor: `Name(field: val, ...)` (keeps `()` when all fields have defaults)
                if let Some(&s_idx) = self.tir.struct_by_name.get(name) {
                    let fields = self.tir.structs[s_idx].fields.clone();
                    self.check_named_record_args(name, &fields, args, span);
                    return Ty::Struct(s_idx);
                }

                // Migration hints for undeclared bare `Confirmed(...)` / `Pending(...)`
                if name == "Confirmed" {
                    self.error(
                        "bare `Confirmed` is not supported",
                        span,
                        Some("use `Stamped::Confirmed(value)` instead"),
                    );
                    return Ty::Error;
                }
                if name == "Pending" {
                    self.error(
                        "bare `Pending` is not supported",
                        span,
                        Some("use `Stamped::Pending` instead"),
                    );
                    return Ty::Error;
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
                        Some("Noon mutations and views are deterministic; generate IDs with `Id.new()`"),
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
                    self.check_positional_args(name, &params, args, span);
                    return Ty::Bool;
                }

                // Function / client function / server function call
                if let Some(&d_idx) = self.tir.def_by_name.get(name) {
                    self.called_defs.insert(d_idx);
                    let tier = self.tir.defs[d_idx].tier;
                    match tier {
                        ast::DefTier::Shared => {}
                        ast::DefTier::Client => {
                            if !self.kind.allows_local_writes() {
                                self.error(
                                    format!(
                                        "`client function {name}` can only be called from event handlers or another `client function`"
                                    ),
                                    span,
                                    Some("views, derives, queries, policies, and synced mutations cannot call `client function`"),
                                );
                            }
                        }
                        ast::DefTier::Server => {
                            if !matches!(
                                self.kind,
                                ContextKind::ServerAction
                                    | ContextKind::ServerDef
                                    | ContextKind::Seed { .. }
                            ) {
                                self.error(
                                    format!(
                                        "`server function {name}` can only be called from `server action`, `server function`, or `seed`"
                                    ),
                                    span,
                                    Some("server functions carry server authority and cannot run in client, query, policy, mutation, or backfill contexts"),
                                );
                            } else if self.kind.is_seed() {
                                let (
                                    uses_session,
                                    uses_password_verify,
                                    uses_viewer,
                                    uses_despawn,
                                    uses_password_hash,
                                ) = {
                                    let d = &self.tir.defs[d_idx];
                                    (
                                        d.uses_session,
                                        d.uses_password_verify,
                                        d.uses_viewer,
                                        d.uses_despawn,
                                        d.uses_password_hash,
                                    )
                                };
                                if uses_session {
                                    self.error(
                                        format!("cannot call `server function {name}` in a seed because it uses `Session`"),
                                        span,
                                        None,
                                    );
                                }
                                if uses_password_verify {
                                    self.error(
                                        format!("cannot call `server function {name}` in a seed because it uses `Password.verify?`"),
                                        span,
                                        None,
                                    );
                                }
                                if uses_viewer {
                                    self.error(
                                        format!("cannot call `server function {name}` in a seed because it reads `Viewer.current()`"),
                                        span,
                                        None,
                                    );
                                }
                                if matches!(self.kind, ContextKind::Seed { is_bootstrap: true }) {
                                    if uses_despawn {
                                        self.error(
                                            format!("cannot call `server function {name}` in `bootstrap seed` because it uses `.despawn!()`"),
                                            span,
                                            Some("bootstrap seeds must be non-destructive"),
                                        );
                                    }
                                    if uses_password_hash {
                                        self.error(
                                            format!("cannot call `server function {name}` in `bootstrap seed` because it uses `Password.hash`"),
                                            span,
                                            Some("bootstrap seeds populate reference data, not hardcoded credentials"),
                                        );
                                    }
                                }
                            }
                        }
                    }
                    let params = self.tir.defs[d_idx].params.clone();
                    let ret = self.tir.defs[d_idx].ret.clone();
                    self.check_positional_args(name, &params, args, span);
                    return ret;
                }

                // Local variable called as function (when no `function`/`predicate` with that name exists)
                if let Some((_, binding)) = self.lookup_any(name) {
                    let kind_label = binding.kind.label();
                    self.error(
                        format!("cannot call {kind_label} `{name}`"),
                        span,
                        Some(&format!("`{name}` is a value, not a function")),
                    );
                    return Ty::Error;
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

                if self.forbidden_schema_deps.contains(name) {
                    self.error(
                        format!(
                            "cannot call schema-dependent `function` `{name}` inside `backfill`"
                        ),
                        callee.span,
                        Some("inline the logic directly against the intermediate schema in `backfill`"),
                    );
                } else {
                    self.error(format!("unknown function `{name}`"), callee.span, None);
                }
                Ty::Error
            }
            _ => {
                self.error("expression is not callable", callee.span, None);
                Ty::Error
            }
        }
    }

    fn check_positional_args(
        &mut self,
        callee_name: &str,
        params: &[(String, Ty)],
        args: &[CallArg],
        span: Span,
    ) {
        self.check_positional_args_with_fk(callee_name, params, args, span, false);
    }

    fn check_positional_args_with_fk(
        &mut self,
        callee_name: &str,
        params: &[(String, Ty)],
        args: &[CallArg],
        span: Span,
        allow_fk: bool,
    ) {
        for (i, arg) in args.iter().enumerate() {
            if let Some(key) = &arg.name {
                self.error(
                    format!(
                        "named argument `{}:` is not allowed on `{callee_name}`",
                        key.name
                    ),
                    key.span,
                    Some(&format!("pass arguments positionally to `{callee_name}`")),
                );
                let _ = self.check_expr(&arg.value, params.get(i).map(|(_, t)| t));
                continue;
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
            let (pname, exp_ty) = &params[i];
            let got = self.check_expr(&arg.value, Some(exp_ty));
            if allow_fk {
                self.check_fk_compatible(&got, exp_ty, arg.value.span, pname);
            } else if !got.is_error() && !exp_ty.is_error() && got != *exp_ty {
                self.error(
                    format!(
                        "argument `{pname}` has type `{}`, expected `{}`",
                        got.display(self.tir),
                        exp_ty.display(self.tir)
                    ),
                    arg.value.span,
                    None,
                );
            }
        }
        if args.len() < params.len() {
            for (pname, _) in &params[args.len()..] {
                self.error(
                    format!("missing argument `{pname}` for `{callee_name}`"),
                    span,
                    None,
                );
            }
        }
    }

    pub fn check_named_call_args(
        &mut self,
        callee_name: &str,
        params: &[(String, Ty)],
        args: &[CallArg],
        span: Span,
        allow_wire_fk: bool,
    ) {
        self.check_named_call_args_opt(callee_name, params, None, args, span, allow_wire_fk);
    }

    /// Named arguments where `required` marks the parameters that must be
    /// passed (all of them when `None`).
    pub fn check_named_call_args_opt(
        &mut self,
        callee_name: &str,
        params: &[(String, Ty)],
        required: Option<&[bool]>,
        args: &[CallArg],
        span: Span,
        allow_wire_fk: bool,
    ) {
        let mut assigned: Vec<Option<Span>> = vec![None; params.len()];
        for (i, arg) in args.iter().enumerate() {
            let Some(key) = &arg.name else {
                let hint = params
                    .get(i)
                    .map(|(n, _)| format!("pass `{n}:` by name"))
                    .unwrap_or_else(|| "pass arguments by name".to_string());
                self.error(
                    format!("`{callee_name}` requires named arguments"),
                    arg.span,
                    Some(&hint),
                );
                let _ = self.check_expr(&arg.value, params.get(i).map(|(_, t)| t));
                if i < params.len() && assigned[i].is_none() {
                    assigned[i] = Some(arg.span);
                }
                continue;
            };
            let Some(p_idx) = params.iter().position(|(n, _)| n == &key.name) else {
                let hint = did_you_mean(&key.name, params.iter().map(|(n, _)| n.as_str()), 2)
                    .map(|s| format!("did you mean `{s}`?"));
                self.error(
                    format!("unknown argument `{}` for `{callee_name}`", key.name),
                    key.span,
                    hint.as_deref(),
                );
                let _ = self.check_expr(&arg.value, None);
                continue;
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
            if allow_wire_fk {
                self.check_fk_compatible(&got, exp_ty, arg.value.span, &params[p_idx].0);
            } else if !got.is_error() && !exp_ty.is_error() && got != *exp_ty {
                self.error(
                    format!(
                        "argument `{}` has type `{}`, expected `{}`",
                        params[p_idx].0,
                        got.display(self.tir),
                        exp_ty.display(self.tir)
                    ),
                    arg.value.span,
                    None,
                );
            }
        }
        for (idx, slot) in assigned.iter().enumerate() {
            if slot.is_none() && required.is_none_or(|r| r[idx]) {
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
        for (i, arg) in args.iter().enumerate() {
            let Some(key) = &arg.name else {
                let hint = fields
                    .get(i)
                    .map(|(n, _, _)| format!("pass `{n}:` by name"))
                    .unwrap_or_else(|| "pass fields by name".to_string());
                self.error(
                    format!("`{type_name}(...)` requires named field arguments"),
                    arg.span,
                    Some(&hint),
                );
                let _ = self.check_expr(&arg.value, None);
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
            if !got.is_error() && !fty.is_error() && got != *fty {
                self.error(
                    format!(
                        "field `{}` has type `{}`, expected `{}`",
                        key.name,
                        got.display(self.tir),
                        fty.display(self.tir)
                    ),
                    arg.value.span,
                    None,
                );
            }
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

    fn check_get(&mut self, must: bool, entity: &ast::Ident, id: &Expr, span: Span) -> Ty {
        if !self.kind.allows_db_reads() {
            self.error(
                "`get`/`must_get` is not allowed in this context",
                span,
                None,
            );
            return Ty::Error;
        }
        if self.kind == ContextKind::View && self.in_view_each_depth > 0 {
            self.error(
                "`Table.get`/`Table.must_get` cannot be called inside `.each` in a `view`",
                span,
                Some("lift lookups outside loops to prevent N+1 queries"),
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

        self.record_direct_table_read(tref);
        let id_ty = self.check_expr(id, Some(&Ty::Id(tref)));
        if !id_ty.is_error() && id_ty != Ty::Id(tref) {
            let op_name = if must { "must_get" } else { "get" };
            self.error(
                format!(
                    "`{op_name}` id has type `{}`, expected `Id<{}>`",
                    id_ty.display(self.tir),
                    entity.name
                ),
                id.span,
                None,
            );
        }
        let row_ty = self.tir.table_ty(tref);
        if must {
            row_ty
        } else {
            Ty::Option(Box::new(row_ty))
        }
    }

    fn looks_like_relational_chain(&self, expr: &Expr) -> bool {
        let mut cur = expr;
        let mut steps: Vec<&str> = Vec::new();
        loop {
            match &cur.kind {
                ExprKind::MethodBlock { target, method, .. }
                    if is_relational_method_name(&method.name) =>
                {
                    steps.push(method.name.as_str());
                    cur = target;
                }
                ExprKind::MethodCall { target, method, .. }
                    if is_relational_method_name(&method.name) =>
                {
                    steps.push(method.name.as_str());
                    cur = target;
                }
                ExprKind::Field { target, field }
                    if matches!(
                        field.name.as_str(),
                        "all" | "first" | "any?" | "count" | "distinct"
                    ) =>
                {
                    steps.push(field.name.as_str());
                    cur = target;
                }
                _ => break,
            }
        }
        if steps.is_empty() {
            return false;
        }
        let first_step = *steps.last().unwrap();
        match &cur.kind {
            ExprKind::TypeRef(name)
                if self.tir.scope_by_name.contains_key(name)
                    || self.tir.entity_by_name.contains_key(name) =>
            {
                matches!(first_step, "in" | "all" | "where" | "any?" | "count")
            }
            ExprKind::TypeRef(name) if self.tir.derive_by_name.contains_key(name) => {
                let d_idx = self.tir.derive_by_name[name];
                if steps.len() == 1
                    && matches!(first_step, "first" | "any?")
                    && (!self.kind.allows_relational_chains()
                        || self.tir.derives[d_idx].kind == DeriveKind::Compute
                        || (first_step == "any?"
                            && !matches!(self.kind, ContextKind::Policy | ContextKind::Predicate)
                            && !self.in_rel_where))
                {
                    return false;
                }
                matches!(
                    first_step,
                    "where"
                        | "join"
                        | "order"
                        | "then_order"
                        | "offset"
                        | "limit"
                        | "select"
                        | "first"
                        | "any?"
                        | "count"
                        | "distinct"
                )
            }
            ExprKind::Call { callee, .. } => {
                if let ExprKind::TypeRef(name) = &callee.kind
                    && let Some(&d_idx) = self.tir.derive_by_name.get(name)
                {
                    if steps.len() == 1
                        && matches!(first_step, "first" | "any?")
                        && (!self.kind.allows_relational_chains()
                            || self.tir.derives[d_idx].kind == DeriveKind::Compute
                            || (first_step == "any?"
                                && !matches!(
                                    self.kind,
                                    ContextKind::Policy | ContextKind::Predicate
                                )
                                && !self.in_rel_where))
                    {
                        return false;
                    }
                    matches!(
                        first_step,
                        "where"
                            | "join"
                            | "order"
                            | "then_order"
                            | "offset"
                            | "limit"
                            | "select"
                            | "first"
                            | "any?"
                            | "count"
                            | "distinct"
                    )
                } else {
                    false
                }
            }
            _ => false,
        }
    }

    fn check_relational_chain(&mut self, expr: &Expr) -> Ty {
        enum ChainStep<'s> {
            Field {
                name: &'s ast::Ident,
                span: Span,
            },
            Call {
                name: &'s ast::Ident,
                args: &'s [CallArg],
                span: Span,
            },
            Block {
                name: &'s ast::Ident,
                args: &'s [CallArg],
                empty_parens: Option<Span>,
                params: &'s [ast::Ident],
                body: &'s Expr,
                span: Span,
            },
        }

        impl<'s> ChainStep<'s> {
            fn name(&self) -> &ast::Ident {
                match self {
                    ChainStep::Field { name, .. }
                    | ChainStep::Call { name, .. }
                    | ChainStep::Block { name, .. } => name,
                }
            }
            fn span(&self) -> Span {
                match self {
                    ChainStep::Field { span, .. }
                    | ChainStep::Call { span, .. }
                    | ChainStep::Block { span, .. } => *span,
                }
            }
        }

        if !self.kind.allows_relational_chains() {
            let hint = if self.kind == ContextKind::DeriveCompute {
                "extract a top-level `query` for SQL-lowered relational chains"
            } else {
                "extract a top-level `query` and call it from your `view` or `derive`"
            };
            self.error(
                "relational queries are only valid in `query`, `policy`, `predicate`, `server action`, `server function`, `seed`, and `backfill`",
                expr.span,
                Some(hint),
            );
        }

        let mut steps = Vec::new();
        let mut cur = expr;
        loop {
            match &cur.kind {
                ExprKind::MethodBlock {
                    target,
                    method,
                    args,
                    empty_parens,
                    params,
                    body,
                } if is_relational_method_name(&method.name) => {
                    steps.push(ChainStep::Block {
                        name: method,
                        args,
                        empty_parens: *empty_parens,
                        params,
                        body,
                        span: cur.span,
                    });
                    cur = target;
                }
                ExprKind::MethodCall {
                    target,
                    method,
                    args,
                    ..
                } if is_relational_method_name(&method.name) => {
                    steps.push(ChainStep::Call {
                        name: method,
                        args,
                        span: cur.span,
                    });
                    cur = target;
                }
                ExprKind::Field { target, field }
                    if matches!(
                        field.name.as_str(),
                        "all" | "first" | "any?" | "count" | "distinct"
                    ) =>
                {
                    steps.push(ChainStep::Field {
                        name: field,
                        span: cur.span,
                    });
                    cur = target;
                }
                _ => break,
            }
        }
        steps.reverse();

        // 1. Resolve source.
        let mut stage_start = 0usize;
        let (rel_source, row_ty, root_tref) = match &cur.kind {
            ExprKind::TypeRef(derive_name) if self.tir.derive_by_name.contains_key(derive_name) => {
                let d_idx = self.tir.derive_by_name[derive_name];
                let hint = if self.tir.derives[d_idx].params.is_empty() {
                    format!("add `()` to call `{derive_name}()`")
                } else {
                    format!("call `{derive_name}(...)` with named arguments")
                };
                self.error(
                    format!("missing `()` on call to `{derive_name}`"),
                    cur.span,
                    Some(&hint),
                );
                return Ty::Error;
            }
            ExprKind::TypeRef(table_name) => {
                let (source_kind, rty, tref, entity_scope) = if let Some(&s_idx) =
                    self.tir.scope_by_name.get(table_name)
                {
                    self.record_direct_table_read(TableRef::Scope(s_idx));
                    (
                        RelSourceKind::Scope(s_idx),
                        Ty::Scope(s_idx),
                        TableRef::Scope(s_idx),
                        None,
                    )
                } else if let Some(&e_idx) = self.tir.entity_by_name.get(table_name) {
                    if self.tir.entities[e_idx].tier == ast::StorageTier::Server
                        && !self.kind.allows_server_reads()
                    {
                        self.error(
                            format!(
                                "cannot query `server entity {table_name}` in a client-visible `query`"
                            ),
                            cur.span,
                            Some("server entities are restricted to server-side `policy`, `predicate`, `server action`, `server function`, `seed`, and `backfill`"),
                        );
                    }
                    self.record_direct_table_read(TableRef::Entity(e_idx));
                    (
                        RelSourceKind::Entity(e_idx),
                        Ty::Entity(e_idx),
                        TableRef::Entity(e_idx),
                        self.tir.entities[e_idx].scope,
                    )
                } else {
                    self.error(
                        format!("unknown query source `{table_name}`"),
                        cur.span,
                        None,
                    );
                    return Ty::Error;
                };

                let mut scope_expr: Option<Expr> = None;
                let mut with_filters: Vec<TableRef> = Vec::new();
                let mut without_filters: Vec<TableRef> = Vec::new();
                let src_span;

                match &steps[0] {
                    ChainStep::Call {
                        name, args, span, ..
                    } if name.name == "in" => {
                        stage_start = 1;
                        src_span = *span;
                        let Some(sc_idx) = entity_scope else {
                            self.error(
                                format!(
                                    "`{table_name}` is not a scoped entity and cannot call `.in(...)`"
                                ),
                                name.span,
                                Some(&format!("use `{table_name}.all()` instead")),
                            );
                            return Ty::Error;
                        };
                        let mut seen_pos = false;
                        let mut named_args: Vec<&CallArg> = Vec::new();
                        for arg in *args {
                            if arg.name.is_some() {
                                named_args.push(arg);
                            } else if !seen_pos {
                                seen_pos = true;
                                let sc_ty = self.check_expr(&arg.value, Some(&Ty::Scope(sc_idx)));
                                let ok = sc_ty == Ty::Scope(sc_idx)
                                    || sc_ty == Ty::Id(TableRef::Scope(sc_idx));
                                if !sc_ty.is_error() && !ok {
                                    let sc_name = self.tir.scopes[sc_idx].name.clone();
                                    self.error(
                                        format!(
                                            "`.in(...)` scope has type `{}`, expected `{sc_name}` or `Id<{sc_name}>`",
                                            sc_ty.display(self.tir)
                                        ),
                                        arg.value.span,
                                        None,
                                    );
                                }
                                scope_expr = Some(arg.value.clone());
                            } else {
                                self.error(
                                    "`.in(...)` accepts at most 1 positional scope argument",
                                    arg.span,
                                    None,
                                );
                            }
                        }
                        if !seen_pos {
                            let sc_name = self.tir.scopes[sc_idx].name.clone();
                            self.error(
                                format!("`{table_name}.in(...)` requires a `{sc_name}` argument"),
                                *span,
                                None,
                            );
                        }
                        self.check_rel_with_without(
                            tref,
                            &named_args,
                            &mut with_filters,
                            &mut without_filters,
                        );
                    }
                    ChainStep::Field { name, span } if name.name == "all" => {
                        stage_start = 1;
                        src_span = *span;
                        self.error(
                            format!("missing `()` on call to `{table_name}.all`"),
                            name.span,
                            Some(&format!("add `()` to call `{table_name}.all()`")),
                        );
                    }
                    ChainStep::Call {
                        name, args, span, ..
                    } if name.name == "all" => {
                        stage_start = 1;
                        src_span = *span;
                        if entity_scope.is_some()
                            && !matches!(
                                self.kind,
                                ContextKind::Policy
                                    | ContextKind::Predicate
                                    | ContextKind::Seed { .. }
                                    | ContextKind::MigrationBackfill
                            )
                        {
                            self.error(
                                format!(
                                    "scoped entity `{table_name}` cannot use `.all()` in client-visible queries"
                                ),
                                name.span,
                                Some(&format!("use `{table_name}.in(scope)` instead")),
                            );
                        }
                        let named_args: Vec<&CallArg> = args.iter().collect();
                        self.check_rel_with_without(
                            tref,
                            &named_args,
                            &mut with_filters,
                            &mut without_filters,
                        );
                    }
                    step if matches!(step.name().name.as_str(), "where" | "any?" | "count") => {
                        let hint = if entity_scope.is_some() {
                            format!("start relational chains with `{table_name}.in(scope)`")
                        } else {
                            format!("start relational chains with `{table_name}.all()`")
                        };
                        self.error(
                            format!(
                                "cannot call `.{}` directly on `{table_name}`",
                                step.name().name
                            ),
                            step.name().span,
                            Some(&hint),
                        );
                        return Ty::Error;
                    }
                    step => {
                        self.error(
                            format!(
                                "invalid relational source `{table_name}.{}`",
                                step.name().name
                            ),
                            step.span(),
                            Some(&format!(
                                "start with `{table_name}.in(scope)` or `{table_name}.all()`"
                            )),
                        );
                        return Ty::Error;
                    }
                }

                (
                    RelSource {
                        kind: source_kind,
                        scope: scope_expr,
                        with_filters,
                        without_filters,
                        span: src_span,
                    },
                    rty,
                    Some(tref),
                )
            }
            ExprKind::Call { callee, args, .. } => {
                let ExprKind::TypeRef(derive_name) = &callee.kind else {
                    return Ty::Error;
                };
                let Some(&d_idx) = self.tir.derive_by_name.get(derive_name) else {
                    return Ty::Error;
                };
                if self.tir.derives[d_idx].kind != DeriveKind::Relational {
                    self.error(
                        format!(
                            "cannot chain relational combinators on `derive {derive_name}`"
                        ),
                        cur.span,
                        Some("only `query` declarations can be chained with `.where`/`.order`/`.join`"),
                    );
                    return Ty::Error;
                }
                self.called_derives.insert(d_idx);
                let params = self.tir.derives[d_idx].params.clone();
                if self.kind.is_seed() && self.tir.derives[d_idx].uses_viewer {
                    self.error(
                        format!(
                            "cannot call `query {derive_name}` in a seed because it reads `Viewer.current()`"
                        ),
                        cur.span,
                        None,
                    );
                }
                self.check_named_call_args(derive_name, &params, args, cur.span, false);
                let tables = self.tir.derives[d_idx].reads_tables.clone();
                self.read_tables.extend(tables);
                let ret = self.tir.derives[d_idx].ret.clone();
                let (inner_ty, tref) = match ret {
                    Ty::List(inner) => {
                        let tr = match inner.as_ref() {
                            Ty::Scope(i) => Some(TableRef::Scope(*i)),
                            Ty::Entity(i) => Some(TableRef::Entity(*i)),
                            _ => None,
                        };
                        (*inner, tr)
                    }
                    Ty::Error => (Ty::Error, None),
                    other => {
                        self.error(
                            format!(
                                "upstream query `{derive_name}` returns `{}`, expected a list `[Row]`",
                                other.display(self.tir)
                            ),
                            cur.span,
                            None,
                        );
                        (Ty::Error, None)
                    }
                };
                (
                    RelSource {
                        kind: RelSourceKind::Derive {
                            idx: d_idx,
                            args: args.clone(),
                        },
                        scope: None,
                        with_filters: Vec::new(),
                        without_filters: Vec::new(),
                        span: cur.span,
                    },
                    inner_ty,
                    tref,
                )
            }
            _ => return Ty::Error,
        };

        // 2. Walk combinator stages.
        let mut active_tys: Vec<Ty> = vec![row_ty.clone()];
        let mut active_tables: Vec<TableRef> = root_tref.into_iter().collect();
        let mut out_row = row_ty;
        let mut seen_order = false;
        let mut last_was_order = false;
        let mut seen_offset = false;
        let mut seen_limit = false;
        let mut seen_select = false;
        let mut seen_terminal = false;
        let mut is_first = false;
        let mut is_any = false;
        let mut is_count = false;
        let mut seen_join = false;
        let mut seen_distinct = false;
        let mut rel_stages: Vec<RelStage> = Vec::new();

        for step in &steps[stage_start..] {
            let mname = step.name().name.as_str();
            if seen_distinct && matches!(mname, "where" | "join" | "select" | "count" | "any?") {
                let shown = match mname {
                    "count" | "any?" => format!("`.{mname}()`"),
                    _ => format!("`.{mname}`"),
                };
                self.error(
                    format!("{shown} cannot follow `.distinct()`"),
                    step.name().span,
                    None,
                );
                // The chain keeps the terminal's type.
                match mname {
                    "count" => is_count = true,
                    "any?" => is_any = true,
                    _ => {}
                }
                continue;
            }
            if seen_terminal {
                self.error(
                    format!("cannot chain `.{mname}` after a terminal combinator"),
                    step.name().span,
                    Some("`.first`, `.any?`, and `.count` must be the final stage of a query"),
                );
                continue;
            }

            match mname {
                "where" => {
                    if seen_limit {
                        self.error(
                            "`.where` cannot follow `.limit`",
                            step.name().span,
                            Some("only `.select` and `.first` may follow `.limit`"),
                        );
                    } else if seen_offset {
                        self.error(
                            "`.where` cannot follow `.offset`",
                            step.name().span,
                            Some("only `.limit`, `.select`, and `.first` may follow `.offset`"),
                        );
                    }
                    last_was_order = false;
                    let ChainStep::Block {
                        args,
                        empty_parens,
                        params,
                        body,
                        span,
                        ..
                    } = step
                    else {
                        self.error(
                            "`.where` requires a `{ row => <Bool> }` block",
                            step.span(),
                            None,
                        );
                        continue;
                    };
                    if let Some(ep) = empty_parens {
                        self.errors.push(empty_parens_call_diag(".where", *ep));
                    } else if !args.is_empty() {
                        self.error("`.where` takes no parenthesized arguments", *span, None);
                    }
                    if self.check_rel_block_params(params, &active_tys, "`.where`", *span) {
                        self.push_scope();
                        for (p, ty) in params.iter().zip(active_tys.iter()) {
                            self.bind_loop_var(p.name.clone(), ty.clone(), p.span);
                        }
                        let prev_w = self.in_rel_where;
                        self.in_rel_where = true;
                        let cty = self.check_expr(body, Some(&Ty::Bool));
                        self.in_rel_where = prev_w;
                        self.pop_scope();
                        if !cty.is_error() && cty != Ty::Bool {
                            self.error(
                                format!(
                                    "`.where` predicate has type `{}`, expected `Bool`",
                                    cty.display(self.tir)
                                ),
                                body.span,
                                None,
                            );
                        }
                        rel_stages.push(RelStage::Where {
                            params: params.iter().map(|p| p.name.clone()).collect(),
                            cond: (*body).clone(),
                            span: *span,
                        });
                    }
                }
                "join" => {
                    seen_join = true;
                    if seen_offset || seen_limit || seen_select {
                        self.error(
                            "`.join` cannot follow `.offset`, `.limit`, or `.select`",
                            step.name().span,
                            None,
                        );
                    }
                    last_was_order = false;
                    let ChainStep::Block {
                        args,
                        params,
                        body,
                        span,
                        ..
                    } = step
                    else {
                        self.error(
                            "`.join(Table)` requires a `{ left, right => <Bool> }` block",
                            step.span(),
                            None,
                        );
                        continue;
                    };
                    if args.len() != 1 || args[0].name.is_some() {
                        self.error(
                            "`.join(Table)` expects 1 positional `PascalCase` table name",
                            *span,
                            None,
                        );
                        continue;
                    }
                    let ExprKind::TypeRef(jname) = &args[0].value.kind else {
                        self.error(
                            "`.join(Table)` expects a `PascalCase` table name",
                            args[0].value.span,
                            None,
                        );
                        continue;
                    };
                    let (jty, jtref) = if let Some(&s_idx) = self.tir.scope_by_name.get(jname) {
                        self.record_direct_table_read(TableRef::Scope(s_idx));
                        (Ty::Scope(s_idx), Some(TableRef::Scope(s_idx)))
                    } else if let Some(&e_idx) = self.tir.entity_by_name.get(jname) {
                        if self.tir.entities[e_idx].tier == ast::StorageTier::Server
                            && !self.kind.allows_server_reads()
                        {
                            self.error(
                                format!("cannot join `server entity {jname}` here"),
                                args[0].value.span,
                                None,
                            );
                        }
                        self.record_direct_table_read(TableRef::Entity(e_idx));
                        (Ty::Entity(e_idx), Some(TableRef::Entity(e_idx)))
                    } else if let Some(&c_idx) = self.tir.component_by_name.get(jname) {
                        if self.tir.components[c_idx].tier == ast::StorageTier::Server
                            && !self.kind.allows_server_reads()
                        {
                            self.error(
                                format!("cannot join `server component {jname}` here"),
                                args[0].value.span,
                                None,
                            );
                        }
                        self.record_direct_table_read(TableRef::Component(c_idx));
                        (Ty::Component(c_idx), Some(TableRef::Component(c_idx)))
                    } else {
                        self.error(
                            format!("unknown join table `{jname}`"),
                            args[0].value.span,
                            None,
                        );
                        (Ty::Error, None)
                    };

                    active_tys.push(jty);
                    if let Some(tr) = jtref {
                        active_tables.push(tr);
                    }
                    if self.check_rel_block_params(params, &active_tys, "`.join`", *span) {
                        self.push_scope();
                        for (p, ty) in params.iter().zip(active_tys.iter()) {
                            self.bind_loop_var(p.name.clone(), ty.clone(), p.span);
                        }
                        let on_ty = self.check_expr(body, Some(&Ty::Bool));
                        self.pop_scope();
                        if !on_ty.is_error() && on_ty != Ty::Bool {
                            self.error(
                                format!(
                                    "`.join` condition has type `{}`, expected `Bool`",
                                    on_ty.display(self.tir)
                                ),
                                body.span,
                                None,
                            );
                        }
                        if let Some(tr) = jtref {
                            rel_stages.push(RelStage::Join {
                                target: tr,
                                params: params.iter().map(|p| p.name.clone()).collect(),
                                on: (*body).clone(),
                                span: *span,
                            });
                        }
                    }
                }
                "order" | "then_order" => {
                    if seen_limit {
                        self.error(
                            format!("`.{mname}` cannot follow `.limit`"),
                            step.name().span,
                            Some("only `.select` and `.first` may follow `.limit`"),
                        );
                    } else if seen_offset {
                        self.error(
                            format!("`.{mname}` cannot follow `.offset`"),
                            step.name().span,
                            Some("place `.order` before `.offset` and `.limit`"),
                        );
                    }
                    if mname == "order" {
                        if seen_order {
                            self.error(
                                "duplicate `.order` in query chain",
                                step.name().span,
                                Some("use `.then_order` for secondary sort keys"),
                            );
                        }
                        seen_order = true;
                        last_was_order = true;
                    } else if !last_was_order {
                        self.error(
                            "`.then_order` requires a preceding `.order` or `.then_order`",
                            step.name().span,
                            None,
                        );
                    }
                    let ChainStep::Block {
                        args,
                        empty_parens,
                        params,
                        body,
                        span,
                        ..
                    } = step
                    else {
                        self.error(
                            format!("`.{mname}` requires a `{{ row => <key> }}` block"),
                            step.span(),
                            None,
                        );
                        continue;
                    };
                    if let Some(ep) = empty_parens {
                        self.errors
                            .push(empty_parens_call_diag(&format!(".{mname}"), *ep));
                    }
                    let mut desc = false;
                    let mut nulls: Option<ast::NullsOrder> = None;
                    let mut seen_desc = false;
                    let mut seen_nulls = false;
                    for arg in *args {
                        let Some(k) = &arg.name else {
                            self.error(
                                format!(
                                    "`.{mname}` only accepts named `desc:` and `nulls:` options"
                                ),
                                arg.span,
                                None,
                            );
                            continue;
                        };
                        match k.name.as_str() {
                            "desc" => {
                                if seen_desc {
                                    self.error("duplicate `desc:` option", k.span, None);
                                }
                                seen_desc = true;
                                match arg.value.kind {
                                    ExprKind::Bool(b) => desc = b,
                                    _ => self.error(
                                        "`desc:` requires a static `Bool` literal (`true` or `false`)",
                                        arg.value.span,
                                        None,
                                    ),
                                }
                            }
                            "nulls" => {
                                if seen_nulls {
                                    self.error("duplicate `nulls:` option", k.span, None);
                                }
                                seen_nulls = true;
                                match &arg.value.kind {
                                    ExprKind::EnumVariant {
                                        enum_name,
                                        variant,
                                        args,
                                        empty_parens,
                                    } if enum_name.name == "Nulls" => match variant.name.as_str() {
                                        "First" | "Last" => {
                                            if let Some(ep) = empty_parens {
                                                self.errors.push(empty_parens_variant_diag(
                                                    &format!("Nulls::{}", variant.name),
                                                    *ep,
                                                ));
                                            } else if !args.is_empty() {
                                                self.error(
                                                    format!(
                                                        "`Nulls::{}` takes no arguments",
                                                        variant.name
                                                    ),
                                                    arg.value.span,
                                                    None,
                                                );
                                            }
                                            nulls = Some(if variant.name == "First" {
                                                ast::NullsOrder::First
                                            } else {
                                                ast::NullsOrder::Last
                                            });
                                        }
                                        other => self.error(
                                            format!("unknown `Nulls::{other}`"),
                                            arg.value.span,
                                            Some("use `Nulls::First` or `Nulls::Last`"),
                                        ),
                                    },
                                    ExprKind::Var(v) if v == "first" => self.error(
                                        "bare `first` is not supported",
                                        arg.value.span,
                                        Some("use `Nulls::First` instead"),
                                    ),
                                    ExprKind::Var(v) if v == "last" => self.error(
                                        "bare `last` is not supported",
                                        arg.value.span,
                                        Some("use `Nulls::Last` instead"),
                                    ),
                                    _ => self.error(
                                        "`nulls:` requires `Nulls::First` or `Nulls::Last`",
                                        arg.value.span,
                                        None,
                                    ),
                                }
                            }
                            other => self.error(
                                format!("unknown `.{mname}` option `{other}`"),
                                k.span,
                                Some("valid options are `desc:` and `nulls:`"),
                            ),
                        }
                    }
                    if self.check_rel_block_params(
                        params,
                        &active_tys,
                        &format!("`.{mname}`"),
                        *span,
                    ) {
                        self.push_scope();
                        for (p, ty) in params.iter().zip(active_tys.iter()) {
                            self.bind_loop_var(p.name.clone(), ty.clone(), p.span);
                        }
                        let kty = self.check_expr(body, None);
                        self.pop_scope();
                        let projected_field = matches!(&body.kind,
                            ExprKind::Field { target, .. }
                                if matches!(&target.kind, ExprKind::Var(v) if params.first().is_some_and(|p| &p.name == v)));
                        if seen_distinct && !projected_field {
                            self.error(
                                format!("`.{mname}` after `.distinct()` must order by a projected field"),
                                body.span,
                                Some("order by a field of the projected row, e.g. `{ row => row.tag }`"),
                            );
                        }
                        if !kty.is_sortable_type(self.tir) {
                            self.error(
                                format!(
                                    "cannot order by expression of type `{}`",
                                    kty.display(self.tir)
                                ),
                                body.span,
                                None,
                            );
                        }
                        let key = RelOrderKey {
                            params: params.iter().map(|p| p.name.clone()).collect(),
                            expr: (*body).clone(),
                            desc,
                            nulls,
                            span: *span,
                        };
                        if mname == "then_order"
                            && let Some(RelStage::Order { keys, .. }) = rel_stages.last_mut()
                        {
                            keys.push(key);
                        } else {
                            rel_stages.push(RelStage::Order {
                                keys: vec![key],
                                span: *span,
                            });
                        }
                    }
                }
                "offset" => {
                    if seen_limit {
                        self.error(
                            "`.offset` cannot follow `.limit`",
                            step.name().span,
                            Some("place `.offset(...)` before `.limit(...)`"),
                        );
                    }
                    if seen_offset {
                        self.error("duplicate `.offset` in query chain", step.name().span, None);
                    }
                    if seen_select {
                        self.error(
                            "`.offset` cannot follow `.select`",
                            step.name().span,
                            Some("place `.offset(...)` before `.select`"),
                        );
                    }
                    seen_offset = true;
                    last_was_order = false;
                    let ChainStep::Call { args, span, .. } = step else {
                        self.error(
                            "`.offset(n)` expects 1 positional `Int` argument",
                            step.span(),
                            None,
                        );
                        continue;
                    };
                    if args.len() != 1 || args[0].name.is_some() {
                        self.error(
                            "`.offset(n)` expects 1 positional `Int` argument",
                            *span,
                            None,
                        );
                        continue;
                    }
                    let cty = self.check_expr(&args[0].value, Some(&Ty::Int));
                    if !cty.is_error() && cty != Ty::Int {
                        self.error(
                            format!(
                                "`.offset` requires `Int`, found `{}`",
                                cty.display(self.tir)
                            ),
                            args[0].value.span,
                            None,
                        );
                    }
                    rel_stages.push(RelStage::Offset {
                        count: args[0].value.clone(),
                        span: *span,
                    });
                }
                "limit" => {
                    if seen_limit {
                        self.error("duplicate `.limit` in query chain", step.name().span, None);
                    }
                    seen_limit = true;
                    last_was_order = false;
                    let ChainStep::Call { args, span, .. } = step else {
                        self.error(
                            "`.limit(n)` expects 1 positional `Int` argument",
                            step.span(),
                            None,
                        );
                        continue;
                    };
                    if args.len() != 1 || args[0].name.is_some() {
                        self.error(
                            "`.limit(n)` expects 1 positional `Int` argument",
                            *span,
                            None,
                        );
                        continue;
                    }
                    let cty = self.check_expr(&args[0].value, Some(&Ty::Int));
                    if !cty.is_error() && cty != Ty::Int {
                        self.error(
                            format!("`.limit` requires `Int`, found `{}`", cty.display(self.tir)),
                            args[0].value.span,
                            None,
                        );
                    }
                    rel_stages.push(RelStage::Limit {
                        count: args[0].value.clone(),
                        span: *span,
                    });
                }
                "select" => {
                    if seen_select {
                        self.error("duplicate `.select` in query chain", step.name().span, None);
                    }
                    last_was_order = false;
                    let ChainStep::Block {
                        args,
                        empty_parens,
                        params,
                        body,
                        span,
                        ..
                    } = step
                    else {
                        self.error(
                            "`.select` requires a `{ row => (field: expr, ...) }` block",
                            step.span(),
                            None,
                        );
                        continue;
                    };
                    if let Some(ep) = empty_parens {
                        self.errors.push(empty_parens_call_diag(".select", *ep));
                    } else if !args.is_empty() {
                        self.error("`.select` takes no parenthesized arguments", *span, None);
                    }
                    if self.check_rel_block_params(params, &active_tys, "`.select`", *span) {
                        let ExprKind::NamedTuple(fields) = &body.kind else {
                            self.error(
                                "`.select` body must be a parenthesized record `(field: expr, ...)`",
                                body.span,
                                None,
                            );
                            continue;
                        };
                        if fields.is_empty() {
                            self.error("`.select` requires at least 1 field", body.span, None);
                        }
                        self.push_scope();
                        for (p, ty) in params.iter().zip(active_tys.iter()) {
                            self.bind_loop_var(p.name.clone(), ty.clone(), p.span);
                        }
                        let mut seen_f = HashSet::new();
                        let mut out_fields = Vec::new();
                        let mut rel_fields = Vec::new();
                        for (fname, fexpr) in fields {
                            if !seen_f.insert(fname.name.clone()) {
                                self.error(
                                    format!(
                                        "duplicate projected field `{}` in `.select`",
                                        fname.name
                                    ),
                                    fname.span,
                                    None,
                                );
                            }
                            let fty = self.check_expr(fexpr, None);
                            out_fields.push((fname.name.clone(), fty));
                            rel_fields.push((fname.name.clone(), fexpr.clone()));
                        }
                        self.pop_scope();
                        out_row = Ty::NamedTuple(out_fields);
                        active_tys = vec![out_row.clone()];
                        seen_select = true;
                        rel_stages.push(RelStage::Select {
                            params: params.iter().map(|p| p.name.clone()).collect(),
                            fields: rel_fields,
                            span: *span,
                        });
                    }
                }
                "distinct" => {
                    match step {
                        ChainStep::Field { name, .. } => {
                            self.error(
                                "missing `()` on call to `.distinct`",
                                name.span,
                                Some("add `()` to call `.distinct()`"),
                            );
                        }
                        ChainStep::Call { args, span, .. } => {
                            if !args.is_empty() {
                                self.error("`.distinct()` takes no arguments", *span, None);
                            }
                        }
                        ChainStep::Block { span, .. } => {
                            self.error("`.distinct()` takes no arguments", *span, None);
                        }
                    }
                    last_was_order = false;
                    if seen_distinct {
                        self.error(
                            "duplicate `.distinct()` in query chain",
                            step.name().span,
                            None,
                        );
                        continue;
                    }
                    seen_distinct = true;
                    let Some(RelStage::Select { params, fields, .. }) = rel_stages.last() else {
                        self.error(
                            "`.distinct()` must immediately follow `.select`",
                            step.name().span,
                            Some("project columns first with `.select { r => (col: r.col) }.distinct()`"),
                        );
                        continue;
                    };
                    let Some(root) = root_tref
                        .filter(|_| !matches!(rel_source.kind, RelSourceKind::Derive { .. }))
                    else {
                        self.error(
                            "`.distinct()` requires a table root",
                            step.name().span,
                            Some("start the chain at `Table.all()` or `Table.in(scope)`"),
                        );
                        continue;
                    };
                    if seen_join {
                        self.error(
                            "`.distinct()` is only supported on single-table queries",
                            step.name().span,
                            None,
                        );
                        continue;
                    }
                    if seen_order || seen_offset || seen_limit {
                        self.error(
                            "`.distinct()` requires `.order`, `.offset`, and `.limit` to follow `.distinct()`",
                            step.name().span,
                            Some("move `.order` / `.offset` / `.limit` after `.distinct()`"),
                        );
                        continue;
                    }
                    let row = params.first().cloned();
                    let cols: Vec<String> = self
                        .tir
                        .table_columns(root)
                        .iter()
                        .map(|c| c.name.clone())
                        .collect();
                    for (_, fexpr) in fields {
                        let direct = match &fexpr.kind {
                            ExprKind::Field { target, field } => {
                                matches!(&target.kind, ExprKind::Var(v) if Some(v) == row.as_ref())
                                    && (field.name == "id" || cols.contains(&field.name))
                            }
                            _ => false,
                        };
                        if !direct {
                            self.error(
                                "`.distinct()` requires `.select` fields to project columns directly",
                                fexpr.span,
                                Some("project a column directly, e.g. `(tag: t.tag)`"),
                            );
                        }
                    }
                    rel_stages.push(RelStage::Distinct { span: step.span() });
                }
                "first" => {
                    match step {
                        ChainStep::Field { name, .. } => {
                            self.error(
                                "missing `()` on call to `.first`",
                                name.span,
                                Some("add `()` to call `.first()`"),
                            );
                        }
                        ChainStep::Call { args, span, .. } => {
                            if !args.is_empty() {
                                self.error("`.first()` takes no arguments", *span, None);
                            }
                        }
                        ChainStep::Block { span, .. } => {
                            self.error(
                                "`.first()` does not take a block",
                                *span,
                                Some("write `.first()` without `{ ... }`"),
                            );
                        }
                    }
                    is_first = true;
                    seen_terminal = true;
                    last_was_order = false;
                    rel_stages.push(RelStage::First { span: step.span() });
                }
                "any?" => {
                    if !matches!(self.kind, ContextKind::Policy | ContextKind::Predicate)
                        && !self.in_rel_where
                    {
                        self.error(
                            "`.any?()` is only valid in `policy`, `predicate`, and relational `.where` clauses",
                            step.name().span,
                            None,
                        );
                    }
                    is_any = true;
                    seen_terminal = true;
                    last_was_order = false;
                    match step {
                        ChainStep::Field { name, span } => {
                            self.error(
                                "missing `()` on call to `.any?`",
                                name.span,
                                Some("add `()` to call `.any?()`"),
                            );
                            rel_stages.push(RelStage::Any {
                                params: Vec::new(),
                                cond: None,
                                span: *span,
                            });
                        }
                        ChainStep::Call { args, span, .. } => {
                            if !args.is_empty() {
                                self.error("`.any?()` takes no arguments", *span, None);
                            }
                            rel_stages.push(RelStage::Any {
                                params: Vec::new(),
                                cond: None,
                                span: *span,
                            });
                        }
                        ChainStep::Block { span, .. } => {
                            self.error(
                                "relational `.any?()` does not take a predicate block",
                                *span,
                                Some("filter with `.where { x => ... }.any?()` instead"),
                            );
                            rel_stages.push(RelStage::Any {
                                params: Vec::new(),
                                cond: None,
                                span: *span,
                            });
                        }
                    }
                }
                "count" => {
                    if matches!(self.kind, ContextKind::Policy | ContextKind::Predicate) {
                        self.error(
                            "`.count()` is not allowed in `policy` or `predicate`",
                            step.name().span,
                            Some("use `.any?()` in `policy` and `predicate`"),
                        );
                    }
                    if seen_order || seen_offset || seen_limit || seen_select {
                        self.error(
                            "`.count()` cannot follow `.order`, `.offset`, `.limit`, or `.select`",
                            step.name().span,
                            Some("remove ordering/slicing/projection before `.count()`, or use `.length()` on the resulting list"),
                        );
                    }
                    match step {
                        ChainStep::Field { name, .. } => {
                            self.error(
                                "missing `()` on call to `.count`",
                                name.span,
                                Some("add `()` to call `.count()`"),
                            );
                        }
                        ChainStep::Call { args, span, .. } => {
                            if !args.is_empty() {
                                self.error("`.count()` takes no arguments", *span, None);
                            }
                        }
                        ChainStep::Block { span, .. } => {
                            self.error(
                                "`.count()` does not take a block",
                                *span,
                                Some("write `.count()` without `{ ... }`"),
                            );
                        }
                    }
                    is_count = true;
                    seen_terminal = true;
                    last_was_order = false;
                    rel_stages.push(RelStage::Count { span: step.span() });
                }
                other => {
                    self.error(
                        format!("unknown relational combinator `.{other}`"),
                        step.name().span,
                        None,
                    );
                }
            }
        }

        self.tir.relational_queries.insert(
            expr.span,
            RelationalQuery {
                source: rel_source,
                stages: rel_stages,
                active_tables,
                row_ty: out_row.clone(),
                is_any,
                is_first,
                is_count,
                span: expr.span,
            },
        );

        if is_any {
            Ty::Bool
        } else if is_count {
            Ty::Int
        } else if is_first {
            Ty::Option(Box::new(out_row))
        } else {
            Ty::List(Box::new(out_row))
        }
    }

    fn check_rel_block_params(
        &mut self,
        params: &[ast::Ident],
        active_tys: &[Ty],
        combinator: &str,
        span: Span,
    ) -> bool {
        let mut seen = HashSet::new();
        for p in params {
            if p.name != "_" {
                super::reject_effect_suffix(p, "closure parameter", self.errors);
                if !seen.insert(p.name.as_str()) {
                    self.error(
                        format!("duplicate block parameter `{}` in {combinator}", p.name),
                        p.span,
                        None,
                    );
                }
            }
        }
        if params.len() != active_tys.len() {
            self.error(
                format!(
                    "{combinator} block expects {} parameter(s), found {}",
                    active_tys.len(),
                    params.len()
                ),
                span,
                None,
            );
            return false;
        }
        true
    }

    fn check_rel_with_without(
        &mut self,
        target_ref: TableRef,
        args: &[&CallArg],
        with_out: &mut Vec<TableRef>,
        without_out: &mut Vec<TableRef>,
    ) {
        let mut seen_with_clause = false;
        let mut seen_without_clause = false;
        let mut with_set = HashSet::new();
        let mut without_set = HashSet::new();

        for arg in args {
            let Some(k) = &arg.name else {
                self.error(
                    "expected named `with:` or `without:` argument",
                    arg.span,
                    None,
                );
                continue;
            };
            let is_with = match k.name.as_str() {
                "with" => {
                    if seen_with_clause {
                        self.error("duplicate `with:` clause", k.span, None);
                    }
                    seen_with_clause = true;
                    true
                }
                "without" => {
                    if seen_without_clause {
                        self.error("duplicate `without:` clause", k.span, None);
                    }
                    seen_without_clause = true;
                    false
                }
                other => {
                    self.error(
                        format!("unknown query source option `{other}`"),
                        k.span,
                        Some("valid options are `with:` and `without:`"),
                    );
                    continue;
                }
            };
            let clause = if is_with { "with" } else { "without" };
            let items: Vec<(&str, Span)> = match &arg.value.kind {
                ExprKind::TypeRef(name) => {
                    self.error(
                        format!("`{clause}:` requires a `[...]` list"),
                        arg.value.span,
                        Some(&format!("wrap items in `[...]`: `{clause}: [{name}]`")),
                    );
                    vec![(name.as_str(), arg.value.span)]
                }
                ExprKind::List(xs) => {
                    if xs.is_empty() {
                        self.error(
                            format!("empty `{clause}:` filter list is not allowed"),
                            arg.value.span,
                            Some("list at least one tag or component name"),
                        );
                        continue;
                    }
                    let mut out = Vec::new();
                    for x in xs {
                        if let ExprKind::TypeRef(name) = &x.kind {
                            out.push((name.as_str(), x.span));
                        } else {
                            self.error(
                                format!(
                                    "expected `PascalCase` tag or component name in `{clause}:`"
                                ),
                                x.span,
                                None,
                            );
                        }
                    }
                    out
                }
                _ => {
                    self.error(
                        format!("`{clause}:` expects a `[Tag, ...]` list"),
                        arg.value.span,
                        Some("wrap items in `[...]`"),
                    );
                    continue;
                }
            };

            for (fname, fspan) in items {
                let fref = if let Some(&c_idx) = self.tir.component_by_name.get(fname) {
                    let (comp_tier, comp_target) = (
                        self.tir.components[c_idx].tier,
                        self.tir.components[c_idx].target,
                    );
                    if comp_tier == ast::StorageTier::Server && !self.kind.allows_server_reads() {
                        self.error(
                            format!(
                                "cannot filter by `server component {fname}` in a client-visible derive"
                            ),
                            fspan,
                            None,
                        );
                    }
                    if comp_target != target_ref {
                        let msg = format!(
                            "component `{fname}` targets `{}`, not `{}`",
                            self.tir.table_name(comp_target),
                            self.tir.table_name(target_ref)
                        );
                        self.error(msg, fspan, None);
                    }
                    self.record_direct_table_read(TableRef::Component(c_idx));
                    Some(TableRef::Component(c_idx))
                } else if let Some(&t_idx) = self.tir.tag_by_name.get(fname) {
                    let (tag_tier, tag_target) =
                        (self.tir.tags[t_idx].tier, self.tir.tags[t_idx].target);
                    if tag_tier == ast::TagTier::Client {
                        self.uses_client = true;
                        if !self.kind.allows_local_reads() {
                            let hint = if self.kind == ContextKind::Query {
                                Some(
                                    "filter by `client tag` in a `derive` using `.filter { x => x.has?(Tag) }`",
                                )
                            } else {
                                None
                            };
                            self.error(
                                format!("cannot filter by `client tag {fname}` in this context"),
                                fspan,
                                hint,
                            );
                        }
                    }
                    if tag_target != target_ref {
                        let msg = format!(
                            "tag `{fname}` targets `{}`, not `{}`",
                            self.tir.table_name(tag_target),
                            self.tir.table_name(target_ref)
                        );
                        self.error(msg, fspan, None);
                    }
                    self.record_direct_table_read(TableRef::Tag(t_idx));
                    Some(TableRef::Tag(t_idx))
                } else {
                    self.error(
                        format!("unknown tag or component `{fname}` in `{clause}:`"),
                        fspan,
                        None,
                    );
                    None
                };

                if let Some(r) = fref {
                    let (set, other, vec) = if is_with {
                        (&mut with_set, &without_set, &mut *with_out)
                    } else {
                        (&mut without_set, &with_set, &mut *without_out)
                    };
                    if !set.insert(r) {
                        self.error(format!("duplicate `{fname}` in `{clause}:`"), fspan, None);
                    } else {
                        vec.push(r);
                    }
                    if other.contains(&r) {
                        self.error(
                            format!("contradictory `with:` and `without:` filter on `{fname}`"),
                            fspan,
                            None,
                        );
                    }
                }
            }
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
                expected.or(if t_ty.is_error() || t_ty == Ty::Never {
                    None
                } else {
                    Some(&t_ty)
                }),
            );
            self.pop_scope();
            if t_ty.is_error() || t_ty == Ty::Never {
                e_ty
            } else if e_ty == Ty::Never || e_ty.is_error() || t_ty == e_ty {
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
                        "`if` yielding `{}` requires an `else` branch",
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

    fn check_if_let(&mut self, pattern: &Pattern, value: &Expr, body: &ast::Block, _span: Span) {
        let val_ty = self.check_expr(value, None);
        let mut tracker = Exhaustiveness::new(&val_ty, self.tir);
        if matches!(pattern.kind, PatternKind::Wildcard) {
            self.error(
                "irrefutable `_` pattern in `if ... =`",
                pattern.span,
                Some("`_` always matches; omit `if _ =`"),
            );
        }
        let bindings = self.check_pattern(pattern, &val_ty, &mut tracker);
        if !matches!(pattern.kind, PatternKind::Wildcard) && tracker.is_exhaustive() {
            self.error(
                "irrefutable pattern in `if ... =`",
                pattern.span,
                Some("this pattern always matches; bind it directly or use `match`"),
            );
        }
        self.push_scope();
        for (bname, bty, bspan) in bindings {
            self.bind_pattern_var(bname, bty, bspan);
        }
        let _ = self.check_block(body, None);
        self.pop_scope();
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
        let mut all_never = !arms.is_empty();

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
                        "multi-pattern `match` arm cannot bind payload variables",
                        pat.span,
                        None,
                    );
                }
            }
            let ty = self.check_block(&arm.body, arm_ty.as_ref());
            self.pop_scope();
            if ty != Ty::Never {
                all_never = false;
            }
            if ty == Ty::Never {
                continue;
            }
            if let Some(prev) = &arm_ty {
                if !prev.is_error() && !ty.is_error() && prev != &ty {
                    self.error(
                        format!(
                            "`match` arm has type `{}`, expected `{}`",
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

        let is_exhaustive = if let Some(eb) = else_block {
            if tracker.is_exhaustive() {
                self.error("unreachable fallback arm in `match`", eb.span, None);
            }
            self.push_scope();
            let ty = self.check_block(eb, arm_ty.as_ref());
            self.pop_scope();
            if ty != Ty::Never {
                all_never = false;
            }
            if ty != Ty::Never {
                if let Some(prev) = &arm_ty {
                    if !prev.is_error() && !ty.is_error() && prev != &ty {
                        self.error(
                            format!(
                                "`match` fallback arm has type `{}`, expected `{}`",
                                ty.display(self.tir),
                                prev.display(self.tir)
                            ),
                            eb.span,
                            None,
                        );
                    }
                } else if !ty.is_error() {
                    arm_ty = Some(ty);
                }
            }
            true
        } else {
            let ex = tracker.is_exhaustive();
            tracker.report_missing(&subj_ty, self.tir, span, self.errors);
            ex
        };

        if all_never && is_exhaustive {
            Ty::Never
        } else {
            arm_ty.unwrap_or(Ty::Unit)
        }
    }

    fn check_viewer_current(&mut self, span: Span) -> Ty {
        let Some(u_idx) = self.tir.auth_user else {
            self.error(
                "`Viewer.current()` requires an `auth <UserEntity>` declaration",
                span,
                Some("declare `auth <UserEntity>` at top level"),
            );
            return Ty::Error;
        };
        match self.kind {
            ContextKind::View
            | ContextKind::DeriveCompute
            | ContextKind::Query
            | ContextKind::LocalDef
            | ContextKind::Handler => {
                self.uses_viewer = true;
                if self.tir.uses_client_viewer.is_none() {
                    self.tir.uses_client_viewer = Some(span);
                }
                Ty::Option(Box::new(Ty::Entity(u_idx)))
            }
            ContextKind::ServerAction | ContextKind::ServerDef => {
                self.uses_viewer = true;
                Ty::Option(Box::new(Ty::Entity(u_idx)))
            }
            ContextKind::Mutation => {
                self.error(
                    "`Viewer.current()` is not allowed in `mutation`",
                    span,
                    Some(
                        "synced mutations must be pure functions of their arguments; pass the user explicitly or use a `server action`",
                    ),
                );
                Ty::Error
            }
            ContextKind::Def => {
                self.error(
                    "`Viewer.current()` is not allowed in `function`",
                    span,
                    Some("pass `user: User` or `viewer: Option<User>` as a parameter instead"),
                );
                Ty::Error
            }
            ContextKind::Policy | ContextKind::Predicate => {
                self.error(
                    "`Viewer.current()` is not allowed in `policy` or `predicate`",
                    span,
                    Some("use the `for Viewer` binding parameter instead"),
                );
                Ty::Error
            }
            ContextKind::StaticRouteView => {
                self.error(
                    "`Viewer.current()` is not allowed in static route views",
                    span,
                    Some("read `Viewer.current()` inside the route's `view` instead"),
                );
                Ty::Error
            }
            ContextKind::Const => {
                self.error(
                    "`Viewer.current()` is not allowed in compile-time constants",
                    span,
                    None,
                );
                Ty::Error
            }
            ContextKind::Seed { .. } => {
                self.error(
                    "`Viewer.current()` is not allowed in `seed`",
                    span,
                    Some("seeds run outside an authenticated HTTP session"),
                );
                Ty::Error
            }
            ContextKind::MigrationBackfill => {
                self.error(
                    "`Viewer.current()` is not allowed in migration `backfill`",
                    span,
                    Some("migrations run outside an authenticated HTTP session"),
                );
                Ty::Error
            }
        }
    }

    fn check_viewer_required(&mut self, span: Span) -> Ty {
        let Some(u_idx) = self.tir.auth_user else {
            self.error(
                "`Viewer.required()` requires an `auth <UserEntity>` declaration",
                span,
                Some("declare `auth <UserEntity>` at top level"),
            );
            return Ty::Error;
        };
        if self.kind != ContextKind::ServerAction {
            self.error(
                "`Viewer.required()` is only allowed directly inside a `server action` with a `for Viewer` policy",
                span,
                Some("use `Viewer.current()` or pass the user as a parameter"),
            );
            return Ty::Error;
        }
        let allowed = self
            .current_server_action
            .map(|i| self.tir.server_actions[i].allows_viewer_required)
            .unwrap_or(false);
        if !allowed {
            let action_name = self
                .current_server_action
                .map(|i| self.tir.server_actions[i].name.as_str())
                .unwrap_or("action");
            self.error(
                format!(
                    "`Viewer.required()` is not allowed in `server action {action_name}` because its policy allows unauthenticated callers"
                ),
                span,
                Some("narrow `policy ServerAction` to `for Viewer` or use `Viewer.current()`"),
            );
            return Ty::Error;
        }
        self.uses_viewer = true;
        Ty::Entity(u_idx)
    }

    fn check_session_revoke(&mut self, span: Span) -> Ty {
        if !matches!(
            self.kind,
            ContextKind::ServerAction | ContextKind::ServerDef
        ) {
            self.error(
                "`Session.revoke!()` is only allowed inside `server action` or `server function`",
                span,
                Some("move password and session operations into a `server action` or `server function`"),
            );
        }
        self.uses_session = true;
        self.mutates_non_local = true;
        if self.tir.auth_user.is_none() {
            self.error(
                "`Session.revoke!()` requires an `auth <UserEntity>` declaration",
                span,
                Some("declare `auth <UserEntity>` at top level"),
            );
        }
        Ty::Unit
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
                } else if !bindings.is_empty() {
                    self.error(
                        "multi-pattern `match` arm cannot bind payload variables",
                        pat.span,
                        None,
                    );
                }
            }
            check_view_block(self, &arm.body, ancestors);
            self.pop_scope();
        }

        if let Some(eb) = else_block {
            if tracker.is_exhaustive() {
                self.error("unreachable fallback arm in `match`", eb.span, None);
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
                    super::reject_effect_suffix(id, "pattern binding", self.errors);
                    bindings.push((id.name.clone(), Ty::Error, id.span));
                }
                PatternKind::EnumVariant {
                    fields, positional, ..
                } => {
                    for (_, bind) in fields {
                        if let PatternBinding::Ident(id) = bind {
                            super::reject_effect_suffix(id, "pattern binding", self.errors);
                            bindings.push((id.name.clone(), Ty::Error, id.span));
                        }
                    }
                    if let Some(PatternBinding::Ident(id)) = positional {
                        super::reject_effect_suffix(id, "pattern binding", self.errors);
                        bindings.push((id.name.clone(), Ty::Error, id.span));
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
            PatternKind::PreludeUnit { name, empty_parens } => match (name.as_str(), subj_ty) {
                ("None", Ty::Option(_)) => {
                    if let Some(ep) = empty_parens {
                        self.errors.push(empty_parens_variant_diag("None", *ep));
                    }
                    tracker.mark_key("None", pat.span, self.errors);
                }
                ("Some", Ty::Option(_)) | ("Ok" | "Error", Ty::Result(_, _)) => {
                    self.error(
                        format!("pattern `{name}` requires a payload binding"),
                        pat.span,
                        Some(&format!("write `{name}(value)` or `{name}(_)`")),
                    );
                    tracker.mark_key(name, pat.span, self.errors);
                }
                ("Err", Ty::Result(_, _)) => {
                    self.error(
                        "`Err` was renamed to `Error`",
                        pat.span,
                        Some("write `Error(value)` or `Error(_)` instead"),
                    );
                    tracker.mark_key("Error", pat.span, self.errors);
                }
                ("Pending", Ty::Stamped(_)) => {
                    self.error(
                        "bare `Pending` pattern is not supported",
                        pat.span,
                        Some("use `Stamped::Pending` instead"),
                    );
                    tracker.mark_key("Stamped::Pending", pat.span, self.errors);
                }
                ("Confirmed", Ty::Stamped(_)) => {
                    self.error(
                        "bare `Confirmed` pattern is not supported",
                        pat.span,
                        Some("use `Stamped::Confirmed(...)` instead"),
                    );
                    tracker.mark_key("Stamped::Confirmed", pat.span, self.errors);
                }
                _ => {
                    self.error(
                        format!(
                            "pattern `{name}` does not match `{}`",
                            subj_ty.display(self.tir)
                        ),
                        pat.span,
                        Some("qualify user enum variants as `EnumName::Variant`"),
                    );
                }
            },
            PatternKind::PreludePayload { variant, binding } => match (variant.as_str(), subj_ty) {
                ("Some", Ty::Option(inner)) => {
                    tracker.mark_key("Some", pat.span, self.errors);
                    if let PatternBinding::Ident(id) = binding {
                        super::reject_effect_suffix(id, "pattern binding", self.errors);
                        bindings.push((id.name.clone(), (**inner).clone(), id.span));
                    }
                }
                ("Ok", Ty::Result(ok, _)) => {
                    tracker.mark_key("Ok", pat.span, self.errors);
                    if let PatternBinding::Ident(id) = binding {
                        super::reject_effect_suffix(id, "pattern binding", self.errors);
                        bindings.push((id.name.clone(), (**ok).clone(), id.span));
                    }
                }
                ("Error", Ty::Result(_, err)) => {
                    tracker.mark_key("Error", pat.span, self.errors);
                    if let PatternBinding::Ident(id) = binding {
                        super::reject_effect_suffix(id, "pattern binding", self.errors);
                        bindings.push((id.name.clone(), (**err).clone(), id.span));
                    }
                }
                ("Err", Ty::Result(_, err)) => {
                    self.error(
                        "`Err(...)` was renamed to `Error(...)`",
                        pat.span,
                        Some("write `Error(...)` instead"),
                    );
                    tracker.mark_key("Error", pat.span, self.errors);
                    if let PatternBinding::Ident(id) = binding {
                        super::reject_effect_suffix(id, "pattern binding", self.errors);
                        bindings.push((id.name.clone(), (**err).clone(), id.span));
                    }
                }
                ("Pending", Ty::Stamped(_)) => {
                    self.error(
                        "bare `Pending` pattern is not supported",
                        pat.span,
                        Some("use `Stamped::Pending` instead"),
                    );
                    tracker.mark_key("Stamped::Pending", pat.span, self.errors);
                }
                ("Confirmed", Ty::Stamped(inner)) => {
                    self.error(
                        "bare `Confirmed` pattern is not supported",
                        pat.span,
                        Some("use `Stamped::Confirmed(...)` instead"),
                    );
                    tracker.mark_key("Stamped::Confirmed", pat.span, self.errors);
                    if let PatternBinding::Ident(id) = binding {
                        super::reject_effect_suffix(id, "pattern binding", self.errors);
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
                positional,
                empty_parens,
            } => {
                if let Ty::Stamped(inner) = subj_ty {
                    if enum_name.name != "Stamped" {
                        self.error(
                            format!("pattern uses enum `{}`, expected `Stamped`", enum_name.name),
                            enum_name.span,
                            None,
                        );
                        return bindings;
                    }
                    match variant.name.as_str() {
                        "Pending" => {
                            if let Some(ep) = empty_parens {
                                self.errors
                                    .push(empty_parens_variant_diag("Stamped::Pending", *ep));
                            } else if !fields.is_empty() || positional.is_some() {
                                self.error(
                                    "unit variant `Stamped::Pending` does not take payload bindings",
                                    pat.span,
                                    Some("write `Stamped::Pending` without `(...)`"),
                                );
                            }
                            tracker.mark_key("Stamped::Pending", pat.span, self.errors);
                        }
                        "Confirmed" => {
                            tracker.mark_key("Stamped::Confirmed", pat.span, self.errors);
                            if !fields.is_empty() {
                                let hint_name = fields
                                    .first()
                                    .map(|(_, b)| match b {
                                        PatternBinding::Ident(id) => id.name.as_str(),
                                        PatternBinding::Wildcard(_) => "_",
                                    })
                                    .unwrap_or("x");
                                self.error(
                                    "`Stamped::Confirmed` takes a positional payload binding",
                                    pat.span,
                                    Some(&format!(
                                        "write `Stamped::Confirmed({hint_name})` instead"
                                    )),
                                );
                                if let Some((_, PatternBinding::Ident(id))) = fields.first() {
                                    super::reject_effect_suffix(id, "pattern binding", self.errors);
                                    bindings.push((id.name.clone(), (**inner).clone(), id.span));
                                }
                            } else if let Some(bind) = positional {
                                if let PatternBinding::Ident(id) = bind {
                                    super::reject_effect_suffix(id, "pattern binding", self.errors);
                                    bindings.push((id.name.clone(), (**inner).clone(), id.span));
                                }
                            } else {
                                self.error(
                                    "`Stamped::Confirmed` requires a payload binding",
                                    pat.span,
                                    Some("write `Stamped::Confirmed(value)` or `Stamped::Confirmed(_)`"),
                                );
                            }
                        }
                        other => {
                            self.error(
                                format!("unknown `Stamped` variant `Stamped::{other}`"),
                                variant.span,
                                Some("valid variants are `Stamped::Pending` and `Stamped::Confirmed(value)`"),
                            );
                        }
                    }
                    return bindings;
                }
                let Ty::Enum(e_idx) = subj_ty else {
                    self.error(
                        format!(
                            "enum pattern `{}::{}` does not match `{}`",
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
                        format!("unknown variant `{}::{}`", enum_info_name, variant.name),
                        variant.span,
                        None,
                    );
                    return bindings;
                };
                tracker.mark_key(&variant.name, pat.span, self.errors);
                if vinfo.fields.is_empty() {
                    if let Some(ep) = empty_parens {
                        self.errors.push(empty_parens_variant_diag(
                            &format!("{enum_info_name}::{}", variant.name),
                            *ep,
                        ));
                    } else if !fields.is_empty() || positional.is_some() {
                        self.error(
                            format!(
                                "unit variant `{enum_info_name}::{}` does not take payload fields",
                                variant.name
                            ),
                            pat.span,
                            None,
                        );
                    }
                    return bindings;
                }
                if let Some(ep) = empty_parens {
                    self.error(
                        format!(
                            "payload variant `{enum_info_name}::{}` requires named field bindings",
                            variant.name
                        ),
                        *ep,
                        Some("name each field such as `field: binding`, or omit `()`"),
                    );
                    return bindings;
                }
                if positional.is_some() {
                    self.error(
                        format!(
                            "payload variant `{enum_info_name}::{}` requires named field bindings",
                            variant.name
                        ),
                        pat.span,
                        Some("name each field such as `field: binding`"),
                    );
                    return bindings;
                }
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
                                "unknown field `{}` on `{}::{}`",
                                fname.name, enum_info_name, variant.name
                            ),
                            fname.span,
                            None,
                        );
                        continue;
                    };
                    if let PatternBinding::Ident(id) = bind {
                        super::reject_effect_suffix(id, "pattern binding", self.errors);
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
                if matches!(event_name, "on_input" | "on_change") && param.is_none() {
                    self.error(
                        format!("`{event_name}` requires a value parameter"),
                        expr.span,
                        Some(&format!("write `{event_name}: {{ val => ... }}`")),
                    );
                } else if !matches!(event_name, "on_input" | "on_change") && param.is_some() {
                    self.error(
                        format!("`{event_name}` does not take a block parameter"),
                        expr.span,
                        None,
                    );
                }
                self.push_scope();
                if let Some(p) = param {
                    super::reject_effect_suffix(p, "handler parameter", self.errors);
                    self.bind_loop_var(p.name.clone(), Ty::String, p.span);
                }
                self.check_block(body, None);
                self.pop_scope();
            }
            _ => {
                if matches!(event_name, "on_input" | "on_change") {
                    self.error(
                        format!("`{event_name}` requires `{{ val => ... }}`"),
                        expr.span,
                        None,
                    );
                }
                if !self.try_check_entity_op_stmt(expr) {
                    let _ = self.check_expr(expr, None);
                }
            }
        }

        self.kind = prev_kind;
    }
}

fn is_relational_method_name(name: &str) -> bool {
    matches!(
        name,
        "in" | "all"
            | "where"
            | "join"
            | "order"
            | "then_order"
            | "offset"
            | "limit"
            | "select"
            | "first"
            | "any?"
            | "count"
            | "distinct"
    )
}

/// Classifies a `derive` body expression as `DeriveKind::Relational` (excluding `.any?` and `.length`).
pub(crate) fn is_relational_derive_expr(expr: &Expr, tir: &TirProgram) -> bool {
    let mut cur = expr;
    let mut steps: Vec<&str> = Vec::new();
    loop {
        match &cur.kind {
            ExprKind::MethodBlock { target, method, .. }
                if matches!(
                    method.name.as_str(),
                    "where" | "join" | "order" | "then_order" | "select"
                ) =>
            {
                steps.push(method.name.as_str());
                cur = target;
            }
            ExprKind::MethodCall { target, method, .. }
                if matches!(
                    method.name.as_str(),
                    "in" | "all" | "offset" | "limit" | "first" | "count" | "distinct"
                ) =>
            {
                steps.push(method.name.as_str());
                cur = target;
            }
            ExprKind::Field { target, field }
                if matches!(field.name.as_str(), "all" | "first" | "count" | "distinct") =>
            {
                steps.push(field.name.as_str());
                cur = target;
            }
            _ => break,
        }
    }
    if steps.is_empty() {
        return false;
    }
    let first_step = *steps.last().unwrap();
    match &cur.kind {
        ExprKind::TypeRef(name)
            if tir.scope_by_name.contains_key(name) || tir.entity_by_name.contains_key(name) =>
        {
            matches!(first_step, "in" | "all" | "where" | "count")
        }
        ExprKind::TypeRef(name) => {
            if let Some(&d_idx) = tir.derive_by_name.get(name)
                && tir.derives[d_idx].kind == DeriveKind::Relational
            {
                matches!(
                    first_step,
                    "where"
                        | "join"
                        | "order"
                        | "then_order"
                        | "offset"
                        | "limit"
                        | "select"
                        | "first"
                        | "count"
                )
            } else {
                false
            }
        }
        ExprKind::Call { callee, .. } => {
            if let ExprKind::TypeRef(name) = &callee.kind
                && let Some(&d_idx) = tir.derive_by_name.get(name)
                && tir.derives[d_idx].kind == DeriveKind::Relational
            {
                matches!(
                    first_step,
                    "where"
                        | "join"
                        | "order"
                        | "then_order"
                        | "offset"
                        | "limit"
                        | "select"
                        | "first"
                        | "count"
                )
            } else {
                false
            }
        }
        _ => false,
    }
}

pub(crate) fn is_entity_mutation_expr(expr: &Expr, tir: &TirProgram) -> bool {
    match &expr.kind {
        ExprKind::Spawn { .. } | ExprKind::Run { .. } => true,
        ExprKind::MethodCall { target, method, .. } => match method.name.as_str() {
            "update!" | "add!" | "remove!" | "despawn!" | "push!" | "set!" => true,
            "clear!" => matches!(
                &target.kind,
                ExprKind::TypeRef(t) if tir.tag_by_name.contains_key(t)
            ),
            _ => false,
        },
        ExprKind::Field { target, field } => match field.name.as_str() {
            "despawn!" => true,
            "clear!" => matches!(
                &target.kind,
                ExprKind::TypeRef(t) if tir.tag_by_name.contains_key(t)
            ),
            _ => false,
        },
        _ => false,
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
            Ty::Result(_, _) => Some(vec!["Ok".into(), "Error".into()]),
            Ty::Stamped(_) => Some(vec!["Stamped::Pending".into(), "Stamped::Confirmed".into()]),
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
            errors.push(Diagnostic::new("unreachable `_` pattern in `match`", span));
        }
        self.has_wildcard = true;
    }

    fn mark_key(&mut self, key: &str, span: Span, errors: &mut Vec<Diagnostic>) {
        if self.has_wildcard || !self.covered.insert(key.to_string()) {
            errors.push(Diagnostic::new(
                format!("duplicate or unreachable `match` pattern `{key}`"),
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
                        "non-exhaustive `match` on `{}`: missing {}",
                        ty.display(tir),
                        missing
                            .iter()
                            .map(|m| format!("`{m}`"))
                            .collect::<Vec<_>>()
                            .join(", ")
                    ),
                    span,
                )
                .label("cover all variants or add a `_ => ...` arm"),
            );
        } else {
            errors.push(
                Diagnostic::new(
                    format!(
                        "`match` on `{}` requires a `_` fallback arm",
                        ty.display(tir)
                    ),
                    span,
                )
                .label("add `_ => ...` to handle remaining values"),
            );
        }
    }
}
