//! Expression, statement, query, and pattern checker with visibility and purity enforcement.

use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet};

use crate::ast::{
    self, AssignOp, AssignTarget, BinaryOp, CallArg, Expr, ExprKind, Pattern, PatternBinding,
    PatternKind, QueryExpr, Stmt, StmtKind, UnaryOp,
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
    DeriveRelational,
    DeriveCompute,
    Query,
    Def,
    LocalDef,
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
                | ContextKind::Seed { .. }
                | ContextKind::MigrationBackfill
        )
    }

    fn allows_server_writes(self) -> bool {
        matches!(
            self,
            ContextKind::ServerAction | ContextKind::Seed { .. } | ContextKind::MigrationBackfill
        )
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
                | ContextKind::ServerAction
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
                | ContextKind::Seed { .. }
                | ContextKind::MigrationBackfill
        )
    }

    fn allows_boundary_constructors(self) -> bool {
        matches!(
            self,
            ContextKind::Handler
                | ContextKind::ServerAction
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

    fn allows_relational_chains(self) -> bool {
        matches!(
            self,
            ContextKind::Policy
                | ContextKind::Predicate
                | ContextKind::DeriveRelational
                | ContextKind::DeriveCompute
                | ContextKind::Query
                | ContextKind::ServerAction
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
    kind: BindingKind,
    check_unused: bool,
    used: bool,
    mutated: bool,
    /// Holds a reference column value: a row handle with only its `id`.
    handle: bool,
}

pub(crate) struct ExprChecker<'a, 'e> {
    pub tir: &'a mut TirProgram,
    pub kind: ContextKind,
    pub errors: &'e mut Vec<Diagnostic>,
    scopes: Vec<HashMap<String, LocalBinding>>,
    pub expected_return: Option<Ty>,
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
    pub uses_session: bool,
    pub uses_despawn: bool,
    pub forbidden_schema_deps: HashSet<String>,
    /// Spans of expressions that read a reference column: row handles with
    /// only their `id`.
    handle_spans: HashSet<Span>,
    /// The table name each handle expression refers to.
    handle_types: HashMap<Span, String>,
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
            uses_session: false,
            uses_despawn: false,
            forbidden_schema_deps: HashSet::new(),
            handle_spans: HashSet::new(),
            handle_types: HashMap::new(),
        }
    }

    /// Whether an already checked expression is a reference column value (or
    /// container/branch carrying one): a row handle whose only readable member
    /// is `id`.
    fn is_handle(&self, e: &Expr) -> bool {
        if self.handle_spans.contains(&e.span) {
            return true;
        }
        match &e.kind {
            ExprKind::Var(name) => self.lookup_any(name).is_some_and(|(_, b)| b.handle),
            ExprKind::Call { callee, args, .. } => {
                matches!(&callee.kind, ExprKind::TypeRef(n) if n == "Some" || n == "Ok" || n == "Err" || self.tir.struct_by_name.contains_key(n))
                    && args.iter().any(|a| self.is_handle(&a.value))
            }
            ExprKind::Ternary {
                then_expr,
                else_expr,
                ..
            } => self.is_handle(then_expr) || self.is_handle(else_expr),
            _ => false,
        }
    }

    /// Whether a checked block yields a handle (must be called before popping
    /// the block's scope).
    fn block_is_handle(&self, b: &ast::Block) -> bool {
        matches!(
            b.stmts.last().map(|s| &s.kind),
            Some(ast::StmtKind::Expr(e)) if self.is_handle(e)
        )
    }

    /// Rejects passing a row handle to a callable that expects a full row
    /// (`def`, `client def`, `view`, `derive`, `query`).
    pub(super) fn check_no_handle_args(&mut self, callee_name: &str, args: &[CallArg]) {
        for arg in args {
            if self.is_handle(&arg.value) {
                let path = expr_path(&arg.value).unwrap_or_else(|| "the reference".to_string());
                let table = self
                    .handle_table(&arg.value)
                    .unwrap_or_else(|| "Table".to_string());
                let hint = if self.kind.allows_relational_chains() {
                    format!(
                        "fetch the row first with `{table}.get!({path}.id)` or pass `{path}.id`"
                    )
                } else {
                    format!(
                        "pass `{path}.id` or fetch the row in a `derive` with `{table}.get!({path}.id)`"
                    )
                };
                self.error(
                    format!(
                        "cannot pass row reference `{path}` to `{callee_name}`: only its `id` can be read"
                    ),
                    arg.value.span,
                    Some(&hint),
                );
            }
        }
    }

    /// Rejects reading a member other than `id` of a row handle `target`.
    fn check_handle_member(&mut self, target: &Expr, member: &str, span: Span) {
        if member == "id" || !self.is_handle(target) {
            return;
        }
        let path = expr_path(target).unwrap_or_else(|| "the reference".to_string());
        let table = match self.handle_table(target) {
            Some(t) => t,
            None => "Table".to_string(),
        };
        let hint = if self.kind.allows_relational_chains() {
            format!("fetch the row first with `{table}.get!({path}.id)`")
        } else {
            format!("fetch the row in a `derive` with `{table}.get!({path}.id)`")
        };
        self.error(
            format!("`{path}` is a reference to a `{table}` row: only its `id` can be read"),
            span,
            Some(&hint),
        );
    }

    /// Records `target.field` as a row handle when it reads a reference column
    /// (or `scope`) of a row.
    fn record_handle(&mut self, target: &Expr, field: &ast::Ident, span: Span, ty: &Ty) {
        if field.name == "id" {
            return;
        }
        let base = match ty {
            Ty::Option(inner) => inner.as_ref(),
            t => t,
        };
        let table = match base {
            Ty::Entity(i) => self.tir.entities[*i].name.clone(),
            Ty::Scope(i) => self.tir.scopes[*i].name.clone(),
            _ => return,
        };
        let row_target = match &target.kind {
            ExprKind::TypeRef(_) => false,
            ExprKind::Var(name) => self.lookup_any(name).is_some_and(|(_, b)| {
                matches!(b.ty, Ty::Entity(_) | Ty::Scope(_) | Ty::Component(_))
            }),
            _ => true,
        };
        if row_target {
            self.handle_spans.insert(span);
            self.handle_types.insert(span, table);
        }
    }

    /// The table name a row handle refers to, from the recorded type of its
    /// expression.
    fn handle_table(&self, e: &Expr) -> Option<String> {
        match &e.kind {
            ExprKind::Var(name) => match &self.lookup_any(name)?.1.ty {
                Ty::Entity(i) => Some(self.tir.entities[*i].name.clone()),
                Ty::Scope(i) => Some(self.tir.scopes[*i].name.clone()),
                Ty::Option(inner) | Ty::List(inner) => match inner.as_ref() {
                    Ty::Entity(i) => Some(self.tir.entities[*i].name.clone()),
                    Ty::Scope(i) => Some(self.tir.scopes[*i].name.clone()),
                    _ => None,
                },
                _ => None,
            },
            _ => {
                if let Some(t) = self.handle_types.get(&e.span) {
                    return Some(t.clone());
                }
                let ty = self.tir.expr_types.get(&e.span)?;
                let base = match ty {
                    Ty::Option(inner) | Ty::List(inner) => inner.as_ref(),
                    other => other,
                };
                match base {
                    Ty::Entity(i) => Some(self.tir.entities[*i].name.clone()),
                    Ty::Scope(i) => Some(self.tir.scopes[*i].name.clone()),
                    _ => None,
                }
            }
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
            for (name, binding) in &scope {
                if binding.check_unused {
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
                kind: BindingKind::Param,
                check_unused: false,
                used: true,
                mutated: false,
                handle: false,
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
                kind: BindingKind::Param,
                check_unused: true,
                used: false,
                mutated: false,
                handle: false,
            },
        );
    }

    pub fn has_local(&self, name: &str) -> bool {
        self.lookup_any(name).is_some()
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
                kind: BindingKind::LoopVar,
                check_unused: false,
                used: true,
                mutated: false,
                handle: false,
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
                kind: BindingKind::Local,
                check_unused: true,
                used: false,
                mutated: false,
                handle: false,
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
            StmtKind::Break | StmtKind::Continue | StmtKind::Next => {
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
                empty_parens,
                binding,
                body,
            } => {
                if let Some(ep) = empty_parens {
                    self.errors.push(empty_parens_call_diag(".each", *ep));
                }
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
            StmtKind::RunMutation {
                name,
                args,
                empty_parens,
            } => {
                self.check_run_mutation(name, args, *empty_parens, stmt.span);
                Ty::Unit
            }
            StmtKind::Navigate { target } => {
                if !self.kind.allows_local_writes() {
                    self.error(
                        "`navigate` is only allowed in event handlers and `client def`",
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
            StmtKind::Every { .. } => {
                self.error(
                    "`every` is only valid inside a `view`",
                    stmt.span,
                    Some("use `.each` over a list or `derive` outside views"),
                );
                Ty::Unit
            }
            StmtKind::PostfixIf {
                stmt: inner, cond, ..
            } => {
                let cty = self.check_expr(cond, Some(&Ty::Bool));
                if !cty.is_error() && cty != Ty::Bool {
                    self.error(
                        format!(
                            "postfix condition has type `{}`, expected `Bool`",
                            cty.display(self.tir)
                        ),
                        cond.span,
                        None,
                    );
                }
                if let Some(exp) = expected
                    && *exp != Ty::Unit
                    && !exp.is_error()
                {
                    self.error(
                        "postfix `if`/`unless` statement always has type `Unit`",
                        stmt.span,
                        Some(
                            "use `cond ? a : b` or `if cond then a else b end` to produce a value",
                        ),
                    );
                }
                if let StmtKind::Assign {
                    target: AssignTarget::Local(ident),
                    ty,
                    value,
                    ..
                } = &inner.kind
                    && (ty.is_some() || self.lookup_any(&ident.name).is_none())
                {
                    self.error(
                        format!(
                            "cannot declare new local variable `{}` with postfix `if`/`unless`",
                            ident.name
                        ),
                        ident.span,
                        Some("initialize the variable before conditionally reassigning it"),
                    );
                    let _ = self.check_expr(value, None);
                    return Ty::Unit;
                }
                self.check_stmt(inner);
                Ty::Unit
            }
            StmtKind::Expr(e) => {
                if self.try_check_entity_op_stmt(e) {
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
                            Some("bind the `Result` or match it with `case`"),
                        );
                    }
                    ty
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
                if op != AssignOp::Assign {
                    self.error(
                        "cannot use compound assignment on discard `_`",
                        ident.span,
                        Some("use `_ = <expr>` to discard a value"),
                    );
                    let _ = self.check_expr(value, None);
                    return;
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
                    let value_handle = self.is_handle(value);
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
                        b.handle |= value_handle;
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
                    let value_handle = self.is_handle(value);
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
                            kind: BindingKind::Local,
                            check_unused: true,
                            used: false,
                            mutated: false,
                            handle: value_handle,
                        },
                    );
                }
            }
            AssignTarget::ResourceField { resource, field } => {
                if !self.kind.allows_local_writes() {
                    self.error(
                        format!(
                            "cannot mutate `client resource {}` outside an event handler or `client def`",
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
                if ent.tier == ast::StorageTier::Server && !self.kind.allows_server_writes() {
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
            && scope_expr.is_none()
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
                format!("`spawn {}` requires an explicit `id:` argument", target.name),
                span,
                Some("pass an explicit `Id<T>` argument generated in the event handler via `Id.new()`"),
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
    }

    fn try_check_entity_op_stmt(&mut self, expr: &Expr) -> bool {
        match &expr.kind {
            ExprKind::MethodCall {
                target,
                method,
                args,
                empty_parens,
            } => match method.name.as_str() {
                "update" => {
                    if let Some(tref) = self.check_update_ret(target, args, expr.span) {
                        self.tir
                            .entity_ops
                            .insert(expr.span, EntityOp::Update { target_table: tref });
                    }
                    true
                }
                "add" => {
                    if args.len() != 1 || args[0].name.is_some() {
                        self.error(
                            "`.add(...)` expects 1 positional `Tag` or `Component(...)` argument",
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
                                    format!("`entity.add({name})` requires `(...)` for components"),
                                    args[0].value.span,
                                    Some(&format!("write `entity.add({name}(...))`")),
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
                                    "`.add(...)` expects a `Tag` or `Component(...)` argument",
                                    args[0].value.span,
                                    None,
                                );
                            }
                        }
                        _ => {
                            self.error(
                                "`.add(...)` expects a `Tag` or `Component(...)` argument",
                                args[0].value.span,
                                None,
                            );
                        }
                    }
                    true
                }
                "set" => {
                    self.check_map_mut_op(MapMutOp::Set, target, args, expr.span);
                    true
                }
                "remove" => {
                    // Distinguish `map.remove(k)` from `entity.remove(Tag|Component)`.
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
                            "`.remove(...)` expects 1 positional `Component` or `Tag` argument",
                            expr.span,
                            None,
                        );
                        return true;
                    }
                    let ExprKind::TypeRef(name) = &args[0].value.kind else {
                        self.error(
                            "`.remove(...)` expects a `PascalCase` component or tag name",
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
                    if let Some(ep) = empty_parens {
                        self.errors.push(empty_parens_call_diag(".despawn", *ep));
                    } else if !args.is_empty() {
                        self.error("`.despawn` takes no arguments", expr.span, None);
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
                        && let Some(&t_idx) = self.tir.tag_by_name.get(tag_name)
                    {
                        if let Some(ep) = empty_parens {
                            self.errors
                                .push(empty_parens_call_diag(&format!("{tag_name}.clear"), *ep));
                        } else if !args.is_empty() {
                            self.error("`.clear` takes no arguments", expr.span, None);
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
                "despawn" => {
                    if let Some(tref) = self.check_despawn_ret(target, expr.span) {
                        self.tir
                            .entity_ops
                            .insert(expr.span, EntityOp::Despawn { target_table: tref });
                    }
                    true
                }
                "clear" => {
                    if let ExprKind::TypeRef(tag_name) = &target.kind
                        && let Some(&t_idx) = self.tir.tag_by_name.get(tag_name)
                    {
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
            _ => false,
        }
    }

    fn check_map_mut_op(&mut self, op: MapMutOp, target: &Expr, args: &[CallArg], span: Span) {
        let op_name = match op {
            MapMutOp::Set => ".set",
            MapMutOp::Remove => ".remove",
        };
        if matches!(
            self.kind,
            ContextKind::View
                | ContextKind::StaticRouteView
                | ContextKind::Policy
                | ContextKind::Predicate
                | ContextKind::Const
        ) {
            self.error(
                format!("map mutation `{op_name}` is not allowed in this context"),
                span,
                Some("mutate local `Map` variables inside `def`, `client def`, `derive`, `query`, `mutation`, `server action`, `seed`, `backfill`, or event handlers"),
            );
            return;
        }
        let (k_ty, v_ty) = match &target.kind {
            ExprKind::Var(vname) => {
                if let Some(b) = self.lookup_mut(vname) {
                    b.used = true;
                    if b.read_only {
                        let kind_label = b.kind.label();
                        self.error(
                            format!("cannot call `{op_name}` on read-only {kind_label} `{vname}`"),
                            span,
                            Some("assign to a mutable local variable first, e.g. `next = param`"),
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
                    format!("`{op_name}` requires a mutable local `Map` variable"),
                    target.span,
                    Some("bind the map to a local variable first"),
                );
                return;
            }
        };

        match op {
            MapMutOp::Set => {
                let params = vec![("key".into(), k_ty), ("value".into(), v_ty)];
                self.check_call_args_against("Map.set", &params, args, span);
            }
            MapMutOp::Remove => {
                let params = vec![("key".into(), k_ty)];
                self.check_call_args_against("Map.remove", &params, args, span);
            }
        }
        self.tir.map_mut_ops.insert(span, op);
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
                let elem_ty = match t_ty {
                    Ty::List(inner) => *inner,
                    Ty::Error => Ty::Error,
                    other => {
                        self.error(
                            format!(
                                "`.{}` requires a list `[T]`, found `{}`",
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
                        "relational combinator `.{}` requires a table or `derive` source",
                        method.name
                    ),
                    span,
                    Some("start a query chain from `Table.in(scope)`, `Table.all`, or a relational `derive`"),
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
        if !self.kind.allows_db_writes() {
            self.error("`.update` is only allowed inside a `mutation`", span, None);
            return None;
        }
        let target_ty = self.check_expr(target, None);
        let tref = self.extract_synced_table_ref(&target_ty, target.span, "`.update`")?;
        self.written_tables.insert(tref);
        if args.is_empty() {
            self.error(
                "`.update` requires at least one field assignment",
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
                self.error("`.update` requires named field arguments", arg.span, None);
                continue;
            };
            if !seen.insert(key.name.clone()) {
                self.error(
                    format!("duplicate field `{}` in `.update`", key.name),
                    key.span,
                    None,
                );
                continue;
            }
            if matches!(key.name.as_str(), "id" | "scope") {
                self.error(
                    format!("cannot modify `{}` in `.update`", key.name),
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
        if matches!(self.kind, ContextKind::Seed { is_bootstrap: true }) {
            self.error(
                "cannot call `.despawn` inside `bootstrap seed`",
                span,
                Some("bootstrap seeds must be non-destructive"),
            );
            let _ = self.check_expr(target, None);
            return None;
        }
        if !self.kind.allows_db_writes() {
            self.error("`.despawn` is only allowed inside a `mutation`", span, None);
            return None;
        }
        let ty = self.check_expr(target, None);
        let tref = self.extract_synced_table_ref(&ty, target.span, "`.despawn`")?;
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
        if self.tir.components[c_idx].tier == ast::StorageTier::Server
            && !self.kind.allows_server_writes()
        {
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
        self.written_tables.insert(TableRef::Component(c_idx));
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
            match col.modifier {
                ast::ColumnModifier::Stamped => {
                    self.error(
                        format!("cannot set `stamped` column `{}` in `add`", col.name),
                        key.span,
                        Some("stamped columns are set automatically by the server"),
                    );
                    continue;
                }
                ast::ColumnModifier::Server if !self.kind.allows_server_writes() => {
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
                            "removing `synced tag {}` is only allowed in a `mutation`",
                            item.name
                        ),
                        span,
                        None,
                    );
                }
                ast::TagTier::Client if !self.kind.allows_local_writes() => {
                    self.error(
                        format!("removing `client tag {}` is only allowed in event handlers and `client def`", item.name),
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
            ast::TagTier::Client if !self.kind.allows_local_writes() => {
                self.error(
                    format!(
                        "adding `client tag {}` is only allowed in event handlers and `client def`",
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
        let Some(&t_idx) = self.tir.tag_by_name.get(&tag.name) else {
            self.error(format!("unknown tag `{}`", tag.name), tag.span, None);
            return;
        };
        if self.tir.tags[t_idx].tier != ast::TagTier::Client {
            self.error(
                format!(
                    "`.clear` is only valid on `client tag` (`{}` is synced)",
                    tag.name
                ),
                tag.span,
                Some("use `entity.remove(Tag)` in a `mutation` for synced tags"),
            );
            return;
        }
        if !self.kind.allows_local_writes() {
            self.error(
                format!(
                    "`{}.clear` is only allowed in event handlers and `client def`",
                    tag.name
                ),
                span,
                Some("client tags cannot be touched inside a synced `mutation`"),
            );
        }
    }

    fn check_run_mutation(
        &mut self,
        name: &ast::Ident,
        args: &[CallArg],
        empty_parens: Option<Span>,
        span: Span,
    ) {
        if self.tir.seed_by_name.contains_key(&name.name) {
            self.error(
                format!("`{}` is a `seed`, not a `mutation`", name.name),
                name.span,
                Some(&format!("use `apply {}` inside a `seed`", name.name)),
            );
            return;
        }
        if !self.kind.allows_local_writes() {
            self.error(
                "`run` is only allowed in event handlers and `client def`",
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
        if params.is_empty()
            && let Some(ep) = empty_parens
        {
            self.errors
                .push(empty_parens_call_diag(&format!("run {}", name.name), ep));
            return;
        }
        self.check_call_args_against(&name.name, &params, args, span);
    }

    fn check_call_action(
        &mut self,
        name: &ast::Ident,
        args: &[CallArg],
        empty_parens: Option<Span>,
        span: Span,
    ) -> Ty {
        if self.tir.seed_by_name.contains_key(&name.name) {
            self.error(
                format!("`{}` is a `seed`, not a `server action`", name.name),
                name.span,
                Some(&format!("use `apply {}` inside a `seed`", name.name)),
            );
            return Ty::Error;
        }
        if !self.kind.allows_local_writes() {
            self.error(
                "`call` is only allowed in event handlers and `client def`",
                span,
                Some("move `call` into an event handler or `client def`"),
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
        if params.is_empty()
            && let Some(ep) = empty_parens
        {
            self.errors
                .push(empty_parens_call_diag(&format!("call {}", name.name), ep));
            return ret;
        }
        self.check_call_args_against(&name.name, &params, args, span);
        ret
    }

    fn check_ensure(&mut self, target: &ast::Ident, args: &[CallArg], span: Span) -> Ty {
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
                Some(&format!("use `entity.add({}(...))` instead", target.name)),
            );
            return Ty::Error;
        }
        if self.tir.tag_by_name.contains_key(&target.name) {
            self.error(
                format!("cannot use `ensure` on `tag {}`", target.name),
                target.span,
                Some(&format!("use `entity.add({})` instead", target.name)),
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

        // First named argument MUST be `by: id` or `by: <unique_index>` (consumed before column checks).
        let Some(first_arg) = args.first() else {
            self.error(
                format!(
                    "`ensure {}` requires `by: id` or `by: <unique_index>` as its first argument",
                    target.name
                ),
                span,
                None,
            );
            return self.tir.table_ty(table_ref);
        };
        let by_ident = match (&first_arg.name, &first_arg.value.kind) {
            (Some(k), ExprKind::Var(v)) if k.name == "by" => {
                Some((v.as_str(), first_arg.value.span))
            }
            _ => None,
        };
        let Some((by_name, by_span)) = by_ident else {
            self.error(
                format!(
                    "`ensure {}` requires `by: id` or `by: <unique_index>` as its first argument",
                    target.name
                ),
                first_arg.span,
                Some("pass `by: id` or `by: <unique_index_name>` first"),
            );
            return self.tir.table_ty(table_ref);
        };

        let lookup = if by_name == "id" {
            Some(EnsureLookup::Id)
        } else {
            match indexes.iter().find(|idx| idx.name == by_name) {
                Some(idx) if idx.unique => {
                    let mut key_cols = Vec::new();
                    let mut has_scope = false;
                    if let Some(sc_idx) = expected_scope
                        && !idx.columns.iter().any(|c| c == "scope" || c == "_scope")
                    {
                        has_scope = true;
                        key_cols.push((
                            "scope".to_string(),
                            "_scope".to_string(),
                            Ty::Scope(sc_idx),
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
                                    Ty::Scope(sc_idx),
                                ));
                            }
                        } else if col_name == "id" {
                            key_cols.push(("id".to_string(), "id".to_string(), Ty::Id(table_ref)));
                        } else if let Some(col) = cols.iter().find(|c| &c.name == col_name) {
                            if matches!(col.ty, Ty::Option(_)) {
                                self.error(
                                    format!(
                                        "`ensure` index `{by_name}` contains nullable column `{}`",
                                        col.name
                                    ),
                                    by_span,
                                    Some(
                                        "use `by: id` with `Id.named(...)` or a `unique index` over non-`Option` columns",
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
                            "`ensure` requires `by: id` or a `unique index` on `{}`",
                            target.name
                        ),
                        by_span,
                        None,
                    );
                    None
                }
            }
        };

        let field_args = &args[1..];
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
                        "`ensure {}` with `by: id` requires an explicit `id:` argument",
                        target.name
                    ),
                    span,
                    Some("pass `id: Id.named(\"...\")` or `id: Id.new`"),
                );
            }
            Some(EnsureLookup::UniqueIndex { key_cols, .. }) => {
                for (arg_name, _, _) in key_cols {
                    if !provided.contains(arg_name) {
                        self.error(
                            format!(
                                "missing index key `{arg_name}` required by `by: {by_name}` in `ensure {}`",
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

    fn check_apply(
        &mut self,
        name: &ast::Ident,
        args: &[CallArg],
        empty_parens: Option<Span>,
        span: Span,
    ) -> Ty {
        if !self.kind.is_seed() {
            self.error(
                "`apply` is only allowed inside a `seed` or `bootstrap seed`",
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
                    "cannot apply dev/test seed `{}` from `bootstrap seed`",
                    name.name
                ),
                name.span,
                Some("bootstrap seeds may only apply other `bootstrap seed` declarations"),
            );
        }

        let params = self.tir.seeds[s_idx].params.clone();
        let ret = self.tir.seeds[s_idx].ret.clone();
        if let Some(ep) = empty_parens {
            self.errors
                .push(empty_parens_call_diag(&format!("apply {}", name.name), ep));
            return ret;
        }
        self.check_seed_call_args(&name.name, &params, args, span);
        self.applied_seeds.push((s_idx, span));
        ret
    }

    fn check_seed_call_args(
        &mut self,
        seed_name: &str,
        params: &[(String, Ty, bool)],
        args: &[CallArg],
        span: Span,
    ) {
        let mut provided: HashSet<String> = HashSet::new();
        let mut seen_named = false;
        for (i, arg) in args.iter().enumerate() {
            if let Some(k) = &arg.name {
                seen_named = true;
                let Some((_, pty, _)) = params.iter().find(|(n, _, _)| n == &k.name) else {
                    self.error(
                        format!("unknown argument `{}` for seed `{seed_name}`", k.name),
                        k.span,
                        None,
                    );
                    let _ = self.check_expr(&arg.value, None);
                    continue;
                };
                if !provided.insert(k.name.clone()) {
                    self.error(
                        format!("duplicate argument `{}` for seed `{seed_name}`", k.name),
                        k.span,
                        None,
                    );
                    let _ = self.check_expr(&arg.value, Some(pty));
                    continue;
                }
                let got = self.check_expr(&arg.value, Some(pty));
                self.check_fk_compatible(&got, pty, arg.value.span, &k.name);
            } else {
                if seen_named {
                    self.error(
                        "positional argument cannot follow named argument",
                        arg.span,
                        None,
                    );
                    let _ = self.check_expr(&arg.value, None);
                    continue;
                }
                if i >= params.len() {
                    self.error(
                        format!(
                            "`apply {seed_name}` expected at most {} argument(s), found {}",
                            params.len(),
                            args.len()
                        ),
                        arg.span,
                        None,
                    );
                    let _ = self.check_expr(&arg.value, None);
                    continue;
                }
                let (pname, pty, _) = &params[i];
                provided.insert(pname.clone());
                let got = self.check_expr(&arg.value, Some(pty));
                self.check_fk_compatible(&got, pty, arg.value.span, pname);
            }
        }
        for (pname, _, has_default) in params {
            if !has_default && !provided.contains(pname) {
                self.error(
                    format!("missing required argument `{pname}` for `apply {seed_name}`"),
                    span,
                    None,
                );
            }
        }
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

    /// Checks `expr` and records its type in `tir.expr_types`.
    pub fn check_expr(&mut self, expr: &Expr, expected: Option<&Ty>) -> Ty {
        let ty = self.check_expr_kind(expr, expected);
        self.tir.expr_types.insert(expr.span, ty.clone());
        let propagated_handle = match &expr.kind {
            ExprKind::List(xs) | ExprKind::Tuple(xs) => xs.iter().any(|x| self.is_handle(x)),
            ExprKind::NamedTuple(fs) => fs.iter().any(|(_, x)| self.is_handle(x)),
            ExprKind::EnumVariant { args, .. } => args.iter().any(|a| self.is_handle(&a.value)),
            ExprKind::Call { callee, args, .. } => {
                matches!(
                    &callee.kind,
                    ExprKind::TypeRef(n)
                        if n == "Some"
                            || n == "Ok"
                            || n == "Err"
                            || self.tir.struct_by_name.contains_key(n)
                ) && args.iter().any(|a| self.is_handle(&a.value))
            }
            ExprKind::Index { target, .. } => self.is_handle(target),
            ExprKind::Field { target, field } => field.name != "id" && self.is_handle(target),
            ExprKind::MethodCall { target, method, .. } => {
                matches!(method.name.as_str(), "first" | "last" | "get" | "values")
                    && self.is_handle(target)
            }
            ExprKind::Ternary {
                then_expr,
                else_expr,
                ..
            } => self.is_handle(then_expr) || self.is_handle(else_expr),
            _ => false,
        };
        if propagated_handle {
            self.handle_spans.insert(expr.span);
        }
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
                } else if let Some(&d_idx) = self.tir.def_by_name.get(name) {
                    let is_client = self.tir.defs[d_idx].client;
                    let params = self.tir.defs[d_idx].params.clone();
                    let ret = self.tir.defs[d_idx].ret.clone();
                    if !params.is_empty() {
                        self.error(
                            format!("function `{name}` requires {} argument(s)", params.len()),
                            expr.span,
                            Some(&format!("call `{name}(...)` with its arguments")),
                        );
                        return Ty::Error;
                    }
                    if is_client && !self.kind.allows_local_writes() {
                        self.error(
                            format!(
                                "`client def {name}` can only be called from event handlers or another `client def`"
                            ),
                            expr.span,
                            Some("views, derives, policies, and synced mutations cannot call `client def`"),
                        );
                    }
                    self.called_defs.insert(d_idx);
                    self.tir.zero_arg_def_calls.insert(expr.span, d_idx);
                    ret
                } else if let Some(&p_idx) = self.tir.predicate_by_name.get(name) {
                    let params = self.tir.predicates[p_idx].params.clone();
                    if !params.is_empty() {
                        self.error(
                            format!("predicate `{name}` requires {} argument(s)", params.len()),
                            expr.span,
                            Some(&format!("call `{name}(...)` with its arguments")),
                        );
                        return Ty::Error;
                    }
                    if !matches!(self.kind, ContextKind::Policy | ContextKind::Predicate) {
                        self.error(
                            format!(
                                "`predicate {name}` can only be called from `policy` or `predicate`"
                            ),
                            expr.span,
                            None,
                        );
                    }
                    self.called_predicates.push((p_idx, expr.span));
                    let reads = self.tir.predicates[p_idx].read_tables.clone();
                    self.read_tables.extend(reads);
                    self.tir.zero_arg_predicate_calls.insert(expr.span, p_idx);
                    Ty::Bool
                } else if self.forbidden_schema_deps.contains(name) {
                    self.error(
                        format!("cannot reference schema-dependent `def` `{name}` inside `backfill`"),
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
                        let allowed_in_server = (self.kind == ContextKind::ServerAction
                            || self.kind.is_seed())
                            && self.tir.derives[d_idx].kind == DeriveKind::Relational;
                        if !matches!(
                            self.kind,
                            ContextKind::View
                                | ContextKind::DeriveCompute
                                | ContextKind::DeriveRelational
                        ) && !allowed_in_server
                        {
                            self.error(
                                format!("cannot call `derive {name}` in this context"),
                                expr.span,
                                Some(
                                    "derives can be called from `view`, other `derive`s, or (for pure-synced relational derives) `server action`s and `seed`s",
                                ),
                            );
                        } else if allowed_in_server && self.tir.derives[d_idx].uses_client {
                            self.error(
                                format!(
                                    "cannot call `derive {name}` here because it reads client state"
                                ),
                                expr.span,
                                Some("remove `client tag` or `client resource` references from the derive"),
                            );
                        } else if self.kind.is_seed() && self.tir.derives[d_idx].uses_viewer {
                            self.error(
                                format!(
                                    "cannot call query/derive `{name}` in a seed because it reads `Viewer.current`"
                                ),
                                expr.span,
                                None,
                            );
                        }
                        if self.kind == ContextKind::View
                            && self.in_view_each_depth > 0
                            && self.tir.derives[d_idx].kind == DeriveKind::Relational
                        {
                            self.error(
                                format!(
                                    "relational `derive {name}` cannot be called inside `each` in a `view`"
                                ),
                                expr.span,
                                Some("hoist the derive outside `each` to prevent N+1 queries"),
                            );
                        }
                        let params = self.tir.derives[d_idx].params.clone();
                        let ret = self.tir.derives[d_idx].ret.clone();
                        if !params.is_empty() {
                            self.error(
                                format!("derive `{name}` requires {} argument(s)", params.len()),
                                expr.span,
                                Some(&format!("call `{name}(...)` with its arguments")),
                            );
                            return Ty::Error;
                        }
                        self.called_derives.insert(d_idx);
                        let tables = self.tir.derives[d_idx].reads_tables.clone();
                        self.read_tables.extend(tables);
                        self.tir.zero_arg_derive_calls.insert(expr.span, d_idx);
                        ret
                    } else if let Some(&q_idx) = self.tir.query_by_name.get(name) {
                        if !matches!(
                            self.kind,
                            ContextKind::View
                                | ContextKind::DeriveCompute
                                | ContextKind::DeriveRelational
                                | ContextKind::ServerAction
                                | ContextKind::Seed { .. }
                        ) {
                            self.error(
                                format!(
                                    "`query {name}` can only be called from `view`, `derive`, `server action`, or `seed`"
                                ),
                                expr.span,
                                Some("mutations use bounded PK reads (`Table.get`/`Table.get!`)"),
                            );
                        } else if self.kind.is_seed() && self.tir.queries[q_idx].uses_viewer {
                            self.error(
                                format!(
                                    "cannot call query/derive `{name}` in a seed because it reads `Viewer.current`"
                                ),
                                expr.span,
                                None,
                            );
                        }
                        if self.kind == ContextKind::View && self.in_view_each_depth > 0 {
                            self.error(
                                format!(
                                    "`query {name}` cannot be called inside `.each` or `every` in a `view`"
                                ),
                                expr.span,
                                Some("hoist the query outside the loop to prevent N+1 queries"),
                            );
                        }
                        let params = self.tir.queries[q_idx].params.clone();
                        let ret = self.tir.queries[q_idx].ret.clone();
                        if !params.is_empty() {
                            self.error(
                                format!("query `{name}` requires {} argument(s)", params.len()),
                                expr.span,
                                Some(&format!("call `{name}(...)` with its arguments")),
                            );
                            return Ty::Error;
                        }
                        self.called_queries.insert(q_idx);
                        let reads = self.tir.queries[q_idx].reads_tables.clone();
                        self.read_tables.extend(reads);
                        ret
                    } else if self.tir.mutation_by_name.contains_key(name) {
                        self.error(
                            format!("mutation `{name}` must be dispatched with `run`"),
                            expr.span,
                            Some(&format!("write `run {name}` inside an event handler")),
                        );
                        Ty::Error
                    } else if self.tir.seed_by_name.contains_key(name) {
                        self.error(
                            format!("seed `{name}` must be invoked with `apply`"),
                            expr.span,
                            Some(&format!("write `apply {name}` inside a `seed`")),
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
                let ty = self.check_field(target, field, expr.span, expected);
                self.record_handle(target, field, expr.span, &ty);
                ty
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
            ExprKind::CallAction {
                name,
                args,
                empty_parens,
            } => self.check_call_action(name, args, *empty_parens, expr.span),
            ExprKind::Ensure { target, args } => self.check_ensure(target, args, expr.span),
            ExprKind::Apply {
                name,
                args,
                empty_parens,
            } => self.check_apply(name, args, *empty_parens, expr.span),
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
                    Some("use `.each do |item| ... end` as a standalone statement"),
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
                "`Color` values are only valid in `theme`, `style`, and view color props",
                span,
                None,
            );
            return Ty::Error;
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
        expected: Option<&Ty>,
    ) -> Ty {
        if let ExprKind::TypeRef(type_name) = &target.kind {
            // Teaching hint for `0.1` `EnumName.Variant` dot syntax (and `Stamped.Pending`).
            if type_name == "Stamped"
                || self.tir.enum_by_name.contains_key(type_name)
                || (is_compile_time_builtin(type_name)
                    && type_name != "Color"
                    && type_name != "Public")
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
                ("Id", "new") => {
                    if !self.kind.allows_boundary_constructors() {
                        self.error(
                            "`Id.new` is only allowed inside client view event handlers",
                            span,
                            Some("pass an explicit `Id<T>` argument into the mutation or function"),
                        );
                    }
                    return match expected {
                        Some(Ty::Id(t)) => Ty::Id(*t),
                        _ => {
                            self.error(
                                "cannot infer entity type for `Id.new`",
                                span,
                                Some("add a type annotation such as `new_id: Id<Block> = Id.new`"),
                            );
                            Ty::Error
                        }
                    };
                }
                ("Instant", "now") => {
                    if !self.kind.allows_boundary_constructors() {
                        self.error(
                            "`Instant.now` is only allowed inside client view event handlers",
                            span,
                            Some("pass an explicit `Instant` argument or use a `stamped` column"),
                        );
                    }
                    return Ty::Instant;
                }
                ("OrderKey", "first") => {
                    return Ty::OrderKey;
                }
                ("Map", "empty") => {
                    return match expected {
                        Some(Ty::Map(k, v)) => {
                            let mty = Ty::Map(k.clone(), v.clone());
                            self.tir.map_key_kinds.insert(span, k.map_key_kind());
                            self.tir.map_empty_tys.insert(span, mty.clone());
                            mty
                        }
                        _ => {
                            self.error(
                                "cannot infer key and value types for `Map.empty`",
                                span,
                                Some("add a type annotation such as `m: Map<String, Int> = Map.empty`"),
                            );
                            Ty::Error
                        }
                    };
                }
                ("Viewer", "current") => {
                    return self.check_viewer_current(span);
                }
                ("Session", "revoke") => {
                    return self.check_session_revoke(span);
                }
                ("Routes", view_name) => {
                    let Some(&v_idx) = self.tir.view_by_name.get(view_name) else {
                        self.error(
                            format!("unknown route view `Routes.{view_name}`"),
                            field.span,
                            None,
                        );
                        return Ty::Error;
                    };
                    let Some(&r_idx) = self.tir.route_by_view.get(&v_idx) else {
                        self.error(
                            format!("view `{view_name}` has no `route` declaration"),
                            field.span,
                            None,
                        );
                        return Ty::Error;
                    };
                    let params = self.tir.routes[r_idx].params.clone();
                    if !params.is_empty() {
                        self.error(
                            format!(
                                "route `Routes.{view_name}` requires {} argument(s)",
                                params.len()
                            ),
                            span,
                            Some(&format!(
                                "call `Routes.{view_name}(...)` with its arguments"
                            )),
                        );
                        return Ty::Error;
                    }
                    self.tir.zero_arg_route_calls.insert(span, r_idx);
                    return Ty::RouteTarget;
                }
                _ => {}
            }
            if field.name == "pending?" && self.tir.server_action_by_name.contains_key(type_name) {
                if !self.kind.allows_pending_check() {
                    self.error(
                        format!(
                            "`{type_name}.pending?` is only allowed in `view`, compute `derive`, `client def`, and event handlers"
                        ),
                        span,
                        Some("remove `.pending?` from server or pure declarations"),
                    );
                }
                self.uses_client = true;
                return Ty::Bool;
            }
            if field.name == "clear" && self.tir.tag_by_name.contains_key(type_name) {
                self.error(
                    format!("`{type_name}.clear` cannot be used as a value"),
                    span,
                    Some("call it as a standalone statement"),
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
        if matches!(t_ty, Ty::Entity(_) | Ty::Scope(_)) {
            self.check_handle_member(target, &field.name, span);
        }
        match (&t_ty, field.name.as_str()) {
            (Ty::String | Ty::List(_) | Ty::Map(_, _), "length") => Ty::Int,
            (Ty::Map(k, _), "keys") => Ty::List(k.clone()),
            (Ty::Map(_, v), "values") => Ty::List(v.clone()),
            (Ty::Map(k, v), "entries") => Ty::List(Box::new(Ty::NamedTuple(vec![
                ("key".to_string(), (**k).clone()),
                ("value".to_string(), (**v).clone()),
            ]))),
            (Ty::String, "trim" | "to_lower" | "to_upper") => Ty::String,
            (Ty::String, "parse_int") => Ty::Option(Box::new(Ty::Int)),
            (Ty::String, "parse_float") => Ty::Option(Box::new(Ty::Float)),
            (Ty::String | Ty::List(_), "len") => {
                self.error(
                    "`.len` is not supported",
                    field.span,
                    Some("use `.length` instead"),
                );
                Ty::Int
            }
            (Ty::List(inner), "first" | "last") => match inner.as_ref() {
                Ty::Option(_) => {
                    self.error(
                        format!(
                            "cannot call `.{}` on `[{}]` because nested `Option<Option<T>>` is not allowed",
                            field.name,
                            inner.display(self.tir)
                        ),
                        field.span,
                        Some("use an explicit `enum` instead of nested `Option<Option<T>>`"),
                    );
                    Ty::Error
                }
                Ty::Unit => {
                    self.error(
                        format!(
                            "cannot call `.{}` on `[Unit]` because `Option<Unit>` is not allowed",
                            field.name
                        ),
                        field.span,
                        Some("use a `Bool` or `enum` instead of `Option<Unit>`"),
                    );
                    Ty::Error
                }
                _ => Ty::Option(inner.clone()),
            },
            (Ty::List(_), "any?") => {
                self.error(
                    "`.any?` on a list requires a predicate block",
                    field.span,
                    Some("add `do |x| <Bool> end`, or use `.length > 0`"),
                );
                Ty::Error
            }
            (Ty::Int, "abs") => Ty::Int,
            (Ty::Int, "to_f") => Ty::Float,
            (Ty::Int, "to_float") => {
                self.error(
                    "`.to_float` is not supported",
                    field.span,
                    Some("use `.to_f` instead"),
                );
                Ty::Float
            }
            (Ty::Float, "abs") => Ty::Float,
            (Ty::Float, "to_i" | "floor" | "ceil" | "round") => Ty::Int,
            (Ty::Float, "to_int") => {
                self.error(
                    "`.to_int` is not supported",
                    field.span,
                    Some("use `.to_i` instead"),
                );
                Ty::Int
            }
            (Ty::Instant, "to_ms") => Ty::Int,
            (Ty::RegexMatch, "text") => Ty::String,
            (Ty::RegexMatch, "start" | "end") => Ty::Int,
            (_, "to_s") => {
                if !supports_to_s(self.tir, &t_ty) {
                    self.error(
                        format!("`.to_s` is not defined on `{}`", t_ty.display(self.tir)),
                        span,
                        None,
                    );
                }
                Ty::String
            }
            (_, "despawn") => {
                self.error(
                    "entity mutation `.despawn` cannot be used as a value",
                    span,
                    Some("call `entity.despawn` as a standalone statement"),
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
                self.check_column_read(TableRef::Entity(*idx), &name, &cols, field)
            }
            (Ty::Component(idx), _) => {
                if field.name == "entity" {
                    return self.tir.table_ty(self.tir.components[*idx].target);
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
                Some("`server` tables cannot be read outside `policy`, `predicate`, `server action`, or `seed`"),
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
            ast::ColumnModifier::Stamped if self.kind == ContextKind::Mutation => {
                self.error(
                    format!(
                        "cannot read `stamped` column `{}.{}` in a `mutation`",
                        table_name, col.name
                    ),
                    field.span,
                    Some("stamped columns are server-assigned and read as `Stamped<T>` in views"),
                );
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
        // Static type methods: `Id.new`, `Instant.now`, `OrderKey.*`, `Routes.*`, `Enum.Variant(...)`.
        if let ExprKind::TypeRef(type_name) = &target.kind {
            match (type_name.as_str(), method.name.as_str()) {
                ("Id", "new") => {
                    if !self.kind.allows_boundary_constructors() {
                        self.error(
                            "`Id.new` is only allowed inside client view event handlers",
                            span,
                            Some("pass an explicit `Id<T>` argument into the mutation or function"),
                        );
                    }
                    if let Some(ep) = empty_parens {
                        self.errors.push(empty_parens_call_diag("Id.new", ep));
                    } else if !args.is_empty() {
                        self.error("`Id.new` takes no arguments", span, None);
                    }
                    match expected {
                        Some(Ty::Id(t)) => return Ty::Id(*t),
                        _ => {
                            self.error(
                                "cannot infer entity type for `Id.new`",
                                span,
                                Some("add a type annotation such as `new_id: Id<Block> = Id.new`"),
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
                    self.check_call_args_against("Id.named", &params, args, span);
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
                            "`Instant.now` is only allowed inside client view event handlers",
                            span,
                            Some("pass an explicit `Instant` argument or use a `stamped` column"),
                        );
                    }
                    if let Some(ep) = empty_parens {
                        self.errors.push(empty_parens_call_diag("Instant.now", ep));
                    } else if !args.is_empty() {
                        self.error("`Instant.now` takes no arguments", span, None);
                    }
                    return Ty::Instant;
                }
                ("OrderKey", "first") => {
                    if let Some(ep) = empty_parens {
                        self.errors
                            .push(empty_parens_call_diag("OrderKey.first", ep));
                    } else if !args.is_empty() {
                        self.error("`OrderKey.first` takes no arguments", span, None);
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
                ("Regex", "compile") => {
                    return self.check_regex_compile(args, empty_parens, span);
                }
                ("Viewer", "current") => {
                    if let Some(ep) = empty_parens {
                        self.errors
                            .push(empty_parens_call_diag("Viewer.current", ep));
                    } else if !args.is_empty() {
                        self.error("`Viewer.current` takes no arguments", span, None);
                    }
                    return self.check_viewer_current(span);
                }
                ("Password", "hash") => {
                    match self.kind {
                        ContextKind::ServerAction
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
                                "`Password.hash` is only allowed inside `server action` or dev/test `seed`",
                                span,
                                Some("move password and session operations into a `server action`"),
                            );
                        }
                    }
                    self.uses_password = true;
                    let params = vec![("plaintext".into(), Ty::String)];
                    self.check_call_args_against("Password.hash", &params, args, span);
                    return Ty::String;
                }
                ("Password", "verify") => {
                    if self.kind != ContextKind::ServerAction {
                        self.error(
                            "`Password.verify` is only allowed inside `server action`",
                            span,
                            Some("move password and session operations into a `server action`"),
                        );
                    }
                    self.uses_password = true;
                    let params = vec![
                        ("plaintext".into(), Ty::String),
                        ("hash".into(), Ty::Option(Box::new(Ty::String))),
                    ];
                    self.check_call_args_against("Password.verify", &params, args, span);
                    return Ty::Bool;
                }
                ("Session", "create") => {
                    if self.kind != ContextKind::ServerAction {
                        self.error(
                            "`Session.create` is only allowed inside `server action`",
                            span,
                            Some("move password and session operations into a `server action`"),
                        );
                    }
                    self.uses_session = true;
                    let Some(u_idx) = self.tir.auth_user else {
                        self.error(
                            "`Session.create` requires an `auth <UserEntity>` declaration",
                            span,
                            Some("declare `auth <UserEntity>` at top level"),
                        );
                        return Ty::Unit;
                    };
                    let params = vec![("user".into(), Ty::Entity(u_idx))];
                    self.check_call_args_against("Session.create", &params, args, span);
                    return Ty::Unit;
                }
                ("Session", "revoke") => {
                    if let Some(ep) = empty_parens {
                        self.errors
                            .push(empty_parens_call_diag("Session.revoke", ep));
                    } else if !args.is_empty() {
                        self.error("`Session.revoke` takes no arguments", span, None);
                    }
                    return self.check_session_revoke(span);
                }
                ("Session", "revoke_all") => {
                    if self.kind != ContextKind::ServerAction {
                        self.error(
                            "`Session.revoke_all` is only allowed inside `server action`",
                            span,
                            Some("move password and session operations into a `server action`"),
                        );
                    }
                    self.uses_session = true;
                    let Some(u_idx) = self.tir.auth_user else {
                        self.error(
                            "`Session.revoke_all` requires an `auth <UserEntity>` declaration",
                            span,
                            Some("declare `auth <UserEntity>` at top level"),
                        );
                        return Ty::Unit;
                    };
                    let params = vec![("user".into(), Ty::Entity(u_idx))];
                    self.check_call_args_against("Session.revoke_all", &params, args, span);
                    return Ty::Unit;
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
                    if params.is_empty()
                        && let Some(ep) = empty_parens
                    {
                        self.errors
                            .push(empty_parens_call_diag(&format!("Routes.{view_name}"), ep));
                        return Ty::RouteTarget;
                    }
                    self.check_call_args_against(
                        &format!("Routes.{view_name}"),
                        &params,
                        args,
                        span,
                    );
                    return Ty::RouteTarget;
                }
                _ => {
                    // `Table.get(id)` / `Table.get!(id)` point lookup.
                    if matches!(method.name.as_str(), "get" | "get!")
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
                        return self.check_get(method.name == "get!", &ident, &args[0].value, span);
                    }
                    // `ActionName.pending?()` empty-parens check.
                    if method.name == "pending?"
                        && self.tir.server_action_by_name.contains_key(type_name)
                    {
                        if let Some(ep) = empty_parens {
                            self.errors
                                .push(empty_parens_call_diag(&format!("{type_name}.pending?"), ep));
                        } else if !args.is_empty() {
                            self.error(
                                format!("`{type_name}.pending?` takes no arguments"),
                                span,
                                None,
                            );
                        }
                        if !self.kind.allows_pending_check() {
                            self.error(
                                format!(
                                    "`{type_name}.pending?` is only allowed in `view`, compute `derive`, `client def`, and event handlers"
                                ),
                                span,
                                Some("remove `.pending?` from server or pure declarations"),
                            );
                        }
                        self.uses_client = true;
                        return Ty::Bool;
                    }
                    // `Map.empty()` empty-parens check.
                    if type_name == "Map" && method.name == "empty" {
                        if let Some(ep) = empty_parens {
                            self.errors.push(empty_parens_call_diag("Map.empty", ep));
                        } else if !args.is_empty() {
                            self.error("`Map.empty` takes no arguments", span, None);
                        }
                        return match expected {
                            Some(Ty::Map(k, v)) => {
                                self.tir.map_key_kinds.insert(span, k.map_key_kind());
                                Ty::Map(k.clone(), v.clone())
                            }
                            _ => Ty::Error,
                        };
                    }
                    // `ClientTag.clear()` in value expression position.
                    if method.name == "clear" && self.tir.tag_by_name.contains_key(type_name) {
                        self.error(
                            format!("`{type_name}.clear` cannot be used as a value"),
                            span,
                            Some("call it as a standalone statement"),
                        );
                        return Ty::Error;
                    }
                    // Teaching hint for `0.1` `Enum.Variant(...)` dot syntax (and `Stamped.Confirmed(...)`).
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
                            "`Color` values are only valid in `theme`, `style`, and view color props",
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
        if matches!(t_ty, Ty::Entity(_) | Ty::Scope(_))
            && matches!(method.name.as_str(), "has?" | "get")
        {
            self.check_handle_member(target, &method.name, span);
        }

        match (&t_ty, method.name.as_str()) {
            (Ty::String | Ty::List(_), "length") => {
                if let Some(ep) = empty_parens {
                    self.errors.push(empty_parens_call_diag(".length", ep));
                } else {
                    self.error(
                        "`.length` is a property, not a method",
                        method.span,
                        Some("write `.length` without `()`"),
                    );
                }
                Ty::Int
            }
            (Ty::String | Ty::List(_), "len") => {
                self.error(
                    "`.len` is not supported",
                    method.span,
                    Some("use `.length` instead"),
                );
                Ty::Int
            }
            (Ty::List(inner), "first" | "last") => {
                if let Some(ep) = empty_parens {
                    self.errors
                        .push(empty_parens_call_diag(&format!(".{}", method.name), ep));
                } else if !args.is_empty() {
                    self.error(format!("`.{}` takes no arguments", method.name), span, None);
                }
                match inner.as_ref() {
                    Ty::Option(_) => {
                        self.error(
                            format!(
                                "cannot call `.{}` on `[{}]` because nested `Option<Option<T>>` is not allowed",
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
                                "cannot call `.{}` on `[Unit]` because `Option<Unit>` is not allowed",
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
            (Ty::List(inner), "contains") => {
                if super::contains_regex_type(self.tir, inner) {
                    self.error(
                        format!(
                            "cannot call `.contains` on `[{}]` because `Regex` does not support `==`",
                            inner.display(self.tir)
                        ),
                        method.span,
                        Some("compare source strings or match results instead"),
                    );
                }
                let params = vec![("item".into(), (**inner).clone())];
                self.check_call_args_against("List.contains", &params, args, span);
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
                        Some("convert elements to `String` with `.map do |x| x.to_s end` before `.join`"),
                    );
                }
                let params = vec![("sep".into(), Ty::String)];
                self.check_call_args_against("List.join", &params, args, span);
                Ty::String
            }
            (Ty::Int, "abs") => {
                if let Some(ep) = empty_parens {
                    self.errors.push(empty_parens_call_diag(".abs", ep));
                } else if !args.is_empty() {
                    self.error("`.abs` takes no arguments", span, None);
                }
                Ty::Int
            }
            (Ty::Int, "min" | "max") => {
                let params = vec![("other".into(), Ty::Int)];
                self.check_call_args_against(&format!("Int.{}", method.name), &params, args, span);
                Ty::Int
            }
            (Ty::Int, "to_f") => {
                if let Some(ep) = empty_parens {
                    self.errors.push(empty_parens_call_diag(".to_f", ep));
                } else if !args.is_empty() {
                    self.error("`.to_f` takes no arguments", span, None);
                }
                Ty::Float
            }
            (Ty::Int, "to_float") => {
                self.error(
                    "`.to_float()` is not supported",
                    method.span,
                    Some("use `.to_f` instead"),
                );
                Ty::Float
            }
            (Ty::Float, "abs") => {
                if let Some(ep) = empty_parens {
                    self.errors.push(empty_parens_call_diag(".abs", ep));
                } else if !args.is_empty() {
                    self.error("`.abs` takes no arguments", span, None);
                }
                Ty::Float
            }
            (Ty::Float, "min" | "max") => {
                let params = vec![("other".into(), Ty::Float)];
                self.check_call_args_against(
                    &format!("Float.{}", method.name),
                    &params,
                    args,
                    span,
                );
                Ty::Float
            }
            (Ty::Float, "to_i" | "floor" | "ceil" | "round") => {
                if let Some(ep) = empty_parens {
                    self.errors
                        .push(empty_parens_call_diag(&format!(".{}", method.name), ep));
                } else if !args.is_empty() {
                    self.error(format!("`.{}` takes no arguments", method.name), span, None);
                }
                Ty::Int
            }
            (Ty::Float, "to_int") => {
                self.error(
                    "`.to_int()` is not supported",
                    method.span,
                    Some("use `.to_i` instead"),
                );
                Ty::Int
            }
            (Ty::Instant, "to_ms") => {
                if let Some(ep) = empty_parens {
                    self.errors.push(empty_parens_call_diag(".to_ms", ep));
                } else if !args.is_empty() {
                    self.error("`.to_ms` takes no arguments", span, None);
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
                if let Some(ep) = empty_parens {
                    self.errors.push(empty_parens_call_diag(".to_s", ep));
                } else if !args.is_empty() {
                    self.error("`.to_s` takes no arguments", span, None);
                }
                if !supports_to_s(self.tir, &t_ty) {
                    self.error(
                        format!("`.to_s` is not defined on `{}`", t_ty.display(self.tir)),
                        span,
                        None,
                    );
                }
                Ty::String
            }
            (Ty::String, "trim" | "to_lower" | "to_upper") => {
                if let Some(ep) = empty_parens {
                    self.errors
                        .push(empty_parens_call_diag(&format!(".{}", method.name), ep));
                } else if !args.is_empty() {
                    self.error(format!("`.{}` takes no arguments", method.name), span, None);
                }
                Ty::String
            }
            (Ty::String, "parse_int") => {
                if let Some(ep) = empty_parens {
                    self.errors.push(empty_parens_call_diag(".parse_int", ep));
                } else if !args.is_empty() {
                    self.error("`.parse_int` takes no arguments", span, None);
                }
                Ty::Option(Box::new(Ty::Int))
            }
            (Ty::String, "parse_float") => {
                if let Some(ep) = empty_parens {
                    self.errors.push(empty_parens_call_diag(".parse_float", ep));
                } else if !args.is_empty() {
                    self.error("`.parse_float` takes no arguments", span, None);
                }
                Ty::Option(Box::new(Ty::Float))
            }
            (Ty::String, "contains" | "starts_with" | "ends_with") => {
                let param_name = match method.name.as_str() {
                    "contains" => "sub",
                    "starts_with" => "prefix",
                    _ => "suffix",
                };
                let params = vec![(param_name.into(), Ty::String)];
                self.check_call_args_against(
                    &format!("String.{}", method.name),
                    &params,
                    args,
                    span,
                );
                Ty::Bool
            }
            (Ty::String, "index_of") => {
                let params = vec![("sub".into(), Ty::String)];
                self.check_call_args_against("String.index_of", &params, args, span);
                Ty::Option(Box::new(Ty::Int))
            }
            (Ty::String, "split") => {
                let params = vec![("sep".into(), Ty::String)];
                self.check_call_args_against("String.split", &params, args, span);
                Ty::List(Box::new(Ty::String))
            }
            (Ty::String, "replace") => {
                let params = vec![("from".into(), Ty::String), ("to".into(), Ty::String)];
                self.check_call_args_against("String.replace", &params, args, span);
                Ty::String
            }
            (Ty::Regex, "match?") => {
                let params = vec![("text".into(), Ty::String)];
                self.check_call_args_against("Regex.match?", &params, args, span);
                Ty::Bool
            }
            (Ty::Regex, "find") => {
                let params = vec![("text".into(), Ty::String)];
                self.check_call_args_against("Regex.find", &params, args, span);
                Ty::Option(Box::new(Ty::RegexMatch))
            }
            (Ty::Regex, "find_all") => {
                let params = vec![("text".into(), Ty::String)];
                self.check_call_args_against("Regex.find_all", &params, args, span);
                Ty::List(Box::new(Ty::RegexMatch))
            }
            (Ty::Regex, "replace") => {
                let params = vec![("text".into(), Ty::String), ("with".into(), Ty::String)];
                self.check_call_args_against("Regex.replace", &params, args, span);
                Ty::String
            }
            (Ty::RegexMatch, "text") => {
                if let Some(ep) = empty_parens {
                    self.errors.push(empty_parens_call_diag(".text", ep));
                } else if !args.is_empty() {
                    self.error("`.text` takes no arguments", span, None);
                }
                Ty::String
            }
            (Ty::RegexMatch, "start" | "end") => {
                if let Some(ep) = empty_parens {
                    self.errors
                        .push(empty_parens_call_diag(&format!(".{}", method.name), ep));
                } else if !args.is_empty() {
                    self.error(format!("`.{}` takes no arguments", method.name), span, None);
                }
                Ty::Int
            }
            (Ty::RegexMatch, "group") => {
                let params = vec![("index".into(), Ty::Int)];
                self.check_call_args_against("RegexMatch.group", &params, args, span);
                Ty::Option(Box::new(Ty::String))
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
            (Ty::Map(k, v), "get") => {
                let params = vec![("key".into(), (**k).clone())];
                self.check_call_args_against("Map.get", &params, args, span);
                Ty::Option(v.clone())
            }
            (Ty::Map(k, _), "has?") => {
                let params = vec![("key".into(), (**k).clone())];
                self.check_call_args_against("Map.has?", &params, args, span);
                Ty::Bool
            }
            (Ty::Map(_, _), "keys" | "values" | "entries" | "length") => {
                if let Some(ep) = empty_parens {
                    self.errors
                        .push(empty_parens_call_diag(&format!(".{}", method.name), ep));
                } else {
                    self.error(format!("`.{}` takes no arguments", method.name), span, None);
                }
                Ty::Error
            }
            (Ty::Map(_, _), "set" | "remove") => {
                self.error(
                    format!("map mutation `.{}` cannot be used as a value", method.name),
                    span,
                    Some("call it as a standalone statement on a mutable local `Map` variable"),
                );
                Ty::Error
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
            (Ty::Scope(_) | Ty::Entity(_) | Ty::Id(_), "update" | "add" | "remove" | "despawn") => {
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
                    if pat_expr.is_some() {
                        self.error(
                            "duplicate `pattern:` argument in `Regex.compile`",
                            k.span,
                            None,
                        );
                        ok = false;
                    } else {
                        pat_expr = Some(&arg.value);
                    }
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
                    _ => {}
                }

                // Derive call: `OrderedBlocks(script)`
                if let Some(&d_idx) = self.tir.derive_by_name.get(name) {
                    let allowed_in_server = (self.kind == ContextKind::ServerAction
                        || self.kind.is_seed())
                        && self.tir.derives[d_idx].kind == DeriveKind::Relational;
                    if !matches!(
                        self.kind,
                        ContextKind::View
                            | ContextKind::DeriveCompute
                            | ContextKind::DeriveRelational
                    ) && !allowed_in_server
                    {
                        self.error(
                            format!("cannot call `derive {name}` in this context"),
                            span,
                            Some(
                                "derives can be called from `view`, other `derive`s, or (for pure-synced relational derives) `server action`s and `seed`s",
                            ),
                        );
                    } else if allowed_in_server && self.tir.derives[d_idx].uses_client {
                        self.error(
                            format!(
                                "cannot call `derive {name}` here because it reads client state"
                            ),
                            span,
                            Some("remove `client tag` or `client resource` references from the derive"),
                        );
                    } else if self.kind.is_seed() && self.tir.derives[d_idx].uses_viewer {
                        self.error(
                            format!(
                                "cannot call query/derive `{name}` in a seed because it reads `Viewer.current`"
                            ),
                            span,
                            None,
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
                    if params.is_empty()
                        && let Some(ep) = empty_parens
                    {
                        self.errors.push(empty_parens_call_diag(name, ep));
                        return ret;
                    }
                    self.check_call_args_against(name, &params, args, span);
                    return ret;
                }

                // Query call: `QueryName(args...)` (PascalCase)
                if let Some(&q_idx) = self.tir.query_by_name.get(name) {
                    if !matches!(
                        self.kind,
                        ContextKind::View
                            | ContextKind::DeriveCompute
                            | ContextKind::DeriveRelational
                            | ContextKind::ServerAction
                            | ContextKind::Seed { .. }
                    ) {
                        self.error(
                            format!("`query {name}` can only be called from `view`, `derive`, `server action`, or `seed`"),
                            span,
                            Some("mutations use bounded PK reads (`Table.get`/`Table.get!`)"),
                        );
                    } else if self.kind.is_seed() && self.tir.queries[q_idx].uses_viewer {
                        self.error(
                            format!(
                                "cannot call query/derive `{name}` in a seed because it reads `Viewer.current`"
                            ),
                            span,
                            None,
                        );
                    }
                    if self.kind == ContextKind::View && self.in_view_each_depth > 0 {
                        self.error(
                            format!("`query {name}` cannot be called inside `.each` or `every` in a `view`"),
                            span,
                            Some("hoist the query outside the loop to prevent N+1 queries"),
                        );
                    }
                    self.called_queries.insert(q_idx);
                    let params = self.tir.queries[q_idx].params.clone();
                    let ret = self.tir.queries[q_idx].ret.clone();
                    let reads = self.tir.queries[q_idx].reads_tables.clone();
                    self.read_tables.extend(reads);
                    if params.is_empty()
                        && let Some(ep) = empty_parens
                    {
                        self.errors.push(empty_parens_call_diag(name, ep));
                        return ret;
                    }
                    self.check_call_args_against(name, &params, args, span);
                    self.check_no_handle_args(name, args);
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
                            "write `call {name}(...)` inside an event handler or `client def`"
                        )),
                    );
                    return Ty::Error;
                }

                // Component constructor outside `entity.add(...)`
                if self.tir.component_by_name.contains_key(name) {
                    self.error(
                        format!(
                            "component constructor `{name}(...)` is only valid directly inside `entity.add(...)`"
                        ),
                        span,
                        Some(&format!("write `entity.add({name}(...))` inside a `mutation`")),
                    );
                    return Ty::Error;
                }

                // Compile-time-only built-ins like `Color(...)` used as runtime values
                if is_compile_time_builtin(name) {
                    self.error(
                        format!(
                            "`{name}(...)` is a compile-time-only built-in and cannot be used as a runtime value"
                        ),
                        span,
                        None,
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
                        Some("use `Instant.now` inside an event handler or a `stamped` column"),
                    );
                    return Ty::Error;
                }
                if name == "random" {
                    self.error(
                        "ambient `random()` is not supported",
                        callee.span,
                        Some("Noon mutations and views are deterministic; generate IDs with `Id.new` in event handlers"),
                    );
                    return Ty::Error;
                }

                // Local variable / parameter / loop variable shadowing check (§5.5).
                if let Some((_, binding)) = self.lookup_any(name) {
                    let kind_label = binding.kind.label();
                    let shadows_zero_param = self
                        .tir
                        .def_by_name
                        .get(name)
                        .is_some_and(|&i| self.tir.defs[i].params.is_empty())
                        || self
                            .tir
                            .predicate_by_name
                            .get(name)
                            .is_some_and(|&i| self.tir.predicates[i].params.is_empty());
                    if shadows_zero_param && empty_parens.is_some() {
                        self.error(
                            format!(
                                "cannot call `{name}` because {kind_label} `{name}` shadows it"
                            ),
                            span,
                            Some(&format!("rename the {kind_label} to call `{name}`")),
                        );
                        return Ty::Error;
                    }
                    let matches_param_fn = self
                        .tir
                        .def_by_name
                        .get(name)
                        .is_some_and(|&i| !self.tir.defs[i].params.is_empty())
                        || self
                            .tir
                            .predicate_by_name
                            .get(name)
                            .is_some_and(|&i| !self.tir.predicates[i].params.is_empty());
                    if !matches_param_fn {
                        self.error(
                            format!("cannot call {kind_label} `{name}`"),
                            span,
                            Some(&format!("`{name}` is a value, not a function")),
                        );
                        return Ty::Error;
                    }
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
                    if params.is_empty()
                        && let Some(ep) = empty_parens
                    {
                        self.errors.push(empty_parens_call_diag(name, ep));
                        return Ty::Bool;
                    }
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
                    if params.is_empty()
                        && let Some(ep) = empty_parens
                    {
                        self.errors.push(empty_parens_call_diag(name, ep));
                        return ret;
                    }
                    self.check_call_args_against(name, &params, args, span);
                    self.check_no_handle_args(name, args);
                    return ret;
                }

                // Def / Client def call
                if let Some(&d_idx) = self.tir.def_by_name.get(name) {
                    self.called_defs.insert(d_idx);
                    let is_client = self.tir.defs[d_idx].client;
                    if is_client && !self.kind.allows_local_writes() {
                        self.error(
                            format!("`client def {name}` can only be called from event handlers or another `client def`"),
                            span,
                            Some("views, derives, policies, and synced mutations cannot call `client def`"),
                        );
                    }
                    let params = self.tir.defs[d_idx].params.clone();
                    let ret = self.tir.defs[d_idx].ret.clone();
                    if params.is_empty()
                        && let Some(ep) = empty_parens
                    {
                        self.errors.push(empty_parens_call_diag(name, ep));
                        return ret;
                    }
                    self.check_call_args_against(name, &params, args, span);
                    self.check_no_handle_args(name, args);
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

                if self.forbidden_schema_deps.contains(name) {
                    self.error(
                        format!("cannot call schema-dependent `def` `{name}` inside `backfill`"),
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
                "`Table.get`/`Table.get!` cannot be called inside `.each` or `every` in a `view`",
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
                    if matches!(field.name.as_str(), "all" | "first" | "any?" | "count") =>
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
                empty_parens: Option<Span>,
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

        if !matches!(
            self.kind,
            ContextKind::Policy
                | ContextKind::Predicate
                | ContextKind::DeriveRelational
                | ContextKind::DeriveCompute
                | ContextKind::Query
                | ContextKind::ServerAction
                | ContextKind::Seed { .. }
                | ContextKind::MigrationBackfill
        ) {
            self.error(
                "relational queries are only valid in `derive`, `query`, `policy`, `predicate`, `server action`, and `seed`",
                expr.span,
                Some("extract a top-level `derive` or use `every` inside a `view`"),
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
                    empty_parens,
                } if is_relational_method_name(&method.name) => {
                    steps.push(ChainStep::Call {
                        name: method,
                        args,
                        empty_parens: *empty_parens,
                        span: cur.span,
                    });
                    cur = target;
                }
                ExprKind::Field { target, field }
                    if matches!(field.name.as_str(), "all" | "first" | "any?" | "count") =>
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
                if (self.kind == ContextKind::ServerAction || self.kind.is_seed())
                    && self.tir.derives[d_idx].uses_client
                {
                    self.error(
                        format!(
                            "cannot call `derive {derive_name}` here because it reads client state"
                        ),
                        cur.span,
                        Some("remove `client tag` or `client resource` references from the derive"),
                    );
                } else if self.kind.is_seed() && self.tir.derives[d_idx].uses_viewer {
                    self.error(
                        format!(
                            "cannot call query/derive `{derive_name}` in a seed because it reads `Viewer.current`"
                        ),
                        cur.span,
                        None,
                    );
                }
                self.called_derives.insert(d_idx);
                let params = self.tir.derives[d_idx].params.clone();
                if !params.is_empty() {
                    self.error(
                        format!(
                            "derive `{derive_name}` requires {} argument(s)",
                            params.len()
                        ),
                        cur.span,
                        Some(&format!("call `{derive_name}(...)` with its arguments")),
                    );
                }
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
                                "upstream derive `{derive_name}` returns `{}`, expected a list `[Row]`",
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
                            args: Vec::new(),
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
                                    "cannot query `server entity {table_name}` in a client-visible derive or query"
                                ),
                                cur.span,
                                Some("server entities are restricted to server-side `policy` and `predicate`"),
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
                let mut src_span = cur.span;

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
                                Some(&format!("use `{table_name}.all` instead")),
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
                                            "`.in(...)` scope has type `{}`, expected `{sc_name}`",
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
                                    "scoped entity `{table_name}` cannot use `.all` in client-visible queries"
                                ),
                                name.span,
                                Some(&format!("use `{table_name}.in(scope)` instead")),
                            );
                        }
                    }
                    ChainStep::Call {
                        name,
                        args,
                        empty_parens,
                        span,
                    } if name.name == "all" => {
                        stage_start = 1;
                        src_span = *span;
                        if let Some(ep) = empty_parens {
                            self.errors
                                .push(empty_parens_call_diag(&format!("{table_name}.all"), *ep));
                        }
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
                                    "scoped entity `{table_name}` cannot use `.all` in client-visible queries"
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
                    step if matches!(step.name().name.as_str(), "where" | "any?") => {
                        // Shorthand `Table.where` / `Table.any?` == `Table.all.where` / `Table.all.any?`.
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
                                    "scoped entity `{table_name}` requires `.in(scope)` before `.{}`",
                                    step.name().name
                                ),
                                step.name().span,
                                Some(&format!("use `{table_name}.in(scope).{}` instead", step.name().name)),
                            );
                        }
                    }
                    step if step.name().name == "count" => {
                        let hint = if entity_scope.is_some() {
                            format!("use `{table_name}.in(scope).count`")
                        } else {
                            format!("use `{table_name}.all.count`")
                        };
                        self.error(
                            format!("cannot call `.count` directly on `{table_name}`"),
                            step.span(),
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
                                "start with `{table_name}.in(scope)`, `{table_name}.all`, `{table_name}.where`, or `{table_name}.any?`"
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
            ExprKind::Call {
                callee,
                args,
                empty_parens,
            } => {
                let ExprKind::TypeRef(derive_name) = &callee.kind else {
                    return Ty::Error;
                };
                let Some(&d_idx) = self.tir.derive_by_name.get(derive_name) else {
                    return Ty::Error;
                };
                self.called_derives.insert(d_idx);
                let params = self.tir.derives[d_idx].params.clone();
                if (self.kind == ContextKind::ServerAction || self.kind.is_seed())
                    && self.tir.derives[d_idx].uses_client
                {
                    self.error(
                        format!(
                            "cannot call `derive {derive_name}` here because it reads client state"
                        ),
                        cur.span,
                        Some("remove `client tag` or `client resource` references from the derive"),
                    );
                } else if self.kind.is_seed() && self.tir.derives[d_idx].uses_viewer {
                    self.error(
                        format!(
                            "cannot call query/derive `{derive_name}` in a seed because it reads `Viewer.current`"
                        ),
                        cur.span,
                        None,
                    );
                }
                if params.is_empty()
                    && let Some(ep) = empty_parens
                {
                    self.errors.push(empty_parens_call_diag(derive_name, *ep));
                } else {
                    self.check_call_args_against(derive_name, &params, args, cur.span);
                }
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
                                "upstream derive `{derive_name}` returns `{}`, expected a list `[Row]`",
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
        let mut rel_stages: Vec<RelStage> = Vec::new();

        for step in &steps[stage_start..] {
            let mname = step.name().name.as_str();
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
                            "`.where` requires a `do |row| <Bool> end` block",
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
                            "`.join(Table)` requires a `do |left, right| <Bool> end` block",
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
                            format!("`.{mname}` requires a `do |row| <key> end` block"),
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
                            "`.select` requires a `do |row| (field: expr, ...) end` block",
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
                "first" => {
                    if let ChainStep::Call {
                        args,
                        empty_parens,
                        span,
                        ..
                    } = step
                    {
                        if let Some(ep) = empty_parens {
                            self.errors.push(empty_parens_call_diag(".first", *ep));
                        } else if !args.is_empty() {
                            self.error("`.first` takes no arguments", *span, None);
                        }
                    } else if matches!(step, ChainStep::Block { .. }) {
                        self.error(
                            "`.first` does not take a `do ... end` block",
                            step.span(),
                            None,
                        );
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
                            "`.any?` is only valid in `policy`, `predicate`, and relational `.where` clauses",
                            step.name().span,
                            None,
                        );
                    }
                    is_any = true;
                    seen_terminal = true;
                    last_was_order = false;
                    match step {
                        ChainStep::Field { span, .. } => {
                            rel_stages.push(RelStage::Any {
                                params: Vec::new(),
                                cond: None,
                                span: *span,
                            });
                        }
                        ChainStep::Call {
                            args,
                            empty_parens,
                            span,
                            ..
                        } => {
                            if let Some(ep) = empty_parens {
                                self.errors.push(empty_parens_call_diag(".any?", *ep));
                            } else if !args.is_empty() {
                                self.error("`.any?` takes no parenthesized arguments", *span, None);
                            }
                            rel_stages.push(RelStage::Any {
                                params: Vec::new(),
                                cond: None,
                                span: *span,
                            });
                        }
                        ChainStep::Block {
                            args,
                            empty_parens,
                            params,
                            body,
                            span,
                            ..
                        } => {
                            if let Some(ep) = empty_parens {
                                self.errors.push(empty_parens_call_diag(".any?", *ep));
                            } else if !args.is_empty() {
                                self.error("`.any?` takes no parenthesized arguments", *span, None);
                            }
                            if self.check_rel_block_params(params, &active_tys, "`.any?`", *span) {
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
                                            "`.any?` predicate has type `{}`, expected `Bool`",
                                            cty.display(self.tir)
                                        ),
                                        body.span,
                                        None,
                                    );
                                }
                                rel_stages.push(RelStage::Any {
                                    params: params.iter().map(|p| p.name.clone()).collect(),
                                    cond: Some((*body).clone()),
                                    span: *span,
                                });
                            }
                        }
                    }
                }
                "count" => {
                    if matches!(self.kind, ContextKind::Policy | ContextKind::Predicate) {
                        self.error(
                            "`.count` is not allowed in `policy` or `predicate`",
                            step.name().span,
                            Some("use `.any?` in `policy` and `predicate`"),
                        );
                    }
                    if seen_order || seen_offset || seen_limit || seen_select {
                        self.error(
                            "`.count` cannot follow `.order`, `.offset`, `.limit`, or `.select`",
                            step.name().span,
                            Some("remove ordering/slicing/projection before `.count`, or use `.length` on the resulting list"),
                        );
                    }
                    match step {
                        ChainStep::Field { .. } => {}
                        ChainStep::Call {
                            args,
                            empty_parens,
                            span,
                            ..
                        } => {
                            if let Some(ep) = empty_parens {
                                self.error(
                                    "unexpected `()` after `.count`",
                                    *ep,
                                    Some("write `.count` without `()`"),
                                );
                            } else if !args.is_empty() {
                                self.error(
                                    "`.count` takes no arguments",
                                    *span,
                                    Some("write `.count` without `()`"),
                                );
                            }
                        }
                        ChainStep::Block { span, .. } => {
                            self.error(
                                "`.count` does not take a `do ... end` block",
                                *span,
                                Some("write `.count` without `()`"),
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
            if !seen.insert(p.name.as_str()) {
                self.error(
                    format!("duplicate block parameter `{}` in {combinator}", p.name),
                    p.span,
                    None,
                );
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
                ExprKind::TypeRef(name) => vec![(name.as_str(), arg.value.span)],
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
                        format!("`{clause}:` expects a tag/component name or `[Tag, ...]` list"),
                        arg.value.span,
                        None,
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
                            self.error(
                                format!("cannot filter by `client tag {fname}` in this context"),
                                fspan,
                                None,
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

    fn check_query(&mut self, _q: &QueryExpr) -> Ty {
        Ty::Error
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
        let then_h = self.block_is_handle(then_block);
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
            let else_h = self.block_is_handle(eb);
            self.pop_scope();
            if then_h || else_h {
                self.handle_spans.insert(span);
            }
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
        let subj_handle = self.is_handle(subject);
        let mut arm_ty: Option<Ty> = expected.cloned();
        let mut all_never = !arms.is_empty();
        let mut any_handle = false;

        for arm in arms {
            self.push_scope();
            for pat in &arm.patterns {
                let bindings = self.check_pattern(pat, &subj_ty, &mut tracker);
                if arm.patterns.len() == 1 {
                    for (bname, bty, bspan) in bindings {
                        let handle = subj_handle
                            && !matches!(
                                bty,
                                Ty::Int
                                    | Ty::Float
                                    | Ty::Bool
                                    | Ty::String
                                    | Ty::Instant
                                    | Ty::OrderKey
                                    | Ty::Id(_)
                                    | Ty::Unit
                            );
                        self.bind_pattern_var(bname.clone(), bty, bspan);
                        if handle && let Some(b) = self.lookup_mut(&bname) {
                            b.handle = true;
                        }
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
            if self.block_is_handle(&arm.body) {
                any_handle = true;
            }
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

        let is_exhaustive = if let Some(eb) = else_block {
            if tracker.is_exhaustive() {
                self.error("unreachable `else` arm in `case`", eb.span, None);
            }
            self.push_scope();
            let ty = self.check_block(eb, arm_ty.as_ref());
            if self.block_is_handle(eb) {
                any_handle = true;
            }
            self.pop_scope();
            if ty != Ty::Never {
                all_never = false;
            }
            if ty != Ty::Never {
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

        if any_handle {
            self.handle_spans.insert(span);
        }
        if all_never && is_exhaustive {
            Ty::Never
        } else {
            arm_ty.unwrap_or(Ty::Unit)
        }
    }

    fn check_viewer_current(&mut self, span: Span) -> Ty {
        let Some(u_idx) = self.tir.auth_user else {
            self.error(
                "`Viewer.current` requires an `auth <UserEntity>` declaration",
                span,
                Some("declare `auth <UserEntity>` at top level"),
            );
            return Ty::Error;
        };
        match self.kind {
            ContextKind::View
            | ContextKind::DeriveCompute
            | ContextKind::DeriveRelational
            | ContextKind::Query
            | ContextKind::LocalDef
            | ContextKind::Handler => {
                self.uses_viewer = true;
                if self.tir.uses_client_viewer.is_none() {
                    self.tir.uses_client_viewer = Some(span);
                }
                Ty::Option(Box::new(Ty::Entity(u_idx)))
            }
            ContextKind::ServerAction => {
                self.uses_viewer = true;
                Ty::Option(Box::new(Ty::Entity(u_idx)))
            }
            ContextKind::Mutation => {
                self.error(
                    "`Viewer.current` is not allowed in `mutation`",
                    span,
                    Some(
                        "synced mutations must be pure functions of their arguments; pass the user explicitly or use a `server action`",
                    ),
                );
                Ty::Error
            }
            ContextKind::Def => {
                self.error(
                    "`Viewer.current` is not allowed in `def`",
                    span,
                    Some("pass `user: User` or `viewer: Option<User>` as a parameter instead"),
                );
                Ty::Error
            }
            ContextKind::Policy | ContextKind::Predicate => {
                self.error(
                    "`Viewer.current` is not allowed in `policy` or `predicate`",
                    span,
                    Some("use the `for: Viewer` binding parameter instead"),
                );
                Ty::Error
            }
            ContextKind::StaticRouteView => {
                self.error(
                    "`Viewer.current` is not allowed in static route views",
                    span,
                    Some("read `Viewer.current` inside the route's `view` instead"),
                );
                Ty::Error
            }
            ContextKind::Const => {
                self.error(
                    "`Viewer.current` is not allowed in compile-time constants",
                    span,
                    None,
                );
                Ty::Error
            }
            ContextKind::Seed { .. } => {
                self.error(
                    "`Viewer.current` is not allowed in `seed`",
                    span,
                    Some("seeds run outside an authenticated HTTP session"),
                );
                Ty::Error
            }
            ContextKind::MigrationBackfill => {
                self.error(
                    "`Viewer.current` is not allowed in migration `backfill`",
                    span,
                    Some("migrations run outside an authenticated HTTP session"),
                );
                Ty::Error
            }
        }
    }

    fn check_session_revoke(&mut self, span: Span) -> Ty {
        if self.kind != ContextKind::ServerAction {
            self.error(
                "`Session.revoke` is only allowed inside `server action`",
                span,
                Some("move password and session operations into a `server action`"),
            );
        }
        self.uses_session = true;
        if self.tir.auth_user.is_none() {
            self.error(
                "`Session.revoke` requires an `auth <UserEntity>` declaration",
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
        let subj_handle = self.is_handle(subject);

        for arm in arms {
            self.push_scope();
            for pat in &arm.patterns {
                let bindings = self.check_pattern(pat, &subj_ty, &mut tracker);
                if arm.patterns.len() == 1 {
                    for (bname, bty, bspan) in bindings {
                        let handle = subj_handle && matches!(bty, Ty::Entity(_) | Ty::Scope(_));
                        self.bind_pattern_var(bname.clone(), bty, bspan);
                        if handle && let Some(b) = self.lookup_mut(&bname) {
                            b.handle = true;
                        }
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
                PatternKind::EnumVariant {
                    fields, positional, ..
                } => {
                    for (_, bind) in fields {
                        if let PatternBinding::Ident(id) = bind {
                            bindings.push((id.name.clone(), Ty::Error, id.span));
                        }
                    }
                    if let Some(PatternBinding::Ident(id)) = positional {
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
                ("Some", Ty::Option(_)) | ("Ok" | "Err", Ty::Result(_, _)) => {
                    self.error(
                        format!("pattern `{name}` requires a payload binding"),
                        pat.span,
                        Some(&format!("write `{name}(value)` or `{name}(_)`")),
                    );
                    tracker.mark_key(name, pat.span, self.errors);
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
                                    bindings.push((id.name.clone(), (**inner).clone(), id.span));
                                }
                            } else if let Some(bind) = positional {
                                if let PatternBinding::Ident(id) = bind {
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
                    "in" | "all" | "offset" | "limit" | "first" | "count"
                ) =>
            {
                steps.push(method.name.as_str());
                cur = target;
            }
            ExprKind::Field { target, field }
                if matches!(field.name.as_str(), "all" | "first" | "count") =>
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
        ExprKind::MethodCall { target, method, .. } => match method.name.as_str() {
            "update" | "add" | "remove" | "despawn" => true,
            "clear" => matches!(
                &target.kind,
                ExprKind::TypeRef(t) if tir.tag_by_name.contains_key(t)
            ),
            _ => false,
        },
        ExprKind::Field { target, field } => match field.name.as_str() {
            "despawn" => true,
            "clear" => matches!(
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
            Ty::Result(_, _) => Some(vec!["Ok".into(), "Err".into()]),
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

/// The source form of a variable or field chain (`n.author`), for diagnostics.
fn expr_path(e: &Expr) -> Option<String> {
    match &e.kind {
        ExprKind::Var(name) => Some(name.clone()),
        ExprKind::Field { target, field } => Some(format!("{}.{}", expr_path(target)?, field.name)),
        _ => None,
    }
}
