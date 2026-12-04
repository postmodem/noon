//! Confinement of server actions: the `reveals:` clause, and which values
//! and control decisions depend on secret data (`server` columns and
//! `server` tables) where they reach client-visible output.
//!
//! The analysis runs over the checked AST with the checker's side tables
//! (expression types, relational chains, entity operations). A label is the
//! set of secret sources a value or a control decision depends on, each with
//! the span where it was read and whether it flows explicitly (the value is
//! computed from it) or implicitly (a branch, loop, or filter it decides).
//!
//! - **Sources:** a `server` column read (`row.col`, including through
//!   `Viewer.current`); a read of the rows of a `server` table (`.get`,
//!   `.first`, `.count`, `.length`, `.each`, `.get(Component)`, a relational
//!   chain rooted in or joining it); a chain whose `where`, `order`, `join`,
//!   `offset`, or `limit` reads secret data (its rows, order, and count).
//! - **Rows:** a row value carries the label of how it was obtained, which
//!   its id and synced columns share; its `server` columns, and every column
//!   of a `server` table, add their own source when read.
//! - **Propagation:** explicit flow through every operation; implicit flow
//!   from `if`/`unless`/`case`/ternary conditions into both arms and into
//!   assignments under them, and from a loop's bound or condition into its
//!   body; after a `return` under a secret condition, the rest of the
//!   server action or `def` (and the `def`'s result); after a `break` or
//!   `next` under a secret condition, the rest of the loop in every later
//!   iteration. A `def` is analyzed per call with its arguments' labels,
//!   memoized per label signature, to a fixpoint for recursion.
//! - **Sinks:** the action's result (its value and its variant); the values
//!   and the running of `spawn`, `update`, `despawn`, `add`, and `remove` on
//!   synced tables, tags, and components (an `update` of only `server`
//!   columns is a sink only on a table with a `stamped` column, and only
//!   for whether it runs); the row and the running of `Session.create`,
//!   `Session.revoke`, and `Session.revoke_all`; the plaintext of
//!   `Password.verify`.
//! - **Built-in reveal point:** the hash argument of `Password.verify`; its
//!   result carries the label of the control context of the call.

use std::collections::{BTreeMap, BTreeSet, HashMap};

use crate::ast::{self, ColumnModifier, Expr, ExprKind, Stmt, StmtKind};
use crate::diag::{Diagnostic, did_you_mean};
use crate::source::Span;
use crate::tir::*;

/// Where a secret source entered a label, and how it flows.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
struct Prov {
    implicit: bool,
    span: Span,
}

impl Prov {
    fn key(&self) -> (bool, u32, u32, u32) {
        (
            self.implicit,
            self.span.file.0,
            self.span.start,
            self.span.end,
        )
    }
}

/// The secret sources a value or a control decision depends on.
#[derive(Clone, Debug, Default, PartialEq, Eq, Hash)]
struct Label(BTreeMap<SecretSource, Prov>);

impl Label {
    fn source(s: SecretSource, span: Span, implicit: bool) -> Label {
        let mut m = BTreeMap::new();
        m.insert(s, Prov { implicit, span });
        Label(m)
    }

    fn is_empty(&self) -> bool {
        self.0.is_empty()
    }

    /// Adds `o`'s sources; a source keeps its explicit flow over an implicit
    /// one, then its earliest span.
    fn join(&mut self, o: &Label) {
        for (s, p) in &o.0 {
            match self.0.get_mut(s) {
                Some(q) if p.key() < q.key() => *q = *p,
                Some(_) => {}
                None => {
                    self.0.insert(s.clone(), *p);
                }
            }
        }
    }

    fn joined(mut self, o: &Label) -> Label {
        self.join(o);
        self
    }

    /// The same sources, flowing implicitly.
    fn implicit(&self) -> Label {
        Label(
            self.0
                .iter()
                .map(|(s, p)| {
                    (
                        s.clone(),
                        Prov {
                            implicit: true,
                            span: p.span,
                        },
                    )
                })
                .collect(),
        )
    }
}

/// Local variables by block scope.
type Env = Vec<HashMap<String, Label>>;

fn join_env(a: &mut Env, b: &Env) {
    for (sa, sb) in a.iter_mut().zip(b) {
        for (k, v) in sb {
            match sa.get_mut(k) {
                Some(x) => x.join(v),
                None => {
                    sa.insert(k.clone(), v.clone());
                }
            }
        }
    }
}

/// The kind of sink a source reached, for its diagnostic.
#[derive(Clone, Debug)]
enum SinkKind {
    Result,
    Write(String),
    Session(&'static str),
    Plaintext,
}

#[derive(Clone, Debug)]
struct Finding {
    sink_pos: (u32, u32),
    kind: SinkKind,
    prov: Prov,
}

/// One server action's analysis.
struct Flow<'t> {
    tir: &'t TirProgram,
    defs: &'t HashMap<String, &'t ast::DefDecl>,
    reveals: Vec<SecretSource>,
    used: Vec<bool>,
    findings: BTreeMap<SecretSource, Finding>,
    verify: BTreeMap<(u32, u32), (Span, BTreeSet<SecretSource>)>,
    memo: HashMap<(usize, Vec<Label>), Label>,
    in_progress: HashMap<(usize, Vec<Label>), Label>,
    // The function being analyzed: the action body or a `def`.
    env: Env,
    pc: Label,
    exit_taint: Label,
    loop_taints: Vec<Label>,
    def_ret: Label,
    in_def: bool,
    /// The action returns `Unit`: its result carries nothing.
    unit_result: bool,
}

impl<'t> Flow<'t> {
    /// The control context: branch conditions, loop taints, and the taint of
    /// a `return` under a secret condition.
    fn pc_eff(&self) -> Label {
        let mut l = self.pc.clone();
        for t in &self.loop_taints {
            l.join(t);
        }
        l.join(&self.exit_taint);
        l
    }

    // ---- sinks ----

    fn sink(&mut self, at: Span, label: &Label, kind: SinkKind) {
        let mut uncovered_tables = BTreeSet::new();
        let mut uncovered = Vec::new();
        for (s, p) in &label.0 {
            let mut covered = false;
            for (i, r) in self.reveals.iter().enumerate() {
                if r.covers(s) {
                    self.used[i] = true;
                    covered = true;
                }
            }
            if !covered {
                if let SecretSource::Table(t) = s {
                    uncovered_tables.insert(*t);
                }
                uncovered.push((s.clone(), *p));
            }
        }
        for (s, p) in uncovered {
            // An entry naming the table declares its columns too.
            if matches!(&s, SecretSource::Column(t, _) if uncovered_tables.contains(t)) {
                continue;
            }
            let pos = (at.file.0, at.start);
            let better = match self.findings.get(&s) {
                Some(f) => pos < f.sink_pos || (pos == f.sink_pos && p.key() < f.prov.key()),
                None => true,
            };
            if better {
                self.findings.insert(
                    s,
                    Finding {
                        sink_pos: pos,
                        kind: kind.clone(),
                        prov: p,
                    },
                );
            }
        }
    }

    /// A write to `t`: the values it writes and whether it runs.
    fn write_sink(&mut self, at: Span, t: TableRef, values: Label, runs: bool) {
        if self.tir.table_visibility(t) != Visibility::Synced {
            return;
        }
        let mut l = values;
        if runs {
            l.join(&self.pc_eff().implicit());
        }
        let name = self.tir.table_name(t).to_string();
        self.sink(at, &l, SinkKind::Write(name));
    }

    fn session_sink(&mut self, at: Span, f: &'static str, arg: Label) {
        let l = arg.joined(&self.pc_eff().implicit());
        self.sink(at, &l, SinkKind::Session(f));
    }

    // ---- statements ----

    fn block(&mut self, b: &ast::Block) -> Label {
        self.env.push(HashMap::new());
        let mut value = Label::default();
        for (i, s) in b.stmts.iter().enumerate() {
            let v = self.stmt(s);
            if i + 1 == b.stmts.len() {
                value = v;
            }
        }
        self.env.pop();
        value
    }

    fn lookup(&self, name: &str) -> Option<&Label> {
        self.env.iter().rev().find_map(|s| s.get(name))
    }

    fn assign(&mut self, name: &str, l: Label) {
        for s in self.env.iter_mut().rev() {
            if let Some(x) = s.get_mut(name) {
                *x = l;
                return;
            }
        }
        if let Some(s) = self.env.last_mut() {
            s.insert(name.to_string(), l);
        }
    }

    fn bind(&mut self, name: &str, l: Label) {
        if let Some(s) = self.env.last_mut() {
            s.insert(name.to_string(), l);
        }
    }

    /// Runs `body` under `pc ∪ cond` and returns its value; the environment
    /// afterwards joins the one before (the branch may not run).
    fn branch<F: FnOnce(&mut Self) -> Label>(&mut self, cond: &Label, body: F) -> (Label, Env) {
        let saved_env = self.env.clone();
        let saved_pc = self.pc.clone();
        self.pc.join(&cond.implicit());
        let v = body(self);
        self.pc = saved_pc;
        let out = std::mem::replace(&mut self.env, saved_env);
        (v, out)
    }

    /// Runs a loop body to a fixpoint of the environment and the loop's
    /// taint. `bound` evaluates the loop's bound or condition each round.
    fn run_loop<B, F>(&mut self, mut bound: B, mut body: F)
    where
        B: FnMut(&mut Self) -> Label,
        F: FnMut(&mut Self, &Label),
    {
        self.loop_taints.push(Label::default());
        let entry = self.env.clone();
        let mut converged = false;
        for _ in 0..256 {
            let before_env = self.env.clone();
            let before_taint = self.loop_taints.last().cloned().unwrap_or_default();
            let c = bound(self);
            let saved_pc = self.pc.clone();
            self.pc.join(&c.implicit());
            body(self, &c);
            self.pc = saved_pc;
            join_env(&mut self.env, &entry);
            let mut merged = self.env.clone();
            join_env(&mut merged, &before_env);
            self.env = merged;
            let taint = self.loop_taints.last().cloned().unwrap_or_default();
            if self.env == before_env && taint == before_taint {
                converged = true;
                break;
            }
        }
        if !converged {
            // Conservatively widen all locals in scope with every label seen so
            // far and the current control context, then run one final pass so
            // sinks observe the widened labels.
            let mut wide = self.pc_eff().implicit();
            for scope in &self.env {
                for l in scope.values() {
                    wide.join(l);
                }
            }
            for scope in &mut self.env {
                for l in scope.values_mut() {
                    l.join(&wide);
                }
            }
            let c = bound(self);
            let saved_pc = self.pc.clone();
            self.pc.join(&c.implicit());
            body(self, &c);
            self.pc = saved_pc;
        }
        self.loop_taints.pop();
    }

    fn stmt(&mut self, s: &Stmt) -> Label {
        match &s.kind {
            StmtKind::Assign {
                target, op, value, ..
            } => {
                let mut v = self.expr(value);
                v.join(&self.pc_eff().implicit());
                if let ast::AssignTarget::Local(id) = target {
                    if *op != ast::AssignOp::Assign
                        && let Some(old) = self.lookup(&id.name)
                    {
                        v.join(&old.clone());
                    }
                    self.assign(&id.name, v);
                }
                Label::default()
            }
            StmtKind::Return(opt) => {
                let mut v = match opt {
                    Some(e) => self.expr(e),
                    None => Label::default(),
                };
                let pc = self.pc_eff();
                v.join(&pc.implicit());
                if self.in_def {
                    self.def_ret.join(&v);
                } else {
                    self.result_sink(s.span, &v);
                }
                if !pc.is_empty() {
                    self.exit_taint.join(&pc.implicit());
                }
                Label::default()
            }
            StmtKind::Break | StmtKind::Continue | StmtKind::Next => {
                let pc = self.pc_eff();
                if !pc.is_empty()
                    && let Some(t) = self.loop_taints.last_mut()
                {
                    t.join(&pc.implicit());
                }
                Label::default()
            }
            StmtKind::While { cond, body } => {
                self.run_loop(
                    |f| f.expr(cond),
                    |f, _| {
                        f.block(body);
                    },
                );
                Label::default()
            }
            StmtKind::Each {
                collection,
                binding,
                body,
                ..
            } => {
                self.each(collection, &[binding.name.as_str()], body);
                Label::default()
            }
            StmtKind::Every {
                entity,
                components,
                scope,
                with_filters,
                without_filters,
                bindings,
                body,
                ..
            } => {
                let mut rows = Label::default();
                for name in std::iter::once(entity)
                    .chain(components)
                    .chain(with_filters)
                    .chain(without_filters)
                {
                    if let Some(t) = self.table_by_name(&name.name)
                        && self.tir.table_visibility(t) == Visibility::ServerOnly
                    {
                        rows.join(&Label::source(SecretSource::Table(t), s.span, false));
                    }
                }
                if let Some(sc) = scope {
                    let l = self.expr(sc);
                    rows.join(&l);
                }
                let names: Vec<&str> = bindings.iter().map(|b| b.name.as_str()).collect();
                self.run_loop(
                    |_| rows.clone(),
                    |f, c| {
                        f.env.push(HashMap::new());
                        for n in &names {
                            f.bind(n, c.clone());
                        }
                        f.block(body);
                        f.env.pop();
                    },
                );
                Label::default()
            }
            StmtKind::PostfixIf { stmt, cond, .. } => {
                let c = self.expr(cond);
                let (_, env) = self.branch(&c, |f| f.stmt(stmt));
                join_env(&mut self.env, &env);
                Label::default()
            }
            StmtKind::Spawn {
                target,
                args,
                scope,
            } => {
                let t = self.table_by_name(&target.name);
                let mut values = Label::default();
                for a in args {
                    let l = self.expr(&a.value);
                    if let (Some(t), Some(n)) = (t, &a.name)
                        && self.is_server_column(t, &n.name)
                    {
                        continue;
                    }
                    values.join(&l);
                }
                if let Some(sc) = scope {
                    let l = self.expr(sc);
                    values.join(&l);
                }
                if let Some(t) = t {
                    self.write_sink(s.span, t, values, true);
                }
                Label::default()
            }
            StmtKind::Update { target, args } => {
                self.update(s.span, target, args);
                Label::default()
            }
            StmtKind::Despawn { target } => {
                let l = self.expr(target);
                if let Some(t) = self.row_table(target) {
                    self.write_sink(s.span, t, l, true);
                }
                Label::default()
            }
            StmtKind::SetComponent {
                component,
                target,
                args,
            } => {
                self.set_component(s.span, &component.name, target, args);
                Label::default()
            }
            StmtKind::Remove { item, target } | StmtKind::AddTag { tag: item, target } => {
                let l = self.expr(target);
                if let Some(t) = self.table_by_name(&item.name) {
                    self.write_sink(s.span, t, l, true);
                }
                Label::default()
            }
            StmtKind::ClearTag { .. } | StmtKind::Navigate { .. } => Label::default(),
            StmtKind::RunMutation { args, .. } | StmtKind::Element { args, .. } => {
                for a in args {
                    self.expr(&a.value);
                }
                Label::default()
            }
            StmtKind::Expr(e) => self.expr(e),
        }
    }

    fn result_sink(&mut self, at: Span, v: &Label) {
        if self.unit_result {
            return;
        }
        self.sink(at, v, SinkKind::Result);
    }

    /// A loop over the elements of `collection`: the elements carry its
    /// label, and its label decides the body.
    fn each(&mut self, collection: &Expr, bindings: &[&str], body: &ast::Block) {
        let c = self.expr(collection);
        self.run_loop(
            |_| c.clone(),
            |f, c| {
                f.env.push(HashMap::new());
                for n in bindings {
                    f.bind(n, c.clone());
                }
                f.block(body);
                f.env.pop();
            },
        );
    }

    fn update(&mut self, at: Span, target: &Expr, args: &[ast::CallArg]) {
        let row = self.expr(target);
        let t = self.row_table(target);
        let mut values = Label::default();
        let mut synced_col = false;
        for a in args {
            let l = self.expr(&a.value);
            let server = match (t, &a.name) {
                (Some(t), Some(n)) => self.is_server_column(t, &n.name),
                _ => false,
            };
            if !server {
                synced_col = true;
                values.join(&l);
            }
        }
        let Some(t) = t else { return };
        let stamped = self
            .tir
            .table_columns(t)
            .iter()
            .any(|c| c.modifier == ColumnModifier::Stamped);
        if synced_col {
            self.write_sink(at, t, values.joined(&row), true);
        } else if stamped {
            self.write_sink(at, t, row.implicit(), true);
        }
    }

    fn set_component(&mut self, at: Span, comp: &str, target: &Expr, args: &[ast::CallArg]) {
        let row = self.expr(target);
        let t = self.table_by_name(comp);
        let mut values = row;
        for a in args {
            let l = self.expr(&a.value);
            if let (Some(t), Some(n)) = (t, &a.name)
                && self.is_server_column(t, &n.name)
            {
                continue;
            }
            values.join(&l);
        }
        if let Some(t) = t {
            self.write_sink(at, t, values, true);
        }
    }

    // ---- expressions ----

    fn args(&mut self, args: &[ast::CallArg]) -> Label {
        let mut l = Label::default();
        for a in args {
            let v = self.expr(&a.value);
            l.join(&v);
        }
        l
    }

    fn expr(&mut self, e: &Expr) -> Label {
        if let Some(op) = self.tir.entity_ops.get(&e.span).copied() {
            self.entity_op(e, op);
            return Label::default();
        }
        if self.tir.relational_queries.contains_key(&e.span) {
            return self.chain(e.span);
        }
        match &e.kind {
            ExprKind::Int(_)
            | ExprKind::Float(_)
            | ExprKind::Bool(_)
            | ExprKind::Dim(_)
            | ExprKind::Color(_)
            | ExprKind::Const(_)
            | ExprKind::TypeRef(_) => Label::default(),
            ExprKind::Str(parts) => {
                let mut l = Label::default();
                for p in parts {
                    if let ast::StrPart::Expr(x, _) = p {
                        let v = self.expr(x);
                        l.join(&v);
                    }
                }
                l
            }
            ExprKind::List(xs) | ExprKind::Tuple(xs) => {
                let mut l = Label::default();
                for x in xs {
                    let v = self.expr(x);
                    l.join(&v);
                }
                l
            }
            ExprKind::NamedTuple(fs) => {
                let mut l = Label::default();
                for (_, x) in fs {
                    let v = self.expr(x);
                    l.join(&v);
                }
                l
            }
            ExprKind::Var(name) => {
                if let Some(l) = self.lookup(name) {
                    return l.clone();
                }
                if let Some(&d) = self.tir.zero_arg_def_calls.get(&e.span) {
                    return self.call_def(d, &[]);
                }
                Label::default()
            }
            ExprKind::Unary { expr, .. } => self.expr(expr),
            ExprKind::Binary {
                op, left, right, ..
            } => {
                let l = self.expr(left);
                if matches!(op, ast::BinaryOp::And | ast::BinaryOp::Or) {
                    let (r, env) = self.branch(&l, |f| f.expr(right));
                    join_env(&mut self.env, &env);
                    l.joined(&r)
                } else {
                    let r = self.expr(right);
                    l.joined(&r)
                }
            }
            ExprKind::Field { target, field } => self.field(e, target, field),
            ExprKind::MethodCall {
                target,
                method,
                args,
                ..
            } => self.method_call(e, target, method, args),
            ExprKind::MethodBlock {
                target,
                method,
                args,
                params,
                body,
                ..
            } => {
                let mut l = self.expr(target);
                let a = self.args(args);
                l.join(&a);
                let short_circuits = matches!(method.name.as_str(), "any?" | "all?" | "find");
                let mut b_acc = Label::default();
                self.run_loop(
                    |_| l.clone(),
                    |f, c| {
                        f.env.push(HashMap::new());
                        for p in params {
                            f.bind(&p.name, c.clone());
                        }
                        let b = f.expr(body);
                        f.env.pop();
                        b_acc.join(&b);
                        if short_circuits
                            && !b.is_empty()
                            && let Some(t) = f.loop_taints.last_mut()
                        {
                            t.join(&b.implicit());
                        }
                    },
                );
                let decides = matches!(
                    method.name.as_str(),
                    "any?" | "all?" | "filter" | "sort_by" | "find" | "reject" | "count"
                );
                if decides {
                    l.join(&b_acc.implicit());
                } else {
                    l.join(&b_acc);
                }
                l
            }
            ExprKind::Each {
                collection,
                binding,
                body,
                ..
            } => {
                self.each(collection, &[binding.name.as_str()], body);
                Label::default()
            }
            ExprKind::EnumVariant { args, .. }
            | ExprKind::CallAction { args, .. }
            | ExprKind::Ensure { args, .. }
            | ExprKind::Apply { args, .. } => self.args(args),
            ExprKind::Ternary {
                cond,
                then_expr,
                else_expr,
            } => {
                let c = self.expr(cond);
                let (vt, et) = self.branch(&c, |f| f.expr(then_expr));
                let (ve, ee) = self.branch(&c, |f| f.expr(else_expr));
                join_env(&mut self.env, &et);
                join_env(&mut self.env, &ee);
                c.implicit().joined(&vt).joined(&ve)
            }
            ExprKind::Call { callee, args, .. } => {
                if let ExprKind::Var(name) = &callee.kind
                    && self.lookup(name).is_none()
                    && let Some(&d) = self.tir.def_by_name.get(name)
                {
                    let params = &self.tir.defs[d].params;
                    let mut labels = vec![Label::default(); params.len()];
                    for (i, a) in args.iter().enumerate() {
                        let v = self.expr(&a.value);
                        if let Some(n) = &a.name {
                            if let Some(pos) = params.iter().position(|(pn, _)| pn == &n.name) {
                                labels[pos].join(&v);
                            }
                        } else if i < labels.len() {
                            labels[i].join(&v);
                        }
                    }
                    return self.call_def(d, &labels);
                }
                let c = self.expr(callee);
                c.joined(&self.args(args))
            }
            ExprKind::Index { target, index } => {
                let t = self.expr(target);
                t.joined(&self.expr(index))
            }
            ExprKind::Get { bang, entity, id } => {
                let mut l = self.expr(id);
                if let Some(t) = self.table_by_name(&entity.name)
                    && !*bang
                    && self.tir.table_visibility(t) == Visibility::ServerOnly
                {
                    l.join(&Label::source(SecretSource::Table(t), e.span, false));
                }
                l
            }
            ExprKind::Exists(q) | ExprKind::Query(q) => {
                let mut l = Label::default();
                if let Some(t) = self.table_by_name(&q.source.target.name)
                    && self.tir.table_visibility(t) == Visibility::ServerOnly
                {
                    l.join(&Label::source(SecretSource::Table(t), e.span, false));
                }
                l
            }
            ExprKind::If {
                cond,
                then_block,
                else_block,
                ..
            } => {
                let c = self.expr(cond);
                let (vt, et) = self.branch(&c, |f| f.block(then_block));
                let (ve, ee) = match else_block {
                    Some(b) => self.branch(&c, |f| f.block(b)),
                    None => (Label::default(), self.env.clone()),
                };
                join_env(&mut self.env, &et);
                join_env(&mut self.env, &ee);
                c.implicit().joined(&vt).joined(&ve)
            }
            ExprKind::Case {
                subject,
                arms,
                else_block,
            } => {
                let s = self.expr(subject);
                let mut value = s.implicit();
                let mut envs = Vec::new();
                for arm in arms {
                    let (v, env) = self.branch(&s, |f| {
                        f.env.push(HashMap::new());
                        for p in &arm.patterns {
                            for n in pattern_names(p) {
                                f.bind(&n, s.clone());
                            }
                        }
                        let v = f.block(&arm.body);
                        f.env.pop();
                        v
                    });
                    value.join(&v);
                    envs.push(env);
                }
                if let Some(b) = else_block {
                    let (v, env) = self.branch(&s, |f| f.block(b));
                    value.join(&v);
                    envs.push(env);
                }
                for env in &envs {
                    join_env(&mut self.env, env);
                }
                value
            }
            ExprKind::HandlerBlock { .. } | ExprKind::HandlerStmt(_) => Label::default(),
        }
    }

    fn field(&mut self, e: &Expr, target: &Expr, field: &ast::Ident) -> Label {
        if let ExprKind::TypeRef(tn) = &target.kind {
            if tn == "Session" && field.name == "revoke" {
                self.session_sink(e.span, "Session.revoke", Label::default());
            }
            return Label::default();
        }
        let l = self.expr(target);
        match self.row_table(target) {
            Some(t) => l.joined(&self.column_label(t, &field.name, e.span)),
            None => l,
        }
    }

    /// The source a read of `col` on a row of `t` adds.
    fn column_label(&self, t: TableRef, col: &str, span: Span) -> Label {
        let server_table = self.tir.table_visibility(t) == Visibility::ServerOnly;
        let Some(c) = self.tir.table_columns(t).iter().find(|c| c.name == col) else {
            return Label::default();
        };
        if server_table || c.modifier == ColumnModifier::Server {
            Label::source(SecretSource::Column(t, col.to_string()), span, false)
        } else {
            Label::default()
        }
    }

    fn method_call(
        &mut self,
        e: &Expr,
        target: &Expr,
        method: &ast::Ident,
        args: &[ast::CallArg],
    ) -> Label {
        // `m.set(k, v)`, `m.remove(k)`, and `xs.push(x)` change a local in place.
        let mutates_local = matches!(&target.kind, ExprKind::Var(n) if self.lookup(n).is_some())
            && (self.tir.map_mut_ops.contains_key(&e.span) || method.name == "push");
        if mutates_local {
            let a = self.args(args);
            if let ExprKind::Var(name) = &target.kind
                && let Some(old) = self.lookup(name).cloned()
            {
                let l = old.joined(&a).joined(&self.pc_eff().implicit());
                self.assign(name, l);
            }
            return Label::default();
        }
        if let ExprKind::TypeRef(tn) = &target.kind {
            match (tn.as_str(), method.name.as_str()) {
                ("Password", "verify") => {
                    let mut plain = Label::default();
                    let mut hash = Label::default();
                    for (i, a) in args.iter().enumerate() {
                        let v = self.expr(&a.value);
                        match a.name.as_ref().map(|n| n.name.as_str()) {
                            Some("plaintext") => plain.join(&v),
                            Some("hash") => hash.join(&v),
                            Some(_) => {}
                            None if i == 0 => plain.join(&v),
                            None if i == 1 => hash.join(&v),
                            None => {}
                        }
                    }
                    self.sink(e.span, &plain, SinkKind::Plaintext);
                    let mut hash_implicit = Label::default();
                    let mut hash_explicit = BTreeSet::new();
                    for (s, p) in &hash.0 {
                        if p.implicit {
                            hash_implicit.0.insert(s.clone(), *p);
                        } else {
                            hash_explicit.insert(s.clone());
                        }
                    }
                    if !hash_explicit.is_empty() && !self.in_def {
                        let site = self
                            .verify
                            .entry((e.span.file.0, e.span.start))
                            .or_insert_with(|| (e.span, BTreeSet::new()));
                        site.1.extend(hash_explicit);
                    }
                    return self.pc_eff().implicit().joined(&hash_implicit);
                }
                ("Session", f @ ("create" | "revoke" | "revoke_all")) => {
                    let a = self.args(args);
                    let name = match f {
                        "create" => "Session.create",
                        "revoke" => "Session.revoke",
                        _ => "Session.revoke_all",
                    };
                    self.session_sink(e.span, name, a);
                    return Label::default();
                }
                (_, m @ ("get" | "get!")) => {
                    let mut l = self.args(args);
                    if m == "get"
                        && let Some(t) = self.table_by_name(tn)
                        && self.tir.table_visibility(t) == Visibility::ServerOnly
                    {
                        l.join(&Label::source(SecretSource::Table(t), e.span, false));
                    }
                    return l;
                }
                _ => return self.args(args),
            }
        }
        let l = self.expr(target);
        if method.name == "get"
            && self.row_table(target).is_some()
            && let [a] = args
            && let ExprKind::TypeRef(cn) = &a.value.kind
            && let Some(&c) = self.tir.component_by_name.get(cn)
        {
            let comp = TableRef::Component(c);
            if self.tir.table_visibility(comp) == Visibility::ServerOnly {
                return l.joined(&Label::source(SecretSource::Table(comp), e.span, false));
            }
            return l;
        }
        l.joined(&self.args(args))
    }

    fn entity_op(&mut self, e: &Expr, op: EntityOp) {
        match (&e.kind, op) {
            (ExprKind::MethodCall { target, args, .. }, EntityOp::Update { .. }) => {
                self.update(e.span, target, args);
            }
            (ExprKind::MethodCall { target, .. }, EntityOp::AddTag { tag_idx }) => {
                let l = self.expr(target);
                self.write_sink(e.span, TableRef::Tag(tag_idx), l, true);
            }
            (ExprKind::MethodCall { target, args, .. }, EntityOp::AddComponent { comp_idx }) => {
                let comp_args = match args.first().map(|a| &a.value.kind) {
                    Some(ExprKind::Call { args, .. }) => args.as_slice(),
                    _ => &[],
                };
                let name = self.tir.components[comp_idx].name.clone();
                self.set_component(e.span, &name, target, comp_args);
            }
            (
                ExprKind::MethodCall { target, .. },
                EntityOp::RemoveComponent { comp_idx: idx } | EntityOp::RemoveTag { tag_idx: idx },
            ) => {
                let l = self.expr(target);
                let t = match op {
                    EntityOp::RemoveComponent { .. } => TableRef::Component(idx),
                    _ => TableRef::Tag(idx),
                };
                self.write_sink(e.span, t, l, true);
            }
            (
                ExprKind::Field { target, .. } | ExprKind::MethodCall { target, .. },
                EntityOp::Despawn { target_table },
            ) => {
                let l = self.expr(target);
                self.write_sink(e.span, target_table, l, true);
            }
            _ => {}
        }
    }

    /// The label of a relational chain's rows, their order, and its count.
    fn chain(&mut self, span: Span) -> Label {
        let rq = self.tir.relational_queries[&span].clone();
        let mut l = Label::default();
        match &rq.source.kind {
            RelSourceKind::Scope(_) => {}
            RelSourceKind::Entity(i) => {
                let t = TableRef::Entity(*i);
                if self.tir.table_visibility(t) == Visibility::ServerOnly {
                    l.join(&Label::source(SecretSource::Table(t), span, false));
                }
            }
            RelSourceKind::Derive { args, .. } => {
                let a = self.args(args);
                l.join(&a);
            }
        }
        if let Some(sc) = &rq.source.scope {
            let v = self.expr(sc);
            l.join(&v);
        }
        for &f in rq
            .source
            .with_filters
            .iter()
            .chain(&rq.source.without_filters)
        {
            if self.tir.table_visibility(f) == Visibility::ServerOnly {
                l.join(&Label::source(SecretSource::Table(f), span, true));
            }
        }
        for stage in &rq.stages {
            match stage {
                RelStage::Where { params, cond, .. } => {
                    let c = self.with_params(params, &l, |f| f.expr(cond));
                    l.join(&c.implicit());
                }
                RelStage::Any {
                    params,
                    cond: Some(cond),
                    ..
                } => {
                    let c = self.with_params(params, &l, |f| f.expr(cond));
                    l.join(&c.implicit());
                }
                RelStage::Join {
                    target, params, on, ..
                } => {
                    if self.tir.table_visibility(*target) == Visibility::ServerOnly {
                        l.join(&Label::source(SecretSource::Table(*target), span, false));
                    }
                    let c = self.with_params(params, &l, |f| f.expr(on));
                    l.join(&c.implicit());
                }
                RelStage::Order { keys, .. } => {
                    for k in keys {
                        let c = self.with_params(&k.params, &l, |f| f.expr(&k.expr));
                        l.join(&c.implicit());
                    }
                }
                RelStage::Offset { count, .. } | RelStage::Limit { count, .. } => {
                    let c = self.expr(count);
                    l.join(&c.implicit());
                }
                RelStage::Select { params, fields, .. } => {
                    let mut v = Label::default();
                    for (_, x) in fields {
                        let c = self.with_params(params, &l, |f| f.expr(x));
                        v.join(&c);
                    }
                    l.join(&v);
                }
                RelStage::Any { cond: None, .. }
                | RelStage::First { .. }
                | RelStage::Count { .. } => {}
            }
        }
        l
    }

    fn with_params<F: FnOnce(&mut Self) -> Label>(
        &mut self,
        params: &[String],
        row: &Label,
        f: F,
    ) -> Label {
        self.env.push(HashMap::new());
        for p in params {
            self.bind(p, row.clone());
        }
        let v = f(self);
        self.env.pop();
        v
    }

    /// The result label of a call to `def` number `d` with argument labels
    /// `args`.
    fn call_def(&mut self, d: usize, args: &[Label]) -> Label {
        let key = (d, args.to_vec());
        if let Some(l) = self.memo.get(&key) {
            return l.clone();
        }
        if let Some(l) = self.in_progress.get(&key) {
            return l.clone();
        }
        let info = &self.tir.defs[d];
        let Some(decl) = self.defs.get(&info.name).copied() else {
            return args.iter().fold(Label::default(), |a, b| a.joined(b));
        };
        let params: Vec<String> = info.params.iter().map(|(n, _)| n.clone()).collect();
        self.in_progress.insert(key.clone(), Label::default());
        let mut result = Label::default();
        let mut converged = false;
        for _ in 0..256 {
            let saved = (
                std::mem::take(&mut self.env),
                std::mem::take(&mut self.pc),
                std::mem::take(&mut self.exit_taint),
                std::mem::take(&mut self.loop_taints),
                std::mem::take(&mut self.def_ret),
                self.in_def,
            );
            let mut scope = HashMap::new();
            for (n, l) in params.iter().zip(args) {
                scope.insert(n.clone(), l.clone());
            }
            self.env = vec![scope];
            self.in_def = true;
            let v = self.block(&decl.body);
            let r = v.joined(&self.def_ret).joined(&self.exit_taint.implicit());
            (
                self.env,
                self.pc,
                self.exit_taint,
                self.loop_taints,
                self.def_ret,
                self.in_def,
            ) = saved;
            if r == self.in_progress[&key] {
                result = r;
                converged = true;
                break;
            }
            self.in_progress.insert(key.clone(), r.clone());
            result = r;
        }
        if !converged {
            for a in args {
                result.join(a);
            }
        }
        self.in_progress.remove(&key);
        // Only memoize once no outer recursive call is still iterating, so
        // mutual recursion never caches an under-approximated result.
        if self.in_progress.is_empty() {
            self.memo.insert(key, result.clone());
        }
        result
    }

    // ---- types ----

    fn table_by_name(&self, name: &str) -> Option<TableRef> {
        let tir = self.tir;
        tir.scope_by_name
            .get(name)
            .map(|&i| TableRef::Scope(i))
            .or_else(|| tir.entity_by_name.get(name).map(|&i| TableRef::Entity(i)))
            .or_else(|| {
                tir.component_by_name
                    .get(name)
                    .map(|&i| TableRef::Component(i))
            })
            .or_else(|| tir.tag_by_name.get(name).map(|&i| TableRef::Tag(i)))
    }

    /// The table of a row-typed expression.
    fn row_table(&self, e: &Expr) -> Option<TableRef> {
        match self.tir.expr_types.get(&e.span)? {
            Ty::Scope(i) => Some(TableRef::Scope(*i)),
            Ty::Entity(i) => Some(TableRef::Entity(*i)),
            Ty::Component(i) => Some(TableRef::Component(*i)),
            Ty::Id(t) => Some(*t),
            _ => None,
        }
    }

    /// Whether `col` of `t` holds secret data: a `server` column, or any
    /// column of a `server` table.
    fn is_server_column(&self, t: TableRef, col: &str) -> bool {
        self.tir.table_visibility(t) == Visibility::ServerOnly
            || self
                .tir
                .table_columns(t)
                .iter()
                .any(|c| c.name == col && c.modifier == ColumnModifier::Server)
    }
}

/// The names a `case` pattern binds.
fn pattern_names(p: &ast::Pattern) -> Vec<String> {
    let mut out = Vec::new();
    let mut add = |b: &ast::PatternBinding| {
        if let ast::PatternBinding::Ident(id) = b {
            out.push(id.name.clone());
        }
    };
    match &p.kind {
        ast::PatternKind::PreludePayload { binding, .. } => add(binding),
        ast::PatternKind::EnumVariant {
            fields, positional, ..
        } => {
            for (_, b) in fields {
                add(b);
            }
            if let Some(b) = positional {
                add(b);
            }
        }
        _ => {}
    }
    out
}

/// Resolves every server action's `reveals:` entries and reports the name
/// errors of each.
pub(crate) fn check_reveals(tir: &mut TirProgram, errors: &mut Vec<Diagnostic>) {
    let mut resolved_all: Vec<(usize, Vec<SecretSource>)> = Vec::new();
    for item in &tir.ast.items {
        let ast::ItemKind::ServerAction(a) = &item.kind else {
            continue;
        };
        let Some(&idx) = tir.server_action_by_name.get(&a.name.name) else {
            continue;
        };
        let Some(clause) = &a.reveals else { continue };
        let mut resolved: Vec<SecretSource> = Vec::new();
        let mut seen: Vec<(SecretSource, Span)> = Vec::new();
        for entry in &clause.entries {
            let Some(src) = resolve_entry(tir, entry, errors) else {
                continue;
            };
            if seen.iter().any(|(s, _)| *s == src) {
                errors.push(
                    Diagnostic::new(
                        format!("duplicate `reveals:` entry `{}`", entry.text()),
                        entry.span,
                    )
                    .label("remove the repeated entry"),
                );
                continue;
            }
            seen.push((src.clone(), entry.span));
            resolved.push(src);
        }
        for (src, span) in &seen {
            if let SecretSource::Column(t, c) = src
                && resolved.contains(&SecretSource::Table(*t))
            {
                let table = tir.table_name(*t).to_string();
                errors.push(
                    Diagnostic::new(
                        format!("`reveals:` entry `{table}` also names `{table}.{c}`"),
                        *span,
                    )
                    .label(format!(
                        "`{table}` covers every column of `{table}`; remove `{table}.{c}`"
                    )),
                );
            }
        }
        resolved_all.push((idx, resolved));
    }
    for (idx, resolved) in resolved_all {
        tir.server_actions[idx].reveals = resolved;
    }
}

/// The secret source an entry names, or `None` after reporting why it names
/// none.
fn resolve_entry(
    tir: &TirProgram,
    entry: &ast::RevealEntry,
    errors: &mut Vec<Diagnostic>,
) -> Option<SecretSource> {
    let tables: Vec<(&str, TableRef)> = tir
        .scopes
        .iter()
        .enumerate()
        .map(|(i, s)| (s.name.as_str(), TableRef::Scope(i)))
        .chain(
            tir.entities
                .iter()
                .enumerate()
                .map(|(i, s)| (s.name.as_str(), TableRef::Entity(i))),
        )
        .chain(
            tir.components
                .iter()
                .enumerate()
                .map(|(i, s)| (s.name.as_str(), TableRef::Component(i))),
        )
        .chain(
            tir.tags
                .iter()
                .enumerate()
                .map(|(i, s)| (s.name.as_str(), TableRef::Tag(i))),
        )
        .collect();
    let unknown = |hint: Option<String>| {
        Diagnostic::new(
            format!("unknown `reveals:` entry `{}`", entry.text()),
            entry.span,
        )
        .label(hint.unwrap_or_else(|| {
            "name a `server` column as `Table.column` or a `server` table as `Table`".into()
        }))
    };
    let Some(&(_, t)) = tables.iter().find(|(n, _)| *n == entry.table.name) else {
        let hint =
            did_you_mean(&entry.table.name, tables.iter().map(|(n, _)| *n), 2).map(
                |s| match &entry.column {
                    Some(c) => format!("did you mean `{s}.{}`?", c.name),
                    None => format!("did you mean `{s}`?"),
                },
            );
        errors.push(unknown(hint));
        return None;
    };
    let server_table = tir.table_visibility(t) == Visibility::ServerOnly;
    let not_server = || {
        Diagnostic::new(
            format!(
                "`reveals:` entry `{}` is not a `server` column or table",
                entry.text()
            ),
            entry.span,
        )
        .label("only `server` columns and `server` tables need declaring")
    };
    match &entry.column {
        None => {
            if server_table {
                Some(SecretSource::Table(t))
            } else {
                errors.push(not_server());
                None
            }
        }
        Some(c) => {
            let cols = tir.table_columns(t);
            let Some(col) = cols.iter().find(|x| x.name == c.name) else {
                let hint = did_you_mean(&c.name, cols.iter().map(|x| x.name.as_str()), 2)
                    .map(|s| format!("did you mean `{}.{s}`?", entry.table.name));
                errors.push(unknown(hint));
                return None;
            };
            if server_table || col.modifier == ColumnModifier::Server {
                Some(SecretSource::Column(t, c.name.clone()))
            } else {
                errors.push(not_server());
                None
            }
        }
    }
}

/// Runs the flow analysis over every server action: reports each secret
/// source that reaches a sink undeclared, and each unused `reveals:` entry,
/// and records each action's `Password.verify` reveal points.
pub(crate) fn check_flows(tir: &mut TirProgram, errors: &mut Vec<Diagnostic>) {
    let results: Vec<(usize, Vec<Vec<SecretSource>>)> = {
        let tir_ref: &TirProgram = tir;
        let mut defs: HashMap<String, &ast::DefDecl> = HashMap::new();
        for item in &tir_ref.ast.items {
            if let ast::ItemKind::Def(d) = &item.kind {
                defs.insert(d.name.name.clone(), d);
            }
        }
        let mut results: Vec<(usize, Vec<Vec<SecretSource>>)> = Vec::new();
        for item in &tir_ref.ast.items {
            let ast::ItemKind::ServerAction(a) = &item.kind else {
                continue;
            };
            let Some(&idx) = tir_ref.server_action_by_name.get(&a.name.name) else {
                continue;
            };
            let info = &tir_ref.server_actions[idx];
            let mut flow = Flow {
                tir: tir_ref,
                defs: &defs,
                reveals: info.reveals.clone(),
                used: vec![false; info.reveals.len()],
                findings: BTreeMap::new(),
                verify: BTreeMap::new(),
                memo: HashMap::new(),
                in_progress: HashMap::new(),
                env: vec![HashMap::new()],
                pc: Label::default(),
                exit_taint: Label::default(),
                loop_taints: Vec::new(),
                def_ret: Label::default(),
                in_def: false,
                unit_result: info.ret == Ty::Unit,
            };
            for (n, _) in &info.params {
                flow.bind(n, Label::default());
            }
            let v = flow.block(&a.body);
            let at = a.body.stmts.last().map(|s| s.span).unwrap_or(a.body.span);
            let l = v.joined(&flow.pc_eff().implicit());
            flow.result_sink(at, &l);
            let action = &a.name.name;
            let mut found: Vec<(&SecretSource, &Finding)> = flow.findings.iter().collect();
            found.sort_by_key(|(s, f)| (f.sink_pos, f.prov.key(), (*s).clone()));
            for (s, f) in found {
                let name = s.display(tir_ref);
                let decides = f.prov.implicit;
                let msg = match (&f.kind, decides) {
                    (SinkKind::Result, false) => {
                        format!("`{name}` reaches the result of server action `{action}`")
                    }
                    (SinkKind::Result, true) => {
                        format!("`{name}` decides the result of server action `{action}`")
                    }
                    (SinkKind::Write(t), false) => {
                        format!("`{name}` reaches a write to `{t}` in server action `{action}`")
                    }
                    (SinkKind::Write(t), true) => {
                        format!("`{name}` decides whether server action `{action}` writes `{t}`")
                    }
                    (SinkKind::Session(fname), false) => {
                        format!(
                            "`{name}` reaches the argument of `{fname}` in server action `{action}`"
                        )
                    }
                    (SinkKind::Session(fname), true) => {
                        format!("`{name}` decides whether server action `{action}` calls `{fname}`")
                    }
                    (SinkKind::Plaintext, _) => format!(
                        "`{name}` reaches the plaintext of `Password.verify` in server action `{action}`"
                    ),
                };
                errors.push(Diagnostic::new(msg, f.prov.span).label(format!(
                    "declare it with `reveals: [{name}]` on `{action}`, or remove the flow"
                )));
            }
            if let Some(clause) = &a.reveals {
                for (entry, used) in clause.entries.iter().zip(&flow.used) {
                    if !used {
                        errors.push(
                            Diagnostic::new(
                                format!(
                                    "`reveals:` entry `{}` is not used by server action `{action}`",
                                    entry.text()
                                ),
                                entry.span,
                            )
                            .label("no flow in the action reveals it; remove the entry"),
                        );
                    }
                }
            }
            results.push((
                idx,
                flow.verify
                    .values()
                    .map(|(_, v)| v.iter().cloned().collect())
                    .collect(),
            ));
        }
        results
    };
    for (idx, v) in results {
        tir.server_actions[idx].verify_reveals = v;
    }
}

/// The `server` data each policy question reads, by target and action:
/// `server` columns of synced tables as `Table.column`, then `server` tables
/// by name, each group sorted. Questions that read none are left out.
pub(crate) fn policy_reveal_points(tir: &TirProgram) -> Vec<(String, Vec<String>)> {
    let mut targets: Vec<(String, &ast::PolicyDecl)> = tir
        .policies
        .iter()
        .map(|(t, decl)| {
            let name = match *t {
                PolicyTarget::Scope(i) => tir.scopes[i].name.clone(),
                PolicyTarget::Entity(i) => tir.entities[i].name.clone(),
                PolicyTarget::Component(i) => tir.components[i].name.clone(),
                PolicyTarget::Tag(i) => tir.tags[i].name.clone(),
                PolicyTarget::Query(i) => tir.queries[i].name.clone(),
                PolicyTarget::ServerAction(i) => tir.server_actions[i].name.clone(),
            };
            (name, decl)
        })
        .collect();
    targets.sort_by(|a, b| a.0.cmp(&b.0));
    let mut reader = PolicyReader {
        tir,
        memo: HashMap::new(),
        stack: Vec::new(),
    };
    let mut out = Vec::new();
    for (name, decl) in targets {
        for action in [
            ast::PolicyAction::Read,
            ast::PolicyAction::Insert,
            ast::PolicyAction::Update,
            ast::PolicyAction::Delete,
            ast::PolicyAction::Call,
        ] {
            let mut reads = PolicyReads::default();
            for rule in decl.rules.iter().filter(|r| r.actions.contains(&action)) {
                if let Some(c) = &rule.condition {
                    reader.expr(c, &mut reads);
                }
            }
            if reads.columns.is_empty() && reads.tables.is_empty() {
                continue;
            }
            let list: Vec<String> = reads.columns.into_iter().chain(reads.tables).collect();
            out.push((
                format!("{name}.{}", crate::policy_sql::action_name(action)),
                list,
            ));
        }
    }
    out
}

#[derive(Clone, Default)]
struct PolicyReads {
    columns: BTreeSet<String>,
    tables: BTreeSet<String>,
}

impl PolicyReads {
    fn extend(&mut self, o: &PolicyReads) {
        self.columns.extend(o.columns.iter().cloned());
        self.tables.extend(o.tables.iter().cloned());
    }
}

/// Collects the `server` data policy rule bodies read, through the
/// predicates they call.
struct PolicyReader<'t> {
    tir: &'t TirProgram,
    memo: HashMap<usize, PolicyReads>,
    stack: Vec<usize>,
}

impl PolicyReader<'_> {
    fn table(&self, t: TableRef, out: &mut PolicyReads) {
        if self.tir.table_visibility(t) == Visibility::ServerOnly {
            out.tables.insert(self.tir.table_name(t).to_string());
        }
    }

    fn row_table(&self, x: &Expr) -> Option<TableRef> {
        match self.tir.expr_types.get(&x.span)? {
            Ty::Scope(i) => Some(TableRef::Scope(*i)),
            Ty::Entity(i) => Some(TableRef::Entity(*i)),
            Ty::Component(i) => Some(TableRef::Component(*i)),
            _ => None,
        }
    }

    fn predicate(&mut self, p: usize, out: &mut PolicyReads) {
        if let Some(r) = self.memo.get(&p) {
            out.extend(r);
            return;
        }
        if self.stack.contains(&p) {
            return;
        }
        let tir = self.tir;
        let name = &tir.predicates[p].name;
        let Some(decl) = tir.ast.items.iter().find_map(|i| match &i.kind {
            ast::ItemKind::Predicate(d) if d.name.name == *name => Some(d),
            _ => None,
        }) else {
            return;
        };
        self.stack.push(p);
        let mut r = PolicyReads::default();
        self.block(&decl.body, &mut r);
        self.stack.pop();
        out.extend(&r);
        self.memo.insert(p, r);
    }

    fn block(&mut self, b: &ast::Block, out: &mut PolicyReads) {
        for s in &b.stmts {
            self.stmt(s, out);
        }
    }

    fn stmt(&mut self, s: &Stmt, out: &mut PolicyReads) {
        match &s.kind {
            StmtKind::Expr(e) | StmtKind::Assign { value: e, .. } | StmtKind::Return(Some(e)) => {
                self.expr(e, out)
            }
            StmtKind::PostfixIf { stmt, cond, .. } => {
                self.expr(cond, out);
                self.stmt(stmt, out);
            }
            StmtKind::While { cond, body } => {
                self.expr(cond, out);
                self.block(body, out);
            }
            StmtKind::Each {
                collection, body, ..
            } => {
                self.expr(collection, out);
                self.block(body, out);
            }
            StmtKind::Every {
                entity,
                components,
                scope,
                with_filters,
                without_filters,
                body,
                ..
            } => {
                for name in std::iter::once(entity)
                    .chain(components)
                    .chain(with_filters)
                    .chain(without_filters)
                {
                    if let Some(&i) = self.tir.entity_by_name.get(&name.name) {
                        self.table(TableRef::Entity(i), out);
                    } else if let Some(&i) = self.tir.component_by_name.get(&name.name) {
                        self.table(TableRef::Component(i), out);
                    }
                }
                if let Some(sc) = scope {
                    self.expr(sc, out);
                }
                self.block(body, out);
            }
            _ => {}
        }
    }

    fn chain(&mut self, rq: &RelationalQuery, out: &mut PolicyReads) {
        match &rq.source.kind {
            RelSourceKind::Entity(i) => self.table(TableRef::Entity(*i), out),
            RelSourceKind::Scope(_) => {}
            RelSourceKind::Derive { args, .. } => {
                for a in args {
                    self.expr(&a.value, out);
                }
            }
        }
        for &f in rq
            .source
            .with_filters
            .iter()
            .chain(&rq.source.without_filters)
        {
            self.table(f, out);
        }
        if let Some(sc) = &rq.source.scope {
            self.expr(sc, out);
        }
        for st in &rq.stages {
            match st {
                RelStage::Where { cond, .. }
                | RelStage::Any {
                    cond: Some(cond), ..
                } => self.expr(cond, out),
                RelStage::Join { target, on, .. } => {
                    self.table(*target, out);
                    self.expr(on, out);
                }
                RelStage::Order { keys, .. } => {
                    for k in keys {
                        self.expr(&k.expr, out);
                    }
                }
                RelStage::Offset { count, .. } | RelStage::Limit { count, .. } => {
                    self.expr(count, out)
                }
                RelStage::Select { fields, .. } => {
                    for (_, x) in fields {
                        self.expr(x, out);
                    }
                }
                RelStage::Any { cond: None, .. }
                | RelStage::First { .. }
                | RelStage::Count { .. } => {}
            }
        }
    }

    fn expr(&mut self, e: &Expr, out: &mut PolicyReads) {
        let tir = self.tir;
        if let Some(rq) = tir.relational_queries.get(&e.span) {
            self.chain(rq, out);
            return;
        }
        match &e.kind {
            ExprKind::Var(_) => {
                if let Some(&p) = tir.zero_arg_predicate_calls.get(&e.span) {
                    self.predicate(p, out);
                }
            }
            ExprKind::Field { target, field } => {
                if let Some(t) = self.row_table(target)
                    && let Some(c) = tir.table_columns(t).iter().find(|c| c.name == field.name)
                {
                    if tir.table_visibility(t) == Visibility::ServerOnly {
                        self.table(t, out);
                    } else if c.modifier == ColumnModifier::Server {
                        out.columns
                            .insert(format!("{}.{}", tir.table_name(t), c.name));
                    }
                }
                self.expr(target, out);
            }
            ExprKind::MethodCall {
                target,
                method,
                args,
                ..
            } => {
                if let ExprKind::TypeRef(tn) = &target.kind
                    && matches!(method.name.as_str(), "get" | "get!")
                {
                    if let Some(&i) = tir.entity_by_name.get(tn) {
                        self.table(TableRef::Entity(i), out);
                    } else if let Some(&i) = tir.scope_by_name.get(tn) {
                        self.table(TableRef::Scope(i), out);
                    }
                } else if method.name == "get"
                    && self.row_table(target).is_some()
                    && let [a] = args.as_slice()
                    && let ExprKind::TypeRef(cn) = &a.value.kind
                    && let Some(&c) = tir.component_by_name.get(cn)
                {
                    self.table(TableRef::Component(c), out);
                }
                self.expr(target, out);
                for a in args {
                    self.expr(&a.value, out);
                }
            }
            ExprKind::Each {
                collection, body, ..
            } => {
                self.expr(collection, out);
                self.block(body, out);
            }
            ExprKind::Call { callee, args, .. } => {
                if let ExprKind::Var(n) = &callee.kind
                    && let Some(&p) = tir.predicate_by_name.get(n)
                {
                    self.predicate(p, out);
                }
                for a in args {
                    self.expr(&a.value, out);
                }
            }
            ExprKind::MethodBlock {
                target, args, body, ..
            } => {
                self.expr(target, out);
                for a in args {
                    self.expr(&a.value, out);
                }
                self.expr(body, out);
            }
            ExprKind::Get { entity, id, .. } => {
                if let Some(&i) = tir.entity_by_name.get(&entity.name) {
                    self.table(TableRef::Entity(i), out);
                }
                self.expr(id, out);
            }
            ExprKind::Unary { expr, .. } => self.expr(expr, out),
            ExprKind::Binary { left, right, .. }
            | ExprKind::Index {
                target: left,
                index: right,
            } => {
                self.expr(left, out);
                self.expr(right, out);
            }
            ExprKind::Ternary {
                cond,
                then_expr,
                else_expr,
            } => {
                self.expr(cond, out);
                self.expr(then_expr, out);
                self.expr(else_expr, out);
            }
            ExprKind::List(xs) | ExprKind::Tuple(xs) => {
                for x in xs {
                    self.expr(x, out);
                }
            }
            ExprKind::NamedTuple(fs) => {
                for (_, x) in fs {
                    self.expr(x, out);
                }
            }
            ExprKind::EnumVariant { args, .. } => {
                for a in args {
                    self.expr(&a.value, out);
                }
            }
            ExprKind::Str(parts) => {
                for p in parts {
                    if let ast::StrPart::Expr(x, _) = p {
                        self.expr(x, out);
                    }
                }
            }
            ExprKind::If {
                cond,
                then_block,
                else_block,
                ..
            } => {
                self.expr(cond, out);
                self.block(then_block, out);
                if let Some(b) = else_block {
                    self.block(b, out);
                }
            }
            ExprKind::Case {
                subject,
                arms,
                else_block,
            } => {
                self.expr(subject, out);
                for a in arms {
                    self.block(&a.body, out);
                }
                if let Some(b) = else_block {
                    self.block(b, out);
                }
            }
            _ => {}
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn policy_reader_finds_server_get_and_loop_reads() {
        let src = r#"
server entity Secret
  code: String
end

synced entity Doc
  title: String
  server sec_id: Option<Id<Secret>> = None
  server flag: Bool = false
end

predicate check_doc(d: Doc) -> Bool
  found = false
  case d.sec_id
  when Some(sid)
    case Secret.get(sid)
    when Some(_)
      found = true
    when None
    end
  when None
  end
  xs = [1]
  xs.each do |_x|
    if d.flag
      found = true
    end
  end
  found
end

policy Doc
  allow Action::Read, for: Public do |d|
    check_doc(d)
  end
end
"#;
        let prog = crate::parser::parse(crate::source::FileId(0), src).expect("parse");
        let tir = crate::check::check(prog).unwrap_or_else(|e| panic!("check: {e:?}"));
        let pts = policy_reveal_points(&tir);
        let reads = pts
            .iter()
            .find(|(k, _)| k == "Doc.read")
            .map(|(_, v)| v.clone())
            .expect("Doc.read reveal points");
        assert!(
            reads.contains(&"Secret".to_string()),
            "expected Secret from Secret.get in {reads:?}"
        );
        assert!(
            reads.contains(&"Doc.flag".to_string()),
            "expected Doc.flag from .each body in {reads:?}"
        );
    }
}
