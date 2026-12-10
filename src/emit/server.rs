//! The plan-driven server: the viewer statement, route loads, the mutation
//! statement sequence, and transaction memory (held row images and policy
//! answers) for mutation and server action bodies.

use std::collections::{BTreeSet, HashMap};

use super::js::JsEmitter;
use super::nir_js::{FxCtx, WriteBind};
use crate::ast::{PolicyAction, StorageTier};
use crate::nir::{
    CountNode, Effect, Expr, ExprKind, FnId, Function, LocalId, Op, OwnerKind, Stmt, WriteKind,
};
use crate::policy_sql::{self, Bind, SqlB, Term, Translator, action_name, deps, is_pure};
use crate::rir::{RouteSliceKind, SliceBind, SliceScopeBinding, sql_table_name};
use crate::sql_predicate::SqlVal;
use crate::sqlterm::{self, B, Label, Proj, Select, WherePart};
use crate::tir::{TableRef, Ty};

/// A policy question's table part: a scope's rules or a table's own rules.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum QTable {
    /// A scope's question (scopes have no parent).
    Scope(usize),
    /// The table's own rules (entity, tag, component).
    Own(TableRef),
}

/// A question in the form a statement asks it.
#[derive(Clone, Debug)]
pub(super) enum KeyQ {
    Sql(SqlB),
    Mixed(policy_sql::MixedQ),
}

/// The row a question is about, by the local that holds it.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum SubjSym {
    Row(LocalId),
    ScopeOf(LocalId),
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct QKey {
    pub q: QTable,
    pub action: PolicyAction,
    pub subj: SubjSym,
}

/// A policy answer known at this point of a body.
#[derive(Clone, Debug)]
pub struct Answer {
    pub key: QKey,
    pub js: String,
    /// Tables the answer reads (SQL names); a write to one invalidates it.
    pub tables: BTreeSet<String>,
    /// The subject's table and the subject columns the answer reads.
    pub subj_table: String,
    pub subj_cols: BTreeSet<String>,
}

/// A row image the transaction holds, by the local that names its id.
#[derive(Clone, Debug)]
pub struct Held {
    pub local: LocalId,
    pub table: TableRef,
    pub var: String,
}

/// Transaction memory of the body being printed.
#[derive(Clone, Debug, Default)]
pub struct TxState {
    /// Mutation bodies check policies; server action bodies do not.
    pub mutation: bool,
    pub held: Vec<Held>,
    pub answers: Vec<Answer>,
    /// Write questions to fuse into each row local's fetch.
    pub plans: HashMap<LocalId, Vec<QKey>>,
    /// Defining expressions of single-assignment locals.
    pub defs: HashMap<LocalId, Expr>,
    /// The local a `Let` is binding while its value prints.
    pub binding: Option<LocalId>,
    /// The write prints as a statement (its held image is visible afterwards).
    pub stmt_write: bool,
    pub next: usize,
    /// Variables declared at the top of the body (held images).
    pub decls: Vec<String>,
}

/// What a write operand names.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Sym {
    Local(LocalId),
    ScopeOf(LocalId),
    Unknown,
}

fn peel(defs: &HashMap<LocalId, Expr>, e: &Expr) -> Sym {
    match &e.kind {
        ExprKind::Local(l) => match defs.get(l).map(|d| &d.kind) {
            Some(ExprKind::Local(_)) | Some(ExprKind::Op(Op::RowId | Op::RowScope, _)) => {
                peel(defs, &defs[l])
            }
            _ => Sym::Local(*l),
        },
        ExprKind::Op(Op::RowId, xs) if xs.len() == 1 => peel(defs, &xs[0]),
        ExprKind::Op(Op::RowScope, xs) if xs.len() == 1 => match peel(defs, &xs[0]) {
            Sym::Local(l) => Sym::ScopeOf(l),
            _ => Sym::Unknown,
        },
        _ => Sym::Unknown,
    }
}

fn collect_defs(f: &Function, stmts: &[Stmt], out: &mut HashMap<LocalId, Expr>) {
    for s in stmts {
        match s {
            Stmt::Let(l, e) if !f.locals[*l].mutable => {
                out.insert(*l, e.clone());
            }
            Stmt::If(_, a, b) => {
                collect_defs(f, a, out);
                collect_defs(f, b, out);
            }
            Stmt::Switch { arms, default, .. } => {
                for a in arms {
                    collect_defs(f, &a.body, out);
                }
                if let Some(d) = default {
                    collect_defs(f, d, out);
                }
            }
            Stmt::For { body, .. } | Stmt::While(_, body, _) => collect_defs(f, body, out),
            _ => {}
        }
    }
}

fn visit_exprs(stmts: &[Stmt], fx: &mut dyn FnMut(&Expr)) {
    fn expr(e: &Expr, fx: &mut dyn FnMut(&Expr)) {
        fx(e);
        match &e.kind {
            ExprKind::Op(_, xs) | ExprKind::Call(_, xs) | ExprKind::Effect(_, xs) => {
                for x in xs {
                    expr(x, fx);
                }
            }
            ExprKind::And(a, b) | ExprKind::Or(a, b) => {
                expr(a, fx);
                expr(b, fx);
            }
            ExprKind::Cond(a, b, c) => {
                expr(a, fx);
                expr(b, fx);
                expr(c, fx);
            }
            _ => {}
        }
    }
    for s in stmts {
        match s {
            Stmt::Let(_, e)
            | Stmt::Assign(_, e)
            | Stmt::Expr(e)
            | Stmt::Return(Some(e))
            | Stmt::ReturnCommit(e) => expr(e, fx),
            Stmt::If(c, a, b) => {
                expr(c, fx);
                visit_exprs(a, fx);
                visit_exprs(b, fx);
            }
            Stmt::Switch { arms, default, .. } => {
                for a in arms {
                    visit_exprs(&a.body, fx);
                }
                if let Some(d) = default {
                    visit_exprs(d, fx);
                }
            }
            Stmt::For { list, body, .. } => {
                expr(list, fx);
                visit_exprs(body, fx);
            }
            Stmt::While(c, body, _) => {
                expr(c, fx);
                visit_exprs(body, fx);
            }
            Stmt::ListPush { value, .. } => expr(value, fx),
            Stmt::MapSet { key, value, .. } => {
                expr(key, fx);
                expr(value, fx);
            }
            Stmt::MapRemove { key, .. } => expr(key, fx),
            _ => {}
        }
    }
}

/// The SQL tables a list of statements writes.
pub fn written_tables(tir: &crate::tir::TirProgram, stmts: &[Stmt]) -> BTreeSet<String> {
    let mut out = BTreeSet::new();
    visit_exprs(stmts, &mut |e| {
        if let ExprKind::Effect(Effect::RowWrite { table, kind, .. }, _) = &e.kind {
            out.insert(sql_table_name(tir.table_name(*table)));
            if *kind == WriteKind::Delete {
                for (child, _) in cascade_children(tir, *table) {
                    out.insert(sql_table_name(tir.table_name(child)));
                }
            }
        }
    });
    out
}

/// The synced entity tables whose rows a delete of `t` cascades to, each with
/// the column referencing its parent, depth-first.
pub fn cascade_children(tir: &crate::tir::TirProgram, t: TableRef) -> Vec<(TableRef, String)> {
    let mut out = Vec::new();
    for (e, ent) in tir.entities.iter().enumerate() {
        if ent.tier != StorageTier::Synced {
            continue;
        }
        let child = TableRef::Entity(e);
        if child == t {
            continue;
        }
        if let (TableRef::Scope(s), Some(es)) = (t, ent.scope)
            && s == es
        {
            out.push((child, "_scope".to_string()));
        }
        for c in &ent.columns {
            let refs = match &c.ty {
                Ty::Entity(i) => TableRef::Entity(*i) == t,
                Ty::Scope(i) => TableRef::Scope(*i) == t,
                Ty::Id(tr) => *tr == t,
                _ => false,
            };
            if refs {
                out.push((child, c.name.clone()));
            }
        }
    }
    out
}

impl<'a> JsEmitter<'a> {
    /// Starts recording statements for an owner (table mode).
    pub fn begin_owner(&mut self, kind: OwnerKind, name: &str) {
        if let Some(r) = self.stmts.as_mut() {
            r.begin(kind, name);
        }
    }

    pub fn end_owner(&mut self) {
        if let Some(r) = self.stmts.as_mut() {
            r.end();
        }
    }

    /// Opens a count-tree frame for a branch or loop body.
    pub fn cf_push(&mut self) {
        if let Some(r) = self.stmts.as_mut() {
            r.push_frame();
        }
    }

    pub fn cf_pop(&mut self) -> CountNode {
        match self.stmts.as_mut() {
            Some(r) => r.pop_frame(),
            None => CountNode::Seq(Vec::new()),
        }
    }

    pub fn cf_node(&mut self, n: CountNode) {
        if let Some(r) = self.stmts.as_mut() {
            r.push_node(n);
        }
    }

    /// Records that the code being printed may run the general definition
    /// of `table`'s policy (its policy statements) once, deciding `actions`
    /// row by row.
    pub fn count_policy_call(&mut self, table: &str, actions: &[PolicyAction]) {
        self.record_general(table, actions);
        self.cf_node(CountNode::Alt(vec![
            CountNode::Seq(Vec::new()),
            CountNode::Call(OwnerKind::Policy, table.to_string()),
        ]));
    }

    /// Records the questions the server decides with the general definition
    /// of `table`'s policy.
    pub fn record_general(&mut self, table: &str, actions: &[PolicyAction]) {
        if let Some(r) = self.stmts.as_mut() {
            for a in actions {
                let k = (table.to_string(), *a);
                if !r.general.contains(&k) {
                    r.general.push(k);
                }
            }
        }
    }

    /// Whether `e` is the viewer's row (`Viewer.current`'s payload).
    pub fn is_viewer_row(&self, e: &Expr) -> bool {
        let Some(tx) = self.tx.as_ref() else {
            return false;
        };
        let mut e = e;
        for _ in 0..16 {
            match &e.kind {
                ExprKind::Local(l) => match tx.defs.get(l) {
                    Some(d) => e = d,
                    None => return false,
                },
                ExprKind::Op(Op::OptPayload, xs) if xs.len() == 1 => e = &xs[0],
                ExprKind::Effect(Effect::ViewerCurrent | Effect::ViewerRequired, _) => return true,
                _ => return false,
            }
        }
        false
    }

    /// Records a server action's transaction bookkeeping node (no-op for
    /// other owners).
    pub fn cf_action(&mut self, n: CountNode) {
        if let Some(r) = self.stmts.as_mut()
            && matches!(
                r.owner_kind(),
                Some(OwnerKind::ServerAction | OwnerKind::Def)
            )
        {
            r.push_node(n);
        }
    }

    /// Replaces each `__host.sql.<method>("text"` in hand-written server code
    /// with its statement-table id.
    pub fn subst_sql(&mut self, js: &str) -> String {
        let mut out = String::with_capacity(js.len());
        let mut rest = js;
        while let Some(pos) = rest.find("__host.sql.") {
            out.push_str(&rest[..pos]);
            let after = &rest[pos + "__host.sql.".len()..];
            let Some(paren) = after.find('(') else {
                out.push_str(&rest[pos..]);
                rest = "";
                break;
            };
            let method = &after[..paren];
            let inner = &after[paren + 1..];
            let trimmed = inner.trim_start();
            if !["get", "all", "run", "exec"].contains(&method) || !trimmed.starts_with('"') {
                out.push_str(&rest[pos..pos + "__host.sql.".len() + paren + 1]);
                rest = inner;
                continue;
            }
            let lit = &trimmed[1..];
            let end = lit.find('"').expect("statement literal");
            let text = &lit[..end];
            let ph = self.stmt(sqlterm::Stmt::fixed(text));
            out.push_str(&format!("__host.sql.{method}({ph}"));
            rest = &lit[end + 1..];
        }
        out.push_str(rest);
        out
    }

    /// The JavaScript value of a policy bind parameter; `img` names the
    /// subject image.
    pub fn bind_js(&self, b: &Bind, img: &str) -> String {
        match b {
            Bind::ViewerId => "(__viewer ? __viewer.id : null)".into(),
            Bind::ViewerCol(c, ty) => format!(
                "(__viewer ? {} : null)",
                JsEmitter::sql_bind_expr(ty, &format!("__viewer.user.{c}"))
            ),
            Bind::Const(i, ty) => JsEmitter::sql_bind_expr(ty, &self.tir.consts[*i].name),
            Bind::Img(c, ty) => JsEmitter::sql_bind_expr(ty, &format!("{img}.{c}")),
        }
    }

    /// The JavaScript values of a statement's binds in text order:
    /// parameter `i` is `params[i]`; image columns are fields of `img`, a row
    /// image of `img_table`.
    pub fn binds_js(
        &self,
        stmt: &sqlterm::Stmt,
        params: &[String],
        img: &str,
        img_table: Option<TableRef>,
    ) -> Vec<String> {
        let cols = img_table.map(|t| self.row_cols(t)).unwrap_or_default();
        let ty_of = |c: &str| {
            cols.iter()
                .find(|(n, _)| n == c)
                .map(|(_, t)| t.clone())
                .unwrap_or(Ty::String)
        };
        stmt.binds()
            .iter()
            .map(|b| match b {
                sqlterm::Bind::Param(i) => params[*i].clone(),
                b => self.bind_js(&b.policy_bind(&ty_of).expect("a policy bind"), img),
            })
            .collect()
    }

    pub(super) fn slice_bind_js(&self, b: &SliceBind, scope_js: &str) -> String {
        match b {
            SliceBind::PkParam(p) => format!("matched.params[{p:?}]"),
            SliceBind::Scope => scope_js.to_string(),
            SliceBind::Where(v) => self.emit_sql_val_bind_js(v),
            SliceBind::Policy(b) => self.bind_js(b, ""),
            SliceBind::Limit(v) => format!("checkLimit({})", self.emit_sql_val_raw_js(v)),
            SliceBind::Offset(v) => format!("checkOffset({})", self.emit_sql_val_raw_js(v)),
        }
    }

    // ---- residuals ----

    /// A residual evaluated over the subject image `img` and `__viewer`.
    fn residual_js(&mut self, t: TableRef, r: &policy_sql::Residual, img: &str) -> String {
        let row_ty = self.tir.table_ty(match t {
            TableRef::Tag(i) => self.tir.tags[i].target,
            other => other,
        });
        self.push_vars();
        for (n, viewer) in &r.binds {
            self.bind_var(n, if *viewer { Ty::Viewer } else { row_ty.clone() });
        }
        let js = self.emit_expr_in(&r.expr, FxCtx::Host);
        self.pop_vars();
        let params: Vec<&str> = r.binds.iter().map(|(n, _)| n.as_str()).collect();
        let args: Vec<&str> = r
            .binds
            .iter()
            .map(|(_, v)| if *v { "__viewer" } else { img })
            .collect();
        format!("(({}) => {js})({})", params.join(", "), args.join(", "))
    }

    /// The JavaScript of a statement-free policy boolean over the image
    /// `img`, recorded as a decision with `label`; `None` when it has no
    /// JavaScript form.
    pub fn js_decision(&mut self, b: &SqlB, img: &str, label: Label) -> Option<String> {
        let term = B::of(b, &[]);
        let tir = self.tir;
        let text = term.js(img, &|i| tir.consts[i].name.clone())?;
        if let Some(r) = self.stmts.as_mut() {
            let d = sqlterm::Decision {
                label,
                term,
                img: img.to_string(),
                text: text.clone(),
            };
            if !r.decisions.contains(&d) {
                r.decisions.push(d);
            }
        }
        Some(text)
    }

    /// The decision of a mixed question `qn`: `atom(k, atom)` prints the
    /// `k`th SQL atom's value (`None` decides it in JavaScript over `img`),
    /// residuals run over `img`.
    fn mixed_js(
        &mut self,
        t: TableRef,
        q: &policy_sql::MixedQ,
        atom: &mut dyn FnMut(usize, &SqlB) -> Option<String>,
        img: &str,
        qn: &sqlterm::Question,
    ) -> String {
        let res: Vec<String> = q
            .residuals
            .iter()
            .map(|r| self.residual_js(t, r, img))
            .collect();
        let mut texts = Vec::new();
        for (k, b) in q.atoms().iter().enumerate() {
            let js = match atom(k, b) {
                Some(js) => js,
                None => self
                    .js_decision(b, img, Label::Atom(qn.clone(), k))
                    .expect("atom without a column is statement-free"),
            };
            texts.push(js);
        }
        let mut k = 0;
        q.walk(
            &mut |_| {
                k += 1;
                texts[k - 1].clone()
            },
            &mut |i| res[i].clone(),
        )
    }

    // ---- the viewer ----

    /// The columns of the `auth` user row the viewer statement selects: `id`
    /// and every column the program reads, plus every non-`server` column
    /// when a mutation or server action result can carry a user row whole.
    pub fn viewer_cols(&self) -> Vec<String> {
        let Some(u) = self.tir.auth_user else {
            return Vec::new();
        };
        let ent = TableRef::Entity(u);
        let whole = self
            .tir
            .mutations
            .iter()
            .map(|m| &m.ret)
            .chain(self.tir.server_actions.iter().map(|a| &a.ret))
            .any(|ty| ty_mentions(self.tir, ty, u, &mut Vec::new()));
        let server: Vec<&str> = self.tir.entities[u]
            .columns
            .iter()
            .filter(|c| c.modifier == crate::ast::ColumnModifier::Server)
            .map(|c| c.name.as_str())
            .collect();
        self.row_cols(ent)
            .into_iter()
            .map(|(c, _)| c)
            .filter(|c| {
                c == "id"
                    || c == "_scope"
                    || self.tir.auth_read_columns.contains(c)
                    || (whole && !server.contains(&c.as_str()))
            })
            .collect()
    }

    /// The auth table, when the viewer load decides its read policy with the
    /// general definition.
    pub fn viewer_policy(&self) -> Option<String> {
        let u = self.tir.auth_user?;
        let t = TableRef::Entity(u);
        let mut tr = Translator::new(self.tir);
        if tr.question(t, PolicyAction::Read).is_some()
            || tr.own_mixed(t, PolicyAction::Read).is_some()
        {
            return None;
        }
        Some(self.tir.entities[u].name.clone())
    }

    /// The policy question `action` on a row of `t` (`own`: the table's own
    /// rules only).
    pub fn qn(&self, t: TableRef, action: PolicyAction, own: bool) -> sqlterm::Question {
        sqlterm::Question {
            table: sql_table_name(self.tir.table_name(t)),
            action,
            own,
        }
    }

    /// The viewer columns sent to the client: `viewer_cols` without `server`
    /// columns.
    pub fn viewer_wire(&self) -> Vec<String> {
        let Some(u) = self.tir.auth_user else {
            return Vec::new();
        };
        self.viewer_cols()
            .into_iter()
            .filter(|c| {
                !self.tir.entities[u]
                    .columns
                    .iter()
                    .any(|ci| &ci.name == c && ci.modifier == crate::ast::ColumnModifier::Server)
            })
            .collect()
    }

    /// `resolveViewer(__host, session)`: one statement joining the session and
    /// its user (the viewer columns the program reads), with the user's own
    /// read decision, plus one `UPDATE` when sliding renewal is due.
    pub fn emit_viewer(&mut self) -> String {
        let Some(u) = self.tir.auth_user else {
            return "export function resolveViewer(__host, session, allowRenew = true) { return null; }\n\nfunction __viewerWire(u) { return null; }\n\n".into();
        };
        self.begin_owner(OwnerKind::System, "");
        let t = TableRef::Entity(u);
        let uname = self.tir.entities[u].name.clone();
        let usql = sql_table_name(&uname);
        let vcols = self.viewer_cols();
        let ncols = vcols.len();
        let all = self.row_cols(t);
        let ty_of = |c: &str| {
            all.iter()
                .find(|(n, _)| n == c)
                .map(|(_, t)| t.clone())
                .unwrap_or(Ty::String)
        };
        let user_fields: Vec<String> = vcols
            .iter()
            .enumerate()
            .map(|(i, c)| format!("{c}: {}", JsEmitter::col_value_js("r", i, &ty_of(c))))
            .collect();
        let wire_fields: Vec<String> = self
            .viewer_wire()
            .iter()
            .map(|c| format!("u.{c}"))
            .collect();
        let q = Translator::new(self.tir)
            .question(t, PolicyAction::Read)
            .map(policy_sql::viewer_present);
        let (extra, read_js) = match &q {
            Some(q) => (
                vec![(
                    B::of(q, &[]),
                    "read_ok".to_string(),
                    Label::Question(self.qn(t, PolicyAction::Read, false)),
                )],
                format!("r[{}] === 1", ncols + 2),
            ),
            None => match Translator::new(self.tir).own_mixed(t, PolicyAction::Read) {
                Some(m) => {
                    let mut cols = Vec::new();
                    let mut at = Vec::new();
                    for (k, a) in m.atoms().iter().enumerate() {
                        cols.push((
                            B::of(a, &[]),
                            format!("ok_{}", k + 1),
                            Label::Atom(self.qn(t, PolicyAction::Read, false), k),
                        ));
                        at.push(ncols + 2 + k);
                    }
                    let js = self.mixed_js(
                        t,
                        &m,
                        &mut |i, _| Some(format!("r[{}] === 1", at[i])),
                        "user",
                        &self.qn(t, PolicyAction::Read, false),
                    );
                    (cols, js)
                }
                None => (
                    {
                        self.record_general(&uname, &[PolicyAction::Read]);
                        Vec::new()
                    },
                    format!("policy_{uname}(__host, __viewer, \"read\", user)"),
                ),
            },
        };
        let wire_cols = self.viewer_wire();
        let wire = vcols
            .iter()
            .enumerate()
            .filter(|(_, c)| wire_cols.contains(c))
            .map(|(i, _)| i)
            .collect();
        let viewer_stmt = sqlterm::Stmt::Viewer(sqlterm::ViewerStmt {
            user: usql,
            cols: vcols.clone(),
            extra,
            wire,
        });
        let viewer_binds = self.binds_js(&viewer_stmt, &["session.tokenHash".into()], "", None);
        let s = self.stmt(viewer_stmt);
        let renew = self.stmt(sqlterm::Stmt::Runtime(sqlterm::RuntimeStmt::SessionRenew));
        let vhook = self.oracle_row_as(t, PolicyAction::Read, "user.id", "readOk", "__viewer");
        self.end_owner();
        format!(
            "export function resolveViewer(__host, session, allowRenew = true) {{\n  if (session === null) return null;\n  const r = __host.sql.get({s}, [{}]);\n  const now = __host.instant;\n  if (r === null || r[{e}] <= now || r[{c}] + SESSION_ABSOLUTE_TTL_MS <= now) return null;\n  const user = {{ {} }};\n  const __viewer = {{ id: user.id, user }};\n  const readOk = {read_js};\n  {vhook}\n  const renewedExpires = allowRenew ? sessionRenewal(r[{c}], r[{e}], now) : null;\n  if (renewedExpires !== null) __host.sql.run({renew}, [renewedExpires, session.tokenHash]);\n  return {{ id: user.id, tokenHash: session.tokenHash, user, readOk, renewedExpires }};\n}}\n\nfunction __viewerWire(u) {{ return [{}]; }}\n\n",
            viewer_binds.join(", "),
            user_fields.join(", "),
            wire_fields.join(", "),
            c = ncols,
            e = ncols + 1
        )
    }

    // ---- route loads ----

    /// The point check of a route parameter's read policy: `ok` (and, when
    /// slices bind its columns, the row as `__param_<p>`).
    pub(super) fn route_guard_js(
        &mut self,
        t: TableRef,
        p: &str,
        need_row: bool,
        ind: &str,
        fail: &str,
    ) -> String {
        let name = self.tir.table_name(t).to_string();
        let tsql = sql_table_name(&name);
        let q = Translator::new(self.tir).question(t, PolicyAction::Read);
        match q {
            Some(q) if !need_row => {
                let stmt = sqlterm::Stmt::Guard(
                    tsql,
                    "id".into(),
                    B::of(&q, &[]),
                    "ok".into(),
                    Label::Question(self.qn(t, PolicyAction::Read, false)),
                );
                let binds = self.binds_js(&stmt, &[format!("matched.params[{p:?}]")], "", None);
                let s = self.stmt(stmt);
                let hook = self.oracle_row(
                    t,
                    PolicyAction::Read,
                    &format!("matched.params[{p:?}]"),
                    &format!("__g_{p}"),
                );
                format!(
                    "{ind}const __g_{p} = __host.sql.get({s}, [{}])[0] === 1;
{ind}{hook}
{ind}if (!__g_{p}) {fail}\n",
                    binds.join(", ")
                )
            }
            Some(q) => {
                let n = self.row_cols(t).len();
                let mut sel = self.row_query(t);
                sel.projs.push(Proj::Named(
                    B::of(&q, &[]),
                    "read_ok".into(),
                    Label::Question(self.qn(t, PolicyAction::Read, false)),
                ));
                let stmt = sel.where_eq(0, "id", 0).stmt();
                let binds = self.binds_js(&stmt, &[format!("matched.params[{p:?}]")], "", None);
                let s = self.stmt(stmt);
                let hook = self.oracle_row(
                    t,
                    PolicyAction::Read,
                    &format!("matched.params[{p:?}]"),
                    &format!("(__gr_{p} !== null && __gr_{p}[{n}] === 1)"),
                );
                format!(
                    "{ind}const __gr_{p} = __host.sql.get({s}, [{}]);\n{ind}{hook}\n{ind}if (__gr_{p} === null || __gr_{p}[{n}] !== 1) {fail}\n{ind}const __param_{p} = {}(__gr_{p});\n",
                    binds.join(", "),
                    self.row_ctor(t)
                )
            }
            None => {
                if let Some((parent, m)) = crate::rir::slice_read_mixed(self.tir, t, false) {
                    let id = format!("matched.params[{p:?}]");
                    let (sql_call, ok) =
                        self.mixed_row_fetch(t, parent.as_ref(), &m, &id, &format!("__gr_{p}"));
                    let hook = self.oracle_row(t, PolicyAction::Read, &id, &format!("__g_{p}"));
                    return format!(
                        "{ind}const __gr_{p} = {sql_call};\n{ind}const __g_{p} = __gr_{p} !== null && {ok};\n{ind}{hook}\n{ind}if (!__g_{p}) {fail}\n{ind}const __param_{p} = {}(__gr_{p});\n",
                        self.row_ctor(t)
                    );
                }
                let get = self.get_row_js(t, &format!("matched.params[{p:?}]"));
                self.count_policy_call(&name, &[PolicyAction::Read]);
                format!(
                    "{ind}const __param_{p} = {get};\n{ind}if (__param_{p} === null || !policy_{name}(__host, __viewer, \"read\", __param_{p})) {fail}\n"
                )
            }
        }
    }

    /// One statement fetching the row of `t` with id `id_js`, a pure SQL
    /// part as a column, and each SQL atom of `m` as a column; returns the
    /// call and the decision over the row `r` (valid when it is not `null`).
    fn mixed_row_fetch(
        &mut self,
        t: TableRef,
        parent: Option<&SqlB>,
        m: &policy_sql::MixedQ,
        id_js: &str,
        r: &str,
    ) -> (String, String) {
        let n = self.row_cols(t).len();
        let q = self.qn(t, PolicyAction::Read, false);
        let atoms = m.atoms();
        let mut sel = self.row_query(t);
        let mut checks = Vec::new();
        if let Some(pq) = parent {
            sel.projs.push(Proj::Named(
                B::of(pq, &[]),
                "read_ok".into(),
                Label::Atom(q.clone(), atoms.len()),
            ));
            checks.push(format!("{r}[{n}] === 1"));
        }
        let mut at = Vec::new();
        for a in &atoms {
            sel.projs.push(Proj::Named(
                B::of(a, &[]),
                format!("ok_{}", at.len() + 1),
                Label::Atom(q.clone(), at.len()),
            ));
            at.push(sel.projs.len() - 1);
        }
        let stmt = sel.where_eq(0, "id", 0).stmt();
        let binds = self.binds_js(&stmt, &[format!("idOf({id_js})")], "", None);
        let s = self.stmt(stmt);
        let img = format!("{}({r})", self.row_ctor(t));
        checks.push(self.mixed_js(
            t,
            m,
            &mut |i, _| Some(format!("{r}[{}] === 1", at[i])),
            &img,
            &q,
        ));
        (
            format!("__host.sql.get({s}, [{}])", binds.join(", ")),
            format!("({})", checks.join(" && ")),
        )
    }

    /// The read check of a slice's scope known by value: `ok` in `__scOk`.
    fn scope_check_js(&mut self, s_idx: usize, id_js: &str, ind: &str) -> String {
        let t = TableRef::Scope(s_idx);
        let name = self.tir.scopes[s_idx].name.clone();
        let tsql = sql_table_name(&name);
        match Translator::new(self.tir).question(t, PolicyAction::Read) {
            Some(q) => {
                let stmt = sqlterm::Stmt::Guard(
                    tsql,
                    "id".into(),
                    B::of(&q, &[]),
                    "ok".into(),
                    Label::Question(self.qn(t, PolicyAction::Read, false)),
                );
                let binds = self.binds_js(&stmt, &[format!("idOf({id_js})")], "", None);
                let s = self.stmt(stmt);
                let hook = self.oracle_row(t, PolicyAction::Read, "__scId", "__scOk");
                format!(
                    "{ind}const __scId = idOf({id_js});\n{ind}const __scOk = __host.sql.get({s}, [{}])[0] === 1;\n{ind}{hook}\n",
                    binds.join(", ")
                )
            }
            None => {
                if let Some((parent, m)) = crate::rir::slice_read_mixed(self.tir, t, false) {
                    let (call, ok) =
                        self.mixed_row_fetch(t, parent.as_ref(), &m, "__scId", "__scRow");
                    let hook = self.oracle_row(t, PolicyAction::Read, "__scId", "__scOk");
                    return format!(
                        "{ind}const __scId = idOf({id_js});\n{ind}const __scRow = {call};\n{ind}const __scOk = __scRow !== null && {ok};\n{ind}{hook}\n"
                    );
                }
                let get = self.get_row_js(t, id_js);
                self.count_policy_call(&name, &[PolicyAction::Read]);
                format!(
                    "{ind}const __scId = idOf({id_js});\n{ind}const __scRow = {get};\n{ind}const __scOk = __scRow !== null && policy_{name}(__host, __viewer, \"read\", __scRow);\n"
                )
            }
        }
    }

    /// `loadRouteSnapshot`: guards and slices in one read transaction; routes
    /// with neither open none.
    pub fn emit_route_loads(&mut self) -> String {
        let mut out = String::new();
        self.begin_owner(OwnerKind::System, "");
        let begin = self.stmt(sqlterm::Stmt::fixed("BEGIN DEFERRED"));
        let commit = self.stmt(sqlterm::Stmt::fixed("COMMIT"));
        let rollback = self.stmt(sqlterm::Stmt::fixed("ROLLBACK"));
        self.end_owner();
        out.push_str(&format!(
            "const __S_COMMIT = {commit};\n\nexport function loadRouteSnapshot(__host, __viewer, matched) {{\n"
        ));
        let snap_viewer = if self.tir.auth_user.is_some() {
            "__viewer && __viewer.readOk ? __viewerWire(__viewer.user) : null".to_string()
        } else {
            "null".into()
        };
        let routes = self.rir.routes.clone();
        for rp in &routes {
            let route = self.tir.routes[rp.route_idx].clone();
            let vname = rp.view_name.clone();
            self.begin_owner(OwnerKind::Route, &route.path);
            out.push_str(&format!("  if (matched.name === {vname:?}) {{\n"));
            let guarded: Vec<(String, TableRef)> = route
                .params
                .iter()
                .filter_map(|(p, t)| match t {
                    Ty::Scope(i) => Some((p.clone(), TableRef::Scope(*i))),
                    Ty::Entity(i) => Some((p.clone(), TableRef::Entity(*i))),
                    _ => None,
                })
                .collect();
            if guarded.is_empty() && rp.slices.is_empty() {
                out.push_str(&format!(
                    "    return {{ status: \"ok\", route: matched.name, params: matched.params, viewer: {snap_viewer}, slices: [] }};\n  }}\n"
                ));
                self.end_owner();
                continue;
            }
            out.push_str(&format!("    __host.sql.exec({begin});\n    try {{\n"));
            for (p, t) in &guarded {
                let need_row = rp.slices.iter().any(|s| slice_uses_param_col(s, p));
                out.push_str(&self.route_guard_js(
                    *t,
                    p,
                    need_row,
                    "      ",
                    "{ __host.sql.exec(__S_COMMIT); return { status: \"not_found\" }; }",
                ));
            }
            for (p, t) in &route.params {
                if !matches!(t, Ty::Scope(_) | Ty::Entity(_)) {
                    out.push_str(&format!(
                        "      const __param_{p} = matched.params[{p:?}];\n"
                    ));
                }
            }
            out.push_str(&format!(
                "      const slices = new Array({});\n",
                rp.slices.len()
            ));
            for (k, slice) in rp.slices.iter().enumerate() {
                out.push_str(&self.emit_slice_load(slice, k, true));
            }
            out.push_str(&format!(
                "      __host.sql.exec({commit});\n      return {{ status: \"ok\", route: matched.name, params: matched.params, viewer: {snap_viewer}, slices }};\n    }} catch (err) {{\n      try {{ __host.sql.exec({rollback}); }} catch {{}}\n      throw err;\n    }}\n  }}\n"
            ));
            self.end_owner();
        }
        out.push_str("  return { status: \"not_found\" };\n}\n\n");
        out
    }

    /// A slice's statement into `slices[k]`. With `gated`, a `Query` or
    /// `Count` slice whose branch condition is false runs no statement and
    /// leaves `null` in its slot.
    pub(super) fn emit_slice_load(
        &mut self,
        slice: &crate::rir::RouteSlice,
        k: usize,
        gated: bool,
    ) -> String {
        let Some(cond) = slice.branch.as_ref().filter(|_| gated) else {
            return self.emit_slice_body(slice, k, "        ");
        };
        let cond_js = super::js::branch_cond_js(self.tir, cond);
        self.cf_push();
        let body = self.emit_slice_body(slice, k, "          ");
        let ran = self.cf_pop();
        self.cf_node(CountNode::Alt(vec![ran, CountNode::Seq(Vec::new())]));
        format!(
            "      if ({cond_js}) {{\n{body}      }} else {{\n        slices[{k}] = null;\n      }}\n"
        )
    }

    fn emit_slice_body(&mut self, slice: &crate::rir::RouteSlice, k: usize, ind0: &str) -> String {
        let outer = &ind0[2..];
        let mut out = format!("{outer}{{\n");
        let mut ind = ind0.to_string();
        let mut scope_js = String::new();
        let mut guard_close = String::new();
        match &slice.scope_binding {
            Some(SliceScopeBinding::RouteParam { param_name }) => {
                scope_js = format!("matched.params[{param_name:?}]");
            }
            Some(SliceScopeBinding::Val { val, scope_idx }) if slice.pk_param.is_none() => {
                let v = self.emit_sql_val_raw_js(val);
                out.push_str(&self.scope_check_js(*scope_idx, &v, &ind));
                let empty = match &slice.kind {
                    RouteSliceKind::Rows | RouteSliceKind::Query { .. } => format!(
                        "slices[{k}] = [{}];",
                        vec!["[]"; slice.wire_tuple.len()].join(", ")
                    ),
                    RouteSliceKind::Count { .. } => format!("slices[{k}] = 0;"),
                };
                out.push_str(&format!(
                    "{ind}if (!__scOk) {{\n{ind}  {empty}\n{ind}}} else {{\n"
                ));
                guard_close = format!("{ind}}}\n");
                ind.push_str("  ");
                scope_js = "__scId".into();
            }
            _ => {}
        }
        let binds: Vec<String> = slice
            .binds
            .iter()
            .map(|b| self.slice_bind_js(b, &scope_js))
            .collect();
        let s = self.stmt(slice.term.clone());
        match &slice.kind {
            // A page of rows or tuples, in the slice's `wire:` columns.
            RouteSliceKind::Query { .. } => {
                out.push_str(&self.emit_rows_slice(slice, k, &s, &binds, &ind));
            }
            RouteSliceKind::Rows => {
                out.push_str(&self.emit_rows_slice(slice, k, &s, &binds, &ind));
                let hook = self.oracle_slice(slice, &scope_js, &format!("slices[{k}][0]"), false);
                if !hook.is_empty() {
                    out.push_str(&format!("{ind}{hook}\n"));
                }
            }
            RouteSliceKind::Count {
                arg_vals,
                residual_filtered,
                rq_span,
                derive_params,
                ..
            } => {
                let pure = slice.sql.starts_with("SELECT COUNT(*)");
                if pure {
                    out.push_str(&format!(
                        "{ind}slices[{k}] = __host.sql.get({s}, [{}])[0];\n",
                        binds.join(", ")
                    ));
                    let hook = self.oracle_slice(slice, &scope_js, &format!("slices[{k}]"), true);
                    if !hook.is_empty() {
                        out.push_str(&format!("{ind}{hook}\n"));
                    }
                } else {
                    let ctor = self.row_ctor(slice.table);
                    out.push_str(&format!(
                        "{ind}const __raw = __host.sql.all({s}, [{}]);\n{ind}let __cnt = 0;\n",
                        binds.join(", ")
                    ));
                    if *residual_filtered {
                        self.push_vars();
                        for ((pname, pty), av) in derive_params.iter().zip(arg_vals.iter()) {
                            let v = self.emit_sql_val_raw_js(av);
                            out.push_str(&format!("{ind}const __dp_{pname} = {v};\n"));
                            self.bind_var(pname, pty.clone());
                        }
                    }
                    out.push_str(&format!(
                        "{ind}for (const r of __raw) {{\n{ind}  const __fullRow = {ctor}(r);\n"
                    ));
                    if slice.policy_fallback {
                        out.push_str(&format!(
                            "{ind}  if (!policy_{}(__host, __viewer, \"read\", __fullRow)) continue;\n",
                            slice.table_name
                        ));
                    }
                    if *residual_filtered
                        && let Some(span) = rq_span
                        && let Some(rq) = self.tir.relational_queries.get(span).cloned()
                    {
                        let row_ty = self.tir.table_ty(slice.table);
                        for (pname, _) in derive_params {
                            out.push_str(&format!(
                                "{ind}  const {} = __dp_{pname};\n",
                                super::js::js_var(pname)
                            ));
                        }
                        for &wf in &rq.source.with_filters {
                            out.push_str(&self.member_filter_js(wf, true, &ind));
                        }
                        for &wf in &rq.source.without_filters {
                            out.push_str(&self.member_filter_js(wf, false, &ind));
                        }
                        for st in &rq.stages {
                            if let crate::tir::RelStage::Where { params, cond, .. } = st {
                                let rp = params.first().map(String::as_str).unwrap_or("__r");
                                let jrp = super::js::js_var(rp);
                                self.push_vars();
                                self.bind_var(rp, row_ty.clone());
                                let c = self.emit_expr_in(cond, FxCtx::Mutation);
                                self.pop_vars();
                                out.push_str(&format!(
                                    "{ind}  if (!(({jrp}) => ({c}))(__fullRow)) continue;\n"
                                ));
                            }
                        }
                    }
                    if *residual_filtered {
                        self.pop_vars();
                    }
                    out.push_str(&format!(
                        "{ind}  __cnt += 1;\n{ind}}}\n{ind}slices[{k}] = __cnt;\n"
                    ));
                    let hook = self.oracle_slice(slice, &scope_js, &format!("slices[{k}]"), true);
                    if !hook.is_empty() {
                        out.push_str(&format!("{ind}{hook}\n"));
                    }
                }
            }
        }
        let per_row = slice.row_by_row_policies();
        for n in &per_row {
            self.record_general(n, &[PolicyAction::Read]);
        }
        if !per_row.is_empty() {
            let calls = per_row
                .into_iter()
                .map(|n| CountNode::Call(OwnerKind::Policy, n))
                .collect();
            self.cf_node(CountNode::LoopUnbounded(
                crate::nir::LoopAt {
                    span: None,
                    func: String::new(),
                    row_by_row_slice: Some(k + 1),
                },
                Box::new(CountNode::Seq(calls)),
            ));
        }
        out.push_str(&guard_close);
        out.push_str(&format!("{outer}}}\n"));
        out
    }

    /// A residual count's tag or component filter over `__fullRow`.
    fn member_filter_js(&mut self, m: TableRef, with: bool, ind: &str) -> String {
        let (has, policy) = match m {
            TableRef::Tag(t) => {
                let has = self.has_tag_js(t, "__fullRow.id");
                let pol = if self.tir.tags[t].has_policy {
                    let q = self.own_q(m, PolicyAction::Read);
                    let check = self.existing_own_check_js(m, PolicyAction::Read, q, "__fullRow");
                    format!(" && ({check})")
                } else {
                    String::new()
                };
                (has, pol)
            }
            TableRef::Component(c) => {
                let get = self.get_comp_js(c, "__fullRow.id");
                if self.tir.components[c].has_policy {
                    let q = self.own_q(m, PolicyAction::Read);
                    let check = self.existing_own_check_js(m, PolicyAction::Read, q, "__c");
                    (
                        format!("((__c) => __c !== null && ({check}))({get})"),
                        String::new(),
                    )
                } else {
                    (format!("({get} !== null)"), String::new())
                }
            }
            _ => return String::new(),
        };
        if with {
            format!("{ind}  if (!({has}{policy})) continue;\n")
        } else {
            format!("{ind}  if ({has}{policy}) continue;\n")
        }
    }

    /// A row slice in the snapshot wire shape: one array per `wire:` column,
    /// filled by position from the positional rows, with tag and component
    /// presence decided per row and component columns `null` when absent.
    pub(super) fn emit_rows_slice(
        &mut self,
        slice: &crate::rir::RouteSlice,
        k: usize,
        s: &str,
        binds: &[String],
        ind: &str,
    ) -> String {
        let tir = self.tir;
        let col_js = |ty: Option<Ty>, i: usize| match ty {
            Some(Ty::Bool) => format!("r[{i}] === 1"),
            Some(Ty::Option(inner)) if matches!(inner.as_ref(), Ty::Bool) => {
                format!("(r[{i}] === null ? null : r[{i}] === 1)")
            }
            _ => format!("r[{i}]"),
        };
        let mut vals: Vec<String> = Vec::new();
        let mut pre: Vec<String> = Vec::new();
        let mut i = 0usize;
        let cols = tir.table_columns(slice.table);
        for c in &slice.projected_columns {
            let ty = cols.iter().find(|ci| &ci.name == c).map(|ci| ci.ty.clone());
            vals.push(col_js(ty, i));
            i += 1;
        }
        let mut hooks = Vec::new();
        for tname in &slice.joined_tags {
            let mut v = format!("r[{i}] === 1");
            let t_idx = tir.tag_by_name[tname];
            if tir.tags[t_idx].has_policy && !slice.member_fallback.contains(tname) {
                hooks.push(self.oracle_member(TableRef::Tag(t_idx), &slice.table_name, "r[0]", &v));
            }
            if slice.member_fallback.contains(tname) {
                v = format!(
                    "{v} && policy_{tname}(__host, __viewer, \"read\", r[0], {})",
                    self.get_row_js(slice.table, "r[0]")
                );
            }
            vals.push(v);
            i += 1;
        }
        for (n, (cname, ccols)) in slice.joined_components.iter().enumerate() {
            let c_idx = tir.component_by_name[cname];
            let mut present = format!("r[{i}] === 1");
            i += 1;
            if tir.components[c_idx].has_policy && !slice.member_fallback.contains(cname) {
                hooks.push(self.oracle_member(
                    TableRef::Component(c_idx),
                    &slice.table_name,
                    "r[0]",
                    &present,
                ));
            }
            if slice.member_fallback.contains(cname) {
                let get = self.get_comp_js(c_idx, "r[0]");
                present =
                    format!("{present} && policy_{cname}(__host, __viewer, \"read\", r[0], {get})");
            }
            if ccols.is_empty() {
                vals.push(present);
                continue;
            }
            pre.push(format!("const __p{n} = {present};"));
            vals.push(format!("__p{n}"));
            for c in ccols {
                let ty = tir.components[c_idx]
                    .columns
                    .iter()
                    .find(|ci| &ci.name == c)
                    .map(|ci| ci.ty.clone());
                vals.push(format!("__p{n} ? {} : null", col_js(ty, i)));
                i += 1;
            }
        }
        debug_assert_eq!(vals.len(), slice.wire_tuple.len());
        let names: Vec<String> = (0..vals.len()).map(|j| format!("__c{j}")).collect();
        let decl: Vec<String> = names.iter().map(|n| format!("{n} = []")).collect();
        let mut out = format!(
            "{ind}const __raw = __host.sql.all({s}, [{}]);\n{ind}const {};\n{ind}for (const r of __raw) {{\n",
            binds.join(", "),
            decl.join(", ")
        );
        if let Some(res) = &slice.residual {
            let tcols = self.row_cols(slice.table);
            let fields: Vec<String> = res
                .img
                .iter()
                .map(|(c, i)| {
                    let ty = tcols
                        .iter()
                        .find(|(n, _)| n == c)
                        .map(|(_, t)| t.clone())
                        .unwrap_or(Ty::String);
                    format!("{c}: {}", JsEmitter::col_value_js("r", *i, &ty))
                })
                .collect();
            let start = res.atom_start;
            let own = slice.scope_binding.is_some()
                && matches!(slice.table, TableRef::Entity(e) if self.tir.entities[e].scope.is_some());
            let slice_q = self.qn(slice.table, PolicyAction::Read, own);
            let ok = self.mixed_js(
                slice.table,
                &res.q,
                &mut |k, _| Some(format!("r[{}] === 1", start + k)),
                "__img",
                &slice_q,
            );
            out.push_str(&format!(
                "{ind}  const __img = {{ {} }};\n{ind}  if (!{ok}) continue;\n",
                fields.join(", ")
            ));
        }
        if slice.policy_fallback {
            let get = self.get_row_js(slice.table, "r[0]");
            out.push_str(&format!(
                "{ind}  if (!policy_{}(__host, __viewer, \"read\", {get})) continue;\n",
                slice.table_name
            ));
        }
        for h in hooks.iter().filter(|h| !h.is_empty()) {
            out.push_str(&format!("{ind}  {h}\n"));
        }
        for p in &pre {
            out.push_str(&format!("{ind}  {p}\n"));
        }
        for (n, v) in names.iter().zip(&vals) {
            out.push_str(&format!("{ind}  {n}.push({v});\n"));
        }
        out.push_str(&format!(
            "{ind}}}\n{ind}slices[{k}] = [{}];\n",
            names.join(", ")
        ));
        out
    }

    /// The oracle's check of a SQL decision on the stored row `id_js` (test
    /// builds that print the oracle; empty otherwise).
    #[cfg_attr(not(test), inline(always))]
    fn oracle_row(&self, t: TableRef, action: PolicyAction, id_js: &str, ok_js: &str) -> String {
        self.oracle_row_as(t, action, id_js, ok_js, "__viewer")
    }

    #[cfg_attr(not(test), inline(always))]
    fn oracle_row_as(
        &self,
        t: TableRef,
        action: PolicyAction,
        id_js: &str,
        ok_js: &str,
        viewer_js: &str,
    ) -> String {
        #[cfg(test)]
        if self.oracle {
            return super::oracle::row_hook(
                self.tir.table_name(t),
                action_name(action),
                id_js,
                ok_js,
                viewer_js,
            );
        }
        let _ = (t, action, id_js, ok_js, viewer_js);
        String::new()
    }

    /// The oracle's check of a decision of `t`'s own rules on an image.
    #[cfg_attr(not(test), inline(always))]
    fn oracle_own(&self, t: TableRef, action: PolicyAction, img_js: &str, ok_js: &str) -> String {
        #[cfg(test)]
        if self.oracle {
            return super::oracle::own_hook(
                self.tir.table_name(t),
                action_name(action),
                img_js,
                ok_js,
            );
        }
        let _ = (t, action, img_js, ok_js);
        String::new()
    }

    /// The oracle's check of a point check of `keys` on the row with id
    /// `id_js` (image `img` when held); empty when a key needs an image
    /// that is not there.
    #[cfg_attr(not(test), inline(always))]
    fn oracle_keys(&self, keys: &[QKey], id_js: &str, img: Option<&str>, ok_js: &str) -> String {
        #[cfg(test)]
        if self.oracle {
            let mut ks = Vec::new();
            for k in keys {
                let a = action_name(k.action);
                ks.push(match (k.q, k.subj, img) {
                    (QTable::Scope(s), SubjSym::ScopeOf(_), Some(im)) => format!(
                        "[\"row\", {:?}, {a:?}, {im}._scope]",
                        self.tir.scopes[s].name
                    ),
                    (QTable::Scope(s), SubjSym::Row(_), _) => format!(
                        "[\"row\", {:?}, {a:?}, idOf({id_js})]",
                        self.tir.scopes[s].name
                    ),
                    (QTable::Own(t), _, Some(im)) => {
                        format!("[\"own\", {:?}, {a:?}, {im}]", self.tir.table_name(t))
                    }
                    _ => return String::new(),
                });
            }
            return super::oracle::keys_hook(&ks.join(", "), &format!("idOf({id_js})"), ok_js);
        }
        let _ = (keys, id_js, img, ok_js);
        String::new()
    }

    /// The oracle's check of a slice row's tag or component presence column.
    #[cfg_attr(not(test), inline(always))]
    fn oracle_member(&self, m: TableRef, table: &str, id_js: &str, ok_js: &str) -> String {
        #[cfg(test)]
        if self.oracle {
            let (name, is_tag) = match m {
                TableRef::Tag(i) => (self.tir.tags[i].name.clone(), true),
                TableRef::Component(i) => (self.tir.components[i].name.clone(), false),
                _ => return String::new(),
            };
            return super::oracle::member_hook(
                &name,
                is_tag,
                &sql_table_name(&name),
                table,
                id_js,
                ok_js,
            );
        }
        let _ = (m, table, id_js, ok_js);
        String::new()
    }

    #[cfg_attr(not(test), inline(always))]
    fn oracle_image(&self, t: TableRef, action: PolicyAction, img_js: &str, ok_js: &str) -> String {
        #[cfg(test)]
        if self.oracle {
            return super::oracle::image_hook(
                self.tir.table_name(t),
                action_name(action),
                img_js,
                ok_js,
            );
        }
        let _ = (t, action, img_js, ok_js);
        String::new()
    }

    /// The oracle's check of a policy-filtered slice: `got_js` is the ids
    /// (rows) or the count.
    #[cfg_attr(not(test), inline(always))]
    fn oracle_slice(
        &self,
        slice: &crate::rir::RouteSlice,
        scope_js: &str,
        got_js: &str,
        count: bool,
    ) -> String {
        let Some((sql, binds)) = &slice.candidates else {
            return String::new();
        };
        #[cfg(test)]
        if self.oracle {
            let b: Vec<String> = binds
                .iter()
                .map(|b| self.slice_bind_js(b, scope_js))
                .collect();
            return super::oracle::slice_hook(&slice.table_name, sql, &b.join(", "), got_js, count);
        }
        let _ = (sql, binds, scope_js, got_js, count);
        String::new()
    }

    /// The oracle's checks of a fused fetch: each whole question (a table
    /// and an action) whose parts all came back from `r` (`oks` holds each
    /// key's decision over `r`).
    #[cfg(not(test))]
    #[inline(always)]
    fn oracle_fused(
        &self,
        _t: TableRef,
        _l: LocalId,
        _keys: &[QKey],
        _oks: &[Option<String>],
        _r: &str,
        _ind: &str,
    ) -> String {
        String::new()
    }

    #[cfg(test)]
    fn oracle_fused(
        &self,
        t: TableRef,
        l: LocalId,
        keys: &[QKey],
        oks: &[Option<String>],
        r: &str,
        ind: &str,
    ) -> String {
        let mut hooks = Vec::new();
        for a in [
            PolicyAction::Read,
            PolicyAction::Update,
            PolicyAction::Delete,
        ] {
            let ks = self.base_keys(t, a, l);
            let parts: Option<Vec<String>> = ks
                .iter()
                .map(|k| {
                    keys.iter()
                        .position(|x| x == k)
                        .and_then(|p| oks[p].clone())
                })
                .collect();
            if let Some(ok) = parts {
                let ok = if ok.is_empty() {
                    "true".to_string()
                } else {
                    format!("({})", ok.join(" && "))
                };
                hooks.push(self.oracle_row(t, a, &format!("{r}[0]"), &ok));
            }
        }
        // Each question on its own, including those of other tables (a tag's
        // own rules on its target row).
        let img = format!("{}({r})", self.row_ctor(t));
        for (k, ok) in keys.iter().zip(oks) {
            if let Some(ok) = ok {
                hooks.push(self.oracle_keys(
                    std::slice::from_ref(k),
                    &format!("{r}[0]"),
                    Some(&img),
                    &format!("({ok})"),
                ));
            }
        }
        if hooks.iter().all(String::is_empty) {
            return String::new();
        }
        format!("{ind}if ({r} !== null) {{ {} }}\n", hooks.join(" "))
    }

    /// Starts transaction memory for the body of function `fid`.
    pub fn begin_tx_body(&mut self, fid: FnId, mutation: bool) {
        let func = self.nir.functions[fid].clone();
        let (defs, plans) = self.plan_tx(&func);
        self.tx = Some(TxState {
            mutation,
            defs,
            plans: if mutation { plans } else { HashMap::new() },
            ..TxState::default()
        });
    }

    /// A server action parameter resolver: the row and its read check in one
    /// statement, or `null`.
    pub fn resolver_js(&mut self, t: TableRef) -> String {
        let keys = self.base_keys(t, PolicyAction::Read, usize::MAX);
        let (call, oks) = self.fused_fetch(t, &keys, "id", "r");
        let hook = self.oracle_fused(t, usize::MAX, &keys, &oks, "r", "");
        let ctor = self.row_ctor(t);
        let mut checks = Vec::new();
        let mut general = false;
        for ok in oks {
            match ok {
                Some(ok) => checks.push(ok),
                None => general = true,
            }
        }
        if general {
            checks.push(self.general_js(t, PolicyAction::Read, &format!("{ctor}(r)")));
        }
        let ok = if checks.is_empty() {
            "true".into()
        } else {
            checks.join(" && ")
        };
        format!(
            "(__host, __viewer, id) => {{ const r = {call}; {hook}return r !== null && {ok} ? {ctor}(r) : null; }}"
        )
    }

    /// The body's hoisted declarations as one `let` line.
    pub fn take_decls(&mut self) -> String {
        match self.tx.as_mut() {
            Some(tx) if !tx.decls.is_empty() => {
                let d = std::mem::take(&mut tx.decls);
                format!("  let {};\n", d.join(", "))
            }
            _ => String::new(),
        }
    }

    /// The transaction memory known at this point.
    pub fn tx_snap(&self) -> Option<(Vec<Answer>, Vec<Held>)> {
        self.tx
            .as_ref()
            .map(|t| (t.answers.clone(), t.held.clone()))
    }

    pub fn tx_restore(&mut self, s: &Option<(Vec<Answer>, Vec<Held>)>) {
        if let (Some(tx), Some((a, h))) = (self.tx.as_mut(), s) {
            tx.answers = a.clone();
            tx.held = h.clone();
        }
    }

    /// Keeps what every branch end knows.
    pub fn tx_meet(&mut self, ends: &[Option<(Vec<Answer>, Vec<Held>)>]) {
        let Some(tx) = self.tx.as_mut() else {
            return;
        };
        let mut answers: Option<Vec<Answer>> = None;
        let mut held: Option<Vec<Held>> = None;
        for (a, h) in ends.iter().flatten() {
            answers = Some(match answers {
                None => a.clone(),
                Some(prev) => prev
                    .into_iter()
                    .filter(|x| a.iter().any(|y| y.key == x.key && y.js == x.js))
                    .collect(),
            });
            held = Some(match held {
                None => h.clone(),
                Some(prev) => prev
                    .into_iter()
                    .filter(|x| h.iter().any(|y| y.local == x.local && y.var == x.var))
                    .collect(),
            });
        }
        if let Some(a) = answers {
            tx.answers = a;
        }
        if let Some(h) = held {
            tx.held = h;
        }
    }

    /// Before a loop: drops the answers a write anywhere in its body can change.
    pub fn tx_loop_enter(&mut self, body: &[Stmt]) {
        if self.tx.is_none() {
            return;
        }
        let written = written_tables(self.tir, body);
        if let Some(tx) = self.tx.as_mut() {
            tx.answers.retain(|a| {
                !written
                    .iter()
                    .any(|w| a.tables.contains(w) || a.subj_table == *w)
            });
        }
    }

    // ---- policy questions in bodies ----

    /// The questions a write `action` on the row held by `x` of table `t` asks;
    /// `None` when one has no SQL translation (the general definition answers).
    pub fn base_keys(&self, t: TableRef, action: PolicyAction, x: LocalId) -> Vec<QKey> {
        let tir = self.tir;
        let parent = |a: PolicyAction| {
            if a == PolicyAction::Read {
                PolicyAction::Read
            } else {
                PolicyAction::Update
            }
        };
        match t {
            TableRef::Scope(s) => vec![QKey {
                q: QTable::Scope(s),
                action,
                subj: SubjSym::Row(x),
            }],
            TableRef::Entity(e) => match tir.entities[e].scope {
                Some(s) => {
                    let mut v = vec![QKey {
                        q: QTable::Scope(s),
                        action: parent(action),
                        subj: SubjSym::ScopeOf(x),
                    }];
                    if tir.entities[e].has_policy {
                        v.push(QKey {
                            q: QTable::Own(t),
                            action,
                            subj: SubjSym::Row(x),
                        });
                    }
                    v
                }
                None => vec![QKey {
                    q: QTable::Own(t),
                    action,
                    subj: SubjSym::Row(x),
                }],
            },
            TableRef::Tag(i) => {
                let mut v = self.base_keys(tir.tags[i].target, parent(action), x);
                if tir.policy_for(crate::tir::PolicyTarget::Tag(i)).is_some() {
                    v.push(QKey {
                        q: QTable::Own(t),
                        action,
                        subj: SubjSym::Row(x),
                    });
                }
                v
            }
            TableRef::Component(i) => self.base_keys(tir.components[i].target, parent(action), x),
        }
    }

    /// A question's SQL with the row it is about as the subject.
    fn key_sql(&self, k: &QKey) -> Option<SqlB> {
        let mut tr = Translator::new(self.tir);
        match (k.q, k.subj) {
            (QTable::Scope(s), SubjSym::Row(_)) => tr.question(TableRef::Scope(s), k.action),
            (QTable::Scope(s), SubjSym::ScopeOf(_)) => tr.question_id(
                TableRef::Scope(s),
                k.action,
                Term::Col(policy_sql::RowRef::Subject, "_scope".into()),
            ),
            (QTable::Own(t), _) => tr.own_question(t, k.action),
        }
    }

    /// A question as SQL, or with residuals over the subject row; `None`
    /// when only the general definition answers it.
    fn key_q(&self, k: &QKey) -> Option<KeyQ> {
        if let Some(q) = self.key_sql(k) {
            return Some(KeyQ::Sql(q));
        }
        let t = match (k.q, k.subj) {
            (QTable::Scope(s), SubjSym::Row(_)) => TableRef::Scope(s),
            (QTable::Own(t @ (TableRef::Entity(_) | TableRef::Scope(_) | TableRef::Tag(_))), _) => {
                t
            }
            _ => return None,
        };
        Translator::new(self.tir)
            .own_mixed(t, k.action)
            .map(KeyQ::Mixed)
    }

    /// The tables a question reads besides its subject and the subject
    /// columns it reads (every column of `subj` when a residual uses the row
    /// whole).
    fn key_deps(&self, kq: &KeyQ, subj: TableRef) -> (BTreeSet<String>, BTreeSet<String>) {
        let (mut tables, cols, viewer_cols) = match kq {
            KeyQ::Sql(q) => {
                let (t, c) = deps(q);
                (t, c, policy_sql::reads_viewer_cols(q))
            }
            KeyQ::Mixed(m) => {
                let (tables, cols) = m.deps();
                let cols = cols
                    .unwrap_or_else(|| self.row_cols(subj).into_iter().map(|(c, _)| c).collect());
                let viewer = m.atoms().iter().any(policy_sql::reads_viewer_cols)
                    || m.residuals.iter().any(|r| r.binds.iter().any(|(_, v)| *v));
                (tables, cols, viewer)
            }
        };
        // Answers that read viewer columns change with the viewer's own row.
        if viewer_cols && let Some(u) = self.tir.auth_user {
            tables.insert(sql_table_name(&self.tir.entities[u].name));
        }
        (tables, cols)
    }

    fn answer_of(&self, k: &QKey) -> Option<String> {
        self.tx
            .as_ref()?
            .answers
            .iter()
            .find(|a| a.key == *k)
            .map(|a| a.js.clone())
    }

    fn record_answer(&mut self, k: QKey, js: String, q: &KeyQ, subj_table: TableRef) {
        let (tables, cols) = self.key_deps(q, subj_table);
        let subj_table = sql_table_name(self.tir.table_name(subj_table));
        if let Some(tx) = self.tx.as_mut() {
            tx.answers.retain(|a| a.key != k);
            tx.answers.push(Answer {
                key: k,
                js,
                tables,
                subj_table,
                subj_cols: cols,
            });
        }
    }

    /// Drops the answers a write to `table` (assigning `cols`, or every
    /// column when `None`) can change.
    fn invalidate(&mut self, table: TableRef, cols: Option<&[String]>) {
        let tsql = sql_table_name(self.tir.table_name(table));
        if let Some(tx) = self.tx.as_mut() {
            tx.answers.retain(|a| {
                if a.tables.contains(&tsql) {
                    return false;
                }
                if a.subj_table == tsql {
                    let changed = a.subj_cols.iter().any(|c| {
                        c != "id" && c != "_scope" && cols.is_none_or(|cs| cs.contains(c))
                    });
                    return !changed;
                }
                true
            });
        }
    }

    fn fresh(&mut self, base: &str) -> String {
        let tx = self.tx.as_mut().expect("transaction state");
        tx.next += 1;
        format!("__{base}{}", tx.next)
    }

    fn held_var(&self, l: LocalId) -> Option<(TableRef, String)> {
        self.tx
            .as_ref()?
            .held
            .iter()
            .rev()
            .find(|h| h.local == l)
            .map(|h| (h.table, h.var.clone()))
    }

    fn sym_of(&self, e: &Expr) -> Sym {
        match &self.tx {
            Some(tx) => peel(&tx.defs, e),
            None => Sym::Unknown,
        }
    }

    /// A fused fetch of the row of `t` with id `id_js`: the row columns, then
    /// one boolean column per question. Returns the statement call and each
    /// question's column index (or `None` when it has no SQL translation).
    fn fused_fetch(
        &mut self,
        t: TableRef,
        keys: &[QKey],
        id_js: &str,
        r: &str,
    ) -> (String, Vec<Option<String>>) {
        let n = self.row_cols(t).len();
        let ctor = self.row_ctor(t);
        let mut sel = self.row_query(t);
        let mut cols: Vec<()> = Vec::new();
        let mut oks = Vec::new();
        let mut names: Vec<String> = Vec::new();
        let mut unique = |base: String| {
            let mut nm = base.clone();
            let mut j = 2;
            while names.contains(&nm) {
                nm = format!("{base}_{j}");
                j += 1;
            }
            names.push(nm.clone());
            nm
        };
        for k in keys {
            let (kq, by_id) = self.key_question(t, k);
            match self.key_q(k) {
                Some(KeyQ::Sql(q)) => {
                    let nm = unique(format!("{}_ok", action_name(k.action)));
                    let label = match by_id {
                        Some(c) => Label::ById(kq, c),
                        None => Label::Question(kq),
                    };
                    sel.projs.push(Proj::Named(B::of(&q, &[]), nm, label));
                    cols.push(());
                    oks.push(Some(format!("{r}[{}] === 1", n + cols.len() - 1)));
                }
                Some(KeyQ::Mixed(m)) => {
                    // Each SQL atom as a column; residuals over the row image.
                    let mut at = Vec::new();
                    for (i, a) in m.atoms().iter().enumerate() {
                        let nm = unique(format!("{}_atom", action_name(k.action)));
                        sel.projs
                            .push(Proj::Named(B::of(a, &[]), nm, Label::Atom(kq.clone(), i)));
                        cols.push(());
                        at.push(n + cols.len() - 1);
                    }
                    let img = format!("{ctor}({r})");
                    let js = self.mixed_js(
                        t,
                        &m,
                        &mut |i, _| Some(format!("{r}[{}] === 1", at[i])),
                        &img,
                        &kq,
                    );
                    oks.push(Some(js));
                }
                None => oks.push(None),
            }
        }
        let stmt = sel.where_eq(0, "id", 0).stmt();
        let binds = self.binds_js(&stmt, &[format!("idOf({id_js})")], "", None);
        let s = self.stmt(stmt);
        (format!("__host.sql.get({s}, [{}])", binds.join(", ")), oks)
    }

    /// The question a key asks, and the subject column holding the id of the
    /// row it is asked of when that is not the subject (a scope's question
    /// asked of an entity's `_scope`).
    /// A scoped entity without its own policy asks exactly its scope's
    /// question, so that key is labeled with the entity's question.
    fn key_question(&self, t: TableRef, k: &QKey) -> (sqlterm::Question, Option<String>) {
        match (k.q, k.subj) {
            (QTable::Scope(_), SubjSym::ScopeOf(_)) if matches!(t, TableRef::Entity(e) if !self.tir.entities[e].has_policy) => {
                (self.qn(t, k.action, false), None)
            }
            (QTable::Scope(s), SubjSym::Row(_)) => {
                (self.qn(TableRef::Scope(s), k.action, false), None)
            }
            (QTable::Scope(s), SubjSym::ScopeOf(_)) => (
                self.qn(TableRef::Scope(s), k.action, false),
                Some("_scope".to_string()),
            ),
            (QTable::Own(t), _) => (self.qn(t, k.action, true), None),
        }
    }

    /// The general row-at-a-time decision of `action` on row `row_js` of `t`.
    fn general_js(&mut self, t: TableRef, action: PolicyAction, row_js: &str) -> String {
        let name = self.tir.table_name(t).to_string();
        self.count_policy_call(&name, &[action]);
        let a = action_name(action);
        match t {
            TableRef::Tag(_) => {
                format!("policy_{name}(__host, __viewer, {a:?}, idOf({row_js}), {row_js})")
            }
            TableRef::Component(_) => {
                format!("policy_{name}(__host, __viewer, {a:?}, {row_js}.entity_id, {row_js})")
            }
            _ => format!("policy_{name}(__host, __viewer, {a:?}, {row_js})"),
        }
    }

    /// Prints the fetch of a row local (a mutation parameter or a `get!`):
    /// one statement with its read check and the write checks the body
    /// applies to it. Returns the code binding `name` and holding its image.
    pub fn fetch_row_local(
        &mut self,
        t: TableRef,
        l: LocalId,
        name: &str,
        id_js: &str,
        bang: bool,
        ind: &str,
    ) -> String {
        let mut keys = self.base_keys(t, PolicyAction::Read, l);
        let nread = keys.len();
        let planned = self
            .tx
            .as_ref()
            .and_then(|tx| tx.plans.get(&l).cloned())
            .unwrap_or_default();
        for k in planned {
            if !keys.contains(&k) {
                keys.push(k);
            }
        }
        let r = format!("__r_{name}");
        let (call, oks) = self.fused_fetch(t, &keys, id_js, &r);
        let ctor = self.row_ctor(t);
        let mut read_parts: Vec<String> = Vec::new();
        let mut general_read = false;
        for ok in oks.iter().take(nread) {
            match ok {
                Some(ok) => read_parts.push(ok.clone()),
                None => general_read = true,
            }
        }
        let miss = if bang {
            "throw new __NoonNotFound();"
        } else {
            ""
        };
        let kw = if ind.is_empty() {
            if let Some(tx) = self.tx.as_mut() {
                tx.decls.push(r.clone());
                tx.decls.push(name.to_string());
            }
            ""
        } else {
            "const "
        };
        let mut out = format!("{ind}{kw}{r} = {call};\n");
        out.push_str(&self.oracle_fused(t, l, &keys, &oks, &r, ind));
        let read_ok = if read_parts.is_empty() {
            "true".to_string()
        } else {
            read_parts.join(" && ")
        };
        if bang {
            out.push_str(&format!(
                "{ind}if ({r} === null || !({read_ok})) {miss}\n{ind}{kw}{name} = {ctor}({r});\n"
            ));
            if general_read {
                out.push_str(&format!(
                    "{ind}if (!{}) {miss}\n",
                    self.general_js(t, PolicyAction::Read, name)
                ));
            }
        } else {
            let general = if general_read {
                format!(
                    " && {}",
                    self.general_js(t, PolicyAction::Read, &format!("{ctor}({r})"))
                )
            } else {
                String::new()
            };
            out.push_str(&format!(
                "{ind}{kw}{name} = {r} !== null && ({read_ok}){general} ? {ctor}({r}) : null;\n"
            ));
        }
        if bang {
            let held = self.fresh("img");
            out.push_str(&format!("{ind}{held} = {name};\n"));
            if let Some(tx) = self.tx.as_mut() {
                tx.decls.push(held.clone());
                tx.held.push(Held {
                    local: l,
                    table: t,
                    var: held.clone(),
                });
            }
            for (k, ok) in keys.iter().zip(&oks) {
                if let Some(ok) = ok
                    && let Some(q) = self.key_q(k)
                {
                    self.record_answer(*k, format!("({ok})"), &q, t);
                }
            }
            out.push_str(&self.memo_record_js(t, &keys[..nread], &oks[..nread], name, ind));
        }
        out
    }

    /// `Table.get`/`get!` in a mutation or server action body.
    pub fn tx_get_row(
        &mut self,
        f: &Function,
        t: TableRef,
        bang: bool,
        id_expr: &Expr,
        id_js: &str,
        ctx: FxCtx,
    ) -> String {
        if self.tx.is_none() || ctx == FxCtx::Host {
            let get = self.get_row_js(t, id_js);
            return if bang {
                format!(
                    "((__r) => {{ if (__r === null) throw new __NoonNotFound(); return __r; }})({get})"
                )
            } else {
                get
            };
        }
        // A row the transaction holds.
        if let Sym::Local(l) = self.sym_of(id_expr)
            && let Some((ht, var)) = self.held_var(l)
            && ht == t
        {
            return var;
        }
        let mutation = self.tx.as_ref().is_some_and(|tx| tx.mutation);
        if !mutation {
            let get = self.get_row_js(t, id_js);
            return if bang {
                format!(
                    "((__r) => {{ if (__r === null) throw new __NoonNotFound(); return __r; }})({get})"
                )
            } else {
                get
            };
        }
        let binding = self.tx.as_mut().and_then(|tx| tx.binding.take());
        let _ = f;
        let l = binding.unwrap_or(usize::MAX);
        let name = self.fresh("got");
        let body = self.fetch_row_local(t, l, &name, id_js, bang, "");
        if binding.is_none() {
            // Not bound to a local: nothing later refers to its held image.
            if let Some(tx) = self.tx.as_mut() {
                tx.held.retain(|h| h.local != usize::MAX);
            }
        }
        format!("(() => {{ {} return {name}; }})()", body.replace('\n', " "))
    }

    /// Point check of keys not answered, on the row with id `id_js`
    /// (row-anchored): returns the code computing `ok` into `var`.
    /// `img` names the row's image when the transaction holds it: questions
    /// with residuals then select their SQL atoms and run the residuals over
    /// it.
    fn point_check_js(
        &mut self,
        t: TableRef,
        keys: &[QKey],
        id_js: &str,
        img: Option<&str>,
        var: &str,
    ) -> String {
        let tsql = sql_table_name(self.tir.table_name(t));
        let mut sel = Select::from(&tsql, Some(sqlterm::Alias::T));
        let mut mixed = Vec::new();
        let mut general = Vec::new();
        let r = format!("{var}r");
        let mut checks = Vec::new();
        for k in keys {
            match self.key_q(k) {
                Some(KeyQ::Sql(q)) => {
                    let (kq, by_id) = self.key_question(t, k);
                    let label = match by_id {
                        Some(c) => Label::ById(kq, c),
                        None => Label::Question(kq),
                    };
                    let i = sel.projs.len();
                    let name = if i == 0 {
                        "ok".to_string()
                    } else {
                        format!("ok_{}", i + 1)
                    };
                    sel.projs.push(Proj::Named(B::of(&q, &[]), name, label));
                    checks.push(format!("{r}[{i}] === 1"));
                }
                Some(KeyQ::Mixed(m)) if img.is_some() => mixed.push((*k, m)),
                _ => general.push(*k),
            }
        }
        let mut atom_cols: Vec<Vec<usize>> = Vec::new();
        for (k, m) in &mixed {
            let (kq, _) = self.key_question(t, k);
            let mut at = Vec::new();
            for (i, a) in m.atoms().iter().enumerate() {
                let name = format!("ok_{}", sel.projs.len() + 1);
                sel.projs
                    .push(Proj::Named(B::of(a, &[]), name, Label::Atom(kq.clone(), i)));
                at.push(sel.projs.len() - 1);
            }
            atom_cols.push(at);
        }
        let mixed_q: Vec<sqlterm::Question> = mixed
            .iter()
            .map(|(k, _)| self.key_question(t, k).0)
            .collect();
        let mixed: Vec<policy_sql::MixedQ> = mixed.into_iter().map(|(_, m)| m).collect();
        let mut out = String::new();
        let stmt = !sel.projs.is_empty();
        if stmt {
            let stmt = sel.where_eq(0, "id", 0).stmt();
            let binds = self.binds_js(&stmt, &[format!("idOf({id_js})")], "", None);
            let s = self.stmt(stmt);
            out.push_str(&format!(
                "const {r} = __host.sql.get({s}, [{}]); ",
                binds.join(", ")
            ));
        }
        for ((m, at), mq) in mixed.iter().zip(&atom_cols).zip(&mixed_q) {
            let im = img.expect("held image");
            let js = self.mixed_js(
                t,
                m,
                &mut |i, _| Some(format!("{r}[{}] === 1", at[i])),
                im,
                mq,
            );
            checks.push(js);
        }
        for k in general {
            let (tt, row) = match (k.q, k.subj) {
                (QTable::Scope(s), SubjSym::ScopeOf(_)) => {
                    let st = TableRef::Scope(s);
                    let base = match img {
                        Some(im) => format!("{im}._scope"),
                        None => format!("{}._scope", self.get_row_js(t, id_js)),
                    };
                    (st, self.get_row_js(st, &base))
                }
                (QTable::Scope(s), _) => (
                    TableRef::Scope(s),
                    img.map(str::to_string)
                        .unwrap_or_else(|| self.get_row_js(t, id_js)),
                ),
                (QTable::Own(tt), _) => (
                    tt,
                    img.map(str::to_string)
                        .unwrap_or_else(|| self.get_row_js(t, id_js)),
                ),
            };
            checks.push(format!(
                "((__g) => __g !== null && {})({row})",
                self.general_js(tt, k.action, "__g")
            ));
        }
        let ok = if checks.is_empty() {
            "true".to_string()
        } else if stmt {
            format!("{r} !== null && {}", checks.join(" && "))
        } else {
            checks.join(" && ")
        };
        out.push_str(&format!("const {var} = {ok};"));
        let hook = self.oracle_keys(keys, id_js, img, var);
        if !hook.is_empty() {
            out.push_str(&format!(" {hook}"));
        }
        out
    }

    /// The decision of a question on a row image (a new or updated row):
    /// statement-free rules run in JavaScript, others as one point check.
    pub(super) fn image_check_js(
        &mut self,
        t: TableRef,
        action: PolicyAction,
        q: Option<KeyQ>,
        img: &str,
    ) -> String {
        self.image_check(t, action, q, img, false)
    }

    /// Checks `t`'s own policy on an existing database row `img` without
    /// emitting `Stmt::Image` (which binds row-image columns, forbidden in
    /// route loads). Pure JS rules run inline; non-JS SQL rules run as a key
    /// lookup over `img`'s id/entity_id; mixed rules with non-JS atoms use
    /// `general_js`.
    pub(super) fn existing_own_check_js(
        &mut self,
        t: TableRef,
        action: PolicyAction,
        q: Option<KeyQ>,
        img: &str,
    ) -> String {
        match q {
            None => self.general_js(t, action, img),
            Some(KeyQ::Sql(b)) => {
                if is_pure(&b) && B::of(&b, &[]).js_form() {
                    self.image_check_js(t, action, Some(KeyQ::Sql(b)), img)
                } else if let TableRef::Component(_) = t {
                    let tsql = sql_table_name(self.tir.table_name(t));
                    let mut sel = Select::from(&tsql, Some(sqlterm::Alias::T));
                    sel.projs.push(Proj::Named(
                        B::of(&b, &[]),
                        "ok".into(),
                        Label::Question(self.qn(t, action, true)),
                    ));
                    let stmt = sel.where_eq(0, "entity_id", 0).stmt();
                    let binds = self.binds_js(&stmt, &[format!("{img}.entity_id")], "", None);
                    let s = self.stmt(stmt);
                    let hook = self.oracle_own(t, action, img, "__o");
                    format!(
                        "(() => {{ const __r = __host.sql.get({s}, [{}]); const __o = __r !== null && __r[0] === 1; {hook} return __o; }})()",
                        binds.join(", ")
                    )
                } else {
                    let row_t = match t {
                        TableRef::Tag(i) => self.tir.tags[i].target,
                        other => other,
                    };
                    let tsql = sql_table_name(self.tir.table_name(row_t));
                    let stmt = sqlterm::Stmt::Guard(
                        tsql,
                        "id".into(),
                        B::of(&b, &[]),
                        "ok".into(),
                        Label::Question(self.qn(t, action, true)),
                    );
                    let binds = self.binds_js(&stmt, &[format!("idOf({img})")], "", None);
                    let s = self.stmt(stmt);
                    let hook = self.oracle_own(t, action, img, "__o");
                    format!(
                        "(() => {{ const __o = __host.sql.get({s}, [{}])[0] === 1; {hook} return __o; }})()",
                        binds.join(", ")
                    )
                }
            }
            Some(KeyQ::Mixed(m)) => {
                if m.atoms()
                    .iter()
                    .all(|a| is_pure(a) && B::of(a, &[]).js_form())
                {
                    self.image_check_js(t, action, Some(KeyQ::Mixed(m)), img)
                } else {
                    self.general_js(t, action, img)
                }
            }
        }
    }

    /// An image check of the whole question of `t` (checked by the oracle).
    fn image_check_js_full(
        &mut self,
        t: TableRef,
        action: PolicyAction,
        q: Option<KeyQ>,
        img: &str,
    ) -> String {
        self.image_check(t, action, q, img, true)
    }

    fn image_check(
        &mut self,
        t: TableRef,
        action: PolicyAction,
        q: Option<KeyQ>,
        img: &str,
        full: bool,
    ) -> String {
        match q {
            None => self.general_js(t, action, img),
            Some(KeyQ::Mixed(m)) => {
                // Statement-free atoms run in JavaScript; the others are the
                // columns of one `SELECT` over the image.
                let row_t = match t {
                    TableRef::Tag(i) => self.tir.tags[i].target,
                    other => other,
                };
                let qn = self.qn(t, action, !full);
                let mut sel = Vec::new();
                let mut at: Vec<Option<usize>> = Vec::new();
                for (k, a) in m.atoms().iter().enumerate() {
                    if is_pure(a) && B::of(a, &[]).js_form() {
                        at.push(None);
                    } else {
                        sel.push((
                            B::of(a, &[]),
                            format!("ok_{}", sel.len() + 1),
                            Label::Atom(qn.clone(), k),
                        ));
                        at.push(Some(sel.len() - 1));
                    }
                }
                let mut pre = String::new();
                if !sel.is_empty() {
                    let tsql = sql_table_name(self.tir.table_name(row_t));
                    let stmt = sqlterm::Stmt::Image(tsql, sel);
                    let binds = self.binds_js(&stmt, &[], img, Some(row_t));
                    let s = self.stmt(stmt);
                    pre = format!("const __ir = __host.sql.get({s}, [{}]); ", binds.join(", "));
                }
                let js = self.mixed_js(
                    t,
                    &m,
                    &mut |i, _| at[i].map(|c| format!("__ir[{c}] === 1")),
                    img,
                    &qn,
                );
                let hook = if full {
                    self.oracle_image(t, action, img, "__o")
                } else {
                    self.oracle_own(t, action, img, "__o")
                };
                format!("(() => {{ {pre}const __o = {js}; {hook} return __o; }})()")
            }
            Some(KeyQ::Sql(q)) => {
                let qn = self.qn(t, action, !full);
                if is_pure(&q)
                    && let Some(js) = self.js_decision(&q, img, Label::Question(qn.clone()))
                {
                    let hook = if full {
                        self.oracle_image(t, action, img, "__o")
                    } else {
                        self.oracle_own(t, action, img, "__o")
                    };
                    if hook.is_empty() {
                        return js;
                    }
                    return format!("((__o) => {{ {hook} return __o; }})({js})");
                }
                let row_t = match t {
                    TableRef::Tag(i) => self.tir.tags[i].target,
                    other => other,
                };
                let tsql = sql_table_name(self.tir.table_name(row_t));
                let stmt = sqlterm::Stmt::Image(
                    tsql,
                    vec![(B::of(&q, &[]), "ok".into(), Label::Question(qn))],
                );
                let binds = self.binds_js(&stmt, &[], img, Some(row_t));
                let s = self.stmt(stmt);
                let sql_ok = format!("(__host.sql.get({s}, [{}])[0] === 1)", binds.join(", "));
                let hook = if full {
                    self.oracle_image(t, action, img, "__o")
                } else {
                    self.oracle_own(t, action, img, "__o")
                };
                if !hook.is_empty() {
                    return format!("((__o) => {{ {hook} return __o; }})({sql_ok})");
                }
                sql_ok
            }
        }
    }

    /// The image-mode question `action` of the whole table `t` (with its
    /// inherited parent question) on an image.
    fn full_question(&self, t: TableRef, action: PolicyAction) -> Option<KeyQ> {
        if let Some(q) = Translator::new(self.tir).question(t, action) {
            return Some(KeyQ::Sql(q));
        }
        // Without a parent question, the whole question is the own rules.
        let parentless = match t {
            TableRef::Scope(_) => true,
            TableRef::Entity(e) => self.tir.entities[e].scope.is_none(),
            _ => false,
        };
        if !parentless {
            return None;
        }
        Translator::new(self.tir)
            .own_mixed(t, action)
            .map(KeyQ::Mixed)
    }

    /// The own rules of `t` for `action` as SQL or with residuals.
    pub(super) fn own_q(&self, t: TableRef, action: PolicyAction) -> Option<KeyQ> {
        let mut tr = Translator::new(self.tir);
        match tr.own_question(t, action) {
            Some(q) => Some(KeyQ::Sql(q)),
            None if !matches!(t, TableRef::Component(_)) => {
                tr.own_mixed(t, action).map(KeyQ::Mixed)
            }
            None => None,
        }
    }

    /// A new image object of `t` from field expressions by column name.
    fn image_js(
        &self,
        t: TableRef,
        fields: &HashMap<String, String>,
        base: Option<&str>,
    ) -> String {
        let parts: Vec<String> = self
            .row_cols(t)
            .iter()
            .map(|(c, _)| {
                let v = fields
                    .get(c)
                    .cloned()
                    .or_else(|| base.map(|b| format!("{b}.{c}")))
                    .unwrap_or_else(|| "null".into());
                format!("{c}: {v}")
            })
            .collect();
        format!("{{ {} }}", parts.join(", "))
    }

    /// The tags and components of `t` whose writes enter the change list.
    fn synced_members(&self, t: TableRef) -> (Vec<usize>, Vec<usize>) {
        let tags = (0..self.tir.tags.len())
            .filter(|&i| {
                self.tir.tags[i].target == t
                    && crate::routing::is_synced(self.tir, TableRef::Tag(i))
            })
            .collect();
        let comps = (0..self.tir.components.len())
            .filter(|&i| {
                self.tir.components[i].target == t
                    && crate::routing::is_synced(self.tir, TableRef::Component(i))
            })
            .collect();
        (tags, comps)
    }

    /// The synced columns of component `c` an image carries.
    fn comp_wire_cols(&self, c: usize) -> Vec<String> {
        self.tir.components[c]
            .columns
            .iter()
            .filter(|ci| ci.modifier != crate::ast::ColumnModifier::Server)
            .map(|ci| ci.name.clone())
            .collect()
    }

    /// The presence flags (and component columns) of a newly inserted row of
    /// `t`: no tags and no components.
    fn fresh_extras_js(&self, t: TableRef) -> String {
        let (tags, comps) = self.synced_members(t);
        let mut parts = Vec::new();
        for i in tags {
            parts.push(format!("has_{}: false", self.tir.tags[i].name));
        }
        for c in comps {
            let name = &self.tir.components[c].name;
            parts.push(format!("has_{name}: false"));
            for col in self.comp_wire_cols(c) {
                parts.push(format!("\"{name}.{col}\": null"));
            }
        }
        if parts.is_empty() {
            "null".into()
        } else {
            format!("{{ {} }}", parts.join(", "))
        }
    }

    /// Records a write in the transaction's write log with the columns of
    /// existing rows it assigns (none for an insert, `None` for every column).
    fn log_write_js(&self, t: TableRef, cols: Option<&[String]>) -> String {
        let tsql = sql_table_name(self.tir.table_name(t));
        let cs = match cols {
            Some(cs) => {
                let q: Vec<String> = cs.iter().map(|c| format!("{c:?}")).collect();
                format!("[{}]", q.join(", "))
            }
            None => "null".into(),
        };
        format!("__tx.w.push([{tsql:?}, {cs}]);")
    }

    /// After a write to the viewer's own row, later statements bind its new
    /// values.
    fn rebind_viewer_js(&self, t: TableRef, cur: &str, img: &str) -> String {
        if self.tir.auth_user.map(TableRef::Entity) != Some(t) {
            return String::new();
        }
        let fields: Vec<String> = self
            .viewer_cols()
            .iter()
            .map(|c| format!("{c}: {img}.{c}"))
            .collect();
        format!(
            "if (__viewer && {cur}.id === __viewer.id) __viewer.user = {{ {} }};\n",
            fields.join(", ")
        )
    }

    /// The transaction-memory key of question `k` about the row with id
    /// `id_js` (whose scope is `scope_js`), as JavaScript; `None` when the
    /// scope is not known.
    pub(super) fn memo_key_js(
        &self,
        k: &QKey,
        id_js: &str,
        scope_js: Option<&str>,
    ) -> Option<String> {
        let a = action_name(k.action);
        Some(match (k.q, k.subj) {
            (QTable::Scope(s), SubjSym::Row(_)) => {
                format!("\"S:{}:{a}:\" + {id_js}", self.tir.scopes[s].name)
            }
            (QTable::Scope(s), SubjSym::ScopeOf(_)) => {
                format!("\"S:{}:{a}:\" + {}", self.tir.scopes[s].name, scope_js?)
            }
            (QTable::Own(t), _) => format!("\"O:{}:{a}:\" + {id_js}", self.tir.table_name(t)),
        })
    }

    /// The transaction-memory keys of the read question of `t` on a row;
    /// `None` when a part has no translation or its scope is not known.
    pub(super) fn read_memo_keys(
        &self,
        t: TableRef,
        id_js: &str,
        scope_js: Option<&str>,
    ) -> Option<Vec<String>> {
        self.base_keys(t, PolicyAction::Read, usize::MAX)
            .iter()
            .map(|k| {
                self.key_q(k)?;
                self.memo_key_js(k, id_js, scope_js)
            })
            .collect()
    }

    /// Records in transaction memory the read answers of a fetched row local.
    fn memo_record_js(
        &self,
        t: TableRef,
        keys: &[QKey],
        oks: &[Option<String>],
        name: &str,
        ind: &str,
    ) -> String {
        let mut out = String::new();
        for (k, ok) in keys.iter().zip(oks) {
            if k.action != PolicyAction::Read {
                continue;
            }
            let (Some(ok), Some(q)) = (ok, self.key_q(k)) else {
                continue;
            };
            let Some(key) =
                self.memo_key_js(k, &format!("{name}.id"), Some(&format!("{name}._scope")))
            else {
                continue;
            };
            let (subj, scope_of) = match (k.q, k.subj) {
                (QTable::Scope(s), SubjSym::Row(_)) => (TableRef::Scope(s), false),
                (QTable::Scope(s), SubjSym::ScopeOf(_)) => (TableRef::Scope(s), true),
                _ => (t, false),
            };
            let (tables, mut cols) = self.key_deps(&q, if scope_of { t } else { subj });
            // A scope question over `_scope` reads no column of the scope row
            // itself; only the scope row's removal changes it.
            if scope_of {
                cols.clear();
            }
            let tables: Vec<String> = tables.iter().map(|x| format!("{x:?}")).collect();
            let cols: Vec<String> = cols.iter().map(|x| format!("{x:?}")).collect();
            out.push_str(&format!(
                "{ind}__txAns(__tx, {key}, ({ok}), [{}], {:?}, [{}]);\n",
                tables.join(", "),
                sql_table_name(self.tir.table_name(subj)),
                cols.join(", ")
            ));
        }
        out
    }

    /// The read decision of `t` on the image `img` and the tables it reads
    /// besides the image (SQL names; `None` when not known).
    pub(super) fn read_image_check(
        &mut self,
        t: TableRef,
        img: &str,
    ) -> (String, Option<Vec<String>>) {
        let q = self.full_question(t, PolicyAction::Read);
        let deps = q
            .as_ref()
            .map(|kq| self.key_deps(kq, t).0.into_iter().collect());
        (
            self.image_check_js_full(t, PolicyAction::Read, q, img),
            deps,
        )
    }

    /// A row write in a mutation or server action body.
    #[allow(clippy::too_many_arguments)]
    pub(super) fn tx_row_write(
        &mut self,
        f: &Function,
        table: TableRef,
        kind: WriteKind,
        cols: &[String],
        a: &[String],
        ops: &[Expr],
        ctx: FxCtx,
        ind: usize,
        bind_out: WriteBind<'_>,
    ) -> String {
        let p = " ".repeat(ind);
        let tir = self.tir;
        let mutation = ctx == FxCtx::Mutation;
        let stmt_write = self.tx.as_ref().is_some_and(|tx| tx.stmt_write);
        let tname = tir.table_name(table).to_string();
        let tsql = sql_table_name(&tname);
        let ensure = if mutation { "" } else { "__ensureTx(); " };
        if !mutation {
            self.cf_action(CountNode::TxOpen);
        }
        let col_ty = |n: &str| {
            tir.table_columns(table)
                .iter()
                .find(|c| c.name == n)
                .map(|c| c.ty.clone())
        };
        let null_lit = |i: usize| {
            ops.get(i)
                .is_some_and(|e| matches!(e.kind, ExprKind::Lit(crate::nir::Value::None)))
        };
        let val = |i: usize| {
            if null_lit(i) {
                "null".to_string()
            } else {
                a[i].clone()
            }
        };
        let bind = |i: usize, n: &str| -> String {
            if null_lit(i) {
                return "null".into();
            }
            match col_ty(n) {
                Some(ty) => JsEmitter::sql_bind_expr(&ty, &a[i]),
                None => a[i].clone(),
            }
        };
        let mut out = String::new();
        let mut insert_img: Option<String> = None;
        match (table, kind) {
            (TableRef::Scope(_) | TableRef::Entity(_), WriteKind::Insert) => {
                let scoped =
                    matches!(table, TableRef::Entity(e) if tir.entities[e].scope.is_some());
                let mut names = vec!["id".to_string()];
                let mut binds = vec![format!("idOf({})", a[0])];
                let mut fields: HashMap<String, String> = HashMap::new();
                fields.insert("id".into(), format!("idOf({})", a[0]));
                let mut i = 1;
                if scoped {
                    names.push("_scope".into());
                    binds.push(format!("idOf({})", a[1]));
                    fields.insert("_scope".into(), format!("idOf({})", a[1]));
                    i = 2;
                }
                for (k, c) in cols.iter().enumerate() {
                    let j = i + k;
                    names.push(c.clone());
                    binds.push(bind(j, c));
                    let v = match col_ty(c) {
                        Some(Ty::Scope(_) | Ty::Entity(_) | Ty::Id(_)) => {
                            format!("idOf({})", val(j))
                        }
                        Some(Ty::Option(inner))
                            if matches!(
                                inner.as_ref(),
                                Ty::Scope(_) | Ty::Entity(_) | Ty::Id(_)
                            ) =>
                        {
                            format!("((__v) => __v === null ? null : idOf(__v))({})", val(j))
                        }
                        _ => val(j),
                    };
                    fields.insert(c.clone(), v);
                }
                let img = self.fresh("new");
                if let Some(tx) = self.tx.as_mut() {
                    tx.decls.push(img.clone());
                }
                out.push_str(&format!(
                    "{p}{ensure}{img} = {};\n",
                    self.image_js(table, &fields, None)
                ));
                if mutation {
                    let mut checks: Vec<String> = Vec::new();
                    if scoped {
                        let TableRef::Entity(e) = table else {
                            unreachable!()
                        };
                        let s = tir.entities[e].scope.unwrap();
                        let key = match self.sym_of(&ops[1]) {
                            Sym::Local(l) => Some(QKey {
                                q: QTable::Scope(s),
                                action: PolicyAction::Update,
                                subj: SubjSym::Row(l),
                            }),
                            Sym::ScopeOf(l) => Some(QKey {
                                q: QTable::Scope(s),
                                action: PolicyAction::Update,
                                subj: SubjSym::ScopeOf(l),
                            }),
                            Sym::Unknown => None,
                        };
                        match key.and_then(|k| self.answer_of(&k)) {
                            Some(js) => checks.push(js),
                            None => {
                                let st = TableRef::Scope(s);
                                let c = self.point_check_js(
                                    st,
                                    &[QKey {
                                        q: QTable::Scope(s),
                                        action: PolicyAction::Update,
                                        subj: SubjSym::Row(usize::MAX),
                                    }],
                                    &format!("{img}._scope"),
                                    None,
                                    "__sok",
                                );
                                out.push_str(&format!(
                                    "{p}{{ {c} if (!__sok) throw new __NoonDenied(); }}\n"
                                ));
                            }
                        }
                        if tir.entities[e].has_policy {
                            let q = self.own_q(table, PolicyAction::Insert);
                            checks.push(self.image_check_js(table, PolicyAction::Insert, q, &img));
                        }
                    } else {
                        let q = self.full_question(table, PolicyAction::Insert);
                        checks.push(self.image_check_js_full(table, PolicyAction::Insert, q, &img));
                    }
                    if !checks.is_empty() {
                        out.push_str(&format!(
                            "{p}if (!({})) throw new __NoonDenied();\n",
                            checks.join(" && ")
                        ));
                    }
                }
                let stmt =
                    sqlterm::Stmt::Insert(sqlterm::InsertMode::Plain, tsql.clone(), names.clone());
                let run = self.sql_run_js(stmt, &binds);
                out.push_str(&format!(
                    "{p}{run};\n{p}{}\n",
                    self.log_write_js(table, Some(&[]))
                ));
                if crate::routing::is_synced(tir, table) {
                    out.push_str(&format!(
                        "{p}__tx.changes.push([{tname:?}, null, {img}, null, {}]);\n",
                        self.fresh_extras_js(table)
                    ));
                }
                self.invalidate(table, None);
                if stmt_write {
                    let bound_local = self.tx.as_mut().and_then(|tx| tx.binding.take());
                    if let Sym::Local(l) = self.sym_of(&ops[0])
                        && let Some(tx) = self.tx.as_mut()
                    {
                        tx.held.push(Held {
                            local: l,
                            table,
                            var: img.clone(),
                        });
                    }
                    if let Some(l) = bound_local
                        && let Some(tx) = self.tx.as_mut()
                    {
                        tx.held.push(Held {
                            local: l,
                            table,
                            var: img.clone(),
                        });
                    }
                }
                insert_img = Some(img);
            }
            (TableRef::Scope(_) | TableRef::Entity(_), WriteKind::Update | WriteKind::Delete) => {
                let action = if kind == WriteKind::Update {
                    PolicyAction::Update
                } else {
                    PolicyAction::Delete
                };
                let (cur, cur_setup) =
                    self.current_image(table, &ops[0], &a[0], action, mutation, &p);
                out.push_str(&format!("{p}{ensure}"));
                out.push_str(cur_setup.trim_start());
                if kind == WriteKind::Update {
                    let mut fields: HashMap<String, String> = HashMap::new();
                    let mut set_cols: Vec<String> = Vec::new();
                    let mut binds = Vec::new();
                    for (k, c) in cols.iter().enumerate() {
                        set_cols.push(c.clone());
                        binds.push(bind(k + 1, c));
                        let v = match col_ty(c) {
                            Some(Ty::Scope(_) | Ty::Entity(_) | Ty::Id(_)) => {
                                format!("idOf({})", val(k + 1))
                            }
                            Some(Ty::Option(inner))
                                if matches!(
                                    inner.as_ref(),
                                    Ty::Scope(_) | Ty::Entity(_) | Ty::Id(_)
                                ) =>
                            {
                                format!(
                                    "((__v) => __v === null ? null : idOf(__v))({})",
                                    val(k + 1)
                                )
                            }
                            _ => val(k + 1),
                        };
                        fields.insert(c.clone(), v);
                    }
                    let img = self.fresh("new");
                    out.push_str(&format!(
                        "{p}const {img} = {};\n",
                        self.image_js(table, &fields, Some(&cur))
                    ));
                    if mutation {
                        // Re-check on the new image the questions that read an assigned column.
                        let mut post = Vec::new();
                        let x = match self.sym_of(&ops[0]) {
                            Sym::Local(l) => l,
                            _ => usize::MAX,
                        };
                        for k in self.base_keys(table, action, x) {
                            let q = self.key_q(&k);
                            let reads_assigned = match &q {
                                Some(q) => {
                                    self.key_deps(q, table).1.iter().any(|c| cols.contains(c))
                                }
                                None => true,
                            };
                            if reads_assigned {
                                let tt = match k.q {
                                    QTable::Scope(s) => TableRef::Scope(s),
                                    QTable::Own(t) => t,
                                };
                                if k.subj == SubjSym::ScopeOf(x) {
                                    continue;
                                }
                                post.push(self.image_check_js(tt, action, q, &img));
                            }
                        }
                        if !post.is_empty() {
                            out.push_str(&format!(
                                "{p}if (!({})) throw new __NoonDenied();\n",
                                post.join(" && ")
                            ));
                        }
                    }
                    binds.push(format!("{cur}.id"));
                    let stmt = sqlterm::Stmt::Update(tsql.clone(), set_cols.clone(), "id".into());
                    let run = self.sql_run_js(stmt, &binds);
                    out.push_str(&format!(
                        "{p}{run};\n{p}{}\n",
                        self.log_write_js(table, Some(cols))
                    ));
                    if crate::routing::is_synced(tir, table) {
                        out.push_str(&format!(
                            "{p}__tx.changes.push([{tname:?}, {cur}, {img}, null, null]);\n"
                        ));
                    }
                    out.push_str(&format!("{p}{}", self.rebind_viewer_js(table, &cur, &img)));
                    if let Sym::Local(l) = self.sym_of(&ops[0])
                        && let Some((_, var)) = self.held_var(l)
                    {
                        out.push_str(&format!("{p}{var} = {img};\n"));
                    }
                    self.invalidate(table, Some(cols));
                } else {
                    // Cascaded rows: one statement per cascading child table.
                    let mut chain: Vec<(TableRef, sqlterm::Stmt)> = Vec::new();
                    self.cascade_selects(table, None, &mut chain, 0);
                    for (child, sql) in &chain {
                        let s = self.stmt(sql.clone());
                        let ctor = self.row_ctor(*child);
                        let cname = tir.table_name(*child);
                        if crate::routing::is_synced(tir, *child) {
                            out.push_str(&format!(
                                "{p}for (const __c of __host.sql.all({s}, [{cur}.id])) __tx.changes.push([{cname:?}, {ctor}(__c), null, null, null]);\n"
                            ));
                        } else {
                            out.push_str(&format!("{p}__host.sql.all({s}, [{cur}.id]);\n"));
                        }
                    }
                    let stmt = sqlterm::Stmt::Delete(tsql.clone(), "id".into());
                    let run = self.sql_run_js(stmt, &[format!("{cur}.id")]);
                    out.push_str(&format!(
                        "{p}{run};\n{p}{}\n",
                        self.log_write_js(table, None)
                    ));
                    for (child, _) in &chain {
                        out.push_str(&format!("{p}{}\n", self.log_write_js(*child, None)));
                    }
                    if crate::routing::is_synced(tir, table) {
                        out.push_str(&format!(
                            "{p}__tx.changes.push([{tname:?}, {cur}, null, null, null]);\n"
                        ));
                    }
                    self.invalidate(table, None);
                    for (child, _) in &chain {
                        self.invalidate(*child, None);
                    }
                    if let Sym::Local(l) = self.sym_of(&ops[0])
                        && let Some(tx) = self.tx.as_mut()
                    {
                        tx.held.retain(|h| h.local != l);
                    }
                }
            }
            (TableRef::Tag(t_idx), _) => {
                let target = tir.tags[t_idx].target;
                let action = if kind == WriteKind::Delete {
                    PolicyAction::Delete
                } else {
                    PolicyAction::Insert
                };
                let (cur, cur_setup) =
                    self.current_image(target, &ops[0], &a[0], PolicyAction::Update, mutation, &p);
                out.push_str(&format!("{p}{ensure}"));
                out.push_str(cur_setup.trim_start());
                if mutation
                    && tir
                        .policy_for(crate::tir::PolicyTarget::Tag(t_idx))
                        .is_some()
                {
                    let x = match self.sym_of(&ops[0]) {
                        Sym::Local(l) => l,
                        _ => usize::MAX,
                    };
                    let k = QKey {
                        q: QTable::Own(table),
                        action,
                        subj: SubjSym::Row(x),
                    };
                    let c = match self.answer_of(&k) {
                        Some(js) => js,
                        None => match self.own_q(table, action) {
                            Some(q) => self.image_check_js(table, action, Some(q), &cur),
                            None => {
                                self.count_policy_call(&tname, &[action]);
                                format!(
                                    "policy_{tname}(__host, __viewer, {:?}, {cur}.id, {cur})",
                                    action_name(action)
                                )
                            }
                        },
                    };
                    out.push_str(&format!("{p}if (!({c})) throw new __NoonDenied();\n"));
                }
                let stmt = if kind == WriteKind::Delete {
                    sqlterm::Stmt::Delete(tsql.clone(), "entity_id".into())
                } else {
                    sqlterm::Stmt::Insert(
                        sqlterm::InsertMode::OrIgnore,
                        tsql.clone(),
                        vec!["entity_id".into()],
                    )
                };
                let run = self.sql_run_js(stmt, &[format!("{cur}.id")]);
                let tn = tir.table_name(target);
                // The statement's change count tells whether the tag was present before.
                out.push_str(&format!(
                    "{p}const __tc = {run}.changes;\n{p}{}\n",
                    self.log_write_js(table, None)
                ));
                if crate::routing::is_synced(tir, table) && crate::routing::is_synced(tir, target) {
                    let flag = format!("has_{}", tir.tags[t_idx].name);
                    let (old, new) = if kind == WriteKind::Delete {
                        ("__tc === 1", "false")
                    } else {
                        ("__tc === 0", "true")
                    };
                    out.push_str(&format!(
                        "{p}__tx.changes.push([{tn:?}, {cur}, {cur}, {{ {flag}: {old} }}, {{ {flag}: {new} }}]);\n"
                    ));
                }
                self.invalidate(table, None);
            }
            (TableRef::Component(c_idx), _) => {
                let target = tir.components[c_idx].target;
                let (cur, cur_setup) =
                    self.current_image(target, &ops[0], &a[0], PolicyAction::Update, mutation, &p);
                out.push_str(&format!("{p}{ensure}"));
                out.push_str(cur_setup.trim_start());
                let existing = self.get_comp_js(c_idx, &format!("{cur}.id"));
                let cname = tir.components[c_idx].name.clone();
                let wire_cols = self.comp_wire_cols(c_idx);
                // The presence flag and columns before the write, when the
                // body fetched the existing component.
                let old_x = {
                    let mut parts = vec![format!("has_{cname}: __existing !== null")];
                    for c in &wire_cols {
                        parts.push(format!(
                            "\"{cname}.{c}\": __existing === null ? null : __existing.{c}"
                        ));
                    }
                    format!("{{ {} }}", parts.join(", "))
                };
                let mut new_x = vec![format!("has_{cname}: {}", kind == WriteKind::Insert)];
                if kind == WriteKind::Insert {
                    let mut names = vec!["entity_id".to_string()];
                    let mut binds = vec![format!("{cur}.id")];
                    let mut obj = vec![format!("entity_id: {cur}.id")];
                    let mut ups = Vec::new();
                    for (k, c) in cols.iter().enumerate() {
                        names.push(c.clone());
                        binds.push(bind(k + 1, c));
                        obj.push(format!("{c}: {}", val(k + 1)));
                        ups.push(c.clone());
                        if wire_cols.contains(c) {
                            new_x.push(format!("\"{cname}.{c}\": {}", val(k + 1)));
                        }
                    }
                    if mutation {
                        let qi = self.full_question(table, PolicyAction::Insert);
                        let qu = self.full_question(table, PolicyAction::Update);
                        let ci =
                            self.image_check_js_full(table, PolicyAction::Insert, qi, "__cimg");
                        let cu =
                            self.image_check_js_full(table, PolicyAction::Update, qu, "__cimg");
                        out.push_str(&format!(
                            "{p}const __existing = {existing};\n{p}const __cimg = {{ {} }};\n{p}if (!(__existing ? {cu} : {ci})) throw new __NoonDenied();\n",
                            obj.join(", ")
                        ));
                    }
                    let mode = if ups.is_empty() {
                        sqlterm::InsertMode::OrIgnore
                    } else {
                        sqlterm::InsertMode::Upsert("entity_id".into(), ups.clone())
                    };
                    let stmt = sqlterm::Stmt::Insert(mode, tsql.clone(), names.clone());
                    let run = self.sql_run_js(stmt, &binds);
                    out.push_str(&format!("{p}{run};\n"));
                } else {
                    let stmt = sqlterm::Stmt::Delete(tsql.clone(), "entity_id".into());
                    let run = self.sql_run_js(stmt, &[format!("{cur}.id")]);
                    if mutation {
                        let qd = self.full_question(table, PolicyAction::Delete);
                        let cd =
                            self.image_check_js_full(table, PolicyAction::Delete, qd, "__existing");
                        out.push_str(&format!(
                            "{p}const __existing = {existing};\n{p}if (__existing !== null) {{\n{p}  if (!({cd})) throw new __NoonDenied();\n{p}  {run};\n{p}}}\n"
                        ));
                    } else {
                        out.push_str(&format!("{p}{run};\n"));
                    }
                }
                let tn = tir.table_name(target);
                out.push_str(&format!("{p}{}\n", self.log_write_js(table, None)));
                if crate::routing::is_synced(tir, table) && crate::routing::is_synced(tir, target) {
                    if kind == WriteKind::Delete {
                        for c in &wire_cols {
                            new_x.push(format!("\"{cname}.{c}\": null"));
                        }
                    }
                    let old = if mutation { old_x } else { "null".into() };
                    out.push_str(&format!(
                        "{p}__tx.changes.push([{tn:?}, {cur}, {cur}, {old}, {{ {} }}]);\n",
                        new_x.join(", ")
                    ));
                }
                self.invalidate(table, None);
            }
        }
        let _ = f;
        if let Some(img) = insert_img {
            match bind_out {
                WriteBind::None => format!("{p}{{\n{out}{p}}}"),
                WriteBind::Const(v) => format!("{p}{{\n{out}{p}}}\n{p}const {v} = {img};"),
                WriteBind::Let(v) => format!("{p}{{\n{out}{p}}}\n{p}let {v} = {img};"),
                WriteBind::Assign(v) => format!("{p}{{\n{out}{p}}}\n{p}{v} = {img};"),
                WriteBind::Return => {
                    out.push_str(&format!("{p}return {img};\n"));
                    format!("{p}{{\n{out}{p}}}")
                }
            }
        } else {
            format!("{p}{{\n{out}{p}}}")
        }
    }

    /// The current image of a write's target row and its checks: the held
    /// image when the transaction holds it (checks from memory or one point
    /// check), else one fused fetch.
    fn current_image(
        &mut self,
        t: TableRef,
        target: &Expr,
        target_js: &str,
        action: PolicyAction,
        mutation: bool,
        p: &str,
    ) -> (String, String) {
        let sym = self.sym_of(target);
        if let Sym::Local(l) = sym
            && let Some((ht, var)) = self.held_var(l)
            && ht == t
        {
            if !mutation {
                return (var, String::new());
            }
            let keys = self.base_keys(t, action, l);
            let mut known = Vec::new();
            let mut missing = Vec::new();
            for k in keys {
                match self.answer_of(&k) {
                    Some(js) => known.push(js),
                    None => missing.push(k),
                }
            }
            let mut setup = String::new();
            if !missing.is_empty() {
                let c = self.point_check_js(t, &missing, &var, Some(&var), "__pok");
                setup.push_str(&format!("{p}{c}\n"));
                // `__pok` is scoped to this write's block: later writes ask again.
                known.push("__pok".into());
            }
            setup.push_str(&format!(
                "{p}if (!({})) throw new __NoonDenied();\n",
                known.join(" && ")
            ));
            return (var, setup);
        }
        let cur = self.fresh("cur");
        if !mutation {
            let get = self.get_row_js(t, target_js);
            return (
                cur.clone(),
                format!(
                    "{p}const {cur} = {get};\n{p}if ({cur} === null) throw new __NoonNotFound();\n"
                ),
            );
        }
        let x = match sym {
            Sym::Local(l) => l,
            _ => usize::MAX,
        };
        let mut keys = self.base_keys(t, PolicyAction::Read, x);
        let nread = keys.len();
        keys.extend(self.base_keys(t, action, x));
        let r = format!("{cur}r");
        let (call, oks) = self.fused_fetch(t, &keys, target_js, &r);
        let ctor = self.row_ctor(t);
        let mut read = Vec::new();
        let mut act = Vec::new();
        for (i, ok) in oks.iter().enumerate() {
            let part = match ok {
                Some(ok) => ok.clone(),
                None => {
                    let a = if i < nread {
                        PolicyAction::Read
                    } else {
                        action
                    };
                    self.general_js(t, a, &format!("{ctor}({r})"))
                }
            };
            if i < nread {
                read.push(part);
            } else {
                act.push(part);
            }
        }
        let read = if read.is_empty() {
            "true".into()
        } else {
            read.join(" && ")
        };
        let act = if act.is_empty() {
            "true".into()
        } else {
            act.join(" && ")
        };
        let hook = self.oracle_fused(t, x, &keys, &oks, &r, p);
        (
            cur.clone(),
            format!(
                "{p}const {r} = {call};\n{hook}{p}if ({r} === null || !({read})) throw new __NoonNotFound();\n{p}if (!({act})) throw new __NoonDenied();\n{p}const {cur} = {ctor}({r});\n"
            ),
        )
    }

    /// One `SELECT` per cascading child table of a delete of `t`, recursively;
    /// `parent_ids` is the SQL selecting the deleted parent ids.
    fn cascade_selects(
        &self,
        t: TableRef,
        parent_ids: Option<Select>,
        out: &mut Vec<(TableRef, sqlterm::Stmt)>,
        depth: usize,
    ) {
        if depth > 4 {
            return;
        }
        for (child, col) in cascade_children(self.tir, t) {
            let cond = match &parent_ids {
                None => sqlterm::Predicate::Cmp(
                    0,
                    col.clone(),
                    policy_sql::CmpOp::Eq,
                    sqlterm::PVal::Bind(0),
                ),
                Some(ids) => sqlterm::Predicate::InSelect(0, col.clone(), Box::new(ids.clone())),
            };
            let mut rows = self.row_query(child);
            rows.wheres.push(WherePart::Predicate(cond));
            let mut ids = rows.clone();
            ids.projs = vec![Proj::Col(0, "id".into())];
            out.push((child, rows.stmt()));
            self.cascade_selects(child, Some(ids), out, depth + 1);
        }
    }

    /// `ensure T(...)`: the existing row by its lookup, or a newly inserted
    /// one (held without a re-read).
    pub fn tx_ensure(
        &mut self,
        span: crate::source::Span,
        table: TableRef,
        cols: &[String],
        a: &[String],
    ) -> String {
        self.cf_action(CountNode::TxOpen);
        let op = self.tir.ensure_ops[&span].clone();
        let tname = self.tir.table_name(table).to_string();
        let tsql = sql_table_name(&tname);
        let arg = |n: &str| cols.iter().position(|c| c == n).map(|i| a[i].clone());
        let (where_cols, params): (Vec<String>, Vec<String>) = match &op.lookup {
            crate::tir::EnsureLookup::Id => (
                vec!["id".to_string()],
                vec![format!(
                    "idOf({})",
                    arg("id").unwrap_or_else(|| "null".into())
                )],
            ),
            crate::tir::EnsureLookup::UniqueIndex { key_cols, .. } => {
                let mut clauses = Vec::new();
                let mut ps = Vec::new();
                for (arg_name, sql_col, col_ty) in key_cols {
                    clauses.push(sql_col.clone());
                    let v = arg(arg_name).unwrap_or_else(|| "null".into());
                    ps.push(JsEmitter::sql_bind_expr(col_ty, &v));
                }
                (clauses, ps)
            }
        };
        let mut select = self.row_query(table);
        for (i, c) in where_cols.iter().enumerate() {
            select = select.where_eq(0, c, i);
        }
        let s = self.stmt(select.stmt());
        let ctor = self.row_ctor(table);
        let id = match arg("id") {
            Some(v) => format!("idOf({v})"),
            None => "newUuidV7(__host, __host.instant)".into(),
        };
        let mut names = vec!["id".to_string()];
        let mut vals = vec!["__ins_id".to_string()];
        let mut fields: HashMap<String, String> = HashMap::new();
        fields.insert("id".into(), "__ins_id".into());
        if matches!(table, TableRef::Entity(e) if self.tir.entities[e].scope.is_some()) {
            let sc = format!("idOf({})", arg("scope").unwrap_or_else(|| "null".into()));
            names.push("_scope".into());
            vals.push(sc.clone());
            fields.insert("_scope".into(), sc);
        }
        for col in self.tir.table_columns(table) {
            let (bindv, imgv) = if col.modifier == crate::ast::ColumnModifier::Stamped {
                ("__host.instant".to_string(), "__host.instant".to_string())
            } else if let Some(v) = arg(&col.name) {
                let img = match &col.ty {
                    Ty::Scope(_) | Ty::Entity(_) | Ty::Id(_) => format!("idOf({v})"),
                    Ty::Option(inner)
                        if matches!(inner.as_ref(), Ty::Scope(_) | Ty::Entity(_) | Ty::Id(_)) =>
                    {
                        format!("((__v) => __v === null ? null : idOf(__v))({v})")
                    }
                    _ => v.clone(),
                };
                (JsEmitter::sql_bind_expr(&col.ty, &v), img)
            } else {
                ("null".to_string(), "null".to_string())
            };
            names.push(col.name.clone());
            vals.push(bindv);
            fields.insert(col.name.clone(), imgv);
        }
        let ins = self.stmt(sqlterm::Stmt::Insert(
            sqlterm::InsertMode::Plain,
            tsql,
            names,
        ));
        let img = self.image_js(table, &fields, None);
        format!(
            "((() => {{ __ensureTx(); const __e = __host.sql.get({s}, [{}]); if (__e !== null) return {ctor}(__e); const __ins_id = {id}; __host.sql.run({ins}, [{}]); return {img}; }})())",
            params.join(", "),
            vals.join(", ")
        )
    }

    // ---- mutations ----

    /// Plans the write questions to fuse into each row local's fetch.
    fn plan_tx(&self, f: &Function) -> (HashMap<LocalId, Expr>, HashMap<LocalId, Vec<QKey>>) {
        let mut defs = HashMap::new();
        collect_defs(f, &f.body, &mut defs);
        let mut plans: HashMap<LocalId, Vec<QKey>> = HashMap::new();
        let mut add = |l: LocalId, ks: Vec<QKey>| {
            let e = plans.entry(l).or_default();
            for k in ks {
                if !e.contains(&k) {
                    e.push(k);
                }
            }
        };
        let tir = self.tir;
        let mut found: Vec<(LocalId, Vec<QKey>)> = Vec::new();
        visit_exprs(&f.body, &mut |e| {
            let ExprKind::Effect(Effect::RowWrite { table, kind, .. }, ops) = &e.kind else {
                return;
            };
            match (table, kind) {
                (TableRef::Scope(_) | TableRef::Entity(_), WriteKind::Insert) => {
                    if let TableRef::Entity(en) = table
                        && let Some(s) = tir.entities[*en].scope
                        && let Some(op) = ops.get(1)
                    {
                        match peel(&defs, op) {
                            Sym::Local(l) => found.push((
                                l,
                                vec![QKey {
                                    q: QTable::Scope(s),
                                    action: PolicyAction::Update,
                                    subj: SubjSym::Row(l),
                                }],
                            )),
                            Sym::ScopeOf(l) => found.push((
                                l,
                                vec![QKey {
                                    q: QTable::Scope(s),
                                    action: PolicyAction::Update,
                                    subj: SubjSym::ScopeOf(l),
                                }],
                            )),
                            Sym::Unknown => {}
                        }
                    }
                }
                (_, k) => {
                    if let Some(op) = ops.first()
                        && let Sym::Local(l) = peel(&defs, op)
                    {
                        let action = match (table, k) {
                            (TableRef::Tag(_), WriteKind::Insert) => PolicyAction::Insert,
                            (_, WriteKind::Delete) => PolicyAction::Delete,
                            (TableRef::Component(_), _) => PolicyAction::Update,
                            _ => PolicyAction::Update,
                        };
                        if matches!(table, TableRef::Component(_)) {
                            return;
                        }
                        found.push((l, self.base_keys(*table, action, l)));
                    }
                }
            }
        });
        for (l, ks) in found {
            add(l, ks);
        }
        (defs, plans)
    }

    /// The mutation functions and the envelope: `BEGIN IMMEDIATE`, the viewer
    /// statement, the client row, `SAVEPOINT m_body`, the body,
    /// `RELEASE m_body`, the client row upsert, `COMMIT`.
    pub fn emit_mutations_table(&mut self) -> String {
        let mut out = String::from(
            "class __NoonNotFound extends Error {}\nclass __NoonDenied extends Error {}\n\n",
        );
        let mut entries = Vec::new();
        let mut idxs: Vec<usize> = (0..self.tir.mutations.len()).collect();
        idxs.sort_by(|a, b| {
            self.tir.mutations[*a]
                .name
                .cmp(&self.tir.mutations[*b].name)
        });
        let prev_mut = self.in_mutation;
        self.in_mutation = true;
        for idx in idxs {
            let info = self.tir.mutations[idx].clone();
            let fid: FnId = self.nir.mutation_fns[&idx];
            let func = self.nir.functions[fid].clone();
            let specs: Vec<String> = info
                .params
                .iter()
                .map(|(p, t)| format!("[{p:?}, {}]", self.emit_ty_spec(t)))
                .collect();
            entries.push((info.name.clone(), specs.join(", ")));
            self.begin_owner(OwnerKind::Mutation, &info.name);
            let (defs, plans) = self.plan_tx(&func);
            self.tx = Some(TxState {
                mutation: true,
                defs,
                plans,
                ..TxState::default()
            });
            self.push_vars();
            let mut head = String::new();
            for (i, (pname, pty)) in info.params.iter().enumerate() {
                self.bind_var(pname, pty.clone());
                let l = func.params[i];
                let jp = super::js::js_var(pname);
                match pty {
                    Ty::Scope(s) => {
                        head.push_str(&self.fetch_row_local(
                            TableRef::Scope(*s),
                            l,
                            &jp,
                            &format!("__args[{pname:?}]"),
                            true,
                            "  ",
                        ));
                    }
                    Ty::Entity(e) => {
                        head.push_str(&self.fetch_row_local(
                            TableRef::Entity(*e),
                            l,
                            &jp,
                            &format!("__args[{pname:?}]"),
                            true,
                            "  ",
                        ));
                    }
                    _ => {
                        if self.ty_contains_map(pty) {
                            let spec = self.emit_ty_spec(pty);
                            head.push_str(&format!(
                                "  const {jp} = hydrateWireVal(__args[{pname:?}], {spec});\n"
                            ));
                        } else {
                            head.push_str(&format!("  const {jp} = __args[{pname:?}];\n"));
                        }
                    }
                }
            }
            let body = self.nir_body(fid, FxCtx::Mutation, 2);
            self.pop_vars();
            let decls = self.take_decls();
            self.tx = None;
            self.end_owner();
            out.push_str(&format!(
                "function mut_{}(__host, __viewer, __tx, __args) {{\n{decls}{head}{body}\n}}\n\n",
                info.name
            ));
        }
        self.in_mutation = prev_mut;
        out.push_str("const __MUTATIONS = {\n");
        for (name, params) in &entries {
            out.push_str(&format!(
                "  {name}: {{ fn: mut_{name}, params: [{params}] }},\n"
            ));
        }
        out.push_str("};\n\n");
        self.begin_owner(OwnerKind::System, "");
        let envelope = self.subst_sql(MUTATION_ENVELOPE_JS);
        self.end_owner();
        out.push_str(&envelope);
        out
    }
}

/// Whether a value of type `ty` can hold a row of entity `u`.
fn ty_mentions(tir: &crate::tir::TirProgram, ty: &Ty, u: usize, seen: &mut Vec<usize>) -> bool {
    match ty {
        Ty::Entity(e) => *e == u,
        Ty::Option(t) | Ty::Stamped(t) | Ty::List(t) => ty_mentions(tir, t, u, seen),
        Ty::Result(a, b) | Ty::Map(a, b) => {
            ty_mentions(tir, a, u, seen) || ty_mentions(tir, b, u, seen)
        }
        Ty::NamedTuple(fs) => fs.iter().any(|(_, t)| ty_mentions(tir, t, u, seen)),
        Ty::Struct(i) => {
            if seen.contains(i) {
                return false;
            }
            seen.push(*i);
            tir.structs[*i]
                .fields
                .iter()
                .any(|(_, t, _)| ty_mentions(tir, t, u, seen))
        }
        _ => false,
    }
}

/// Whether a slice needs route parameter `p`'s row object (so the guard
/// fetches it as `__param_<p>`).
pub(super) fn slice_uses_param_col(s: &crate::rir::RouteSlice, p: &str) -> bool {
    let uses_col = |v: &SqlVal| matches!(v, SqlVal::RouteParam { param_name, col: Some(_), .. } if param_name == p);
    let uses_any =
        |v: &SqlVal| matches!(v, SqlVal::RouteParam { param_name, .. } if param_name == p);
    s.binds
        .iter()
        .any(|b| matches!(b, SliceBind::Where(v) if uses_col(v)))
        || matches!(&s.scope_binding, Some(SliceScopeBinding::Val { val, .. }) if uses_col(val))
        || match &s.kind {
            RouteSliceKind::Count {
                arg_vals,
                residual_filtered,
                ..
            } => {
                if *residual_filtered {
                    arg_vals.iter().any(uses_any)
                } else {
                    arg_vals.iter().any(uses_col)
                }
            }
            _ => false,
        }
}

const MUTATION_ENVELOPE_JS: &str = r#"export function executeMutation(__host, session, payload) {
  if (!__checkEnvelope(payload, ["client_id", "mutation_id", "schema_version", "path", "mutation", "args"]) || typeof payload.client_id !== "string" || payload.client_id.length === 0 || !payload.client_id.isWellFormed() || payload.client_id.includes("\u0000") || !Number.isSafeInteger(payload.mutation_id) || payload.mutation_id < 1 || typeof payload.mutation !== "string" || payload.args === null || typeof payload.args !== "object" || Array.isArray(payload.args)) {
    return { httpStatus: 400, body: { status: "bad_request" } };
  }
  const { client_id, mutation_id, schema_version, path, mutation, args } = payload;
  if (schema_version !== SCHEMA_VERSION) {
    return { httpStatus: 409, body: { status: "schema_mismatch" } };
  }
  const desc = Object.prototype.hasOwnProperty.call(__MUTATIONS, mutation) ? __MUTATIONS[mutation] : null;
  if (!desc) {
    return { httpStatus: 400, body: { status: "bad_request" } };
  }

  __host.sql.exec("BEGIN IMMEDIATE");
  let __viewer = null;
  try {
    __viewer = resolveViewer(__host, session);
    const clientRow = __host.sql.get("SELECT last_mutation_id, last_response_json FROM noon_clients WHERE client_id = ?", [client_id]);
    const lastId = clientRow ? clientRow[0] : 0;
    if (mutation_id === lastId) {
      const cached = JSON.parse(clientRow[1]);
      __host.sql.exec("COMMIT");
      return { httpStatus: cached.httpStatus ?? 200, body: { ...cached.body, idempotent: true, resync: true }, viewer: __viewer };
    }
    if (mutation_id < lastId) {
      __host.sql.exec("COMMIT");
      return { httpStatus: 200, body: { status: "ok", already_applied: true, resync: true }, viewer: __viewer };
    }
    if (mutation_id > lastId + 1) {
      __host.sql.exec("COMMIT");
      return { httpStatus: 409, body: { status: "out_of_order" }, viewer: __viewer };
    }

    const checkedArgs = __checkArgs(args, desc.params);
    let result;
    let reply = null;
    if (checkedArgs === __BAD) {
      result = { httpStatus: 400, body: { status: "bad_request" } };
    } else {
      __host.sql.exec("SAVEPOINT m_body");
      const __tx = __txNew();
      try {
        const val = desc.fn(__host, __viewer, __tx, checkedArgs);
        reply = __replyFrames(__host, __viewer, __tx, path);
        __host.sql.exec("RELEASE m_body");
        result = { httpStatus: 200, body: val === undefined ? { status: "ok" } : { status: "ok", result: val } };
      } catch (err) {
        __host.sql.exec("ROLLBACK TO m_body");
        __host.sql.exec("RELEASE m_body");
        if (err instanceof __NoonNotFound) {
          result = { httpStatus: 404, body: { status: "not_found" } };
        } else if (err instanceof __NoonDenied) {
          result = { httpStatus: 403, body: { status: "denied" } };
        } else if (err && (err.errcode === 2067 || err.errcode === 1555)) {
          result = { httpStatus: 409, body: { status: "conflict", reason: "unique_violation" } };
        } else if (err && err.errcode === 787) {
          result = { httpStatus: 409, body: { status: "conflict", reason: "foreign_key_violation" } };
        } else {
          throw err;
        }
      }
    }

    __host.sql.run("INSERT INTO noon_clients(client_id, last_mutation_id, last_response_json) VALUES (?, ?, ?) ON CONFLICT(client_id) DO UPDATE SET last_mutation_id = excluded.last_mutation_id, last_response_json = excluded.last_response_json", [client_id, mutation_id, JSON.stringify(result)]);
    __host.sql.exec("COMMIT");
    return { httpStatus: result.httpStatus, body: __withReply(result.body, reply), viewer: __viewer };
  } catch (err) {
    try { __host.sql.exec("ROLLBACK"); } catch {}
    // A trap aborts the request: nothing commits.
    if (err && (err.noonTrap || err.name === "NoonTrap")) {
      return { httpStatus: 500, body: { status: "error", message: err.noonTrap || err.code }, viewer: __viewer };
    }
    throw err;
  }
}
"#;
