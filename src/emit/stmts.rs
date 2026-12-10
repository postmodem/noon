//! The server statement table: every statement `server.mjs` runs against the
//! program's schema, interned while the server module prints, with ids in
//! canonical order (owning declaration kind, then name, then position), and
//! the statement-count tree of every route load, mutation, and server action.

use std::collections::HashMap;

use super::js::JsEmitter;
use crate::nir::{CountNode, OwnerKind, ServerPlan};
use crate::rir::sql_table_name;
use crate::sqlterm::{Alias, Entry, Proj, Select, Stmt};
use crate::tir::{TableRef, Ty};

/// Opens a statement placeholder; the interned index follows, then `PH_CLOSE`.
const PH_OPEN: char = '\u{FDD0}';
const PH_CLOSE: char = '\u{FDD1}';

/// Whether two entries have identical terms (ignoring wire projections) and
/// join metadata, so they can share one statement-table slot safely.
fn entries_compatible(a: &Entry, b: &Entry) -> bool {
    if a.join != b.join {
        return false;
    }
    match (&a.stmt, &b.stmt) {
        (Stmt::Select(x), Stmt::Select(y)) => {
            x.projs == y.projs
                && x.source == y.source
                && x.joins == y.joins
                && x.subj == y.subj
                && x.locals == y.locals
                && x.wheres == y.wheres
                && x.order == y.order
                && x.limit == y.limit
                && x.offset == y.offset
        }
        (Stmt::Viewer(x), Stmt::Viewer(y)) => {
            x.user == y.user && x.cols == y.cols && x.extra == y.extra
        }
        (x, y) => x == y,
    }
}

/// Unions wire-projected column indices from `from` into `into` (sorted).
fn merge_wire(into: &mut Stmt, from: &Stmt) {
    let (dst, src) = match (into, from) {
        (Stmt::Select(x), Stmt::Select(y)) => (&mut x.wire, &y.wire),
        (Stmt::Viewer(x), Stmt::Viewer(y)) => (&mut x.wire, &y.wire),
        _ => return,
    };
    for &i in src {
        if !dst.contains(&i) {
            dst.push(i);
        }
    }
    dst.sort_unstable();
}

/// An owner of statements: a declaration kind and name.
pub type OwnerKey = (OwnerKind, String);

#[derive(Default)]
pub struct StmtRegistry {
    texts: Vec<String>,
    /// The term of each interned text.
    entries: Vec<Entry>,
    /// The JavaScript policy decisions, in order of first printing.
    pub decisions: Vec<crate::sqlterm::Decision>,
    /// The `(table, action)` questions decided with the general definition.
    pub general: Vec<(String, crate::ast::PolicyAction)>,
    index: HashMap<String, Vec<usize>>,
    /// The first owner and position of each interned text.
    first: Vec<(OwnerKey, usize)>,
    owner: Option<OwnerKey>,
    positions: HashMap<OwnerKey, usize>,
    /// Open count-tree frames of the current owner, innermost last.
    frames: Vec<Vec<CountNode>>,
    /// Finished count trees by owner.
    pub trees: HashMap<OwnerKey, CountNode>,
}

impl StmtRegistry {
    /// Starts recording statements and their count tree for `owner`.
    pub fn begin(&mut self, kind: OwnerKind, name: &str) {
        self.owner = Some((kind, name.to_string()));
        self.frames = vec![Vec::new()];
    }

    /// Ends the current owner and stores its count tree.
    pub fn end(&mut self) {
        if let Some(owner) = self.owner.take() {
            let mut frames = std::mem::take(&mut self.frames);
            let seq = frames.pop().unwrap_or_default();
            let node = CountNode::Seq(seq);
            match self.trees.get_mut(&owner) {
                Some(CountNode::Seq(prev)) => prev.push(node),
                _ => {
                    self.trees.insert(owner, node);
                }
            }
        }
    }

    /// Interns statement `e` for the current owner and returns its
    /// placeholder. Identical SQL texts share an entry only when their terms
    /// (up to wire projections) and join metadata agree, unioning their wire
    /// projections and row-by-row policy questions.
    pub fn intern(&mut self, e: Entry) -> String {
        let text = e.stmt.sql();
        let owner = self
            .owner
            .clone()
            .unwrap_or((OwnerKind::System, String::new()));
        let pos = self.positions.entry(owner.clone()).or_insert(0);
        let found = self.index.get(&text).and_then(|ids| {
            ids.iter()
                .copied()
                .find(|&k| entries_compatible(&self.entries[k], &e))
        });
        let k = match found {
            Some(k) => {
                merge_wire(&mut self.entries[k].stmt, &e.stmt);
                for q in e.policy_of {
                    if !self.entries[k].policy_of.contains(&q) {
                        self.entries[k].policy_of.push(q);
                    }
                }
                k
            }
            None => {
                let k = self.texts.len();
                self.texts.push(text.clone());
                self.entries.push(e);
                self.index.entry(text).or_default().push(k);
                self.first.push((owner.clone(), *pos));
                *pos += 1;
                k
            }
        };
        if let Some(f) = self.frames.last_mut() {
            f.push(CountNode::Stmt(k));
        }
        format!("{PH_OPEN}{k}{PH_CLOSE}")
    }

    /// The kind of the owner being recorded.
    pub fn owner_kind(&self) -> Option<OwnerKind> {
        self.owner.as_ref().map(|(k, _)| *k)
    }

    /// Records a call to another owner's code in the current count tree.
    pub fn call(&mut self, kind: OwnerKind, name: &str) {
        if let Some(f) = self.frames.last_mut() {
            f.push(CountNode::Call(kind, name.to_string()));
        }
    }

    /// Opens a nested frame (a branch or a loop body).
    pub fn push_frame(&mut self) {
        if self.owner.is_some() {
            self.frames.push(Vec::new());
        }
    }

    /// Closes the innermost frame and returns its sequence.
    pub fn pop_frame(&mut self) -> CountNode {
        if self.owner.is_some() && self.frames.len() > 1 {
            CountNode::Seq(self.frames.pop().unwrap_or_default())
        } else {
            CountNode::Seq(Vec::new())
        }
    }

    /// Appends a finished node to the current frame.
    pub fn push_node(&mut self, node: CountNode) {
        if self.owner.is_some()
            && let Some(f) = self.frames.last_mut()
        {
            f.push(node);
        }
    }

    /// Canonical ids: the interned index of each id, and the id of each
    /// interned index.
    fn canonical(&self) -> (Vec<usize>, Vec<usize>) {
        let mut order: Vec<usize> = (0..self.texts.len()).collect();
        order.sort_by(|a, b| {
            let (oa, pa) = &self.first[*a];
            let (ob, pb) = &self.first[*b];
            (oa.0, &oa.1, pa).cmp(&(ob.0, &ob.1, pb))
        });
        let mut id_of = vec![0; self.texts.len()];
        for (id, &k) in order.iter().enumerate() {
            id_of[k] = id;
        }
        (order, id_of)
    }

    /// Replaces every placeholder in `code` by its canonical id and returns
    /// the code plus the statement texts in id order.
    pub fn finish(&self, code: &str) -> (String, Vec<String>) {
        let (order, id_of) = self.canonical();
        let mut out = String::with_capacity(code.len());
        let mut chars = code.chars();
        while let Some(c) = chars.next() {
            if c == PH_OPEN {
                let mut n = String::new();
                for d in chars.by_ref() {
                    if d == PH_CLOSE {
                        break;
                    }
                    n.push(d);
                }
                let k: usize = n.parse().expect("statement placeholder");
                out.push_str(&id_of[k].to_string());
            } else {
                out.push(c);
            }
        }
        let texts = order.iter().map(|&k| self.texts[k].clone()).collect();
        (out, texts)
    }

    /// The server plan: the statement table and the count tree of every owner,
    /// with statements named by canonical id.
    pub fn plan(&self) -> ServerPlan {
        let (order, id_of) = self.canonical();
        let mut trees: Vec<((OwnerKind, String), CountNode)> = self
            .trees
            .iter()
            .map(|(k, v)| (k.clone(), v.renumber(&id_of)))
            .collect();
        trees.sort_by(|a, b| (a.0.0, &a.0.1).cmp(&(b.0.0, &b.0.1)));
        ServerPlan {
            stmts: order.iter().map(|&k| self.texts[k].clone()).collect(),
            trees,
            entries: order.iter().map(|&k| self.entries[k].clone()).collect(),
            decisions: self.decisions.clone(),
            general: self.general.clone(),
            ..ServerPlan::default()
        }
    }
}

impl<'a> JsEmitter<'a> {
    /// Whether server code prints statement-table calls (`server.mjs`) rather
    /// than statement text (migration backfills, the harness, the oracle).
    pub fn table_mode(&self) -> bool {
        self.stmts.is_some()
    }

    /// The placeholder of statement `e` in the statement table.
    pub fn stmt(&mut self, e: impl Into<Entry>) -> String {
        self.stmts
            .as_mut()
            .expect("statement table in table mode")
            .intern(e.into())
    }

    /// The columns of a row value of `t`, in declaration order: `id`, `_scope`
    /// on scoped entities (components: `entity_id`), then every column.
    pub fn row_cols(&self, t: TableRef) -> Vec<(String, Ty)> {
        let mut out = Vec::new();
        match t {
            TableRef::Component(_) | TableRef::Tag(_) => {
                out.push(("entity_id".to_string(), Ty::String));
            }
            TableRef::Entity(e) => {
                out.push(("id".to_string(), Ty::String));
                if let Some(s) = self.tir.entities[e].scope {
                    out.push(("_scope".to_string(), Ty::Scope(s)));
                }
            }
            TableRef::Scope(_) => out.push(("id".to_string(), Ty::String)),
        }
        for c in self.tir.table_columns(t) {
            out.push((c.name.clone(), c.ty.clone()));
        }
        out
    }

    /// The name of the per-table row constructor of `t`.
    pub fn row_ctor(&self, t: TableRef) -> String {
        format!("__row_{}", self.tir.table_name(t))
    }

    /// One positional column `r[i]` read as a value of type `ty`.
    pub fn col_value_js(r: &str, i: usize, ty: &Ty) -> String {
        match ty {
            Ty::Bool => format!("{r}[{i}] === 1"),
            Ty::Option(inner) if matches!(inner.as_ref(), Ty::Bool) => {
                format!("({r}[{i}] === null ? null : {r}[{i}] === 1)")
            }
            _ => format!("{r}[{i}]"),
        }
    }

    /// Per-table row constructors over positional statement rows.
    pub fn emit_row_ctors(&self) -> String {
        let mut tables: Vec<TableRef> = Vec::new();
        tables.extend((0..self.tir.scopes.len()).map(TableRef::Scope));
        tables.extend((0..self.tir.entities.len()).map(TableRef::Entity));
        tables.extend((0..self.tir.components.len()).map(TableRef::Component));
        tables.sort_by(|a, b| self.tir.table_name(*a).cmp(self.tir.table_name(*b)));
        let mut out = String::new();
        for t in tables {
            let fields: Vec<String> = self
                .row_cols(t)
                .iter()
                .enumerate()
                .map(|(i, (c, ty))| format!("{c}: {}", Self::col_value_js("r", i, ty)))
                .collect();
            out.push_str(&format!(
                "function {}(r) {{ return {{ {} }}; }}\n",
                self.row_ctor(t),
                fields.join(", ")
            ));
        }
        out.push_str("function __mkRows(rs, mk) {\n  const out = new Array(rs.length);\n  for (let i = 0; i < rs.length; i++) out[i] = mk(rs[i]);\n  return out;\n}\n");
        out.push_str("function __mkOne(r, mk) { return r === null ? null : mk(r); }\n\n");
        out
    }

    /// The `SELECT` of every column of a row of `t` from `t AS t`.
    pub fn row_query(&self, t: TableRef) -> Select {
        let name = self.tir.table_name(t).to_string();
        let cols: Vec<String> = self.row_cols(t).into_iter().map(|(c, _)| c).collect();
        Select::from(&sql_table_name(&name), Some(Alias::T)).cols(0, &cols)
    }

    /// The row of `t` with id `id_js`, or `null`.
    pub fn get_row_js(&mut self, t: TableRef, id_js: &str) -> String {
        let name = self.tir.table_name(t).to_string();
        let sql = sql_table_name(&name);
        if self.table_mode() {
            let s = self.stmt(self.row_query(t).where_eq(0, "id", 0).stmt());
            format!(
                "__mkOne(__host.sql.get({s}, [idOf({id_js})]), {})",
                self.row_ctor(t)
            )
        } else {
            format!("__srvGetRow(__host, {sql:?}, {name:?}, {id_js})")
        }
    }

    /// Every row of `t`.
    pub fn all_rows_js(&mut self, t: TableRef) -> String {
        let name = self.tir.table_name(t).to_string();
        let sql = sql_table_name(&name);
        if self.table_mode() {
            let s = self.stmt(self.row_query(t).stmt());
            format!("__mkRows(__host.sql.all({s}, []), {})", self.row_ctor(t))
        } else {
            format!("__srvAllRows(__host, {sql:?}, {name:?})")
        }
    }

    /// The rows of `t` a query returns: `query` is the query without its
    /// result columns, which are the row's columns.
    pub fn query_rows_js(&mut self, t: TableRef, mut query: Select, binds: &[String]) -> String {
        let name = self.tir.table_name(t).to_string();
        if self.table_mode() {
            query.projs = self.row_query(t).projs;
            let s = self.stmt(query.stmt());
            format!(
                "__mkRows(__host.sql.all({s}, [{}]), {})",
                binds.join(", "),
                self.row_ctor(t)
            )
        } else {
            query.projs = vec![Proj::Col(0, "*".into())];
            format!(
                "__srvQueryRows(__host, {:?}, [{}], {name:?})",
                query.stmt().sql(),
                binds.join(", ")
            )
        }
    }

    /// Whether the row with id `id_js` carries synced tag `t_idx`.
    pub fn has_tag_js(&mut self, t_idx: usize, id_js: &str) -> String {
        let tsql = sql_table_name(&self.tir.tags[t_idx].name);
        if self.table_mode() {
            let mut q = Select::from(&tsql, None).where_eq(0, "entity_id", 0);
            q.projs.push(Proj::One(None));
            let s = self.stmt(q.stmt());
            format!("(__host.sql.get({s}, [idOf({id_js})]) !== null)")
        } else {
            format!("__srvHasTag(__host, {tsql:?}, {id_js})")
        }
    }

    /// The component `c_idx` row of the row with id `id_js`, or `null`.
    pub fn get_comp_js(&mut self, c_idx: usize, id_js: &str) -> String {
        let cname = self.tir.components[c_idx].name.clone();
        let csql = sql_table_name(&cname);
        if self.table_mode() {
            let t = TableRef::Component(c_idx);
            let s = self.stmt(self.row_query(t).where_eq(0, "entity_id", 0).stmt());
            format!(
                "__mkOne(__host.sql.get({s}, [idOf({id_js})]), {})",
                self.row_ctor(t)
            )
        } else {
            format!("__srvGetComp(__host, {csql:?}, {cname:?}, {id_js})")
        }
    }

    /// Runs a write statement.
    pub fn sql_run_js(&mut self, stmt: Stmt, binds: &[String]) -> String {
        if self.table_mode() {
            let s = self.stmt(stmt);
            format!("__host.sql.run({s}, [{}])", binds.join(", "))
        } else {
            format!("__host.sql.run({:?}, [{}])", stmt.sql(), binds.join(", "))
        }
    }

    /// The first row of a query as a positional array (table mode) or an
    /// object (text mode), or `null`.
    pub fn sql_get_js(&mut self, stmt: Stmt, binds: &[String]) -> String {
        if self.table_mode() {
            let s = self.stmt(stmt);
            format!("__host.sql.get({s}, [{}])", binds.join(", "))
        } else {
            format!("__host.sql.get({:?}, [{}])", stmt.sql(), binds.join(", "))
        }
    }

    /// Records a call to another owner's statements in the count tree.
    pub fn count_call(&mut self, kind: OwnerKind, name: &str) {
        if let Some(r) = self.stmts.as_mut() {
            r.call(kind, name);
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::ast::PolicyAction;
    use crate::sqlterm::{B, JoinLabel, Label, Question, Source, WherePart};

    fn base_select(wire: Vec<usize>, label: Option<Label>) -> Entry {
        let mut wheres = Vec::new();
        if let Some(l) = label {
            wheres.push(WherePart::Policy(B::Tt, l));
        }
        Entry::new(Stmt::Select(Select {
            projs: vec![Proj::Col(0, "id".into()), Proj::Col(0, "title".into())],
            source: Some(Source {
                tbl: "item".into(),
                alias: Some(Alias::T),
            }),
            joins: Vec::new(),
            subj: 0,
            locals: Vec::new(),
            wheres,
            order: Vec::new(),
            limit: None,
            offset: None,
            wire,
            distinct: false,
        }))
    }

    #[test]
    fn intern_unions_wire_columns_on_compatible_entries() {
        let mut reg = StmtRegistry::default();
        reg.begin(OwnerKind::Mutation, "M");
        let a = reg.intern(base_select(vec![], None));
        reg.end();
        reg.begin(OwnerKind::Route, "/");
        let b = reg.intern(base_select(vec![0, 1], None));
        reg.end();
        assert_eq!(a, b);
        let plan = reg.plan();
        assert_eq!(plan.entries.len(), 1);
        match &plan.entries[0].stmt {
            Stmt::Select(sel) => assert_eq!(sel.wire, vec![0, 1]),
            other => panic!("expected select, got {other:?}"),
        }
    }

    #[test]
    fn intern_separates_identical_sql_with_different_labels_or_joins() {
        let mut reg = StmtRegistry::default();
        let q_ins = Question {
            table: "item".into(),
            action: PolicyAction::Insert,
            own: false,
        };
        let q_upd = Question {
            table: "item".into(),
            action: PolicyAction::Update,
            own: false,
        };
        reg.begin(OwnerKind::Mutation, "M");
        let s1 = reg.intern(base_select(vec![0], Some(Label::Question(q_ins.clone()))));
        let s2 = reg.intern(base_select(vec![0], Some(Label::Question(q_upd.clone()))));
        let mut with_join = base_select(vec![0], Some(Label::Question(q_ins.clone())));
        with_join.join = Some(JoinLabel {
            q: q_ins,
            index: "idx".into(),
            viewer_col: "id".into(),
        });
        let s3 = reg.intern(with_join);
        reg.end();
        assert_ne!(s1, s2);
        assert_ne!(s1, s3);
        assert_ne!(s2, s3);
        let plan = reg.plan();
        assert_eq!(plan.entries.len(), 3);
    }
}
