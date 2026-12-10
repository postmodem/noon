//! `noon emit-lean`: the program's certificate as a Lean module over the
//! prelude in `proofs/`: its name table, schema, DDL text, rules, every
//! statement of the statement table with its text and labels, its JavaScript
//! decisions, its route loads with their reveal points, and the questions it
//! decides row by row, then the two theorems closed by kernel evaluation.
//! The module is a function of the source and the compiler version only.

use std::collections::{BTreeSet, HashMap};

use crate::ast::{self, BinaryOp, PolicyAction, PolicyAudience, PolicyEffect, StrPart, UnaryOp};
use crate::nir::{CountNode, OwnerKind, ServerPlan};
use crate::policy_sql::{CmpOp, Lit};
use crate::rir::{RirProgram, canonical_index_sql_cols, sql_table_name};
use crate::sqlterm::{
    Alias, B, Entry, InsertMode, Label, Lim, PVal, Predicate, Proj, Question, RuntimeStmt, Select,
    Stmt, Term, TxCmd, WherePart,
};
use crate::tir::{ColumnInfo, PolicyTarget, RelSourceKind, RelStage, TableRef, TirProgram, Ty};

/// Lists longer than this are written as `List.flatten` of chunks.
const CHUNK: usize = 64;

/// The interned name table, in order of first use.
#[derive(Default)]
struct Names {
    list: Vec<String>,
    index: HashMap<String, usize>,
}

impl Names {
    fn n(&mut self, s: &str) -> String {
        if let Some(&i) = self.index.get(s) {
            return i.to_string();
        }
        let i = self.list.len();
        self.list.push(s.to_string());
        self.index.insert(s.to_string(), i);
        i.to_string()
    }
}

/// A byte list: inline up to 64 bytes, else `List.flatten` of 64-byte chunks.
fn bytes(s: &str) -> String {
    let b = s.as_bytes();
    let row = |c: &[u8]| {
        let parts: Vec<String> = c.iter().map(|x| x.to_string()).collect();
        format!("[{}]", parts.join(", "))
    };
    if b.len() <= CHUNK {
        return row(b);
    }
    let rows: Vec<String> = b.chunks(CHUNK).map(row).collect();
    format!("List.flatten [\n    {}]", rows.join(",\n    "))
}

/// A list of terms: inline up to 64 elements, else `List.flatten` of chunks.
fn list(items: Vec<String>) -> String {
    if items.len() <= CHUNK {
        return format!("[{}]", items.join(", "));
    }
    let rows: Vec<String> = items
        .chunks(CHUNK)
        .map(|c| format!("[{}]", c.join(", ")))
        .collect();
    format!("List.flatten [\n    {}]", rows.join(",\n    "))
}

fn int(n: i64) -> String {
    if n < 0 {
        format!("({n})")
    } else {
        n.to_string()
    }
}

fn boolean(b: bool) -> &'static str {
    if b { "true" } else { "false" }
}

fn opt(x: Option<String>) -> String {
    match x {
        Some(s) => format!("(some {s})"),
        None => "none".into(),
    }
}

fn lit(x: &Lit) -> String {
    match x {
        Lit::Str(s) => format!("(.str {})", bytes(s)),
        Lit::Int(n) => format!("(.int {})", int(*n)),
        Lit::Bool(b) => format!("(.bool {})", boolean(*b)),
    }
}

fn cmp_op(op: CmpOp) -> &'static str {
    match op {
        CmpOp::Eq => ".eq",
        CmpOp::Ne => ".ne",
        CmpOp::Is => ".is",
        CmpOp::IsNot => ".isNot",
        CmpOp::Lt => ".lt",
        CmpOp::Le => ".le",
        CmpOp::Gt => ".gt",
        CmpOp::Ge => ".ge",
    }
}

fn action(a: PolicyAction) -> &'static str {
    match a {
        PolicyAction::Read => ".read",
        PolicyAction::Insert => ".insert",
        PolicyAction::Update => ".update",
        PolicyAction::Delete => ".delete",
        PolicyAction::Call => ".read",
    }
}

fn action_rank(a: PolicyAction) -> u8 {
    match a {
        PolicyAction::Read => 0,
        PolicyAction::Insert => 1,
        PolicyAction::Update => 2,
        PolicyAction::Delete => 3,
        PolicyAction::Call => 4,
    }
}

/// The printer of one certificate.
struct Lean<'a> {
    tir: &'a TirProgram,
    names: Names,
    /// Predicates being inlined.
    inlining: Vec<usize>,
}

impl Lean<'_> {
    fn n(&mut self, s: &str) -> String {
        self.names.n(s)
    }

    /// A route guard condition as a `GuardExpr` term.
    fn guard(&mut self, e: &crate::tir::GuardExpr) -> String {
        use crate::tir::{GuardCmp, GuardExpr as G};
        match e {
            G::Int(n) => format!("(.lit (.int {}))", int(*n)),
            G::Bool(b) => format!("(.bool {b})"),
            G::Str(s) => format!("(.lit (.text {}))", bytes(s)),
            G::Variant(ei, vi) => format!(
                "(.lit (.text {}))",
                bytes(&self.tir.enums[*ei].variants[*vi].name)
            ),
            G::None => "(.lit .null)".into(),
            G::Param(n) => format!("(.param {})", self.n(n)),
            G::Const(i) => format!("(.const {i})"),
            G::Neg(x) => format!("(.neg {})", self.guard(x)),
            G::Not(x) => format!("(.not {})", self.guard(x)),
            G::And(a, b) => format!("(.and {} {})", self.guard(a), self.guard(b)),
            G::Or(a, b) => format!("(.or {} {})", self.guard(a), self.guard(b)),
            G::Cmp(op, s, a, b) => {
                let op = match op {
                    GuardCmp::Eq => ".eq",
                    GuardCmp::Ne => ".ne",
                    GuardCmp::Lt => ".lt",
                    GuardCmp::Le => ".le",
                    GuardCmp::Gt => ".gt",
                    GuardCmp::Ge => ".ge",
                };
                format!("(.cmp {op} {s} {} {})", self.guard(a), self.guard(b))
            }
        }
    }

    fn question(&mut self, q: &Question) -> String {
        format!(
            "⟨{}, {}, {}⟩",
            self.n(&q.table),
            action(q.action),
            boolean(q.own)
        )
    }

    fn term(&mut self, t: &Term) -> String {
        match t {
            Term::Subj(c) => format!("(.subj {})", self.n(c)),
            Term::Loc(k, c) => format!("(.loc {k} {})", self.n(c)),
            Term::Viewer => ".viewer".into(),
            Term::ViewerCol(c, _) => format!("(.viewerCol {})", self.n(c)),
            Term::Lit(x) => format!("(.lit {})", lit(x)),
            Term::Const(i, _) => format!("(.const {i})"),
        }
    }

    fn b(&mut self, b: &B) -> String {
        match b {
            B::Tt => ".tt".into(),
            B::Ff => ".ff".into(),
            B::Cmp(a, op, c) => format!("(.cmp {} {} {})", self.term(a), cmp_op(*op), self.term(c)),
            B::InList(a, xs) => {
                let a = self.term(a);
                let xs: Vec<String> = xs.iter().map(|x| self.term(x)).collect();
                format!("(.inList {a} {})", list(xs))
            }
            B::Truthy(a) => format!("(.truthy {})", self.term(a)),
            B::IsNull(a, neg) => format!("(.isNull {} {})", self.term(a), boolean(*neg)),
            B::Exist(t, c) => format!("(.exist {} {})", self.n(t), self.b(c)),
            B::ViewerPresent => ".viewerPresent".into(),
            B::And(a, c) => format!("(.and {} {})", self.b(a), self.b(c)),
            B::Or(a, c) => format!("(.or {} {})", self.b(a), self.b(c)),
            B::Not(a) => format!("(.not {})", self.b(a)),
        }
    }

    fn alias(&mut self, a: &Alias) -> String {
        match a {
            Alias::T => ".t".into(),
            Alias::U => ".u".into(),
            Alias::P(n) => format!("(.p {n})"),
            Alias::E(n) => format!("(.e {n})"),
            Alias::Tag(t) => format!("(.tag {})", self.n(t)),
            Alias::Comp(t) => format!("(.comp {})", self.n(t)),
        }
    }

    fn pval(&mut self, v: &PVal) -> String {
        match v {
            PVal::Bind(i) => format!("(.bind {i})"),
            PVal::Lit(x) => format!("(.lit {})", lit(x)),
        }
    }

    fn sql_predicate(&mut self, p: &Predicate) -> String {
        match p {
            Predicate::Tt => ".tt".into(),
            Predicate::Ff => ".ff".into(),
            Predicate::Cmp(s, c, op, v) => {
                format!("(.cmp {s} {} {} {})", self.n(c), cmp_op(*op), self.pval(v))
            }
            Predicate::InList(s, c, vs) => {
                let c = self.n(c);
                let vs: Vec<String> = vs.iter().map(|v| self.pval(v)).collect();
                format!("(.inList {s} {c} {})", list(vs))
            }
            Predicate::IsNull(s, c, neg) => {
                format!("(.isNull {s} {} {})", self.n(c), boolean(*neg))
            }
            Predicate::And(a, b) => {
                format!("(.and {} {})", self.sql_predicate(a), self.sql_predicate(b))
            }
            Predicate::Or(a, b) => {
                format!("(.or {} {})", self.sql_predicate(a), self.sql_predicate(b))
            }
            Predicate::CmpCol(s1, c1, op, s2, c2) => {
                let c1 = self.n(c1);
                let c2 = self.n(c2);
                format!("(.cmpCol {s1} {c1} {} {s2} {c2})", cmp_op(*op))
            }
            Predicate::Exists(t, p, pol, _, neg) => {
                let t = self.n(t);
                let p = self.sql_predicate(p);
                let pol = self.b(pol);
                format!("(.exists {t} {p} {pol} {})", boolean(*neg))
            }
            Predicate::InSelect(s, c, q) => {
                // `a.c IN (SELECT t.key FROM tbl AS t WHERE p)`: the inner query has
                // one key column and relational filters only.
                let tbl = &q.source.as_ref().expect("an inner FROM table").tbl;
                let key = match q.projs.as_slice() {
                    [Proj::Col(0, k)] => k,
                    _ => panic!("an inner query selects one key column"),
                };
                let parts: Vec<Predicate> = q
                    .wheres
                    .iter()
                    .map(|w| match w {
                        WherePart::Predicate(p) => p.clone(),
                        WherePart::Policy(..) => panic!("an inner query has no policy part"),
                    })
                    .collect();
                let c = self.n(c);
                let tbl = self.n(tbl);
                let key = self.n(key);
                let p = self.sql_predicate(&crate::sqlterm::predicate_and(parts));
                format!("(.inSelect {s} {c} {tbl} {key} {p})")
            }
        }
    }

    fn proj(&mut self, p: &Proj) -> String {
        match p {
            Proj::Col(s, c) => format!(".col {s} {}", self.n(c)),
            Proj::ColAs(s, c, name) => format!(".colAs {s} {} {}", self.n(c), self.n(name)),
            Proj::Present(s, c, subj, b, name, _) => {
                let c = self.n(c);
                let b = self.b(b);
                format!(".present {s} {c} {subj} {b} {}", self.n(name))
            }
            Proj::Named(b, name, _) => {
                let b = self.b(b);
                format!(".named {b} {}", self.n(name))
            }
            Proj::One(None) => ".one none".into(),
            Proj::One(Some(name)) => format!(".one (some {})", self.n(name)),
            Proj::Count(name) => format!(".count {}", self.n(name)),
        }
    }

    fn lim(&mut self, l: &Option<Lim>) -> String {
        match l {
            None => "none".into(),
            Some(Lim::Lit(n)) => format!("(some (.lit {}))", int(*n)),
            Some(Lim::Bind(i)) => format!("(some (.bind {i}))"),
        }
    }

    fn select(&mut self, s: &Select) -> String {
        let projs: Vec<String> = s.projs.iter().map(|p| self.proj(p)).collect();
        let source = match &s.source {
            Some(src) => {
                let t = self.n(&src.tbl);
                let a = src.alias.as_ref().map(|a| self.alias(a));
                format!("(some ⟨{t}, {}⟩)", opt(a))
            }
            None => "none".into(),
        };
        let joins: Vec<String> = s
            .joins
            .iter()
            .map(|j| {
                let t = self.n(&j.tbl);
                let a = self.alias(&j.alias);
                let c = self.n(&j.col);
                let oc = self.n(&j.on_col);
                format!("⟨{}, {t}, {a}, {c}, {}, {oc}⟩", boolean(j.left), j.on_src)
            })
            .collect();
        let wheres: Vec<String> = s
            .wheres
            .iter()
            .map(|w| match w {
                WherePart::Predicate(p) => format!(".predicate {}", self.sql_predicate(p)),
                WherePart::Policy(b, _) => format!(".policy {}", self.b(b)),
            })
            .collect();
        let order: Vec<String> = s
            .order
            .iter()
            .map(|k| {
                let nulls = match k.nulls {
                    None => "none",
                    Some(true) => "(some true)",
                    Some(false) => "(some false)",
                };
                format!(
                    "⟨{}, {}, {}, {}, {nulls}⟩",
                    k.src,
                    self.n(&k.col),
                    boolean(k.collate),
                    boolean(k.desc)
                )
            })
            .collect();
        let nums = |v: &[usize]| list(v.iter().map(|x| x.to_string()).collect());
        format!(
            "{{\n      projs := {}\n      source := {source}\n      joins := {}\n      subj := {}\n      locals := {}\n      wheres := {}\n      order := {}\n      limit := {}\n      offset := {}\n      wire := {}{} }}",
            list(projs),
            list(joins),
            s.subj,
            nums(&s.locals),
            list(wheres),
            list(order),
            self.lim(&s.limit),
            self.lim(&s.offset),
            nums(&s.wire),
            if s.distinct {
                "\n      distinct := true"
            } else {
                ""
            }
        )
    }

    fn named_cols(&mut self, cols: &[(B, String, Label)]) -> String {
        let items: Vec<String> = cols
            .iter()
            .map(|(b, name, _)| {
                let b = self.b(b);
                format!("({b}, {})", self.n(name))
            })
            .collect();
        list(items)
    }

    fn stmt(&mut self, s: &Stmt) -> String {
        match s {
            Stmt::Tx(c) => match c {
                TxCmd::BeginImmediate => ".tx .beginImmediate".into(),
                TxCmd::BeginDeferred => ".tx .beginDeferred".into(),
                TxCmd::Commit => ".tx .commit".into(),
                TxCmd::Rollback => ".tx .rollback".into(),
                TxCmd::Savepoint(n) => format!(".tx (.savepoint {})", self.n(n)),
                TxCmd::Release(n) => format!(".tx (.release {})", self.n(n)),
                TxCmd::RollbackTo(n) => format!(".tx (.rollbackTo {})", self.n(n)),
            },
            Stmt::Select(sel) => format!(".select {}", self.select(sel)),
            Stmt::Guard(t, k, b, name, _) => {
                let t = self.n(t);
                let k = self.n(k);
                let b = self.b(b);
                format!(".guard {t} {k} {b} {}", self.n(name))
            }
            Stmt::Image(t, cols) => {
                let t = self.n(t);
                format!(".image {t} {}", self.named_cols(cols))
            }
            Stmt::Viewer(v) => {
                let user = self.n(&v.user);
                let id = self.n("id");
                let cols: Vec<String> = v.cols.iter().map(|c| self.n(c)).collect();
                let extra = self.named_cols(&v.extra);
                let wire: Vec<String> = v.wire.iter().map(|x| x.to_string()).collect();
                format!(
                    ".viewer {{ user := {user}, idCol := {id}, cols := {}, extra := {extra}, wire := {} }}",
                    list(cols),
                    list(wire)
                )
            }
            Stmt::Insert(mode, t, cols) => {
                let mode = match mode {
                    InsertMode::Plain => ".plain".to_string(),
                    InsertMode::OrIgnore => ".orIgnore".to_string(),
                    InsertMode::Upsert(k, set) => {
                        let k = self.n(k);
                        let set: Vec<String> = set.iter().map(|c| self.n(c)).collect();
                        format!("(.upsert {k} {})", list(set))
                    }
                };
                let t = self.n(t);
                let cols: Vec<String> = cols.iter().map(|c| self.n(c)).collect();
                format!(".insert {mode} {t} {}", list(cols))
            }
            Stmt::Update(t, set, k) => {
                let t = self.n(t);
                let set: Vec<String> = set.iter().map(|c| self.n(c)).collect();
                format!(".update {t} {} {}", list(set), self.n(k))
            }
            Stmt::Delete(t, k) => {
                let t = self.n(t);
                format!(".delete {t} {}", self.n(k))
            }
            Stmt::Runtime(r) => format!(
                ".runtime .{}",
                match r {
                    RuntimeStmt::SessionGet => "sessionGet",
                    RuntimeStmt::SessionDelete => "sessionDelete",
                    RuntimeStmt::SessionInsert => "sessionInsert",
                    RuntimeStmt::SessionDeleteUser => "sessionDeleteUser",
                    RuntimeStmt::SessionRenew => "sessionRenew",
                    RuntimeStmt::ClientGet => "clientGet",
                    RuntimeStmt::ClientUpsert => "clientUpsert",
                    RuntimeStmt::MetaProbe => "metaProbe",
                    RuntimeStmt::MetaEnv => "metaEnv",
                }
            ),
        }
    }

    fn label(&mut self, l: &Label) -> String {
        match l {
            Label::Question(q) => format!(".question {}", self.question(q)),
            Label::ById(q, _) => format!(".byId {}", self.question(q)),
            Label::Atom(q, k) => format!(".atom {} {k}", self.question(q)),
            Label::Join => ".join".into(),
            Label::Plain => ".plain".into(),
        }
    }

    // ---- schema ----

    fn col_kind(&mut self, ty: &Ty) -> String {
        let inner = match ty {
            Ty::Option(i) => i.as_ref(),
            t => t,
        };
        match inner {
            Ty::Int | Ty::Instant => ".int".into(),
            Ty::Float => ".real".into(),
            Ty::Bool => ".bool".into(),
            Ty::Id(TableRef::Scope(s)) => format!(
                "(.ref {})",
                self.n(&sql_table_name(&self.tir.scopes[*s].name))
            ),
            Ty::Id(TableRef::Entity(e)) => format!(
                "(.ref {})",
                self.n(&sql_table_name(&self.tir.entities[*e].name))
            ),
            Ty::Id(_) => ".id".into(),
            Ty::Scope(s) => format!(
                "(.ref {})",
                self.n(&sql_table_name(&self.tir.scopes[*s].name))
            ),
            Ty::Entity(e) => {
                format!(
                    "(.ref {})",
                    self.n(&sql_table_name(&self.tir.entities[*e].name))
                )
            }
            Ty::Enum(e) if self.tir.enums[*e].is_unit => {
                let mut vs: Vec<&str> = self.tir.enums[*e]
                    .variants
                    .iter()
                    .map(|v| v.name.as_str())
                    .collect();
                vs.sort();
                let vs: Vec<String> = vs.iter().map(|v| bytes(v)).collect();
                format!("(.enum {})", list(vs))
            }
            _ => ".text".into(),
        }
    }

    fn columns(&mut self, cols: &[ColumnInfo]) -> String {
        let items: Vec<String> = cols
            .iter()
            .map(|c| {
                let name = self.n(&c.name);
                let kind = self.col_kind(&c.ty);
                format!(
                    "⟨{name}, {kind}, {}, {}, {}⟩",
                    boolean(!matches!(c.ty, Ty::Option(_))),
                    boolean(c.modifier == ast::ColumnModifier::Server),
                    boolean(c.modifier == ast::ColumnModifier::Stamped)
                )
            })
            .collect();
        list(items)
    }

    fn indexes(&mut self, idxs: &[crate::tir::IndexInfo], scoped: bool) -> String {
        let items: Vec<String> = idxs
            .iter()
            .map(|i| {
                let name = self.n(&i.name);
                let cols: Vec<String> = canonical_index_sql_cols(i, scoped)
                    .iter()
                    .map(|c| self.n(c))
                    .collect();
                format!("⟨{name}, {}, {}⟩", boolean(i.unique), list(cols))
            })
            .collect();
        list(items)
    }

    fn schema(&mut self) -> String {
        let tir = self.tir;
        let id = self.n("id");
        let eid = self.n("entity_id");
        let sc = self.n("_scope");
        let mut tables = Vec::new();
        let mut scopes: Vec<usize> = (0..tir.scopes.len()).collect();
        scopes.sort_by_key(|&i| sql_table_name(&tir.scopes[i].name));
        for i in scopes {
            let s = &tir.scopes[i];
            let name = self.n(&sql_table_name(&s.name));
            let cols = self.columns(&s.columns);
            let idx = self.indexes(&s.indexes, false);
            tables.push(format!(
                "{{ name := {name}, kind := .scope, server := false,\n      cols := {cols},\n      indexes := {idx} }}"
            ));
        }
        for scoped in [false, true] {
            let mut ents: Vec<usize> = (0..tir.entities.len())
                .filter(|&i| tir.entities[i].scope.is_some() == scoped)
                .collect();
            ents.sort_by_key(|&i| sql_table_name(&tir.entities[i].name));
            for i in ents {
                let e = &tir.entities[i];
                let name = self.n(&sql_table_name(&e.name));
                let kind = match e.scope {
                    Some(s) => format!(
                        "(.entity (some {}))",
                        self.n(&sql_table_name(&tir.scopes[s].name))
                    ),
                    None => "(.entity none)".into(),
                };
                let cols = self.columns(&e.columns);
                let idx = self.indexes(&e.indexes, scoped);
                tables.push(format!(
                    "{{ name := {name}, kind := {kind}, server := {},\n      cols := {cols},\n      indexes := {idx} }}",
                    boolean(e.tier == ast::StorageTier::Server)
                ));
            }
        }
        let mut comps: Vec<usize> = (0..tir.components.len()).collect();
        comps.sort_by_key(|&i| sql_table_name(&tir.components[i].name));
        for i in comps {
            let c = &tir.components[i];
            let name = self.n(&sql_table_name(&c.name));
            let target = self.n(&sql_table_name(tir.table_name(c.target)));
            let cols = self.columns(&c.columns);
            let idx = self.indexes(&c.indexes, false);
            tables.push(format!(
                "{{ name := {name}, kind := (.component {target}), server := {},\n      cols := {cols},\n      indexes := {idx} }}",
                boolean(c.tier == ast::StorageTier::Server)
            ));
        }
        let mut tags: Vec<usize> = (0..tir.tags.len())
            .filter(|&i| tir.tags[i].tier == ast::TagTier::Synced)
            .collect();
        tags.sort_by_key(|&i| sql_table_name(&tir.tags[i].name));
        for i in tags {
            let t = &tir.tags[i];
            let name = self.n(&sql_table_name(&t.name));
            let target = self.n(&sql_table_name(tir.table_name(t.target)));
            tables.push(format!(
                "{{ name := {name}, kind := (.tag {target}), server := false, cols := [], indexes := [] }}"
            ));
        }
        let auth = tir
            .auth_user
            .map(|u| self.n(&sql_table_name(&tir.entities[u].name)));
        let consts: Vec<String> = tir
            .consts
            .iter()
            .map(|c| {
                let name = self.n(&c.name);
                let kind = self.col_kind(&c.ty);
                format!(
                    "⟨{name}, {kind}, {}⟩",
                    boolean(matches!(c.ty, Ty::Option(_)))
                )
            })
            .collect();
        format!(
            "{{\n  idCol := {id}\n  entityIdCol := {eid}\n  scopeCol := {sc}\n  tables := {}\n  authUser := {}\n  consts := {} }}",
            if tables.len() <= CHUNK {
                format!("[\n    {}]", tables.join(",\n    "))
            } else {
                list(tables)
            },
            opt(auth),
            list(consts)
        )
    }
}

// ---------------------------------------------------------------------------
// Rules (`Noon/Policy.lean`): rule conditions as `NE`, the rule's row as
// variable 0 and each `.any` binding the next variable.

#[derive(Clone)]
enum Vb {
    Viewer,
    Row(usize, TableRef),
}

struct RuleCx {
    env: HashMap<String, Vb>,
    depth: usize,
}

impl Lean<'_> {
    fn other(&self) -> String {
        "(.other 0)".into()
    }

    /// A scalar of a rule condition as an `NT` term, or `None` when it is
    /// outside the fragment.
    fn nt(&mut self, e: &ast::Expr, cx: &RuleCx) -> Option<String> {
        use ast::ExprKind as K;
        let tir = self.tir;
        match &e.kind {
            K::Int(n) => Some(format!("(.lit (.int {}))", int(*n))),
            K::Bool(b) => Some(format!("(.lit (.bool {}))", boolean(*b))),
            K::Str(parts) => {
                let mut s = String::new();
                for p in parts {
                    match p {
                        StrPart::Lit(l) => s.push_str(l),
                        StrPart::Expr(..) => return None,
                    }
                }
                Some(format!("(.lit (.str {}))", bytes(&s)))
            }
            K::EnumVariant {
                enum_name,
                variant,
                args,
                ..
            } if args.is_empty() => {
                let &ei = tir.enum_by_name.get(&enum_name.name)?;
                if !tir.enums[ei].is_unit {
                    return None;
                }
                Some(format!("(.lit (.str {}))", bytes(&variant.name)))
            }
            K::Const(name) => {
                let &ci = tir.const_by_name.get(name)?;
                let inner = match &tir.consts[ci].ty {
                    Ty::Option(i) => i.as_ref().clone(),
                    t => t.clone(),
                };
                if !scalar(tir, &inner) {
                    return None;
                }
                Some(format!("(.const {ci})"))
            }
            K::Call { callee, args, .. } => {
                if let K::TypeRef(n) = &callee.kind
                    && n == "Some"
                    && args.len() == 1
                {
                    return self.nt(&args[0].value, cx);
                }
                None
            }
            K::Var(v) => match cx.env.get(v)? {
                Vb::Viewer => Some(".viewerId".into()),
                Vb::Row(i, _) => Some(format!("(.col {i} {})", self.n("id"))),
            },
            K::Field { target, field } => {
                if let K::Var(v) = &target.kind {
                    match cx.env.get(v)?.clone() {
                        Vb::Viewer => {
                            if field.name == "id" {
                                return Some(".viewerId".into());
                            }
                            let u = tir.auth_user?;
                            let col = tir.entities[u]
                                .columns
                                .iter()
                                .find(|c| c.name == field.name)?;
                            let inner = match &col.ty {
                                Ty::Option(i) => i.as_ref().clone(),
                                t => t.clone(),
                            };
                            if !scalar(tir, &inner) {
                                return None;
                            }
                            return Some(format!("(.viewerCol {})", self.n(&col.name)));
                        }
                        Vb::Row(i, t) => {
                            if field.name == "id" {
                                return Some(format!("(.col {i} {})", self.n("id")));
                            }
                            if field.name == "scope"
                                && let TableRef::Entity(e) = t
                                && tir.entities[e].scope.is_some()
                            {
                                return Some(format!("(.col {i} {})", self.n("_scope")));
                            }
                            let col = tir.table_columns(t).iter().find(|c| c.name == field.name)?;
                            let inner = match &col.ty {
                                Ty::Option(i) => i.as_ref().clone(),
                                t => t.clone(),
                            };
                            if !scalar(tir, &inner) {
                                return None;
                            }
                            return Some(format!("(.col {i} {})", self.n(&col.name)));
                        }
                    }
                }
                // `row.fk.id`
                if field.name == "id" {
                    return self.nt(target, cx);
                }
                None
            }
            _ => None,
        }
    }

    /// A rule condition as an `NE` term.
    fn ne(&mut self, e: &ast::Expr, cx: &RuleCx) -> String {
        self.ne_opt(e, cx).unwrap_or_else(|| self.other())
    }

    fn ne_opt(&mut self, e: &ast::Expr, cx: &RuleCx) -> Option<String> {
        use ast::ExprKind as K;
        if self.tir.relational_queries.contains_key(&e.span) {
            return self.chain(e, cx);
        }
        match &e.kind {
            K::Bool(b) => Some(if *b { ".tt" } else { ".ff" }.into()),
            K::Unary {
                op: UnaryOp::Not,
                expr,
            } => Some(format!("(.not {})", self.ne(expr, cx))),
            K::Binary {
                op: BinaryOp::And,
                left,
                right,
            } => Some(format!(
                "(.and {} {})",
                self.ne(left, cx),
                self.ne(right, cx)
            )),
            K::Binary {
                op: BinaryOp::Or,
                left,
                right,
            } => Some(format!(
                "(.or {} {})",
                self.ne(left, cx),
                self.ne(right, cx)
            )),
            K::Binary { op, left, right } => {
                let none_l = is_none(left);
                let none_r = is_none(right);
                if matches!(op, BinaryOp::Eq | BinaryOp::Ne) && (none_l || none_r) {
                    let other = if none_l { right } else { left };
                    let neg = *op == BinaryOp::Ne;
                    if let Some(c) = self.comp_presence(other, cx) {
                        return Some(if neg { c } else { format!("(.not {c})") });
                    }
                    let t = self.nt(other, cx)?;
                    return Some(format!("(.isNone {t} {})", boolean(neg)));
                }
                let op = match op {
                    BinaryOp::Eq => ".eq",
                    BinaryOp::Ne => ".ne",
                    BinaryOp::Lt => ".lt",
                    BinaryOp::Le => ".le",
                    BinaryOp::Gt => ".gt",
                    BinaryOp::Ge => ".ge",
                    _ => return None,
                };
                let l = self.nt(left, cx)?;
                let r = self.nt(right, cx)?;
                Some(format!("(.cmp {op} {l} {r})"))
            }
            K::MethodCall {
                target,
                method,
                args,
                ..
            } if method.name == "has?" && args.len() == 1 => {
                let K::TypeRef(tname) = &args[0].value.kind else {
                    return None;
                };
                let &t_idx = self.tir.tag_by_name.get(tname)?;
                if self.tir.tags[t_idx].tier != ast::TagTier::Synced {
                    return None;
                }
                let id = self.nt(target, cx)?;
                Some(format!("(.has {} {id})", self.n(&sql_table_name(tname))))
            }
            K::Call { callee, args, .. } => {
                let K::Var(name) = &callee.kind else {
                    return None;
                };
                let &p_idx = self.tir.predicate_by_name.get(name)?;
                self.predicate(p_idx, args, cx)
            }
            K::Field { .. } | K::Var(_) | K::Const(_) => {
                Some(format!("(.truthy {})", self.nt(e, cx)?))
            }
            _ => None,
        }
    }

    fn comp_presence(&mut self, e: &ast::Expr, cx: &RuleCx) -> Option<String> {
        let ast::ExprKind::MethodCall {
            target,
            method,
            args,
            ..
        } = &e.kind
        else {
            return None;
        };
        if method.name != "get" || args.len() != 1 {
            return None;
        }
        let ast::ExprKind::TypeRef(cname) = &args[0].value.kind else {
            return None;
        };
        self.tir.component_by_name.get(cname)?;
        let id = self.nt(target, cx)?;
        Some(format!(
            "(.present {} {id})",
            self.n(&sql_table_name(cname))
        ))
    }

    fn predicate(&mut self, p_idx: usize, args: &[ast::CallArg], cx: &RuleCx) -> Option<String> {
        let tir = self.tir;
        let info = &tir.predicates[p_idx];
        let decl = tir.ast.items.iter().find_map(|it| match &it.kind {
            ast::ItemKind::Predicate(p) if p.name.name == info.name => Some(p),
            _ => None,
        })?;
        if decl.body.stmts.len() != 1 || self.inlining.contains(&p_idx) {
            return None;
        }
        let body = match &decl.body.stmts[0].kind {
            ast::StmtKind::Expr(e) => e,
            _ => return None,
        };
        let mut env = HashMap::new();
        let mut nargs = Vec::new();
        for (i, (pname, pty)) in info.params.iter().enumerate() {
            let arg = args
                .iter()
                .find(|a| a.name.as_ref().is_some_and(|n| &n.name == pname))
                .or_else(|| args.get(i).filter(|a| a.name.is_none()))?;
            match pty {
                Ty::Viewer => match &arg.value.kind {
                    ast::ExprKind::Var(v) if matches!(cx.env.get(v), Some(Vb::Viewer)) => {
                        env.insert(pname.clone(), Vb::Viewer);
                    }
                    _ => return None,
                },
                Ty::Entity(_) | Ty::Scope(_) | Ty::Id(TableRef::Entity(_) | TableRef::Scope(_)) => {
                    let table = match pty {
                        Ty::Entity(e) | Ty::Id(TableRef::Entity(e)) => TableRef::Entity(*e),
                        Ty::Scope(s) | Ty::Id(TableRef::Scope(s)) => TableRef::Scope(*s),
                        _ => unreachable!(),
                    };
                    let tname = self.n(&sql_table_name(tir.table_name(table)));
                    let a = match &arg.value.kind {
                        ast::ExprKind::Var(v) => match cx.env.get(v)? {
                            Vb::Row(r, _) => format!("(.row {r})"),
                            Vb::Viewer => return None,
                        },
                        ast::ExprKind::Field { target, field } if field.name == "id" => {
                            if let ast::ExprKind::Var(v) = &target.kind
                                && let Some(Vb::Row(r, t)) = cx.env.get(v)
                                && *t == table
                            {
                                format!("(.row {r})")
                            } else {
                                format!("(.idOf {} {tname})", self.nt(&arg.value, cx)?)
                            }
                        }
                        _ => format!("(.idOf {} {tname})", self.nt(&arg.value, cx)?),
                    };
                    env.insert(pname.clone(), Vb::Row(nargs.len(), table));
                    nargs.push(a);
                }
                _ => return None,
            }
        }
        let inner = RuleCx {
            depth: nargs.len(),
            env,
        };
        self.inlining.push(p_idx);
        let b = self.ne(body, &inner);
        self.inlining.pop();
        Some(format!("(.call {} {b})", list(nargs)))
    }

    fn chain(&mut self, e: &ast::Expr, cx: &RuleCx) -> Option<String> {
        let rq = self.tir.relational_queries.get(&e.span)?.clone();
        if !rq.is_any {
            return None;
        }
        let table = match rq.source.kind {
            RelSourceKind::Entity(i) => TableRef::Entity(i),
            RelSourceKind::Scope(i) => TableRef::Scope(i),
            RelSourceKind::Derive { .. } => return None,
        };
        let v = cx.depth;
        let mut conds = Vec::new();
        if let Some(sc) = &rq.source.scope {
            let id = self.nt(sc, cx)?;
            conds.push(format!("(.cmp .eq (.col {v} {}) {id})", self.n("_scope")));
        }
        let member = |me: &mut Self, m: TableRef| -> Option<String> {
            let idc = me.n("id");
            match m {
                TableRef::Tag(t) if me.tir.tags[t].tier == ast::TagTier::Synced => Some(format!(
                    "(.has {} (.col {v} {idc}))",
                    me.n(&sql_table_name(&me.tir.tags[t].name))
                )),
                TableRef::Component(c) => Some(format!(
                    "(.present {} (.col {v} {idc}))",
                    me.n(&sql_table_name(&me.tir.components[c].name))
                )),
                _ => None,
            }
        };
        for &wf in &rq.source.with_filters {
            conds.push(member(self, wf)?);
        }
        for &wf in &rq.source.without_filters {
            conds.push(format!("(.not {})", member(self, wf)?));
        }
        for st in &rq.stages {
            match st {
                RelStage::Where { params, cond, .. }
                | RelStage::Any {
                    params,
                    cond: Some(cond),
                    ..
                } => {
                    let mut env = cx.env.clone();
                    if let Some(p) = params.first() {
                        env.insert(p.clone(), Vb::Row(v, table));
                    }
                    let inner = RuleCx { env, depth: v + 1 };
                    conds.push(self.ne(cond, &inner));
                }
                RelStage::Any { cond: None, .. } | RelStage::Order { .. } => {}
                _ => return None,
            }
        }
        let c = right_and(conds);
        Some(format!(
            "(.any {} {c})",
            self.n(&sql_table_name(self.tir.table_name(table)))
        ))
    }

    fn rules(&mut self) -> String {
        let tir = self.tir;
        let mut targets: Vec<(String, PolicyTarget, TableRef)> = Vec::new();
        for target in tir.policies.keys() {
            let t = match *target {
                PolicyTarget::Scope(i) => TableRef::Scope(i),
                PolicyTarget::Entity(i) => TableRef::Entity(i),
                PolicyTarget::Component(i) => TableRef::Component(i),
                PolicyTarget::Tag(i) => {
                    if tir.tags[i].tier != ast::TagTier::Synced {
                        continue;
                    }
                    TableRef::Tag(i)
                }
                _ => continue,
            };
            targets.push((sql_table_name(tir.table_name(t)), *target, t));
        }
        targets.sort_by(|a, b| a.0.cmp(&b.0));
        let mut out = Vec::new();
        for (name, target, t) in targets {
            let pol = tir.policy_for(target).expect("a policy");
            let row_table = match t {
                TableRef::Tag(i) => tir.tags[i].target,
                other => other,
            };
            let mut rules = Vec::new();
            for rule in &pol.rules {
                let viewer = rule.audience == PolicyAudience::User;
                let actions: Vec<&str> = rule
                    .actions
                    .iter()
                    .filter(|a| **a != PolicyAction::Call)
                    .map(|a| action(*a))
                    .collect();
                let cond = match &rule.condition {
                    None => "none".to_string(),
                    Some(c) => {
                        let mut env = HashMap::new();
                        let mut bind = |p: Option<&ast::Ident>, b: Vb| {
                            if let Some(p) = p
                                && p.name != "_"
                            {
                                env.insert(p.name.clone(), b);
                            }
                        };
                        if viewer {
                            bind(rule.params.first(), Vb::Viewer);
                            bind(rule.params.get(1), Vb::Row(0, row_table));
                        } else {
                            bind(rule.params.first(), Vb::Row(0, row_table));
                        }
                        let cx = RuleCx { env, depth: 1 };
                        format!("(some {})", self.ne(c, &cx))
                    }
                };
                rules.push(format!(
                    "⟨{}, [{}], {}, {cond}⟩",
                    match rule.effect {
                        PolicyEffect::Allow => ".allow",
                        PolicyEffect::Forbid => ".forbid",
                    },
                    actions.join(", "),
                    if viewer { ".viewer" } else { ".pub" }
                ));
            }
            let n = self.n(&name);
            out.push(format!("⟨{n}, {}⟩", list(rules)));
        }
        if out.len() <= CHUNK {
            format!("[\n  {}]", out.join(",\n  "))
        } else {
            list(out)
        }
    }
}

fn right_and(xs: Vec<String>) -> String {
    xs.into_iter()
        .rev()
        .reduce(|acc, x| format!("(.and {x} {acc})"))
        .unwrap_or_else(|| ".tt".into())
}

fn is_none(e: &ast::Expr) -> bool {
    matches!(&e.kind, ast::ExprKind::TypeRef(n) if n == "None")
}

fn scalar(tir: &TirProgram, ty: &Ty) -> bool {
    match ty {
        Ty::Int
        | Ty::Bool
        | Ty::String
        | Ty::Instant
        | Ty::OrderKey
        | Ty::Id(_)
        | Ty::Scope(_)
        | Ty::Entity(_)
        | Ty::Float => true,
        Ty::Enum(i) => tir.enums[*i].is_unit,
        _ => false,
    }
}

// ---------------------------------------------------------------------------
// Route loads and their reveal points.

/// Whether a table (by SQL name) is a `server` entity or component, and the
/// `server` columns of each table.
struct Tiers {
    server_tables: BTreeSet<String>,
    server_cols: BTreeSet<(String, String)>,
}

impl Tiers {
    fn of(tir: &TirProgram) -> Tiers {
        let mut server_tables = BTreeSet::new();
        let mut server_cols = BTreeSet::new();
        let mut cols = |name: &str, cs: &[ColumnInfo]| {
            for c in cs {
                if c.modifier == ast::ColumnModifier::Server {
                    server_cols.insert((sql_table_name(name), c.name.clone()));
                }
            }
        };
        for s in &tir.scopes {
            cols(&s.name, &s.columns);
        }
        for e in &tir.entities {
            cols(&e.name, &e.columns);
            if e.tier == ast::StorageTier::Server {
                server_tables.insert(sql_table_name(&e.name));
            }
        }
        for c in &tir.components {
            cols(&c.name, &c.columns);
            if c.tier == ast::StorageTier::Server {
                server_tables.insert(sql_table_name(&c.name));
            }
        }
        Tiers {
            server_tables,
            server_cols,
        }
    }
}

/// What a load's statements read that reveal points account for.
#[derive(Default)]
struct ReadSet {
    cols: BTreeSet<(String, String)>,
    tables: BTreeSet<String>,
}

impl ReadSet {
    fn term(&mut self, t: &Term, subj: &str, locals: &[String], auth: Option<&str>) {
        match t {
            Term::Subj(c) => {
                self.cols.insert((subj.to_string(), c.clone()));
            }
            Term::Loc(k, c) => {
                if let Some(t) = locals.get(*k) {
                    self.cols.insert((t.clone(), c.clone()));
                }
            }
            Term::Viewer => {
                if let Some(u) = auth {
                    self.cols.insert((u.to_string(), "id".into()));
                }
            }
            Term::ViewerCol(c, _) => {
                if let Some(u) = auth {
                    self.cols.insert((u.to_string(), c.clone()));
                }
            }
            Term::Lit(_) | Term::Const(..) => {}
        }
    }

    fn b(&mut self, b: &B, subj: &str, locals: &mut Vec<String>, auth: Option<&str>) {
        match b {
            B::Tt | B::Ff => {}
            B::Cmp(a, _, c) => {
                self.term(a, subj, locals, auth);
                self.term(c, subj, locals, auth);
            }
            B::InList(a, xs) => {
                self.term(a, subj, locals, auth);
                for x in xs {
                    self.term(x, subj, locals, auth);
                }
            }
            B::Truthy(a) | B::IsNull(a, _) => self.term(a, subj, locals, auth),
            B::Exist(t, c) => {
                self.tables.insert(t.clone());
                locals.push(t.clone());
                self.b(c, subj, locals, auth);
                locals.pop();
            }
            B::ViewerPresent => {
                if let Some(u) = auth {
                    self.cols.insert((u.to_string(), "id".into()));
                }
            }
            B::And(a, c) | B::Or(a, c) => {
                self.b(a, subj, locals, auth);
                self.b(c, subj, locals, auth);
            }
            B::Not(a) => self.b(a, subj, locals, auth),
        }
    }

    fn predicate(&mut self, p: &Predicate, tables: &[String]) {
        match p {
            Predicate::Tt | Predicate::Ff => {}
            Predicate::Cmp(s, c, ..) | Predicate::InList(s, c, _) | Predicate::IsNull(s, c, _) => {
                if let Some(t) = tables.get(*s) {
                    self.cols.insert((t.clone(), c.clone()));
                }
            }
            Predicate::InSelect(s, c, q) => {
                if let Some(t) = tables.get(*s) {
                    self.cols.insert((t.clone(), c.clone()));
                }
                self.select_plain(q);
            }
            Predicate::And(a, b) | Predicate::Or(a, b) => {
                self.predicate(a, tables);
                self.predicate(b, tables);
            }
            Predicate::CmpCol(s1, c1, _, s2, c2) => {
                for (s, c) in [(s1, c1), (s2, c2)] {
                    if let Some(t) = tables.get(*s) {
                        self.cols.insert((t.clone(), c.clone()));
                    }
                }
            }
            Predicate::Exists(t, p, ..) => {
                self.tables.insert(t.clone());
                let mut inner = tables.to_vec();
                inner.push(t.clone());
                self.predicate(p, &inner);
            }
        }
    }

    /// What the policy booleans of a filter's relational `EXISTS` read
    /// (`SqlPredicate.policyReads`).
    fn predicate_policy(&mut self, p: &Predicate, auth: Option<&str>) {
        match p {
            Predicate::Exists(t, p, pol, ..) => {
                self.predicate_policy(p, auth);
                self.b(pol, t, &mut Vec::new(), auth);
            }
            Predicate::And(a, b) | Predicate::Or(a, b) => {
                self.predicate_policy(a, auth);
                self.predicate_policy(b, auth);
            }
            Predicate::InSelect(_, _, q) => {
                for w in &q.wheres {
                    if let WherePart::Predicate(p) = w {
                        self.predicate_policy(p, auth);
                    }
                }
            }
            _ => {}
        }
    }

    fn select_plain(&mut self, s: &Select) {
        let tables = select_tables(s);
        self.tables.extend(tables.iter().cloned());
        for j in &s.joins {
            self.cols.insert((j.tbl.clone(), j.col.clone()));
            if let Some(t) = tables.get(j.on_src) {
                self.cols.insert((t.clone(), j.on_col.clone()));
            }
        }
        for p in &s.projs {
            if let Proj::Col(src, c) | Proj::ColAs(src, c, _) | Proj::Present(src, c, ..) = p
                && let Some(t) = tables.get(*src)
            {
                self.cols.insert((t.clone(), c.clone()));
            }
        }
        for w in &s.wheres {
            if let WherePart::Predicate(p) = w {
                self.predicate(p, &tables);
            }
        }
        for k in &s.order {
            if let Some(t) = tables.get(k.src) {
                self.cols.insert((t.clone(), k.col.clone()));
            }
        }
    }

    /// What a statement's policy booleans read, and everything a policy
    /// statement reads.
    fn stmt(&mut self, e: &Entry, auth: Option<&str>) {
        match &e.stmt {
            Stmt::Select(s) => {
                let tables = select_tables(s);
                let locals: Vec<String> = s
                    .locals
                    .iter()
                    .filter_map(|k| tables.get(*k).cloned())
                    .collect();
                let policy = |rs: &mut ReadSet, subj: usize, b: &B| {
                    let st = tables.get(subj).cloned().unwrap_or_default();
                    let mut l = locals.clone();
                    rs.b(b, &st, &mut l, auth);
                };
                for p in &s.projs {
                    match p {
                        Proj::Present(_, _, subj, b, _, _) => policy(self, *subj, b),
                        Proj::Named(b, _, _) => policy(self, s.subj, b),
                        _ => {}
                    }
                }
                for w in &s.wheres {
                    match w {
                        WherePart::Policy(b, _) => policy(self, s.subj, b),
                        WherePart::Predicate(p) => self.predicate_policy(p, auth),
                    }
                }
                if !e.policy_of.is_empty() {
                    self.select_plain(s);
                }
            }
            Stmt::Guard(t, k, b, _, _) => {
                self.b(b, t, &mut Vec::new(), auth);
                if !e.policy_of.is_empty() {
                    self.tables.insert(t.clone());
                    self.cols.insert((t.clone(), k.clone()));
                }
            }
            Stmt::Image(t, cols) => {
                for (b, _, _) in cols {
                    self.b(b, t, &mut Vec::new(), auth);
                }
            }
            Stmt::Viewer(v) => {
                for (b, _, _) in &v.extra {
                    self.b(b, &v.user, &mut Vec::new(), auth);
                }
                if !e.policy_of.is_empty() {
                    self.tables.insert(v.user.clone());
                    for c in &v.cols {
                        self.cols.insert((v.user.clone(), c.clone()));
                    }
                }
            }
            _ => {}
        }
    }
}

fn select_tables(s: &Select) -> Vec<String> {
    let mut out: Vec<String> = s.source.iter().map(|src| src.tbl.clone()).collect();
    out.extend(s.joins.iter().map(|j| j.tbl.clone()));
    out
}

/// The statement-table ids of a count-tree node, with the code it calls, in
/// order of first appearance.
fn tree_statements(server: &ServerPlan, n: &CountNode, out: &mut Vec<usize>) {
    for id in crate::plan::node_statements(server, n) {
        if !out.contains(&id) {
            out.push(id);
        }
    }
}

/// A route load's statements: the viewer statement (with its policy
/// statements), then the transaction statements, guards, slices, and the
/// policy statements they call.
pub fn route_statements(server: &ServerPlan, path: &str) -> Vec<usize> {
    let mut out = Vec::new();
    if let Some(v) = server
        .entries
        .iter()
        .position(|e| matches!(e.stmt, Stmt::Viewer(_)))
    {
        out.push(v);
        if let Some(u) = &server.viewer_policy {
            tree_statements(
                server,
                &CountNode::Call(OwnerKind::Policy, u.clone()),
                &mut out,
            );
        }
    }
    let route = server.statements(OwnerKind::Route, path);
    if !route.is_empty() {
        for text in ["BEGIN DEFERRED", "COMMIT", "ROLLBACK"] {
            if let Some(i) = server.stmts.iter().position(|s| s == text)
                && !out.contains(&i)
            {
                out.push(i);
            }
        }
    }
    if let Some(t) = server.tree(OwnerKind::Route, path) {
        tree_statements(server, t, &mut out);
    }
    out
}

/// The certificate's facts beyond the statement terms: the questions
/// decided row by row and each statement's `policyOf`.
pub struct RowByRow {
    pub questions: Vec<Question>,
    pub policy_of: Vec<Vec<Question>>,
}

pub fn row_by_row(tir: &TirProgram, server: &ServerPlan) -> RowByRow {
    let mut qs: Vec<Question> = Vec::new();
    let mut push = |q: Question| {
        if !qs.contains(&q) {
            qs.push(q);
        }
    };
    let mut general: Vec<(String, Question)> = Vec::new();
    for (name, a) in &server.general {
        let q = Question {
            table: sql_table_name(name),
            action: *a,
            own: false,
        };
        general.push((name.clone(), q.clone()));
        push(q);
    }
    for e in &server.entries {
        for l in e.stmt.labels() {
            if let Label::Atom(q, _) = l {
                push(q.clone());
            }
        }
    }
    for d in &server.decisions {
        if let Label::Atom(q, _) = &d.label {
            push(q.clone());
        }
    }
    qs.sort_by(|a, b| {
        (&a.table, action_rank(a.action), a.own).cmp(&(&b.table, action_rank(b.action), b.own))
    });
    let _ = tir;
    let mut policy_of: Vec<Vec<Question>> = vec![Vec::new(); server.entries.len()];
    for (name, q) in &general {
        let ids =
            crate::plan::node_statements(server, &CountNode::Call(OwnerKind::Policy, name.clone()));
        for id in ids {
            if !policy_of[id].contains(q) {
                policy_of[id].push(q.clone());
            }
        }
    }
    for out in &mut policy_of {
        out.sort_by(|a, b| {
            (&a.table, action_rank(a.action), a.own).cmp(&(&b.table, action_rank(b.action), b.own))
        });
    }
    RowByRow {
        questions: qs,
        policy_of,
    }
}

/// The `server` columns and tables a route load reveals (`revealedBy`).
pub fn route_reveals(
    tir: &TirProgram,
    entries: &[Entry],
    stmts: &[usize],
) -> (Vec<(String, String)>, Vec<String>) {
    let tiers = Tiers::of(tir);
    let auth = tir.auth_user.map(|u| sql_table_name(&tir.entities[u].name));
    let mut rs = ReadSet::default();
    for &i in stmts {
        rs.stmt(&entries[i], auth.as_deref());
    }
    let mut tables: BTreeSet<String> = rs
        .tables
        .iter()
        .filter(|t| tiers.server_tables.contains(*t))
        .cloned()
        .collect();
    let mut cols = Vec::new();
    for (t, c) in &rs.cols {
        if tiers.server_tables.contains(t) {
            tables.insert(t.clone());
        } else if tiers.server_cols.contains(&(t.clone(), c.clone())) {
            cols.push((t.clone(), c.clone()));
        }
    }
    (cols, tables.into_iter().collect())
}

/// The statement table's SHA-256: the texts in id order, each followed by
/// `\n`, as UTF-8.
pub fn stmt_table_sha256(stmts: &[String]) -> String {
    let mut all = String::new();
    for s in stmts {
        all.push_str(s);
        all.push('\n');
    }
    crate::sha256::sha256_hex_prefix(all.as_bytes(), 64)
}

/// The program's certificate module.
pub fn emit_lean(tir: &TirProgram, rir: &RirProgram, server: &ServerPlan, base: &str) -> String {
    emit_lean_with(tir, rir, server, base, &mut |_| {})
}

/// A route load: its path, statements, stated reveal points, view, gates
/// (condition and redirect URL, public gate first), and the lines of
/// `checkRouteAuthGate` the server runs for them.
pub struct RoutePart {
    pub path: String,
    pub stmts: Vec<usize>,
    pub cols: Vec<(String, String)>,
    pub tables: Vec<String>,
    pub view: String,
    pub gates: [Option<(Option<crate::tir::GuardExpr>, String)>; 2],
    pub guard_text: String,
}

/// What a certificate states besides its schema and rules, before printing.
pub struct Parts {
    pub entries: Vec<Entry>,
    /// Statement texts that are not the printed form of their term.
    pub texts: Vec<(usize, String)>,
    pub decisions: Vec<crate::sqlterm::Decision>,
    pub ddl: String,
    /// Each route's path, statements, and stated reveal points.
    pub routes: Vec<RoutePart>,
    /// Questions listed as decided row by row.
    pub row_by_row: Vec<Question>,
}

/// The certificate module after `edit` changes its parts; a decision's text
/// is the printed form of its (edited) term.
pub fn emit_lean_with(
    tir: &TirProgram,
    rir: &RirProgram,
    server: &ServerPlan,
    base: &str,
    edit: &mut dyn FnMut(&mut Parts),
) -> String {
    let mut p = Lean {
        tir,
        names: Names::default(),
        inlining: Vec::new(),
    };
    let rbr = row_by_row(tir, server);
    let entries: Vec<Entry> = server
        .entries
        .iter()
        .zip(&rbr.policy_of)
        .map(|(e, pof)| Entry {
            policy_of: pof.clone(),
            ..e.clone()
        })
        .collect();
    let routes = rir
        .routes
        .iter()
        .map(|r| {
            let stmts = route_statements(server, &r.path);
            let (cols, tables) = route_reveals(tir, &entries, &stmts);
            let route = &tir.routes[r.route_idx];
            let gate = |g: &Option<crate::tir::RouteGateInfo>| {
                g.as_ref().map(|g| (g.cond.clone(), g.target_url.clone()))
            };
            RoutePart {
                path: r.path.clone(),
                stmts,
                cols,
                tables,
                view: tir.views[route.view_idx].name.clone(),
                gates: [gate(&route.unauth_gate), gate(&route.auth_gate)],
                guard_text: super::js::route_guard_text(tir, route),
            }
        })
        .collect();
    let mut parts = Parts {
        entries,
        texts: Vec::new(),
        decisions: server.decisions.clone(),
        ddl: rir.ddl.clone(),
        routes,
        row_by_row: rbr.questions,
    };
    edit(&mut parts);
    for d in &mut parts.decisions {
        if let Some(t) = d.term.js(&d.img, &|i| tir.consts[i].name.clone()) {
            d.text = t;
        }
    }
    let entries = parts.entries;
    let schema = p.schema();
    let rules = p.rules();
    let mut defs = Vec::new();
    let mut max_text = 0;
    for (i, e) in entries.iter().enumerate() {
        let stmt = p.stmt(&e.stmt);
        let text = match parts.texts.iter().find(|(k, _)| *k == i) {
            Some((_, t)) => t.clone(),
            None => e.stmt.sql(),
        };
        max_text = max_text.max(text.len());
        let labels: Vec<String> = e.stmt.labels().iter().map(|l| p.label(l)).collect();
        let join = match &e.join {
            Some(j) => {
                let q = p.question(&j.q);
                let idx = p.n(&j.index);
                let vc = p.n(&j.viewer_col);
                format!("(some ⟨{q}, {idx}, {vc}⟩)")
            }
            None => "none".into(),
        };
        let pof: Vec<String> = e.policy_of.iter().map(|q| p.question(q)).collect();
        defs.push(format!(
            "def s{i} : StmtEntry := {{\n  stmt := {stmt}\n  text := {}\n  labels := {}\n  join := {join}\n  policyOf := {} }}\n",
            bytes(&text),
            list(labels),
            list(pof)
        ));
    }
    let decisions: Vec<String> = parts
        .decisions
        .iter()
        .map(|d| {
            let l = p.label(&d.label);
            let t = p.b(&d.term);
            format!("⟨{l}, {t}, {}, {}⟩", bytes(&d.img), bytes(&d.text))
        })
        .collect();
    let mut routes = Vec::new();
    for r in &parts.routes {
        let cols: Vec<String> = r
            .cols
            .iter()
            .map(|(t, c)| {
                let t = p.n(t);
                format!("({t}, {})", p.n(c))
            })
            .collect();
        let tables: Vec<String> = r.tables.iter().map(|t| p.n(t)).collect();
        let ids: Vec<String> = r.stmts.iter().map(|i| i.to_string()).collect();
        let view = p.n(&r.view);
        let gates: Vec<String> = r
            .gates
            .iter()
            .map(|g| match g {
                Some((cond, target)) => {
                    let cond = match cond {
                        Some(c) => p.guard(c),
                        None => "(.bool true)".into(),
                    };
                    format!("(some ⟨{cond}, {}⟩)", bytes(target))
                }
                None => "none".into(),
            })
            .collect();
        routes.push(format!(
            "⟨{}, {}, ⟨{}, {}⟩, {view}, ⟨{}, {}⟩, {}⟩",
            bytes(&r.path),
            list(ids),
            list(cols),
            list(tables),
            gates[0],
            gates[1],
            bytes(&r.guard_text)
        ));
    }
    let row_by_row: Vec<String> = parts.row_by_row.iter().map(|q| p.question(q)).collect();

    let safe_base: String = base
        .chars()
        .map(|c| if c.is_control() { ' ' } else { c })
        .collect();
    let mut out = String::new();
    out.push_str(&format!(
        "-- noon {} certificate for {safe_base}\n-- schema_version {}, statements {}, stmt_table_sha256 {}\nimport Noon\nopen Noon\n\n",
        env!("CARGO_PKG_VERSION"),
        rir.schema_version,
        server.stmts.len(),
        stmt_table_sha256(&server.stmts)
    ));
    let max_dec = parts
        .decisions
        .iter()
        .map(|d| d.text.len())
        .max()
        .unwrap_or(0);
    let depth = 4096usize
        .max((max_text.max(max_dec) * 4).div_ceil(1024) * 1024)
        .max(parts.ddl.len().div_ceil(1024) * 1024);
    out.push_str(&format!(
        "set_option maxRecDepth {depth}\nset_option maxHeartbeats 0\n\n"
    ));
    let name_rows: Vec<String> = p
        .names
        .list
        .chunks(CHUNK)
        .map(|c| {
            let items: Vec<String> = c.iter().map(|s| bytes(s)).collect();
            format!("[{}]", items.join(", "))
        })
        .collect();
    out.push_str(&format!(
        "def names : Names := [\n  {}]\n\n",
        name_rows.join(",\n  ")
    ));
    out.push_str(&format!("def schema : Schema := {schema}\n\n"));
    out.push_str(&format!("def ddl : Bytes := {}\n\n", bytes(&parts.ddl)));
    out.push_str(&format!("def rules : Rules := {rules}\n\n"));
    for d in &defs {
        out.push_str(d);
        out.push('\n');
    }
    let chunks: Vec<String> = (0..entries.len())
        .collect::<Vec<_>>()
        .chunks(CHUNK)
        .map(|c| {
            let items: Vec<String> = c.iter().map(|i| format!("s{i}")).collect();
            format!("[{}]", items.join(", "))
        })
        .collect();
    out.push_str(&format!(
        "def cert : Certificate := {{\n  names := names\n  schema := schema\n  ddl := ddl\n  rules := rules\n  stmts := [\n  {}]\n  decisions := {}\n  routes := {}\n  rowByRow := {} }}\n\n",
        chunks.join(",\n  "),
        list(decisions),
        list(routes),
        list(row_by_row)
    ));
    out.push_str("theorem certified : certify cert = true := by decide +kernel\n");
    out.push_str("theorem guarantees : Guarantees cert := certify_sound certified\n");
    out
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::collections::BTreeMap;
    use std::path::{Path, PathBuf};

    use crate::nir::NirProgram;

    /// Every program with a certificate golden.
    fn programs() -> Vec<PathBuf> {
        let root = Path::new(env!("CARGO_MANIFEST_DIR"));
        let mut out = Vec::new();
        for dir in ["examples", "tests/drive", "tests/plan"] {
            let mut ps: Vec<PathBuf> = std::fs::read_dir(root.join(dir))
                .unwrap()
                .map(|e| e.unwrap().path())
                .filter(|p| p.extension().is_some_and(|e| e == "noon"))
                .collect();
            ps.sort();
            out.extend(ps);
        }
        out
    }

    struct Built {
        name: String,
        tir: TirProgram,
        rir: RirProgram,
        server_js: String,
        plan: ServerPlan,
    }

    fn build(path: &Path) -> Built {
        let mut sources = crate::source::SourceMap::new();
        let (program, _) = crate::loader::load_program(&mut sources, path, None)
            .unwrap_or_else(|_| panic!("load `{}`", path.display()));
        let tir =
            crate::check::check(program).unwrap_or_else(|_| panic!("check `{}`", path.display()));
        let vir = crate::vir::build(&tir);
        let nir: NirProgram = crate::nir_lower::lower(&tir, &vir)
            .unwrap_or_else(|_| panic!("lower `{}`", path.display()));
        let rir = crate::rir::build(&tir);
        let (server_js, plan) = super::super::build_server(&tir, &rir, &nir, None, "", &|_| {});
        Built {
            name: path.file_stem().unwrap().to_string_lossy().into_owned(),
            tir,
            rir,
            server_js,
            plan,
        }
    }

    fn all() -> &'static [Built] {
        static CACHE: std::sync::OnceLock<Vec<Built>> = std::sync::OnceLock::new();
        CACHE.get_or_init(|| programs().iter().map(|p| build(p)).collect())
    }

    /// The `__STMTS` lines of a server module, as printed.
    fn bundle_stmts(js: &str) -> Vec<String> {
        let start = js.find("export const __STMTS = [\n").expect("__STMTS") + 25;
        let end = start + js[start..].find("\n];").expect("end of __STMTS");
        js[start..end]
            .lines()
            .map(|l| l.trim().trim_end_matches(',').to_string())
            .collect()
    }

    #[test]
    fn v08_certificate_matches_bundle() {
        for b in all() {
            let printed = bundle_stmts(&b.server_js);
            assert_eq!(printed.len(), b.plan.entries.len(), "{}", b.name);
            for (i, e) in b.plan.entries.iter().enumerate() {
                let text = e.stmt.sql();
                assert_eq!(text, b.plan.stmts[i], "{}: statement {i}", b.name);
                assert_eq!(
                    crate::nir_interp::json_string(&text),
                    printed[i],
                    "{}: statement {i} is not the bundle's",
                    b.name
                );
            }
            let cert = emit_lean(&b.tir, &b.rir, &b.plan, "x.noon");
            assert!(cert.contains(&format!("def ddl : Bytes := {}\n", bytes(&b.rir.ddl))));
            for (i, e) in b.plan.entries.iter().enumerate() {
                let expected = format!("\ndef s{i} : StmtEntry := {{\n  stmt := ");
                let start = cert
                    .find(&expected)
                    .unwrap_or_else(|| panic!("{}: missing def s{i}", b.name));
                let tail = &cert[start..];
                let text_line = format!("  text := {}\n", bytes(&e.stmt.sql()));
                assert!(
                    tail.contains(&text_line),
                    "{}: certificate s{i} text does not match bundle statement {i}",
                    b.name
                );
            }
            for d in &b.plan.decisions {
                assert!(
                    b.server_js.contains(&d.text),
                    "{}: decision `{}` is not in the server module",
                    b.name,
                    d.text
                );
                // Verify decisions appear at a real policy guard or boolean
                // expression site on a non-comment line, not inside a comment.
                let patterns = [
                    format!("({})", d.text),
                    format!("= {};", d.text),
                    format!("&& {}", d.text),
                    format!("{} &&", d.text),
                    format!("?? {}", d.text),
                    format!("? {} :", d.text),
                    format!(": {})", d.text),
                    format!("return {};", d.text),
                ];
                let at_site = b.server_js.lines().any(|line| {
                    let trimmed = line.trim_start();
                    !trimmed.starts_with("//")
                        && patterns.iter().any(|pat| trimmed.contains(pat.as_str()))
                });
                assert!(
                    at_site,
                    "{}: decision `{}` does not appear at a decision site in server.mjs",
                    b.name, d.text
                );
                let tir = &b.tir;
                assert_eq!(
                    d.term
                        .js(&d.img, &|i| tir.consts[i].name.clone())
                        .as_deref(),
                    Some(d.text.as_str())
                );
            }
            // Every route's `guardText` is in the body of `checkRouteAuthGate`.
            let gate_start = b
                .server_js
                .find("export function checkRouteAuthGate(matched, __viewer) {\n")
                .unwrap_or_else(|| panic!("{}: no checkRouteAuthGate", b.name));
            let gate_body = &b.server_js[gate_start..];
            let gate_body =
                &gate_body[..gate_body.find("\n}\n").expect("end of checkRouteAuthGate")];
            for r in &b.tir.routes {
                let text = super::super::js::route_guard_text(&b.tir, r);
                assert!(
                    text.is_empty() || gate_body.contains(&text),
                    "{}: guard text of `{}` is not in checkRouteAuthGate",
                    b.name,
                    r.template
                );
                assert!(
                    cert.contains(&bytes(&text)),
                    "{}: guard text of `{}` is not in the certificate",
                    b.name,
                    r.template
                );
            }
        }
    }

    #[test]
    fn v08_statement_shapes() {
        for b in all() {
            let cert = emit_lean(&b.tir, &b.rir, &b.plan, "x.noon");
            assert!(cert.contains(&format!(", statements {}, ", b.plan.stmts.len())));
            for i in 0..b.plan.stmts.len() {
                assert!(
                    cert.contains(&format!("\ndef s{i} : StmtEntry := {{\n  stmt := ")),
                    "{}: statement {i} has no term",
                    b.name
                );
            }
        }
    }

    #[test]
    fn v08_runtime_tables_fixed() {
        let runtime = [
            "noon_sessions",
            "noon_clients",
            "noon_meta",
            "noon_migrations",
        ];
        for b in all() {
            for (i, e) in b.plan.entries.iter().enumerate() {
                let tables: Vec<String> = match &e.stmt {
                    Stmt::Select(s) => select_tables(s),
                    Stmt::Guard(t, ..) | Stmt::Image(t, _) => vec![t.clone()],
                    Stmt::Insert(_, t, _) | Stmt::Update(t, ..) | Stmt::Delete(t, _) => {
                        vec![t.clone()]
                    }
                    Stmt::Viewer(v) => vec![v.user.clone()],
                    Stmt::Tx(_) | Stmt::Runtime(_) => Vec::new(),
                };
                for t in &tables {
                    assert!(
                        !runtime.contains(&t.as_str()) && !t.starts_with("noon_"),
                        "{}: statement {i} reads runtime table `{t}`",
                        b.name
                    );
                }
                let text = e.stmt.sql();
                if runtime.iter().any(|t| text.contains(t)) {
                    assert!(
                        matches!(e.stmt, Stmt::Runtime(_) | Stmt::Viewer(_)),
                        "{}: statement {i} names a runtime table: {text}",
                        b.name
                    );
                }
            }
        }
    }

    #[test]
    fn v08_question_coverage() {
        // Every general-definition call the server module prints with a
        // fixed action is a question listed as decided row by row.
        for b in all() {
            let rbr = row_by_row(&b.tir, &b.plan);
            let js = &b.server_js;
            let mut rest = js.as_str();
            while let Some(i) = rest.find("policy_") {
                let tail = &rest[i + 7..];
                rest = tail;
                let Some(p) = tail.find("(__host, __viewer, \"") else {
                    continue;
                };
                let name = &tail[..p];
                if !name.chars().all(|c| c.is_alphanumeric() || c == '_') {
                    continue;
                }
                let act = &tail[p + 20..];
                let act = &act[..act.find('"').unwrap()];
                let action = match act {
                    "read" => PolicyAction::Read,
                    "insert" => PolicyAction::Insert,
                    "update" => PolicyAction::Update,
                    _ => PolicyAction::Delete,
                };
                let q = Question {
                    table: sql_table_name(name),
                    action,
                    own: false,
                };
                assert!(
                    rbr.questions.contains(&q),
                    "{}: `policy_{name}` decides `{act}` but the question is not listed",
                    b.name
                );
            }
            // Every server action has a deny-by-default `policy_action_<Name>`
            // checked both before execution and inside `ensureTx` after `await`.
            for act in &b.tir.server_actions {
                let fn_hdr = format!(
                    "function policy_action_{}(__host, __viewer, action, __args) {{",
                    act.name
                );
                let Some(start) = js.find(&fn_hdr) else {
                    panic!("{}: missing `policy_action_{}`", b.name, act.name);
                };
                let body = &js[start..];
                let end = body.find("\n}\n").unwrap_or(body.len());
                let body = &body[..end];
                assert!(
                    body.contains("return __allowed && !__forbidden;")
                        || body.contains("return false;"),
                    "{}: `policy_action_{}` is not deny-by-default",
                    b.name,
                    act.name
                );
                assert!(
                    !body.contains("sql.raw"),
                    "{}: `policy_action_{}` uses raw SQL",
                    b.name,
                    act.name
                );
                assert!(
                    js.contains(&format!("policy: policy_action_{}", act.name)),
                    "{}: `__SERVER_ACTIONS` does not wire `policy_action_{}`",
                    b.name,
                    act.name
                );
            }
            if !b.tir.server_actions.is_empty() {
                assert!(
                    js.contains("if (!desc.policy(__host, __viewer, \"call\", resolvedArgs))"),
                    "{}: `executeServerAction` missing entry `call` policy check",
                    b.name
                );
                assert!(
                    js.contains("if (!desc.policy(actHost, freshViewer, \"call\", resolvedArgs))"),
                    "{}: `executeServerAction` missing post-await `call` policy re-check",
                    b.name
                );
            }
            // Every policy boolean of every statement carries a label.
            for (i, e) in b.plan.entries.iter().enumerate() {
                let n = match &e.stmt {
                    Stmt::Select(s) => {
                        s.projs
                            .iter()
                            .filter(|p| matches!(p, Proj::Present(..) | Proj::Named(..)))
                            .count()
                            + s.wheres
                                .iter()
                                .map(|w| match w {
                                    WherePart::Policy(..) => 1,
                                    WherePart::Predicate(p) => p.e_count(),
                                })
                                .sum::<usize>()
                    }
                    Stmt::Guard(..) => 1,
                    Stmt::Image(_, c) => c.len(),
                    Stmt::Viewer(v) => v.extra.len(),
                    _ => 0,
                };
                assert_eq!(e.stmt.labels().len(), n, "{}: statement {i}", b.name);
            }
        }
    }

    #[test]
    fn v08_route_statements_match_plan() {
        // `server_host.mjs` calls `checkRouteAuthGate` on every page request
        // and returns on a redirect before `loadRouteSnapshot`, and refuses an
        // app without it.
        let host = super::super::SERVER_HOST_MJS;
        let call = host
            .find("const redirectPath = app.checkRouteAuthGate(matched, viewer);\n      if (redirectPath !== null) {")
            .expect("server_host.mjs calls checkRouteAuthGate unconditionally");
        let ret = call + host[call..].find("return {").expect("redirect return");
        let load = host
            .find("app.loadRouteSnapshot(")
            .expect("server_host.mjs loads route snapshots");
        assert!(
            call < ret && ret < load,
            "the gate decides before loadRouteSnapshot"
        );
        assert_eq!(host.matches("app.loadRouteSnapshot(").count(), 1);
        assert!(host.contains(
            "if (typeof app.checkRouteAuthGate !== \"function\") {\n    throw new Error("
        ));
        for b in all() {
            // `__replyFrames` calls `checkRouteAuthGate` before any `__reply_<View>`.
            let rf = b
                .server_js
                .find("function __replyFrames(")
                .unwrap_or_else(|| panic!("{}: no __replyFrames", b.name));
            let body = &b.server_js[rf..];
            let gate = body
                .find("checkRouteAuthGate(matched, __viewer) !== null) return out;")
                .unwrap_or_else(|| panic!("{}: __replyFrames does not call the gate", b.name));
            if let Some(reply) = body.find("__reply_") {
                assert!(gate < reply, "{}: a reply runs before the gate", b.name);
            }
            let viewer_wire = &b.plan.viewer_wire;
            for r in &b.rir.routes {
                let stmts = route_statements(&b.plan, &r.path);
                if b.tir.auth_user.is_some() {
                    assert!(
                        matches!(b.plan.entries[stmts[0]].stmt, Stmt::Viewer(_)),
                        "{} {}: the load does not start with the viewer statement",
                        b.name,
                        r.path
                    );
                }
                let texts: Vec<&String> = stmts.iter().map(|&i| &b.plan.stmts[i]).collect();
                // Every slice statement the plan prints is in the load, and
                // the interned entry in `b.plan.entries` (what actually enters
                // the certificate) preserves its full wire projection.
                for s in &r.slices {
                    // A slice binds only viewer columns the load observes.
                    for bind in &s.binds {
                        if let crate::rir::SliceBind::Where(v)
                        | crate::rir::SliceBind::Limit(v)
                        | crate::rir::SliceBind::Offset(v) = bind
                            && let crate::sql_predicate::SqlVal::ViewerCol { col, .. } = v
                        {
                            assert!(
                                viewer_wire.contains(col),
                                "{} {}: slice `{}` binds unobserved viewer column `{col}`",
                                b.name,
                                r.path,
                                s.sql
                            );
                        }
                    }
                    let pos = texts.iter().position(|&t| t == &s.sql).unwrap_or_else(|| {
                        panic!(
                            "{} {}: slice `{}` is not in the load",
                            b.name, r.path, s.sql
                        )
                    });
                    let sid = stmts[pos];
                    if let Stmt::Select(sel) = &b.plan.entries[sid].stmt {
                        if matches!(s.kind, crate::rir::RouteSliceKind::Rows) {
                            assert!(
                                sel.wire.len() >= s.wire_tuple.len(),
                                "{} {}: certificate entry s{sid} dropped wire columns (got {:?}, need {})",
                                b.name,
                                r.path,
                                sel.wire,
                                s.wire_tuple.len()
                            );
                        }
                        if let Stmt::Select(raw_sel) = &s.term.stmt {
                            for &w in &raw_sel.wire {
                                assert!(
                                    sel.wire.contains(&w),
                                    "{} {}: certificate entry s{sid} missing wire column {w}",
                                    b.name,
                                    r.path
                                );
                            }
                        }
                        for &w in &sel.wire {
                            assert!(
                                matches!(
                                    sel.projs[w],
                                    Proj::Col(..)
                                        | Proj::ColAs(..)
                                        | Proj::Present(..)
                                        | Proj::Count(_)
                                ),
                                "{}: wire column {w} of `{}`",
                                b.name,
                                s.sql
                            );
                        }
                    }
                }
                // Every literal statement index executed inside this route's
                // branch of `loadRouteSnapshot` in server.mjs must be in `stmts`.
                if let Some(load_start) = b.server_js.find("export function loadRouteSnapshot(") {
                    let load_body = &b.server_js[load_start..];
                    let load_end = load_body.find("\n}\n").unwrap_or(load_body.len());
                    let load_fn = &load_body[..load_end];
                    let branch_hdr = format!("  if (matched.name === {:?}) {{", r.view_name);
                    let bstart = load_fn.find(&branch_hdr).unwrap_or_else(|| {
                        panic!("{} {}: missing loadRouteSnapshot branch", b.name, r.path)
                    });
                    let after = &load_fn[bstart + branch_hdr.len()..];
                    let bend = after.find("\n  }\n").unwrap_or(after.len());
                    let branch = &after[..bend];
                    for method in [
                        "__host.sql.all(",
                        "__host.sql.get(",
                        "__host.sql.run(",
                        "__host.sql.exec(",
                    ] {
                        let mut rest = branch;
                        while let Some(pos) = rest.find(method) {
                            let tail = &rest[pos + method.len()..];
                            let digits: String =
                                tail.chars().take_while(|c| c.is_ascii_digit()).collect();
                            if !digits.is_empty() {
                                let id: usize = digits.parse().unwrap();
                                assert!(
                                    stmts.contains(&id),
                                    "{} {}: loadRouteSnapshot calls statement {id} which is absent from route_statements ({stmts:?})",
                                    b.name,
                                    r.path
                                );
                            }
                            rest = tail;
                        }
                    }
                }
                // Binds come from route parameters, the viewer id, constants,
                // or observed viewer columns; never from a row image or a
                // viewer column the load does not observe.
                for &i in &stmts {
                    for bind in b.plan.entries[i].stmt.binds() {
                        match bind {
                            crate::sqlterm::Bind::Img(c) => {
                                panic!(
                                    "{} {}: statement {i} binds image column `{c}`",
                                    b.name, r.path
                                )
                            }
                            crate::sqlterm::Bind::ViewerCol(c, _) => assert!(
                                viewer_wire.contains(&c),
                                "{} {}: statement {i} binds unobserved viewer column `{c}`",
                                b.name,
                                r.path
                            ),
                            _ => {}
                        }
                    }
                    assert!(
                        !matches!(
                            b.plan.entries[i].stmt,
                            Stmt::Insert(..) | Stmt::Update(..) | Stmt::Delete(..)
                        ),
                        "{} {}: statement {i} writes",
                        b.name,
                        r.path
                    );
                }
            }
        }
    }

    #[test]
    fn v08_reveal_points_match_certificate() {
        for b in all() {
            let plan_by_question: BTreeMap<String, Vec<String>> =
                crate::check::confine::policy_reveal_points(&b.tir)
                    .into_iter()
                    .collect();
            let rbr = row_by_row(&b.tir, &b.plan);
            let entries: Vec<Entry> = b
                .plan
                .entries
                .iter()
                .zip(&rbr.policy_of)
                .map(|(e, p)| Entry {
                    policy_of: p.clone(),
                    ..e.clone()
                })
                .collect();
            let names: BTreeMap<String, String> = all_tables(&b.tir);
            for r in &b.rir.routes {
                let stmts = route_statements(&b.plan, &r.path);
                // Collect only the questions actually asked by this route's
                // statements (plus any inherited parent/scope read questions),
                // so unrelated actions/routes cannot mask a missing reveal.
                let mut route_qs: BTreeSet<String> = BTreeSet::new();
                for &sid in &stmts {
                    let e = &entries[sid];
                    let stmt_qs = e.stmt.labels().into_iter().filter_map(|l| match l {
                        crate::sqlterm::Label::Question(q)
                        | crate::sqlterm::Label::ById(q, _)
                        | crate::sqlterm::Label::Atom(q, _) => Some(q.clone()),
                        crate::sqlterm::Label::Join | crate::sqlterm::Label::Plain => None,
                    });
                    for q in stmt_qs
                        .chain(e.join.iter().map(|j| j.q.clone()))
                        .chain(e.policy_of.iter().cloned())
                    {
                        let tname = &names[&q.table];
                        let act = crate::policy_sql::action_name(q.action);
                        route_qs.insert(format!("{tname}.{act}"));
                        if !q.own {
                            if let Some(ent) = b.tir.entities.iter().find(|x| &x.name == tname)
                                && let Some(sc) = ent.scope
                            {
                                route_qs.insert(format!("{}.read", b.tir.scopes[sc].name));
                            }
                            let target = b
                                .tir
                                .components
                                .iter()
                                .find(|x| &x.name == tname)
                                .map(|c| c.target)
                                .or_else(|| {
                                    b.tir
                                        .tags
                                        .iter()
                                        .find(|x| &x.name == tname)
                                        .map(|t| t.target)
                                });
                            if let Some(tref) = target {
                                route_qs.insert(format!("{}.read", b.tir.table_name(tref)));
                                if let TableRef::Entity(ei) = tref
                                    && let Some(sc) = b.tir.entities[ei].scope
                                {
                                    route_qs.insert(format!("{}.read", b.tir.scopes[sc].name));
                                }
                            }
                        }
                    }
                }
                let route_plan_reads: BTreeSet<String> = route_qs
                    .iter()
                    .filter_map(|k| plan_by_question.get(k))
                    .flatten()
                    .cloned()
                    .collect();
                let (cols, tables) = route_reveals(&b.tir, &entries, &stmts);
                for (t, c) in cols {
                    let shown = format!("{}.{c}", names[&t]);
                    assert!(
                        route_plan_reads.contains(&shown),
                        "{} {}: the certificate reveals `{shown}`, which route questions {route_qs:?} do not list",
                        b.name,
                        r.path
                    );
                }
                for t in tables {
                    let n = &names[&t];
                    assert!(
                        route_plan_reads.contains(n)
                            || route_plan_reads
                                .iter()
                                .any(|s| s.starts_with(&format!("{n}."))),
                        "{} {}: the certificate reveals `{n}`, which route questions {route_qs:?} do not list",
                        b.name,
                        r.path
                    );
                }
            }
        }
    }

    fn all_tables(tir: &TirProgram) -> BTreeMap<String, String> {
        let mut out = BTreeMap::new();
        for n in tir
            .scopes
            .iter()
            .map(|s| &s.name)
            .chain(tir.entities.iter().map(|s| &s.name))
            .chain(tir.components.iter().map(|s| &s.name))
            .chain(tir.tags.iter().map(|s| &s.name))
        {
            out.insert(sql_table_name(n), n.clone());
        }
        out
    }

    /// The forms a statement term, label, or decision uses.
    fn forms(b: &Built, out: &mut BTreeMap<String, Vec<String>>) {
        let mut add = |k: &str| {
            let v = out.entry(k.to_string()).or_default();
            if !v.contains(&b.name) {
                v.push(b.name.clone());
            }
        };
        fn guard(g: &crate::tir::GuardExpr, add: &mut dyn FnMut(&str)) {
            use crate::tir::GuardExpr as G;
            match g {
                G::Int(_) | G::Str(_) | G::Variant(..) | G::None => add("GuardExpr.lit"),
                G::Bool(_) => add("GuardExpr.bool"),
                G::Param(_) => add("GuardExpr.param"),
                G::Const(_) => add("GuardExpr.const"),
                G::Neg(x) => {
                    add("GuardExpr.neg");
                    guard(x, add);
                }
                G::Not(x) => {
                    add("GuardExpr.not");
                    guard(x, add);
                }
                G::And(a, c) | G::Or(a, c) => {
                    add(if matches!(g, G::And(..)) {
                        "GuardExpr.and"
                    } else {
                        "GuardExpr.or"
                    });
                    guard(a, add);
                    guard(c, add);
                }
                G::Cmp(_, s, a, c) => {
                    add(if *s {
                        "GuardExpr.cmp string"
                    } else {
                        "GuardExpr.cmp"
                    });
                    guard(a, add);
                    guard(c, add);
                }
            }
        }
        for r in &b.tir.routes {
            if r.unauth_gate.is_some() && r.auth_gate.is_some() {
                add("RouteGuard both gates");
            }
            for g in [&r.unauth_gate, &r.auth_gate].into_iter().flatten() {
                match &g.cond {
                    Some(c) => {
                        add("Gate conditional");
                        guard(c, &mut add);
                    }
                    None => add("Gate unconditional"),
                }
            }
        }
        fn sqlb(b: &B, add: &mut dyn FnMut(&str)) {
            match b {
                B::Tt => add("SqlB.tt"),
                B::Ff => add("SqlB.ff"),
                B::Cmp(_, op, _) => {
                    add("SqlB.cmp");
                    add(&format!("CmpOp{}", cmp_op(*op)));
                }
                B::InList(..) => add("SqlB.inList"),
                B::Truthy(_) => add("SqlB.truthy"),
                B::IsNull(..) => add("SqlB.isNull"),
                B::Exist(_, c) => {
                    add("SqlB.exist");
                    sqlb(c, add);
                }
                B::ViewerPresent => add("SqlB.viewerPresent"),
                B::And(a, c) => {
                    add("SqlB.and");
                    sqlb(a, add);
                    sqlb(c, add);
                }
                B::Or(a, c) => {
                    add("SqlB.or");
                    sqlb(a, add);
                    sqlb(c, add);
                }
                B::Not(a) => {
                    add("SqlB.not");
                    sqlb(a, add);
                }
            }
        }
        fn predicate(p: &Predicate, add: &mut dyn FnMut(&str)) {
            match p {
                Predicate::Tt => add("SqlPredicate.tt"),
                Predicate::Ff => add("SqlPredicate.ff"),
                Predicate::Cmp(_, _, op, _) => {
                    add("SqlPredicate.cmp");
                    add(&format!("CmpOp{}", cmp_op(*op)));
                }
                Predicate::InList(..) => add("SqlPredicate.inList"),
                Predicate::IsNull(..) => add("SqlPredicate.isNull"),
                Predicate::And(a, c) => {
                    add("SqlPredicate.and");
                    predicate(a, add);
                    predicate(c, add);
                }
                Predicate::Or(a, c) => {
                    add("SqlPredicate.or");
                    predicate(a, add);
                    predicate(c, add);
                }
                Predicate::InSelect(_, _, q) => {
                    add("SqlPredicate.inSelect");
                    for w in &q.wheres {
                        if let WherePart::Predicate(p) = w {
                            predicate(p, add);
                        }
                    }
                }
                Predicate::CmpCol(_, _, op, _, _) => {
                    add("SqlPredicate.cmpCol");
                    add(&format!("CmpOp{}", cmp_op(*op)));
                }
                Predicate::Exists(_, p, pol, l, neg) => {
                    add("SqlPredicate.exists");
                    if *neg {
                        add("SqlPredicate.exists negated");
                    }
                    if p.e_count() > 0 {
                        add("SqlPredicate.exists nested");
                    }
                    match l {
                        Label::Plain => add("position exists plain"),
                        _ if *pol == B::Tt => add("position exists policy tt"),
                        _ => add("position exists policy"),
                    }
                    predicate(p, add);
                    sqlb(pol, add);
                }
            }
        }
        fn js(b: &B, add: &mut dyn FnMut(&str)) {
            match b {
                B::Tt => add("js true"),
                B::Ff => add("js false"),
                B::Cmp(_, CmpOp::Ne | CmpOp::IsNot, _) => add("js !=="),
                B::Cmp(..) => add("js ==="),
                B::InList(..) => add("js includes"),
                B::Truthy(_) => add("js === true"),
                B::IsNull(_, false) => add("js === null"),
                B::IsNull(_, true) => add("js !== null"),
                B::ViewerPresent => add("js __viewer !== null"),
                B::And(a, c) => {
                    add("js &&");
                    js(a, add);
                    js(c, add);
                }
                B::Or(a, c) => {
                    add("js ||");
                    js(a, add);
                    js(c, add);
                }
                B::Not(a) => {
                    add("js !");
                    js(a, add);
                }
                B::Exist(..) => {}
            }
        }
        let rbr = row_by_row(&b.tir, &b.plan);
        for (i, e) in b.plan.entries.iter().enumerate() {
            if !rbr.policy_of[i].is_empty() {
                add("position policy statement");
            }
            if e.join.is_some() {
                add("position join slice");
            }
            for l in e.stmt.labels() {
                if let Label::Atom(..) = l {
                    add("position atom");
                }
            }
            match &e.stmt {
                Stmt::Tx(c) => add(match c {
                    TxCmd::BeginImmediate => "stmt BEGIN IMMEDIATE",
                    TxCmd::BeginDeferred => "stmt BEGIN DEFERRED",
                    TxCmd::Commit => "stmt COMMIT",
                    TxCmd::Rollback => "stmt ROLLBACK",
                    TxCmd::Savepoint(_) => "stmt SAVEPOINT",
                    TxCmd::Release(_) => "stmt RELEASE",
                    TxCmd::RollbackTo(_) => "stmt ROLLBACK TO",
                }),
                Stmt::Select(s) => {
                    add("stmt SELECT");
                    if s.joins.iter().any(|j| !j.left) {
                        add("stmt SELECT JOIN");
                    }
                    if s.joins.iter().any(|j| j.left) {
                        add("stmt SELECT LEFT JOIN");
                    }
                    if s.source.as_ref().is_some_and(|x| x.alias.is_none()) {
                        add("stmt SELECT without alias");
                    }
                    if s.distinct {
                        add("stmt SELECT DISTINCT");
                    }
                    for k in &s.order {
                        add(if k.desc {
                            "stmt ORDER BY DESC"
                        } else {
                            "stmt ORDER BY ASC"
                        });
                        if k.collate {
                            add("stmt ORDER BY COLLATE BINARY");
                        }
                        match k.nulls {
                            Some(true) => add("stmt NULLS FIRST"),
                            Some(false) => add("stmt NULLS LAST"),
                            None => {}
                        }
                    }
                    for l in [&s.limit, &s.offset].into_iter().flatten() {
                        add(match l {
                            Lim::Lit(_) => "stmt LIMIT/OFFSET literal",
                            Lim::Bind(_) => "stmt LIMIT/OFFSET bind",
                        });
                    }
                    if s.offset.is_some() {
                        add("stmt OFFSET");
                    }
                    let count = s.projs.iter().any(|p| matches!(p, Proj::Count(_)));
                    for p in &s.projs {
                        match p {
                            Proj::Col(..) => add("proj col"),
                            Proj::ColAs(..) => add("proj colAs"),
                            Proj::Present(_, _, _, b, _, l) => {
                                add("proj present");
                                sqlb(b, &mut add);
                                if matches!(l, Label::Question(_)) {
                                    add("position presence column");
                                }
                            }
                            Proj::Named(b, name, l) => {
                                add("proj named");
                                sqlb(b, &mut add);
                                if matches!(l, Label::Question(_)) {
                                    if name == "ok" || name.starts_with("ok_") {
                                        add("position standalone point check");
                                    } else {
                                        add("position fused point check");
                                    }
                                }
                            }
                            Proj::One(_) => add("proj one"),
                            Proj::Count(_) => add("proj count"),
                        }
                    }
                    for w in &s.wheres {
                        match w {
                            WherePart::Predicate(p) => predicate(p, &mut add),
                            WherePart::Policy(b, l) => {
                                sqlb(b, &mut add);
                                if matches!(l, Label::Question(_)) {
                                    add(if count {
                                        "position count slice"
                                    } else {
                                        "position filter slice"
                                    });
                                }
                            }
                        }
                    }
                }
                Stmt::Guard(_, _, b, _, _) => {
                    add("stmt guard");
                    add("position guard");
                    sqlb(b, &mut add);
                }
                Stmt::Image(_, cols) => {
                    add("stmt image");
                    for (b, _, l) in cols {
                        sqlb(b, &mut add);
                        if matches!(l, Label::Question(_) | Label::ById(..)) {
                            add("position image point check");
                        }
                    }
                }
                Stmt::Viewer(v) => {
                    add("stmt viewer");
                    for (b, _, l) in &v.extra {
                        sqlb(b, &mut add);
                        if matches!(l, Label::Question(_)) {
                            add("position viewer read_ok");
                        }
                    }
                }
                Stmt::Insert(m, ..) => add(match m {
                    InsertMode::Plain => "stmt INSERT",
                    InsertMode::OrIgnore => "stmt INSERT OR IGNORE",
                    InsertMode::Upsert(..) => "stmt INSERT ON CONFLICT",
                }),
                Stmt::Update(..) => add("stmt UPDATE"),
                Stmt::Delete(..) => add("stmt DELETE"),
                Stmt::Runtime(_) => add("stmt runtime"),
            }
        }
        for d in &b.plan.decisions {
            sqlb(&d.term, &mut add);
            js(&d.term, &mut add);
            if matches!(d.label, Label::Question(_)) {
                add("position JavaScript decision site");
            }
        }
    }

    /// Applies `f` to the first boolean (preorder) of the statements'
    /// question-labeled policy positions that it changes.
    fn edit_first_bool(entries: &mut [Entry], f: &mut dyn FnMut(&mut B) -> bool) -> bool {
        fn walk(b: &mut B, f: &mut dyn FnMut(&mut B) -> bool) -> bool {
            if f(b) {
                return true;
            }
            match b {
                B::Exist(_, c) | B::Not(c) => walk(c, f),
                B::And(a, c) | B::Or(a, c) => walk(a, f) || walk(c, f),
                _ => false,
            }
        }
        for e in entries {
            let bools: Vec<&mut B> = match &mut e.stmt {
                Stmt::Select(s) => {
                    let mut v: Vec<&mut B> = Vec::new();
                    for p in &mut s.projs {
                        if let Proj::Named(b, _, Label::Question(_))
                        | Proj::Present(_, _, _, b, _, Label::Question(_)) = p
                        {
                            v.push(b);
                        }
                    }
                    for w in &mut s.wheres {
                        if let WherePart::Policy(b, Label::Question(_)) = w {
                            v.push(b);
                        }
                    }
                    v
                }
                Stmt::Guard(_, _, b, _, Label::Question(_)) => vec![b],
                Stmt::Image(_, cols) => cols
                    .iter_mut()
                    .filter(|(_, _, l)| matches!(l, Label::Question(_)))
                    .map(|(b, _, _)| b)
                    .collect(),
                Stmt::Viewer(v) => v.extra.iter_mut().map(|(b, _, _)| b).collect(),
                _ => Vec::new(),
            };
            for b in bools {
                if walk(b, f) {
                    return true;
                }
            }
        }
        false
    }

    /// Applies `f` to the policy boolean and label of the first relational
    /// `EXISTS` labeled with a question and holding a policy.
    fn edit_first_exists(entries: &mut [Entry], f: &mut dyn FnMut(&mut B, &mut Label)) -> bool {
        fn walk(p: &mut Predicate, f: &mut dyn FnMut(&mut B, &mut Label)) -> bool {
            match p {
                Predicate::Exists(_, inner, pol, label, _) => {
                    if matches!(label, Label::Question(_)) && *pol != B::Tt {
                        f(pol, label);
                        return true;
                    }
                    walk(inner, f)
                }
                Predicate::And(a, c) | Predicate::Or(a, c) => walk(a, f) || walk(c, f),
                _ => false,
            }
        }
        for e in entries {
            if let Stmt::Select(s) = &mut e.stmt {
                for w in &mut s.wheres {
                    if let WherePart::Predicate(p) = w
                        && walk(p, f)
                    {
                        return true;
                    }
                }
            }
        }
        false
    }

    /// The text-level mutants of Spec 0008 §5.2 as certificates, each with
    /// the `certify` item that must reject it: written to
    /// `NOON_MUTANTS_DIR` as `NAME.lean` plus `expected` (`NAME ITEM` lines)
    /// for `checks.proofs`. Without it the test only builds them.
    #[test]
    fn v08_certificate_mutants() {
        // Relative to the working directory: the crate root under `cargo test`,
        // the source tree in `checks.proofs`.
        let root = Path::new(".");
        let screenplay = build(&root.join("examples/screenplay.noon"));
        let nullable = build(&root.join("tests/drive/v08_nullable_forbid.noon"));
        let reveals = build(&root.join("tests/drive/v08_confinement_results.noon"));
        let js = build(&root.join("tests/drive/v08_or_precedence.noon"));
        let mut out: Vec<(&str, u8, String)> = Vec::new();
        let emit = |b: &Built, edit: &mut dyn FnMut(&mut Parts) -> bool| {
            let mut applied = false;
            let text = emit_lean_with(&b.tir, &b.rir, &b.plan, "mutant.noon", &mut |p| {
                applied = edit(p);
            });
            assert!(applied, "a mutant of `{}` found nothing to change", b.name);
            text
        };
        out.push((
            "is_not_to_ne",
            3,
            emit(&nullable, &mut |p| {
                edit_first_bool(&mut p.entries, &mut |b| match b {
                    B::Cmp(_, op @ CmpOp::IsNot, _) => {
                        *op = CmpOp::Ne;
                        true
                    }
                    _ => false,
                })
            }),
        ));
        out.push((
            "forbid_dropped",
            3,
            emit(&screenplay, &mut |p| {
                edit_first_bool(&mut p.entries, &mut |b| match b {
                    B::And(a, c) if matches!(**c, B::Not(_)) => {
                        *b = (**a).clone();
                        true
                    }
                    _ => false,
                })
            }),
        ));
        out.push((
            "viewer_column_moved",
            3,
            emit(&screenplay, &mut |p| {
                edit_first_bool(&mut p.entries, &mut |b| match b {
                    B::Cmp(Term::Loc(_, c), CmpOp::Eq, Term::Viewer) if c == "user" => {
                        *c = "screenplay".into();
                        true
                    }
                    _ => false,
                })
            }),
        ));
        {
            // The schema's (and DDL's) unique index of the join slice widened.
            let mut tir = build(&root.join("examples/screenplay.noon")).tir;
            let m = tir
                .entities
                .iter()
                .position(|e| e.name == "Membership")
                .unwrap();
            let idx = tir.entities[m]
                .indexes
                .iter_mut()
                .find(|i| i.columns == ["screenplay", "user"])
                .unwrap();
            idx.columns.push("role".into());
            let rir = crate::rir::build(&tir);
            assert!(screenplay.plan.entries.iter().any(|e| e.join.is_some()));
            out.push((
                "join_index_widened",
                3,
                emit_lean_with(&tir, &rir, &screenplay.plan, "mutant.noon", &mut |_| {}),
            ));
        }
        out.push((
            "statement_text_byte",
            1,
            emit(&screenplay, &mut |p| {
                let i = p
                    .entries
                    .iter()
                    .position(|e| matches!(e.stmt, Stmt::Select(_)))
                    .unwrap();
                let text = p.entries[i].stmt.sql().replacen("SELECT", "SELECt", 1);
                p.texts.push((i, text));
                true
            }),
        ));
        out.push((
            "ddl_extra_unique",
            1,
            emit(&screenplay, &mut |p| {
                let from = "CREATE INDEX IF NOT EXISTS \"idx_membership_user\"";
                let to = "CREATE UNIQUE INDEX IF NOT EXISTS \"idx_membership_user\"";
                let found = p.ddl.contains(from);
                p.ddl = p.ddl.replacen(from, to, 1);
                found
            }),
        ));
        out.push((
            "route_projects_server_column",
            5,
            emit(&screenplay, &mut |p| {
                for e in &mut p.entries {
                    if let Stmt::Viewer(v) = &mut e.stmt
                        && let Some(i) = v.cols.iter().position(|c| c == "password_hash")
                    {
                        v.wire.push(i);
                        return true;
                    }
                }
                false
            }),
        ));
        out.push((
            "route_reveal_omitted",
            5,
            emit(&reveals, &mut |p| {
                for r in &mut p.routes {
                    if !r.cols.is_empty() {
                        r.cols.remove(0);
                        return true;
                    }
                }
                false
            }),
        ));
        out.push((
            "js_eq_to_ne",
            3,
            emit(&js, &mut |p| {
                for d in &mut p.decisions {
                    let mut e = vec![Entry::new(Stmt::Guard(
                        String::new(),
                        String::new(),
                        d.term.clone(),
                        String::new(),
                        d.label.clone(),
                    ))];
                    if edit_first_bool(&mut e, &mut |b| match b {
                        B::Cmp(_, op @ CmpOp::Eq, _) => {
                            *op = CmpOp::Ne;
                            true
                        }
                        _ => false,
                    }) && let Stmt::Guard(_, _, t, _, _) = &e[0].stmt
                    {
                        d.term = t.clone();
                        return true;
                    }
                }
                false
            }),
        ));
        out.push((
            "js_viewer_guard_dropped",
            3,
            emit(&js, &mut |p| {
                for d in &mut p.decisions {
                    if let B::And(a, c) = &d.term
                        && **a == B::ViewerPresent
                    {
                        d.term = (**c).clone();
                        return true;
                    }
                }
                false
            }),
        ));
        out.push((
            "stmt_unknown_col",
            2,
            emit(&screenplay, &mut |p| {
                for e in &mut p.entries {
                    if let Stmt::Select(sel) = &mut e.stmt
                        && let Some(Proj::Col(_, c)) = sel.projs.first_mut()
                    {
                        *c = "no_such_col".into();
                        return true;
                    }
                }
                false
            }),
        ));
        out.push((
            "row_by_row_pure_sql",
            4,
            emit(&screenplay, &mut |p| {
                p.row_by_row.push(Question {
                    table: "screenplay".into(),
                    action: PolicyAction::Read,
                    own: false,
                });
                true
            }),
        ));
        out.push((
            "route_runtime_write",
            5,
            emit(&screenplay, &mut |p| {
                let idx = p.entries.len();
                p.entries
                    .push(Entry::new(Stmt::Runtime(RuntimeStmt::SessionInsert)));
                if let Some(r) = p.routes.first_mut() {
                    r.stmts.push(idx);
                    return true;
                }
                false
            }),
        ));
        let gates = build(&root.join("tests/drive/v11_conditional_gates.noon"));
        out.push((
            "route_guard_tampered",
            5,
            emit(&gates, &mut |p| {
                for r in &mut p.routes {
                    if let Some((Some(c), _)) = &mut r.gates[0] {
                        *c = crate::tir::GuardExpr::Not(Box::new(c.clone()));
                        return true;
                    }
                }
                false
            }),
        ));
        out.push((
            "route_guard_target_tampered",
            5,
            emit(&gates, &mut |p| {
                for r in &mut p.routes {
                    if let Some((_, target)) = &mut r.gates[1] {
                        *target = "/".into();
                        return true;
                    }
                }
                false
            }),
        ));
        let exists = build(&root.join("tests/drive/v11_exists.noon"));
        out.push((
            "exists_policy_plain",
            5,
            emit(&exists, &mut |p| {
                edit_first_exists(&mut p.entries, &mut |pol, label| {
                    *pol = B::Tt;
                    *label = Label::Plain;
                })
            }),
        ));
        out.push((
            "exists_policy_dropped",
            3,
            emit(&exists, &mut |p| {
                edit_first_exists(&mut p.entries, &mut |pol, _| *pol = B::Tt)
            }),
        ));
        let Ok(dir) = std::env::var("NOON_MUTANTS_DIR") else {
            return;
        };
        let dir = PathBuf::from(dir);
        std::fs::create_dir_all(&dir).unwrap();
        let mut expected = String::new();
        for (name, item, text) in &out {
            std::fs::write(dir.join(format!("{name}.lean")), text).unwrap();
            expected.push_str(&format!("{name} {item}\n"));
        }
        std::fs::write(dir.join("expected"), expected).unwrap();
    }

    #[test]
    fn v08_form_coverage() {
        let mut out: BTreeMap<String, Vec<String>> = BTreeMap::new();
        for b in all() {
            forms(b, &mut out);
        }
        let mut required: Vec<String> = Vec::new();
        for c in [
            "tt",
            "ff",
            "cmp",
            "inList",
            "truthy",
            "isNull",
            "exist",
            "viewerPresent",
            "and",
            "or",
            "not",
        ] {
            required.push(format!("SqlB.{c}"));
        }
        // `SqlPredicate.tt` (`1 = 1`) is never printed: the compiler drops true filters.
        for c in [
            "ff",
            "cmp",
            "inList",
            "isNull",
            "and",
            "or",
            "inSelect",
            "cmpCol",
            "exists",
            "exists negated",
            "exists nested",
        ] {
            required.push(format!("SqlPredicate.{c}"));
        }
        for p in [
            "position exists policy",
            "position exists policy tt",
            "position exists plain",
        ] {
            required.push(p.to_string());
        }
        for op in [".eq", ".ne", ".is", ".isNot", ".lt", ".le", ".gt", ".ge"] {
            required.push(format!("CmpOp{op}"));
        }
        for s in [
            "stmt BEGIN IMMEDIATE",
            "stmt BEGIN DEFERRED",
            "stmt COMMIT",
            "stmt ROLLBACK",
            "stmt SAVEPOINT",
            "stmt RELEASE",
            "stmt ROLLBACK TO",
            "stmt SELECT",
            "stmt SELECT JOIN",
            "stmt SELECT LEFT JOIN",
            "stmt SELECT without alias",
            "stmt SELECT DISTINCT",
            "stmt ORDER BY ASC",
            "stmt ORDER BY DESC",
            "stmt ORDER BY COLLATE BINARY",
            "stmt NULLS FIRST",
            "stmt NULLS LAST",
            "stmt LIMIT/OFFSET literal",
            "stmt LIMIT/OFFSET bind",
            "stmt OFFSET",
            "proj col",
            "proj colAs",
            "proj present",
            "proj named",
            "proj one",
            "proj count",
            "stmt guard",
            "stmt image",
            "stmt viewer",
            "stmt INSERT",
            "stmt INSERT OR IGNORE",
            "stmt INSERT ON CONFLICT",
            "stmt UPDATE",
            "stmt DELETE",
            "stmt runtime",
            "position guard",
            "position fused point check",
            "position standalone point check",
            "position image point check",
            "position filter slice",
            "position join slice",
            "position count slice",
            "position presence column",
            "position viewer read_ok",
            "position JavaScript decision site",
            "position atom",
            "position policy statement",
            "js true",
            "js false",
            "js ===",
            "js !==",
            "js includes",
            "js === true",
            "js === null",
            "js !== null",
            "js __viewer !== null",
            "js &&",
            "js ||",
            "js !",
            "GuardExpr.lit",
            "GuardExpr.bool",
            "GuardExpr.param",
            "GuardExpr.const",
            "GuardExpr.neg",
            "GuardExpr.not",
            "GuardExpr.and",
            "GuardExpr.or",
            "GuardExpr.cmp",
            "GuardExpr.cmp string",
            "Gate conditional",
            "Gate unconditional",
            "RouteGuard both gates",
        ] {
            required.push(s.to_string());
        }
        let mut listing = String::new();
        let mut missing = Vec::new();
        for r in &required {
            match out.get(r) {
                Some(ps) => listing.push_str(&format!("{r}: {}\n", ps.join(", "))),
                None => missing.push(r.clone()),
            }
        }
        eprint!("{listing}");
        assert!(
            missing.is_empty(),
            "forms no golden program uses: {missing:?}"
        );
    }
}
