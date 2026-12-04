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
    Alias, B, Entry, InsertMode, Label, Lim, PVal, Pred, Proj, Question, RuntimeStmt, Select, Stmt,
    Term, TxCmd, WherePart,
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

    fn pred(&mut self, p: &Pred) -> String {
        match p {
            Pred::Tt => ".tt".into(),
            Pred::Ff => ".ff".into(),
            Pred::Cmp(s, c, op, v) => {
                format!("(.cmp {s} {} {} {})", self.n(c), cmp_op(*op), self.pval(v))
            }
            Pred::InList(s, c, vs) => {
                let c = self.n(c);
                let vs: Vec<String> = vs.iter().map(|v| self.pval(v)).collect();
                format!("(.inList {s} {c} {})", list(vs))
            }
            Pred::IsNull(s, c, neg) => format!("(.isNull {s} {} {})", self.n(c), boolean(*neg)),
            Pred::And(a, b) => format!("(.and {} {})", self.pred(a), self.pred(b)),
            Pred::Or(a, b) => format!("(.or {} {})", self.pred(a), self.pred(b)),
            Pred::InSelect(s, c, q) => format!("(.inSelect {s} {} {})", self.n(c), self.select(q)),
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
                WherePart::Pred(p) => format!(".pred {}", self.pred(p)),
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
            "{{\n      projs := {}\n      source := {source}\n      joins := {}\n      subj := {}\n      locals := {}\n      wheres := {}\n      order := {}\n      limit := {}\n      offset := {}\n      wire := {} }}",
            list(projs),
            list(joins),
            s.subj,
            nums(&s.locals),
            list(wheres),
            list(order),
            self.lim(&s.limit),
            self.lim(&s.offset),
            nums(&s.wire)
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
                Ty::Entity(_) | Ty::Scope(_) => {
                    let table = match pty {
                        Ty::Entity(e) => TableRef::Entity(*e),
                        Ty::Scope(s) => TableRef::Scope(*s),
                        _ => unreachable!(),
                    };
                    let tname = self.n(&sql_table_name(tir.table_name(table)));
                    let a = match &arg.value.kind {
                        ast::ExprKind::Var(v) => match cx.env.get(v)? {
                            Vb::Row(r, _) => format!("(.row {r})"),
                            Vb::Viewer => return None,
                        },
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
        for (target, _) in tir.policies.iter() {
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

fn right_and(mut xs: Vec<String>) -> String {
    match xs.len() {
        0 => ".tt".into(),
        1 => xs.pop().unwrap(),
        _ => {
            let first = xs.remove(0);
            format!("(.and {first} {})", right_and(xs))
        }
    }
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

    fn pred(&mut self, p: &Pred, tables: &[String]) {
        match p {
            Pred::Tt | Pred::Ff => {}
            Pred::Cmp(s, c, ..) | Pred::InList(s, c, _) | Pred::IsNull(s, c, _) => {
                if let Some(t) = tables.get(*s) {
                    self.cols.insert((t.clone(), c.clone()));
                }
            }
            Pred::InSelect(s, c, q) => {
                if let Some(t) = tables.get(*s) {
                    self.cols.insert((t.clone(), c.clone()));
                }
                self.select_plain(q);
            }
            Pred::And(a, b) | Pred::Or(a, b) => {
                self.pred(a, tables);
                self.pred(b, tables);
            }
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
            if let WherePart::Pred(p) = w {
                self.pred(p, &tables);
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
                    if let WherePart::Policy(b, _) = w {
                        policy(self, s.subj, b);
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
    let schema = p.schema();
    let rules = p.rules();
    let mut defs = Vec::new();
    let mut max_text = 0;
    for (i, e) in entries.iter().enumerate() {
        let stmt = p.stmt(&e.stmt);
        let text = e.stmt.sql();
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
    let decisions: Vec<String> = server
        .decisions
        .iter()
        .map(|d| {
            let l = p.label(&d.label);
            let t = p.b(&d.term);
            format!("⟨{l}, {t}, {}, {}⟩", bytes(&d.img), bytes(&d.text))
        })
        .collect();
    let mut routes = Vec::new();
    for r in &rir.routes {
        let stmts = route_statements(server, &r.path);
        let (cols, tables) = route_reveals(tir, &entries, &stmts);
        let cols: Vec<String> = cols
            .iter()
            .map(|(t, c)| {
                let t = p.n(t);
                format!("({t}, {})", p.n(c))
            })
            .collect();
        let tables: Vec<String> = tables.iter().map(|t| p.n(t)).collect();
        let ids: Vec<String> = stmts.iter().map(|i| i.to_string()).collect();
        routes.push(format!(
            "⟨{}, {}, ⟨{}, {}⟩⟩",
            bytes(&r.path),
            list(ids),
            list(cols),
            list(tables)
        ));
    }
    let row_by_row: Vec<String> = rbr.questions.iter().map(|q| p.question(q)).collect();

    let mut out = String::new();
    out.push_str(&format!(
        "-- noon {} certificate for {base}\n-- schema_version {}, statements {}, stmt_table_sha256 {}\nimport Noon\nopen Noon\n\n",
        env!("CARGO_PKG_VERSION"),
        rir.schema_version,
        server.stmts.len(),
        stmt_table_sha256(&server.stmts)
    ));
    let depth = 4096usize.max((max_text * 4).div_ceil(1024) * 1024);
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
    out.push_str(&format!("def ddl : Bytes := {}\n\n", bytes(&rir.ddl)));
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
