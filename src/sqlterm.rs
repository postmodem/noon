//! Statement terms: the one structure every statement of the statement table
//! and every JavaScript policy decision is built from. A term prints as the
//! SQL (or JavaScript) text the bundle runs and as the Lean term of the
//! prelude's `Stmt`, `SqlB`, `SqlPredicate`, and decision types
//! (`proofs/Noon/Stmt.lean`, `proofs/Noon/Js.lean`); the printers here follow
//! `Stmt.into`, `Stmt.binds`, and `SqlB.jsInto` of the prelude case for case.

use crate::policy_sql::{self, CmpOp, Lit, RowRef, SqlB};
use crate::tir::Ty;

/// A scalar of a policy boolean.
#[derive(Clone, Debug, PartialEq)]
pub enum Term {
    /// A column of the subject row.
    Subj(String),
    /// A column of the row of the `k`-th enclosing `EXISTS`, outermost first.
    Loc(usize, String),
    Viewer,
    ViewerCol(String, Ty),
    Lit(Lit),
    Const(usize, Ty),
}

/// A SQL boolean of a policy position.
#[derive(Clone, Debug, PartialEq)]
pub enum B {
    Tt,
    Ff,
    Cmp(Term, CmpOp, Term),
    InList(Term, Vec<Term>),
    Truthy(Term),
    IsNull(Term, bool),
    Exist(String, Box<B>),
    ViewerPresent,
    And(Box<B>, Box<B>),
    Or(Box<B>, Box<B>),
    Not(Box<B>),
}

/// A table alias.
#[derive(Clone, Debug, PartialEq)]
pub enum Alias {
    T,
    U,
    P(usize),
    /// The row of a relational `EXISTS`: `e1`, `e2`, … in text order.
    E(usize),
    Tag(String),
    Comp(String),
}

/// A statement parameter or an inline literal.
#[derive(Clone, Debug, PartialEq)]
pub enum PVal {
    Bind(usize),
    Lit(Lit),
}

/// A relational filter over the sources of a `SELECT`.
#[derive(Clone, Debug, PartialEq)]
pub enum Predicate {
    Tt,
    Ff,
    Cmp(usize, String, CmpOp, PVal),
    InList(usize, String, Vec<PVal>),
    IsNull(usize, String, bool),
    And(Box<Predicate>, Box<Predicate>),
    Or(Box<Predicate>, Box<Predicate>),
    /// `col IN (SELECT …)`: the rows of a cascade below a deleted row.
    InSelect(usize, String, Box<Select>),
    /// A column of one source compared with a column of another.
    CmpCol(usize, String, CmpOp, usize, String),
    /// `[NOT ]EXISTS (SELECT 1 FROM tbl AS eN WHERE p [AND pol] LIMIT 1)`:
    /// `p` reads the outer sources and then the row `eN`; `pol` is a policy
    /// boolean about `eN` with its label. `true` is `NOT EXISTS`.
    Exists(String, Box<Predicate>, B, Label, bool),
}

#[derive(Clone, Debug, PartialEq)]
pub struct Source {
    pub tbl: String,
    pub alias: Option<Alias>,
}

/// `[LEFT ]JOIN tbl AS alias ON alias.col = <source on_src>.on_col`.
#[derive(Clone, Debug, PartialEq)]
pub struct Join {
    pub left: bool,
    pub tbl: String,
    pub alias: Alias,
    pub col: String,
    pub on_src: usize,
    pub on_col: String,
}

/// A policy question: the SQL name of the policy target, the action, and
/// whether only the target's own rules are asked.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct Question {
    pub table: String,
    pub action: crate::ast::PolicyAction,
    pub own: bool,
}

/// What one policy boolean of a statement answers.
#[derive(Clone, Debug, PartialEq)]
pub enum Label {
    Question(Question),
    /// The question asked of the row whose id is column `.1` of the
    /// subject (`id` in an image statement, `_scope` in a fetch).
    ById(Question, String),
    Atom(Question, usize),
    Join,
    Plain,
}

/// The join label of a join slice.
#[derive(Clone, Debug, PartialEq)]
pub struct JoinLabel {
    pub q: Question,
    pub index: String,
    pub viewer_col: String,
}

#[derive(Clone, Debug, PartialEq)]
pub enum Proj {
    Col(usize, String),
    ColAs(usize, String, String),
    Present(usize, String, usize, B, String, Label),
    Named(B, String, Label),
    One(Option<String>),
    Count(String),
}

#[derive(Clone, Debug, PartialEq)]
pub enum WherePart {
    Predicate(Predicate),
    Policy(B, Label),
}

#[derive(Clone, Debug, PartialEq)]
pub struct OrderKey {
    pub src: usize,
    pub col: String,
    pub collate: bool,
    pub desc: bool,
    pub nulls: Option<bool>,
}

#[derive(Clone, Debug, PartialEq)]
pub enum Lim {
    /// A literal; `-1` is no limit (`LIMIT -1 OFFSET ?`).
    Lit(i64),
    Bind(usize),
}

#[derive(Clone, Debug, PartialEq)]
pub struct Select {
    pub projs: Vec<Proj>,
    pub source: Option<Source>,
    pub joins: Vec<Join>,
    pub subj: usize,
    pub locals: Vec<usize>,
    pub wheres: Vec<WherePart>,
    pub order: Vec<OrderKey>,
    pub limit: Option<Lim>,
    pub offset: Option<Lim>,
    pub wire: Vec<usize>,
    /// `SELECT DISTINCT`: one row per distinct projected tuple.
    pub distinct: bool,
}

#[derive(Clone, Debug, PartialEq)]
pub enum TxCmd {
    BeginImmediate,
    BeginDeferred,
    Commit,
    Rollback,
    Savepoint(String),
    Release(String),
    RollbackTo(String),
}

#[derive(Clone, Debug, PartialEq)]
pub enum InsertMode {
    Plain,
    OrIgnore,
    Upsert(String, Vec<String>),
}

/// The viewer statement.
#[derive(Clone, Debug, PartialEq)]
pub struct ViewerStmt {
    pub user: String,
    pub cols: Vec<String>,
    pub extra: Vec<(B, String, Label)>,
    pub wire: Vec<usize>,
}

/// The fixed statements of the runtime over its own tables.
#[derive(Clone, Copy, Debug, PartialEq)]
pub enum RuntimeStmt {
    SessionGet,
    SessionDelete,
    SessionInsert,
    SessionDeleteUser,
    SessionRenew,
    ClientGet,
    ClientUpsert,
    MetaProbe,
    MetaEnv,
}

#[derive(Clone, Debug, PartialEq)]
pub enum Stmt {
    Tx(TxCmd),
    Select(Select),
    Guard(String, String, B, String, Label),
    Image(String, Vec<(B, String, Label)>),
    Viewer(ViewerStmt),
    Insert(InsertMode, String, Vec<String>),
    Update(String, Vec<String>, String),
    Delete(String, String),
    Runtime(RuntimeStmt),
}

/// A policy question (or an atom of one) decided by a JavaScript expression
/// over a row image held in memory.
#[derive(Clone, Debug, PartialEq)]
pub struct Decision {
    pub label: Label,
    pub term: B,
    /// The JavaScript expression naming the image.
    pub img: String,
    /// The expression's text.
    pub text: String,
}

/// A statement of the statement table with what the certificate says about
/// it beyond its term.
#[derive(Clone, Debug, PartialEq)]
pub struct Entry {
    pub stmt: Stmt,
    pub join: Option<JoinLabel>,
    /// The row-by-row questions the statement is run to decide.
    pub policy_of: Vec<Question>,
}

impl Entry {
    pub fn new(stmt: Stmt) -> Entry {
        Entry {
            stmt,
            join: None,
            policy_of: Vec::new(),
        }
    }
}

/// What one `?` of a statement is bound to.
#[derive(Clone, Debug, PartialEq)]
pub enum Bind {
    ViewerId,
    ViewerCol(String, Ty),
    Const(usize, Ty),
    /// A column of the row image.
    Img(String),
    /// Statement parameter `i`.
    Param(usize),
}

impl Bind {
    /// The policy bind this is, for the server's bind printer; `None` for a
    /// statement parameter.
    pub fn policy_bind(&self, img_ty: &dyn Fn(&str) -> Ty) -> Option<policy_sql::Bind> {
        Some(match self {
            Bind::ViewerId => policy_sql::Bind::ViewerId,
            Bind::ViewerCol(c, t) => policy_sql::Bind::ViewerCol(c.clone(), t.clone()),
            Bind::Const(i, t) => policy_sql::Bind::Const(*i, t.clone()),
            Bind::Img(c) => policy_sql::Bind::Img(c.clone(), img_ty(c)),
            Bind::Param(_) => return None,
        })
    }
}

// ---------------------------------------------------------------------------
// From the policy translation.

impl B {
    pub fn and(a: B, b: B) -> B {
        B::And(Box::new(a), Box::new(b))
    }

    pub fn or(a: B, b: B) -> B {
        B::Or(Box::new(a), Box::new(b))
    }

    /// A policy boolean of the translation as a term: n-ary `AND`/`OR`
    /// right-nested, `EXISTS` conditions as one conjunction, and local rows
    /// by the depth of the `EXISTS` that binds them. `outer` lists the local
    /// rows bound outside the boolean (the policy table of a join slice).
    pub fn of(b: &SqlB, outer: &[u32]) -> B {
        let mut stack = outer.to_vec();
        Self::of_in(b, &mut stack)
    }

    fn of_in(b: &SqlB, stack: &mut Vec<u32>) -> B {
        match b {
            SqlB::True => B::Tt,
            SqlB::False => B::Ff,
            SqlB::Cmp(a, op, c) => B::Cmp(term(a, stack), *op, term(c, stack)),
            SqlB::In(a, xs) => {
                B::InList(term(a, stack), xs.iter().map(|x| term(x, stack)).collect())
            }
            SqlB::Truthy(a) => B::Truthy(term(a, stack)),
            SqlB::IsNull(a, neg) => B::IsNull(term(a, stack), *neg),
            SqlB::Exists {
                table,
                local,
                conds,
            } => {
                stack.push(*local);
                let parts: Vec<B> = conds.iter().map(|c| Self::of_in(c, stack)).collect();
                stack.pop();
                B::Exist(sql_name(table), Box::new(and_list(parts)))
            }
            SqlB::ViewerPresent => B::ViewerPresent,
            SqlB::And(xs) => and_list(xs.iter().map(|x| Self::of_in(x, stack)).collect()),
            SqlB::Or(xs) => or_list(xs.iter().map(|x| Self::of_in(x, stack)).collect()),
            SqlB::Not(x) => B::Not(Box::new(Self::of_in(x, stack))),
            SqlB::Residual(_) => unreachable!("a residual has no term"),
        }
    }

    /// The number of `EXISTS` in the boolean.
    pub fn exists_count(&self) -> usize {
        match self {
            B::Exist(_, c) => 1 + c.exists_count(),
            B::And(a, b) | B::Or(a, b) => a.exists_count() + b.exists_count(),
            B::Not(a) => a.exists_count(),
            _ => 0,
        }
    }
}

fn sql_name(t: &str) -> String {
    t.to_string()
}

fn term(t: &policy_sql::Term, stack: &[u32]) -> Term {
    match t {
        policy_sql::Term::Col(RowRef::Subject, c) => Term::Subj(c.clone()),
        policy_sql::Term::Col(RowRef::Local(l), c) => {
            let k = stack
                .iter()
                .rposition(|x| x == l)
                .expect("a local row is bound by an enclosing EXISTS");
            Term::Loc(k, c.clone())
        }
        policy_sql::Term::ViewerId => Term::Viewer,
        policy_sql::Term::ViewerCol(c, t) => Term::ViewerCol(c.clone(), t.clone()),
        policy_sql::Term::Lit(l) => Term::Lit(l.clone()),
        policy_sql::Term::Const(i, t) => Term::Const(*i, t.clone()),
    }
}

/// `a AND b AND …` right-nested; `TRUE` for none.
pub fn and_list(xs: Vec<B>) -> B {
    xs.into_iter()
        .rev()
        .reduce(|acc, x| B::and(x, acc))
        .unwrap_or(B::Tt)
}

/// `a OR b OR …` right-nested; `FALSE` for none.
pub fn or_list(xs: Vec<B>) -> B {
    xs.into_iter()
        .rev()
        .reduce(|acc, x| B::or(x, acc))
        .unwrap_or(B::Ff)
}

/// `a AND b AND …` of relational filters, right-nested; `1 = 1` for none.
pub fn predicate_and(xs: Vec<Predicate>) -> Predicate {
    xs.into_iter()
        .rev()
        .reduce(|acc, x| Predicate::And(Box::new(x), Box::new(acc)))
        .unwrap_or(Predicate::Tt)
}

/// `a OR b OR …` of relational filters, right-nested; `0 = 1` for none.
pub fn predicate_or(xs: Vec<Predicate>) -> Predicate {
    xs.into_iter()
        .rev()
        .reduce(|acc, x| Predicate::Or(Box::new(x), Box::new(acc)))
        .unwrap_or(Predicate::Ff)
}

// ---------------------------------------------------------------------------
// Printing SQL (`Stmt.into`).

fn cmp_sql(op: CmpOp) -> &'static str {
    match op {
        CmpOp::Eq => " = ",
        CmpOp::Ne => " != ",
        CmpOp::Is => " IS ",
        CmpOp::IsNot => " IS NOT ",
        CmpOp::Lt => " < ",
        CmpOp::Le => " <= ",
        CmpOp::Gt => " > ",
        CmpOp::Ge => " >= ",
    }
}

impl Alias {
    fn sql(&self) -> String {
        match self {
            Alias::T => "t".into(),
            Alias::U => "u".into(),
            Alias::P(n) => format!("p{n}"),
            Alias::E(n) => format!("e{n}"),
            Alias::Tag(t) => format!("tag_{t}"),
            Alias::Comp(t) => format!("comp_{t}"),
        }
    }
}

/// Double-quotes a SQLite identifier, doubling any embedded `"`.
pub fn q_ident(name: &str) -> String {
    format!("\"{}\"", name.replace('"', "\"\""))
}

fn lit_sql(x: &Lit) -> String {
    match x {
        Lit::Str(s) => format!("'{}'", s.replace('\'', "''")),
        Lit::Int(n) => n.to_string(),
        Lit::Bool(b) => if *b { "1" } else { "0" }.into(),
    }
}

/// How a policy boolean is printed in its statement (`RCtx`).
#[derive(Clone)]
struct RCtx {
    subj: Option<Alias>,
    viewer: Option<Alias>,
    viewer_id: String,
    locals: Vec<Alias>,
}

fn paren(p: bool, s: String) -> String {
    if p { format!("({s})") } else { s }
}

impl Term {
    fn sql(&self, cx: &RCtx) -> String {
        match self {
            Term::Subj(c) => match &cx.subj {
                Some(a) => format!("{}.{}", a.sql(), q_ident(c)),
                None => "?".into(),
            },
            Term::Loc(k, c) => match cx.locals.get(*k) {
                Some(a) => format!("{}.{}", a.sql(), q_ident(c)),
                None => "?".into(),
            },
            Term::Viewer => match &cx.viewer {
                Some(a) => format!("{}.{}", a.sql(), q_ident(&cx.viewer_id)),
                None => "?".into(),
            },
            Term::ViewerCol(c, _) => match &cx.viewer {
                Some(a) => format!("{}.{}", a.sql(), q_ident(c)),
                None => "?".into(),
            },
            Term::Lit(x) => lit_sql(x),
            Term::Const(..) => "?".into(),
        }
    }
}

impl B {
    fn sql(&self, cx: &RCtx, prec: u8, next: usize) -> String {
        match self {
            B::Tt => "1".into(),
            B::Ff => "0".into(),
            B::Cmp(a, op, b) => paren(
                prec >= 2,
                format!("{}{}{}", a.sql(cx), cmp_sql(*op), b.sql(cx)),
            ),
            B::InList(a, xs) => {
                let xs: Vec<String> = xs.iter().map(|x| x.sql(cx)).collect();
                paren(prec >= 2, format!("{} IN ({})", a.sql(cx), xs.join(", ")))
            }
            B::Truthy(a) => paren(prec >= 2, format!("{} = 1", a.sql(cx))),
            B::IsNull(a, neg) => paren(
                prec >= 2,
                format!(
                    "{}{}",
                    a.sql(cx),
                    if *neg { " IS NOT NULL" } else { " IS NULL" }
                ),
            ),
            B::Exist(t, c) => {
                let a = Alias::P(next);
                let mut s = format!("EXISTS (SELECT 1 FROM {} AS {}", q_ident(t), a.sql());
                if **c != B::Tt {
                    let mut inner = cx.clone();
                    inner.locals.push(a);
                    s.push_str(" WHERE ");
                    s.push_str(&c.sql(&inner, 1, next + 1));
                }
                s.push_str(" LIMIT 1)");
                s
            }
            B::ViewerPresent => match &cx.viewer {
                Some(_) => "1".into(),
                None => paren(prec >= 2, "? IS NOT NULL".into()),
            },
            B::And(a, b) => paren(
                prec >= 2,
                format!(
                    "{} AND {}",
                    a.sql(cx, 1, next),
                    b.sql(cx, 1, next + a.exists_count())
                ),
            ),
            B::Or(a, b) => paren(
                prec >= 1,
                format!(
                    "{} OR {}",
                    a.sql(cx, 0, next),
                    b.sql(cx, 0, next + a.exists_count())
                ),
            ),
            B::Not(a) => format!("NOT {}", a.sql(cx, 2, next)),
        }
    }

    /// The boolean as a result column (`SqlB.columnInto`).
    fn column(&self, cx: &RCtx, next: usize) -> String {
        match self {
            B::Tt | B::Ff | B::Exist(..) => self.sql(cx, 0, next),
            b => format!("({})", b.sql(cx, 0, next)),
        }
    }
}

impl PVal {
    fn sql(&self) -> String {
        match self {
            PVal::Bind(_) => "?".into(),
            PVal::Lit(x) => lit_sql(x),
        }
    }
}

fn ref_sql(aliases: &[Option<Alias>], src: usize, c: &str) -> String {
    let col = if c == "*" {
        "*".to_string()
    } else {
        q_ident(c)
    };
    match aliases.get(src).cloned().flatten() {
        Some(a) => format!("{}.{col}", a.sql()),
        None => col,
    }
}

impl Predicate {
    /// The filter as SQL. `next_e` numbers the next relational `EXISTS`
    /// alias and `next_p` the next policy `EXISTS` alias, both in text order.
    fn sql(
        &self,
        aliases: &[Option<Alias>],
        in_or: bool,
        next_e: &mut usize,
        next_p: &mut usize,
    ) -> String {
        match self {
            Predicate::Tt => "1 = 1".into(),
            Predicate::Ff => "0 = 1".into(),
            Predicate::Cmp(src, c, op, v) => {
                format!("{}{}{}", ref_sql(aliases, *src, c), cmp_sql(*op), v.sql())
            }
            Predicate::InList(src, c, vs) => {
                if vs.is_empty() {
                    "0 = 1".into()
                } else {
                    let vs: Vec<String> = vs.iter().map(PVal::sql).collect();
                    format!("{} IN ({})", ref_sql(aliases, *src, c), vs.join(", "))
                }
            }
            Predicate::IsNull(src, c, neg) => format!(
                "{}{}",
                ref_sql(aliases, *src, c),
                if *neg { " IS NOT NULL" } else { " IS NULL" }
            ),
            Predicate::And(a, b) => {
                let a = a.sql(aliases, false, next_e, next_p);
                let b = b.sql(aliases, false, next_e, next_p);
                format!("{a} AND {b}")
            }
            Predicate::InSelect(src, c, s) => {
                format!("{} IN ({})", ref_sql(aliases, *src, c), s.sql())
            }
            Predicate::Or(a, b) => {
                let a = a.sql(aliases, true, next_e, next_p);
                let b = b.sql(aliases, true, next_e, next_p);
                paren(!in_or, format!("{a} OR {b}"))
            }
            Predicate::CmpCol(s1, c1, op, s2, c2) => format!(
                "{}{}{}",
                ref_sql(aliases, *s1, c1),
                cmp_sql(*op),
                ref_sql(aliases, *s2, c2)
            ),
            Predicate::Exists(tbl, p, pol, _, neg) => {
                let e = *next_e;
                *next_e += 1;
                let mut inner = aliases.to_vec();
                inner.push(Some(Alias::E(e)));
                let mut s = format!(
                    "{}EXISTS (SELECT 1 FROM {} AS e{e} WHERE {}",
                    if *neg { "NOT " } else { "" },
                    q_ident(tbl),
                    p.sql(&inner, false, next_e, next_p)
                );
                if *pol != B::Tt {
                    let cx = RCtx {
                        subj: Some(Alias::E(e)),
                        viewer: None,
                        viewer_id: String::new(),
                        locals: Vec::new(),
                    };
                    s.push_str(" AND ");
                    s.push_str(&pol.sql(&cx, 1, *next_p));
                    *next_p += pol.exists_count();
                }
                s.push_str(" LIMIT 1)");
                s
            }
        }
    }

    /// The number of relational `EXISTS` in the filter: the aliases `e1`,
    /// `e2`, … it uses.
    pub fn e_count(&self) -> usize {
        match self {
            Predicate::Exists(_, p, ..) => 1 + p.e_count(),
            Predicate::And(a, b) | Predicate::Or(a, b) => a.e_count() + b.e_count(),
            _ => 0,
        }
    }

    /// The number of policy `EXISTS` in the policy booleans of the filter's
    /// relational `EXISTS`: the aliases `p1`, `p2`, … they use.
    pub fn exists_count(&self) -> usize {
        match self {
            Predicate::Exists(_, p, pol, ..) => p.exists_count() + pol.exists_count(),
            Predicate::And(a, b) | Predicate::Or(a, b) => a.exists_count() + b.exists_count(),
            _ => 0,
        }
    }

    /// The labels of the policy booleans of the filter's relational
    /// `EXISTS`, in text order.
    fn labels<'a>(&'a self, out: &mut Vec<&'a Label>) {
        match self {
            Predicate::Exists(_, p, _, l, _) => {
                p.labels(out);
                out.push(l);
            }
            Predicate::And(a, b) | Predicate::Or(a, b) => {
                a.labels(out);
                b.labels(out);
            }
            _ => {}
        }
    }
}

impl Select {
    pub fn aliases(&self) -> Vec<Option<Alias>> {
        let mut out: Vec<Option<Alias>> = match &self.source {
            Some(s) => vec![s.alias.clone()],
            None => Vec::new(),
        };
        out.extend(self.joins.iter().map(|j| Some(j.alias.clone())));
        out
    }

    fn rctx(&self, subj: usize) -> RCtx {
        let aliases = self.aliases();
        RCtx {
            subj: aliases.get(subj).cloned().flatten(),
            viewer: None,
            viewer_id: String::new(),
            locals: self
                .locals
                .iter()
                .filter_map(|k| aliases.get(*k).cloned().flatten())
                .collect(),
        }
    }

    fn sql(&self) -> String {
        let aliases = self.aliases();
        let first = aliases
            .iter()
            .filter_map(|a| match a {
                Some(Alias::P(n)) => Some(n + 1),
                _ => None,
            })
            .fold(1, usize::max);
        let mut next = first;
        let mut projs = Vec::new();
        for p in &self.projs {
            projs.push(self.proj_sql(p, &aliases, next));
            next += p.exists_count();
        }
        let mut s = format!(
            "SELECT {}{}",
            if self.distinct { "DISTINCT " } else { "" },
            projs.join(", ")
        );
        if let Some(src) = &self.source {
            s.push_str(&format!(" FROM {}", q_ident(&src.tbl)));
            if let Some(a) = &src.alias {
                s.push_str(&format!(" AS {}", a.sql()));
            }
            for j in &self.joins {
                s.push_str(&format!(
                    "{}{} AS {} ON {}.{} = {}",
                    if j.left { " LEFT JOIN " } else { " JOIN " },
                    q_ident(&j.tbl),
                    j.alias.sql(),
                    j.alias.sql(),
                    q_ident(&j.col),
                    ref_sql(&aliases, j.on_src, &j.on_col)
                ));
            }
        }
        if !self.wheres.is_empty() {
            let mut parts = Vec::new();
            let mut next_e = 1;
            for w in &self.wheres {
                match w {
                    WherePart::Predicate(p) => {
                        let (e0, p0) = (next_e, next);
                        parts.push(p.sql(&aliases, false, &mut next_e, &mut next));
                        // The counts the prelude threads (`SqlPredicate.eCount`,
                        // `SqlPredicate.existsCount`) are the aliases printed.
                        debug_assert_eq!(next_e - e0, p.e_count());
                        debug_assert_eq!(next - p0, p.exists_count());
                    }
                    WherePart::Policy(b, _) => {
                        parts.push(b.sql(&self.rctx(self.subj), 1, next));
                        next += b.exists_count();
                    }
                }
            }
            s.push_str(&format!(" WHERE {}", parts.join(" AND ")));
        }
        if !self.order.is_empty() {
            let keys: Vec<String> = self
                .order
                .iter()
                .map(|k| {
                    format!(
                        "{}{}{}{}",
                        ref_sql(&aliases, k.src, &k.col),
                        if k.collate { " COLLATE BINARY" } else { "" },
                        if k.desc { " DESC" } else { " ASC" },
                        match k.nulls {
                            None => "",
                            Some(true) => " NULLS FIRST",
                            Some(false) => " NULLS LAST",
                        }
                    )
                })
                .collect();
            s.push_str(&format!(" ORDER BY {}", keys.join(", ")));
        }
        if let Some(l) = &self.limit {
            s.push_str(&format!(" LIMIT {}", l.sql()));
        }
        if let Some(o) = &self.offset {
            s.push_str(&format!(" OFFSET {}", o.sql()));
        }
        s
    }

    fn proj_sql(&self, p: &Proj, aliases: &[Option<Alias>], next: usize) -> String {
        match p {
            Proj::Col(src, c) => ref_sql(aliases, *src, c),
            Proj::ColAs(src, c, name) => format!("{} AS {name}", ref_sql(aliases, *src, c)),
            Proj::Present(src, c, subj, b, name, _) => {
                if *b == B::Tt {
                    format!("({} IS NOT NULL) AS {name}", ref_sql(aliases, *src, c))
                } else {
                    format!(
                        "({} IS NOT NULL AND {}) AS {name}",
                        ref_sql(aliases, *src, c),
                        b.sql(&self.rctx(*subj), 1, next)
                    )
                }
            }
            Proj::Named(b, name, _) => {
                format!("{} AS {name}", b.column(&self.rctx(self.subj), next))
            }
            Proj::One(None) => "1".into(),
            Proj::One(Some(name)) => format!("1 AS {name}"),
            Proj::Count(name) => format!("COUNT(*) AS {name}"),
        }
    }
}

impl Proj {
    fn exists_count(&self) -> usize {
        match self {
            Proj::Present(_, _, _, b, _, _) | Proj::Named(b, _, _) => b.exists_count(),
            _ => 0,
        }
    }
}

impl Lim {
    fn sql(&self) -> String {
        match self {
            Lim::Lit(n) => n.to_string(),
            Lim::Bind(_) => "?".into(),
        }
    }
}

fn named_sql(cx: &RCtx, cols: &[(B, String, Label)], mut next: usize) -> String {
    let mut parts = Vec::new();
    for (b, name, _) in cols {
        parts.push(format!("{} AS {name}", b.column(cx, next)));
        next += b.exists_count();
    }
    parts.join(", ")
}

impl RuntimeStmt {
    pub fn text(self) -> &'static str {
        match self {
            RuntimeStmt::SessionGet => {
                "SELECT token_hash, created_at, expires_at FROM noon_sessions WHERE token_hash = ?"
            }
            RuntimeStmt::SessionDelete => "DELETE FROM noon_sessions WHERE token_hash = ?",
            RuntimeStmt::SessionInsert => {
                "INSERT INTO noon_sessions(token_hash, user_id, created_at, expires_at) VALUES (?, ?, ?, ?)"
            }
            RuntimeStmt::SessionDeleteUser => "DELETE FROM noon_sessions WHERE user_id = ?",
            RuntimeStmt::SessionRenew => {
                "UPDATE noon_sessions SET expires_at = ? WHERE token_hash = ?"
            }
            RuntimeStmt::ClientGet => {
                "SELECT last_mutation_id, last_response_json FROM noon_clients WHERE client_id = ?"
            }
            RuntimeStmt::ClientUpsert => {
                "INSERT INTO noon_clients(client_id, last_mutation_id, last_response_json) VALUES (?, ?, ?) ON CONFLICT(client_id) DO UPDATE SET last_mutation_id = excluded.last_mutation_id, last_response_json = excluded.last_response_json"
            }
            RuntimeStmt::MetaProbe => {
                "SELECT 1 AS ok FROM sqlite_schema WHERE type = 'table' AND name = 'noon_meta'"
            }
            RuntimeStmt::MetaEnv => "SELECT value FROM noon_meta WHERE key = 'env'",
        }
    }
}

impl Stmt {
    /// The statement's SQL text.
    pub fn sql(&self) -> String {
        match self {
            Stmt::Tx(c) => match c {
                TxCmd::BeginImmediate => "BEGIN IMMEDIATE".into(),
                TxCmd::BeginDeferred => "BEGIN DEFERRED".into(),
                TxCmd::Commit => "COMMIT".into(),
                TxCmd::Rollback => "ROLLBACK".into(),
                TxCmd::Savepoint(n) => format!("SAVEPOINT {n}"),
                TxCmd::Release(n) => format!("RELEASE {n}"),
                TxCmd::RollbackTo(n) => format!("ROLLBACK TO {n}"),
            },
            Stmt::Select(s) => s.sql(),
            Stmt::Guard(tbl, key, b, name, _) => {
                let cx = RCtx {
                    subj: Some(Alias::T),
                    viewer: None,
                    viewer_id: String::new(),
                    locals: Vec::new(),
                };
                if *b == B::Tt {
                    format!(
                        "SELECT EXISTS (SELECT 1 FROM {} AS t WHERE t.{} = ?) AS {name}",
                        q_ident(tbl),
                        q_ident(key)
                    )
                } else {
                    format!(
                        "SELECT EXISTS (SELECT 1 FROM {} AS t WHERE t.{} = ? AND {}) AS {name}",
                        q_ident(tbl),
                        q_ident(key),
                        b.sql(&cx, 1, 1)
                    )
                }
            }
            Stmt::Image(_, cols) => {
                let cx = RCtx {
                    subj: None,
                    viewer: None,
                    viewer_id: String::new(),
                    locals: Vec::new(),
                };
                format!("SELECT {}", named_sql(&cx, cols, 1))
            }
            Stmt::Viewer(v) => {
                let cx = RCtx {
                    subj: Some(Alias::U),
                    viewer: Some(Alias::U),
                    viewer_id: "id".into(),
                    locals: Vec::new(),
                };
                let cols: Vec<String> =
                    v.cols.iter().map(|c| format!("u.{}", q_ident(c))).collect();
                let extra = if v.extra.is_empty() {
                    String::new()
                } else {
                    format!(", {}", named_sql(&cx, &v.extra, 1))
                };
                format!(
                    "SELECT {}, s.created_at, s.expires_at{extra} FROM noon_sessions AS s JOIN {} AS u ON u.\"id\" = s.user_id WHERE s.token_hash = ?",
                    cols.join(", "),
                    q_ident(&v.user)
                )
            }
            Stmt::Insert(mode, tbl, cols) => {
                let head = match mode {
                    InsertMode::OrIgnore => "INSERT OR IGNORE INTO ",
                    _ => "INSERT INTO ",
                };
                let marks = vec!["?"; cols.len()].join(", ");
                let qcols: Vec<String> = cols.iter().map(|c| q_ident(c)).collect();
                let mut s = format!(
                    "{head}{}({}) VALUES ({marks})",
                    q_ident(tbl),
                    qcols.join(", ")
                );
                if let InsertMode::Upsert(key, set) = mode {
                    let sets: Vec<String> = set
                        .iter()
                        .map(|c| {
                            let qc = q_ident(c);
                            format!("{qc} = excluded.{qc}")
                        })
                        .collect();
                    s.push_str(&format!(
                        " ON CONFLICT({}) DO UPDATE SET {}",
                        q_ident(key),
                        sets.join(", ")
                    ));
                }
                s
            }
            Stmt::Update(tbl, set, key) => {
                let sets: Vec<String> = set.iter().map(|c| format!("{} = ?", q_ident(c))).collect();
                format!(
                    "UPDATE {} SET {} WHERE {} = ?",
                    q_ident(tbl),
                    sets.join(", "),
                    q_ident(key)
                )
            }
            Stmt::Delete(tbl, key) => {
                format!("DELETE FROM {} WHERE {} = ?", q_ident(tbl), q_ident(key))
            }
            Stmt::Runtime(r) => r.text().into(),
        }
    }

    /// The binds of the statement in text order (`Stmt.binds`).
    pub fn binds(&self) -> Vec<Bind> {
        match self {
            Stmt::Tx(_) => Vec::new(),
            Stmt::Select(s) => {
                let mut out = Vec::new();
                for p in &s.projs {
                    if let Proj::Present(_, _, _, b, _, _) | Proj::Named(b, _, _) = p {
                        b.binds(false, true, &mut out);
                    }
                }
                for w in &s.wheres {
                    match w {
                        WherePart::Predicate(p) => p.binds(&mut out),
                        WherePart::Policy(b, _) => b.binds(false, true, &mut out),
                    }
                }
                for l in [&s.limit, &s.offset].into_iter().flatten() {
                    if let Lim::Bind(i) = l {
                        out.push(Bind::Param(*i));
                    }
                }
                out
            }
            Stmt::Guard(_, _, b, _, _) => {
                let mut out = vec![Bind::Param(0)];
                b.binds(false, true, &mut out);
                out
            }
            Stmt::Image(_, cols) => {
                let mut out = Vec::new();
                for (b, _, _) in cols {
                    b.binds(true, true, &mut out);
                }
                out
            }
            Stmt::Viewer(v) => {
                let mut out = Vec::new();
                for (b, _, _) in &v.extra {
                    b.binds(false, false, &mut out);
                }
                out.push(Bind::Param(0));
                out
            }
            Stmt::Insert(_, _, cols) => (0..cols.len()).map(Bind::Param).collect(),
            Stmt::Update(_, set, _) => (0..=set.len()).map(Bind::Param).collect(),
            Stmt::Delete(..) => vec![Bind::Param(0)],
            Stmt::Runtime(r) => {
                let n = match r {
                    RuntimeStmt::SessionGet
                    | RuntimeStmt::SessionDelete
                    | RuntimeStmt::SessionDeleteUser
                    | RuntimeStmt::ClientGet => 1,
                    RuntimeStmt::SessionRenew => 2,
                    RuntimeStmt::ClientUpsert => 3,
                    RuntimeStmt::SessionInsert => 4,
                    RuntimeStmt::MetaProbe | RuntimeStmt::MetaEnv => 0,
                };
                (0..n).map(Bind::Param).collect()
            }
        }
    }

    /// The labels of the statement's policy booleans in text order.
    pub fn labels(&self) -> Vec<&Label> {
        match self {
            Stmt::Select(s) => {
                let mut out = Vec::new();
                for p in &s.projs {
                    if let Proj::Present(_, _, _, _, _, l) | Proj::Named(_, _, l) = p {
                        out.push(l);
                    }
                }
                for w in &s.wheres {
                    match w {
                        WherePart::Policy(_, l) => out.push(l),
                        WherePart::Predicate(p) => p.labels(&mut out),
                    }
                }
                out
            }
            Stmt::Guard(_, _, _, _, l) => vec![l],
            Stmt::Image(_, cols) => cols.iter().map(|(_, _, l)| l).collect(),
            Stmt::Viewer(v) => v.extra.iter().map(|(_, _, l)| l).collect(),
            _ => Vec::new(),
        }
    }
}

impl Term {
    fn binds(&self, img: bool, viewer_bound: bool, out: &mut Vec<Bind>) {
        match self {
            Term::Subj(c) => {
                if img {
                    out.push(Bind::Img(c.clone()));
                }
            }
            Term::Loc(..) | Term::Lit(_) => {}
            Term::Viewer => {
                if viewer_bound {
                    out.push(Bind::ViewerId);
                }
            }
            Term::ViewerCol(c, t) => {
                if viewer_bound {
                    out.push(Bind::ViewerCol(c.clone(), t.clone()));
                }
            }
            Term::Const(i, t) => out.push(Bind::Const(*i, t.clone())),
        }
    }
}

impl B {
    fn binds(&self, img: bool, viewer_bound: bool, out: &mut Vec<Bind>) {
        match self {
            B::Tt | B::Ff => {}
            B::Cmp(a, _, b) => {
                a.binds(img, viewer_bound, out);
                b.binds(img, viewer_bound, out);
            }
            B::InList(a, xs) => {
                a.binds(img, viewer_bound, out);
                for x in xs {
                    x.binds(img, viewer_bound, out);
                }
            }
            B::Truthy(a) | B::IsNull(a, _) => a.binds(img, viewer_bound, out),
            B::Exist(_, c) => c.binds(img, viewer_bound, out),
            B::ViewerPresent => {
                if viewer_bound {
                    out.push(Bind::ViewerId);
                }
            }
            B::And(a, b) | B::Or(a, b) => {
                a.binds(img, viewer_bound, out);
                b.binds(img, viewer_bound, out);
            }
            B::Not(a) => a.binds(img, viewer_bound, out),
        }
    }
}

impl Predicate {
    fn binds(&self, out: &mut Vec<Bind>) {
        match self {
            Predicate::Tt | Predicate::Ff | Predicate::IsNull(..) | Predicate::CmpCol(..) => {}
            Predicate::InSelect(_, _, s) => out.extend(Stmt::Select((**s).clone()).binds()),
            Predicate::Exists(_, p, pol, _, _) => {
                p.binds(out);
                pol.binds(false, true, out);
            }
            Predicate::Cmp(_, _, _, v) => {
                if let PVal::Bind(i) = v {
                    out.push(Bind::Param(*i));
                }
            }
            Predicate::InList(_, _, vs) => {
                for v in vs {
                    if let PVal::Bind(i) = v {
                        out.push(Bind::Param(*i));
                    }
                }
            }
            Predicate::And(a, b) | Predicate::Or(a, b) => {
                a.binds(out);
                b.binds(out);
            }
        }
    }
}

// ---------------------------------------------------------------------------
// Printing JavaScript decisions (`SqlB.jsInto`, `renderJs`).

impl Term {
    fn js_form(&self) -> bool {
        !matches!(self, Term::Loc(..))
    }

    fn js(&self, img: &str, const_name: &dyn Fn(usize) -> String) -> String {
        match self {
            Term::Subj(c) => format!("{img}.{c}"),
            Term::Loc(..) => "null".into(),
            Term::Viewer => "(__viewer ? __viewer.id : null)".into(),
            Term::ViewerCol(c, _) => format!("(__viewer ? __viewer.user.{c} : null)"),
            Term::Lit(Lit::Str(s)) => crate::nir_interp::json_string(s),
            Term::Lit(Lit::Int(n)) => n.to_string(),
            Term::Lit(Lit::Bool(b)) => b.to_string(),
            Term::Const(i, _) => const_name(*i),
        }
    }
}

impl B {
    /// Whether the boolean has a JavaScript form: no `EXISTS`, no local row,
    /// and no ordered comparison.
    pub fn js_form(&self) -> bool {
        match self {
            B::Tt | B::Ff | B::ViewerPresent => true,
            B::Cmp(a, op, b) => {
                a.js_form()
                    && b.js_form()
                    && matches!(op, CmpOp::Eq | CmpOp::Ne | CmpOp::Is | CmpOp::IsNot)
            }
            B::InList(a, xs) => a.js_form() && xs.iter().all(Term::js_form),
            B::Truthy(a) | B::IsNull(a, _) => a.js_form(),
            B::Exist(..) => false,
            B::And(a, b) | B::Or(a, b) => a.js_form() && b.js_form(),
            B::Not(a) => a.js_form(),
        }
    }

    /// The JavaScript text of a decision over the image `img`, or `None`
    /// when the boolean has no JavaScript form.
    pub fn js(&self, img: &str, const_name: &dyn Fn(usize) -> String) -> Option<String> {
        self.js_form()
            .then(|| self.js_in(img, const_name, false, false))
    }

    fn js_in(&self, img: &str, cn: &dyn Fn(usize) -> String, in_and: bool, in_or: bool) -> String {
        match self {
            B::Tt => "true".into(),
            B::Ff => "false".into(),
            B::Cmp(a, op, b) => format!(
                "(idOf({}) {} idOf({}))",
                a.js(img, cn),
                match op {
                    CmpOp::Ne | CmpOp::IsNot => "!==",
                    _ => "===",
                },
                b.js(img, cn)
            ),
            B::InList(a, xs) => {
                let xs: Vec<String> = xs.iter().map(|x| x.js(img, cn)).collect();
                format!("[{}].includes({})", xs.join(", "), a.js(img, cn))
            }
            B::Truthy(a) => format!("({} === true)", a.js(img, cn)),
            B::IsNull(a, neg) => format!(
                "({}{})",
                a.js(img, cn),
                if *neg { " !== null" } else { " === null" }
            ),
            B::Exist(..) => "false".into(),
            B::ViewerPresent => "(__viewer !== null)".into(),
            B::And(a, b) => paren(
                !in_and,
                format!(
                    "{} && {}",
                    a.js_in(img, cn, true, false),
                    b.js_in(img, cn, true, false)
                ),
            ),
            B::Or(a, b) => paren(
                !in_or,
                format!(
                    "{} || {}",
                    a.js_in(img, cn, false, true),
                    b.js_in(img, cn, false, true)
                ),
            ),
            B::Not(a) => format!("!{}", a.js_in(img, cn, false, false)),
        }
    }
}

// ---------------------------------------------------------------------------
// Builders.

impl Select {
    /// `SELECT … FROM tbl AS alias` with nothing else.
    pub fn from(tbl: &str, alias: Option<Alias>) -> Select {
        Select {
            projs: Vec::new(),
            source: Some(Source {
                tbl: tbl.to_string(),
                alias,
            }),
            joins: Vec::new(),
            subj: 0,
            locals: Vec::new(),
            wheres: Vec::new(),
            order: Vec::new(),
            limit: None,
            offset: None,
            wire: Vec::new(),
            distinct: false,
        }
    }

    /// The columns `cols` of source `src`.
    pub fn cols(mut self, src: usize, cols: &[String]) -> Select {
        self.projs
            .extend(cols.iter().map(|c| Proj::Col(src, c.clone())));
        self
    }

    /// `WHERE <source src>.col = ?` (parameter `param`).
    pub fn where_eq(mut self, src: usize, col: &str, param: usize) -> Select {
        self.wheres.push(WherePart::Predicate(Predicate::Cmp(
            src,
            col.to_string(),
            CmpOp::Eq,
            PVal::Bind(param),
        )));
        self
    }

    pub fn stmt(self) -> Stmt {
        Stmt::Select(self)
    }
}

impl From<Stmt> for Entry {
    fn from(stmt: Stmt) -> Entry {
        Entry::new(stmt)
    }
}

impl Stmt {
    /// The term of a fixed statement the hand-written server code names by
    /// its text: a transaction command or a runtime statement.
    pub fn fixed(text: &str) -> Stmt {
        let tx = |c| Some(Stmt::Tx(c));
        let found = match text {
            "BEGIN IMMEDIATE" => tx(TxCmd::BeginImmediate),
            "BEGIN DEFERRED" => tx(TxCmd::BeginDeferred),
            "COMMIT" => tx(TxCmd::Commit),
            "ROLLBACK" => tx(TxCmd::Rollback),
            _ => {
                if let Some(n) = text.strip_prefix("SAVEPOINT ") {
                    tx(TxCmd::Savepoint(n.into()))
                } else if let Some(n) = text.strip_prefix("RELEASE ") {
                    tx(TxCmd::Release(n.into()))
                } else if let Some(n) = text.strip_prefix("ROLLBACK TO ") {
                    tx(TxCmd::RollbackTo(n.into()))
                } else {
                    [
                        RuntimeStmt::SessionGet,
                        RuntimeStmt::SessionDelete,
                        RuntimeStmt::SessionInsert,
                        RuntimeStmt::SessionDeleteUser,
                        RuntimeStmt::SessionRenew,
                        RuntimeStmt::ClientGet,
                        RuntimeStmt::ClientUpsert,
                        RuntimeStmt::MetaProbe,
                        RuntimeStmt::MetaEnv,
                    ]
                    .into_iter()
                    .find(|r| r.text() == text)
                    .map(Stmt::Runtime)
                }
            }
        };
        let stmt = found.unwrap_or_else(|| panic!("`{text}` is not a fixed statement"));
        debug_assert_eq!(stmt.sql(), text);
        stmt
    }
}

/// The sources a relational filter's term is built over: `base` is the
/// source of the query's row and `outer` the number of sources of the
/// `SELECT`, so the row of the `k`-th enclosing `EXISTS` is source
/// `outer + k - 1`. Tag and component filters name the source of their
/// join, `member_src(is_tag, idx)`.
pub struct PredicateSrcs<'a> {
    pub tir: &'a crate::tir::TirProgram,
    pub base: usize,
    pub outer: usize,
    pub member_src: &'a dyn Fn(bool, usize) -> usize,
}

impl PredicateSrcs<'_> {
    fn src(&self, s: usize) -> usize {
        if s == 0 {
            self.base
        } else {
            self.outer + s - 1
        }
    }
}

/// A relational filter of the compiler as a term. Each bound value is
/// appended to `vals` as the next statement parameter, counted by `next`.
pub fn predicate_term(
    p: &crate::sql_predicate::SqlPredicate,
    at: &PredicateSrcs,
    next: &mut usize,
    vals: &mut Vec<crate::sql_predicate::SqlVal>,
) -> Predicate {
    use crate::sql_predicate::{SqlCmpOp, SqlPredicate as P};
    fn bind(
        v: &crate::sql_predicate::SqlVal,
        next: &mut usize,
        vals: &mut Vec<crate::sql_predicate::SqlVal>,
    ) -> PVal {
        vals.push(v.clone());
        *next += 1;
        PVal::Bind(*next - 1)
    }
    let member_src = at.member_src;
    match p {
        P::True => Predicate::Tt,
        P::False => Predicate::Ff,
        P::BoolCol { src, col, expected } => Predicate::Cmp(
            at.src(*src),
            col.clone(),
            CmpOp::Eq,
            PVal::Lit(Lit::Bool(*expected)),
        ),
        P::Eq { src, col, val, .. } => {
            Predicate::Cmp(at.src(*src), col.clone(), CmpOp::Eq, bind(val, next, vals))
        }
        P::Neq {
            src,
            col,
            val,
            nullable,
        } => Predicate::Cmp(
            at.src(*src),
            col.clone(),
            if *nullable { CmpOp::IsNot } else { CmpOp::Ne },
            bind(val, next, vals),
        ),
        P::Is {
            src,
            col,
            val,
            negated,
        } => Predicate::Cmp(
            at.src(*src),
            col.clone(),
            if *negated { CmpOp::IsNot } else { CmpOp::Is },
            bind(val, next, vals),
        ),
        P::Cmp { src, col, op, val } => {
            let op = match op {
                SqlCmpOp::Lt => CmpOp::Lt,
                SqlCmpOp::Le => CmpOp::Le,
                SqlCmpOp::Gt => CmpOp::Gt,
                SqlCmpOp::Ge => CmpOp::Ge,
            };
            Predicate::Cmp(at.src(*src), col.clone(), op, bind(val, next, vals))
        }
        P::In { src, col, vals: vs } => Predicate::InList(
            at.src(*src),
            col.clone(),
            vs.iter().map(|v| bind(v, next, vals)).collect(),
        ),
        P::IsNull(s, col) => Predicate::IsNull(at.src(*s), col.clone(), false),
        P::IsNotNull(s, col) => Predicate::IsNull(at.src(*s), col.clone(), true),
        P::CmpCol {
            lhs_src,
            lhs_col,
            op,
            rhs_src,
            rhs_col,
        } => Predicate::CmpCol(
            at.src(*lhs_src),
            lhs_col.clone(),
            *op,
            at.src(*rhs_src),
            rhs_col.clone(),
        ),
        P::HasTag(i) => Predicate::IsNull(member_src(true, *i), "entity_id".into(), true),
        P::WithoutTag(i) => Predicate::IsNull(member_src(true, *i), "entity_id".into(), false),
        P::HasComp(i) => Predicate::IsNull(member_src(false, *i), "entity_id".into(), true),
        P::WithoutComp(i) => Predicate::IsNull(member_src(false, *i), "entity_id".into(), false),
        P::Exists {
            table,
            predicate,
            policy,
            negated,
        } => {
            let tbl = crate::rir::sql_table_name(at.tir.table_name(*table));
            let inner = predicate_term(predicate, at, next, vals);
            let (pol, label) = match policy {
                Some(b) => (
                    b.clone(),
                    Label::Question(Question {
                        table: tbl.clone(),
                        action: crate::ast::PolicyAction::Read,
                        own: false,
                    }),
                ),
                None => (B::Tt, Label::Plain),
            };
            Predicate::Exists(tbl, Box::new(inner), pol, label, *negated)
        }
        P::And(ps) => {
            let parts = ps
                .iter()
                .map(|x| predicate_term(x, at, next, vals))
                .collect();
            predicate_and(parts)
        }
        P::Or(ps) => {
            let parts = ps
                .iter()
                .map(|x| predicate_term(x, at, next, vals))
                .collect();
            predicate_or(parts)
        }
    }
}
