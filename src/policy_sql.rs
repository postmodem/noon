//! Policies as SQL: one translation from a policy question (a table, an
//! action, and the row asked about) to a SQL boolean.
//!
//! Rules combine as `(allow₁ OR …) AND NOT (forbid₁ OR …)`, filtered by
//! action at compile time. Every `for: Viewer` rule is guarded with
//! `? IS NOT NULL` on the viewer id unless its body is one `EXISTS` that
//! compares a column with the viewer id. A predicate call inlines its
//! relational `.any?` chain as a correlated `EXISTS (… LIMIT 1)`;
//! `has?(Tag)` and `get(Component)` presence are `EXISTS` on the tag or
//! component table; scoped entities, tags, and components inherit their
//! parent's question (`read` for `read`, `update` otherwise). Equality with a
//! nullable side uses `IS`/`IS NOT`, so no rule body is `NULL`. A rule that
//! uses anything else has no translation, and the whole question is then
//! answered by the general row-at-a-time definition.

use std::collections::{BTreeSet, HashMap};

use crate::ast::{self, BinaryOp, PolicyAction, PolicyAudience, PolicyEffect, StrPart, UnaryOp};
use crate::rir::{canonical_index_sql_cols, sql_table_name};
use crate::tir::{PolicyTarget, RelSourceKind, RelStage, TableRef, TirProgram, Ty};

/// A row a statement reads: the subject (the row the question is about) or
/// a row of an inlined `EXISTS`.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum RowRef {
    Subject,
    Local(u32),
}

/// A SQL literal, printed inline.
#[derive(Clone, Debug, PartialEq)]
pub enum Lit {
    Str(String),
    Int(i64),
    Bool(bool),
}

#[derive(Clone, Debug, PartialEq)]
pub enum Term {
    Col(RowRef, String),
    ViewerId,
    ViewerCol(String, Ty),
    Lit(Lit),
    Const(usize, Ty),
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum CmpOp {
    Eq,
    Ne,
    Is,
    IsNot,
    Lt,
    Le,
    Gt,
    Ge,
}

#[derive(Clone, Debug, PartialEq)]
pub enum SqlB {
    True,
    False,
    Cmp(Term, CmpOp, Term),
    In(Term, Vec<Term>),
    /// A `Bool` term that is true.
    Truthy(Term),
    IsNull(Term, bool),
    Exists {
        table: String,
        local: u32,
        conds: Vec<SqlB>,
    },
    ViewerPresent,
    And(Vec<SqlB>),
    Or(Vec<SqlB>),
    Not(Box<SqlB>),
    /// A rule atom SQL cannot express, evaluated in JavaScript over the
    /// subject row and the viewer: an index into `MixedQ::residuals`. Only a
    /// mixed question has one; it is never rendered as SQL.
    Residual(usize),
}

/// A rule atom evaluated in JavaScript: the expression and the rule
/// parameters it sees (`true` for the viewer, `false` for the subject row),
/// by name.
#[derive(Clone, Debug, PartialEq)]
pub struct Residual {
    pub expr: ast::Expr,
    pub binds: Vec<(String, bool)>,
    /// The subject columns it reads; `None` when it uses the row whole.
    pub cols: Option<BTreeSet<String>>,
}

/// A policy question whose rules mix SQL atoms and residuals: each rule's
/// effect and guarded body in declaration order.
#[derive(Clone, Debug, PartialEq)]
pub struct MixedQ {
    pub rules: Vec<(PolicyEffect, SqlB)>,
    pub residuals: Vec<Residual>,
}

impl MixedQ {
    /// The subject columns the residuals read; `None` when one uses the row
    /// whole.
    pub fn residual_cols(&self) -> Option<BTreeSet<String>> {
        let mut out = BTreeSet::new();
        for r in &self.residuals {
            out.extend(r.cols.clone()?);
        }
        Some(out)
    }

    /// The SQL atoms in the order `mixed_js` asks for them.
    pub fn atoms(&self) -> Vec<SqlB> {
        let mut out = Vec::new();
        self.walk(
            &mut |b| {
                out.push(b.clone());
                String::new()
            },
            &mut |_| String::new(),
        );
        out
    }

    /// The tables the atoms read and the subject columns the question reads
    /// (`None` when a residual uses the row whole).
    pub fn deps(&self) -> (BTreeSet<String>, Option<BTreeSet<String>>) {
        let mut tables = BTreeSet::new();
        let mut cols = self.residual_cols();
        for a in self.atoms() {
            let (t, c) = deps(&a);
            tables.extend(t);
            if let Some(cs) = cols.as_mut() {
                cs.extend(c);
            }
        }
        (tables, cols)
    }

    /// The JavaScript deciding the question: every rule body in declaration
    /// order (each short-circuiting as Noon does), then
    /// `(allow₁ || …) && !(forbid₁ || …)`. `atom` prints a residual-free
    /// part and `res` a residual, by index.
    pub fn walk(
        &self,
        atom: &mut dyn FnMut(&SqlB) -> String,
        res: &mut dyn FnMut(usize) -> String,
    ) -> String {
        fn body(
            b: &SqlB,
            atom: &mut dyn FnMut(&SqlB) -> String,
            res: &mut dyn FnMut(usize) -> String,
        ) -> String {
            if !has_residual(b) {
                return match b {
                    SqlB::True => "true".into(),
                    SqlB::False => "false".into(),
                    SqlB::ViewerPresent => "(__viewer !== null)".into(),
                    _ => atom(b),
                };
            }
            match b {
                SqlB::Residual(i) => res(*i),
                SqlB::And(xs) => {
                    let parts: Vec<String> = xs.iter().map(|x| body(x, atom, res)).collect();
                    format!("({})", parts.join(" && "))
                }
                SqlB::Or(xs) => {
                    let parts: Vec<String> = xs.iter().map(|x| body(x, atom, res)).collect();
                    format!("({})", parts.join(" || "))
                }
                SqlB::Not(x) => format!("!{}", body(x, atom, res)),
                _ => unreachable!("a residual sits under `AND`, `OR`, or `NOT` only"),
            }
        }
        let bodies: Vec<String> = self.rules.iter().map(|(_, b)| body(b, atom, res)).collect();
        match self.rules.as_slice() {
            [] => return "false".into(),
            [(PolicyEffect::Allow, _)] => return format!("({})", bodies[0]),
            _ => {}
        }
        let pick = |eff: PolicyEffect| -> Vec<String> {
            self.rules
                .iter()
                .enumerate()
                .filter(|(_, (e, _))| *e == eff)
                .map(|(i, _)| format!("__b[{i}]"))
                .collect()
        };
        let allows = pick(PolicyEffect::Allow);
        let forbids = pick(PolicyEffect::Forbid);
        let allow = if allows.is_empty() {
            "false".to_string()
        } else {
            format!("({})", allows.join(" || "))
        };
        let comb = if forbids.is_empty() {
            allow
        } else {
            format!("({allow} && !({}))", forbids.join(" || "))
        };
        format!("((__b) => {comb})([{}])", bodies.join(", "))
    }
}

/// Whether an expression holds a residual.
pub fn has_residual(b: &SqlB) -> bool {
    match b {
        SqlB::Residual(_) => true,
        SqlB::And(xs) | SqlB::Or(xs) => xs.iter().any(has_residual),
        SqlB::Not(x) => has_residual(x),
        SqlB::Exists { conds, .. } => conds.iter().any(has_residual),
        _ => false,
    }
}

/// A bind parameter of a rendered policy expression.
#[derive(Clone, Debug, PartialEq)]
pub enum Bind {
    ViewerId,
    ViewerCol(String, Ty),
    Const(usize, Ty),
    /// A column of the subject's image (a row held in memory).
    Img(String, Ty),
}

/// How the subject and the viewer appear in a rendered statement.
#[derive(Clone, Debug)]
pub enum SubjectSql {
    /// Columns of the row under this alias.
    Alias(String),
    /// Columns bound from a row image.
    Image,
}

#[derive(Clone, Debug)]
pub enum ViewerSql {
    /// The viewer id and columns bind as parameters (`NULL` when public).
    Bind,
    /// The viewer is the row under this alias (the viewer statement).
    Alias(String),
}

pub fn action_name(a: PolicyAction) -> &'static str {
    match a {
        PolicyAction::Read => "read",
        PolicyAction::Insert => "insert",
        PolicyAction::Update => "update",
        PolicyAction::Delete => "delete",
        PolicyAction::Call => "call",
    }
}

/// The action a child asks of its parent: `read` for `read`, else `update`.
fn parent_action(a: PolicyAction) -> PolicyAction {
    if a == PolicyAction::Read {
        PolicyAction::Read
    } else {
        PolicyAction::Update
    }
}

#[derive(Clone)]
enum VBind {
    Viewer,
    Row(RowRef, TableRef),
    /// A row known only by its id.
    Id(Term, TableRef),
}

pub struct Translator<'a> {
    tir: &'a TirProgram,
    next_local: u32,
    /// Predicates being inlined (no recursion).
    inlining: Vec<usize>,
    /// Atoms without SQL become residuals instead of failing the question.
    allow_residual: bool,
    residuals: Vec<Residual>,
}

/// Whether a `def` and every `def` it calls read no table and call no query.
fn def_reads_nothing(tir: &TirProgram, d: usize) -> bool {
    let mut stack = vec![d];
    let mut seen = BTreeSet::new();
    while let Some(d) = stack.pop() {
        if !seen.insert(d) {
            continue;
        }
        let info = &tir.defs[d];
        if info.client || !info.read_tables.is_empty() || !info.called_queries.is_empty() {
            return false;
        }
        stack.extend(info.called_defs.iter().copied());
    }
    true
}

impl<'a> Translator<'a> {
    pub fn new(tir: &'a TirProgram) -> Translator<'a> {
        Translator {
            tir,
            next_local: 1,
            inlining: Vec::new(),
            allow_residual: false,
            residuals: Vec::new(),
        }
    }

    /// The own rules of `t` for `action` on the subject row, with each atom
    /// SQL cannot express as a residual; `None` when an atom is neither (a
    /// residual would need another row or a statement).
    pub fn own_mixed(&mut self, t: TableRef, action: PolicyAction) -> Option<MixedQ> {
        let tir = self.tir;
        let target = policy_target(t);
        let row_table = match t {
            TableRef::Tag(i) => tir.tags[i].target,
            other => other,
        };
        let Some(pol) = tir.policy_for(target) else {
            return Some(MixedQ {
                rules: Vec::new(),
                residuals: Vec::new(),
            });
        };
        self.allow_residual = true;
        self.residuals.clear();
        let mut rules = Vec::new();
        for rule in &pol.rules {
            if !rule.actions.contains(&action) {
                continue;
            }
            let Some(b) = self.rule_body(rule, RowRef::Subject, row_table) else {
                self.allow_residual = false;
                return None;
            };
            rules.push((rule.effect, simplify(b)));
        }
        self.allow_residual = false;
        Some(MixedQ {
            rules,
            residuals: std::mem::take(&mut self.residuals),
        })
    }

    fn fresh(&mut self) -> u32 {
        let l = self.next_local;
        self.next_local += 1;
        l
    }

    /// The question `action` on the subject row of table `t`.
    pub fn question(&mut self, t: TableRef, action: PolicyAction) -> Option<SqlB> {
        self.question_row(t, action, RowRef::Subject).map(simplify)
    }

    /// The question `action` on the row of `t` whose id is `id`.
    pub fn question_id(&mut self, t: TableRef, action: PolicyAction, id: Term) -> Option<SqlB> {
        let l = self.fresh();
        let q = self.question_row(t, action, RowRef::Local(l))?;
        let q = simplify(q);
        if reads_cols_other_than_id(&q, RowRef::Local(l)) {
            Some(SqlB::Exists {
                table: sql_table_name(self.tir.table_name(t)),
                local: l,
                conds: vec![
                    SqlB::Cmp(Term::Col(RowRef::Local(l), "id".into()), CmpOp::Eq, id),
                    q,
                ],
            })
        } else {
            Some(subst_id(q, RowRef::Local(l), &id))
        }
    }

    /// The own rules of a table's policy only (no inherited parent question).
    pub fn own_question(&mut self, t: TableRef, action: PolicyAction) -> Option<SqlB> {
        let target = policy_target(t);
        let row_table = match t {
            TableRef::Tag(i) => self.tir.tags[i].target,
            other => other,
        };
        self.own(target, action, RowRef::Subject, row_table)
            .map(simplify)
    }

    fn question_row(&mut self, t: TableRef, action: PolicyAction, r: RowRef) -> Option<SqlB> {
        let tir = self.tir;
        match t {
            TableRef::Scope(i) => self.own(PolicyTarget::Scope(i), action, r, t),
            TableRef::Entity(e) => {
                let ent = &tir.entities[e];
                match ent.scope {
                    Some(s) => {
                        let parent = self.question_id(
                            TableRef::Scope(s),
                            parent_action(action),
                            Term::Col(r, "_scope".into()),
                        )?;
                        if ent.has_policy {
                            let own = self.own(PolicyTarget::Entity(e), action, r, t)?;
                            Some(SqlB::And(vec![parent, own]))
                        } else {
                            Some(parent)
                        }
                    }
                    None => self.own(PolicyTarget::Entity(e), action, r, t),
                }
            }
            TableRef::Component(c) => {
                let comp = &tir.components[c];
                let parent = self.question_id(
                    comp.target,
                    parent_action(action),
                    Term::Col(r, "entity_id".into()),
                )?;
                if tir.policy_for(PolicyTarget::Component(c)).is_some() {
                    let own = self.own(PolicyTarget::Component(c), action, r, t)?;
                    Some(SqlB::And(vec![parent, own]))
                } else {
                    Some(parent)
                }
            }
            TableRef::Tag(i) => {
                // The subject of a tag question is the tagged row.
                let target = tir.tags[i].target;
                let parent = self.question_row(target, parent_action(action), r)?;
                if tir.policy_for(PolicyTarget::Tag(i)).is_some() {
                    let own = self.own(PolicyTarget::Tag(i), action, r, target)?;
                    Some(SqlB::And(vec![parent, own]))
                } else {
                    Some(parent)
                }
            }
        }
    }

    fn own(
        &mut self,
        target: PolicyTarget,
        action: PolicyAction,
        r: RowRef,
        row_table: TableRef,
    ) -> Option<SqlB> {
        let Some(pol) = self.tir.policy_for(target) else {
            return Some(SqlB::False);
        };
        let mut allows = Vec::new();
        let mut forbids = Vec::new();
        for rule in &pol.rules {
            if !rule.actions.contains(&action) {
                continue;
            }
            let guarded = self.rule_body(rule, r, row_table)?;
            match rule.effect {
                PolicyEffect::Allow => allows.push(guarded),
                PolicyEffect::Forbid => forbids.push(guarded),
            }
        }
        let allow = SqlB::Or(allows);
        if forbids.is_empty() {
            Some(allow)
        } else {
            Some(SqlB::And(vec![
                allow,
                SqlB::Not(Box::new(SqlB::Or(forbids))),
            ]))
        }
    }

    /// A rule's body over row `r`, guarded with `? IS NOT NULL` for a
    /// `for: Viewer` rule unless the body rejects a missing viewer itself.
    fn rule_body(
        &mut self,
        rule: &ast::PolicyRule,
        r: RowRef,
        row_table: TableRef,
    ) -> Option<SqlB> {
        let viewer = rule.audience == PolicyAudience::User;
        let body = match &rule.condition {
            None => SqlB::True,
            Some(cond) => {
                let mut env: HashMap<String, VBind> = HashMap::new();
                let mut bind = |p: Option<&ast::Ident>, b: VBind| {
                    if let Some(p) = p
                        && p.name != "_"
                    {
                        env.insert(p.name.clone(), b);
                    }
                };
                if viewer {
                    bind(rule.params.first(), VBind::Viewer);
                    bind(rule.params.get(1), VBind::Row(r, row_table));
                } else {
                    bind(rule.params.first(), VBind::Row(r, row_table));
                }
                simplify(self.cond(cond, &env)?)
            }
        };
        Some(if viewer && !viewer_null_rejecting(&body) {
            SqlB::And(vec![SqlB::ViewerPresent, body])
        } else {
            body
        })
    }

    /// A rule atom as SQL, or (when residuals are allowed) as a residual
    /// over the subject row and the viewer.
    fn cond(&mut self, e: &ast::Expr, env: &HashMap<String, VBind>) -> Option<SqlB> {
        if let Some(b) = self.cond_sql(e, env) {
            return Some(b);
        }
        if !self.allow_residual {
            return None;
        }
        let combinator = matches!(
            &e.kind,
            ast::ExprKind::Unary {
                op: UnaryOp::Not,
                ..
            } | ast::ExprKind::Binary {
                op: BinaryOp::And | BinaryOp::Or,
                ..
            }
        );
        if combinator {
            return None;
        }
        let mut cols = Some(BTreeSet::new());
        if !self.residual_ok(e, env, &mut cols) {
            return None;
        }
        let mut binds: Vec<(String, bool)> = env
            .iter()
            .filter_map(|(n, b)| match b {
                VBind::Viewer => Some((n.clone(), true)),
                VBind::Row(RowRef::Subject, _) => Some((n.clone(), false)),
                _ => None,
            })
            .collect();
        binds.sort();
        self.residuals.push(Residual {
            expr: e.clone(),
            binds,
            cols,
        });
        Some(SqlB::Residual(self.residuals.len() - 1))
    }

    /// Whether `e` can be evaluated in JavaScript over the subject row and
    /// the viewer alone (no statement): literals, operators, column reads of
    /// the subject, viewer columns, value methods, and calls to `def`s that
    /// read no table. Collects the subject columns it reads into `cols`
    /// (`None` once it uses the row whole).
    fn residual_ok(
        &self,
        e: &ast::Expr,
        env: &HashMap<String, VBind>,
        cols: &mut Option<BTreeSet<String>>,
    ) -> bool {
        use ast::ExprKind as K;
        let tir = self.tir;
        if tir.relational_queries.contains_key(&e.span) {
            return false;
        }
        let args_ok = |s: &Self, args: &[ast::CallArg], cols: &mut Option<BTreeSet<String>>| {
            args.iter().all(|a| s.residual_ok(&a.value, env, cols))
        };
        match &e.kind {
            K::Int(_) | K::Float(_) | K::Bool(_) | K::Const(_) => true,
            K::Str(parts) => parts.iter().all(|p| match p {
                StrPart::Lit(_) => true,
                StrPart::Expr(x, _) => self.residual_ok(x, env, cols),
            }),
            K::Var(v) => match env.get(v) {
                Some(VBind::Viewer) => true,
                Some(VBind::Row(RowRef::Subject, _)) => {
                    *cols = None;
                    true
                }
                Some(_) => false,
                None => tir
                    .zero_arg_def_calls
                    .get(&e.span)
                    .is_some_and(|&d| def_reads_nothing(tir, d)),
            },
            K::Field { target, field } => {
                if let K::Var(v) = &target.kind {
                    match env.get(v) {
                        Some(VBind::Viewer) => return true,
                        Some(VBind::Row(RowRef::Subject, t)) => {
                            let col = match (field.name.as_str(), t) {
                                ("scope", TableRef::Entity(_)) => "_scope".to_string(),
                                (n, _) => n.to_string(),
                            };
                            if let Some(c) = cols.as_mut() {
                                c.insert(col);
                            }
                            return true;
                        }
                        Some(_) => return false,
                        None => {}
                    }
                }
                // A row reached through a reference is another row: only its id.
                let row_valued = matches!(
                    tir.expr_types.get(&target.span),
                    Some(Ty::Entity(_) | Ty::Scope(_) | Ty::Component(_))
                );
                if row_valued && field.name != "id" {
                    return false;
                }
                self.residual_ok(target, env, cols)
            }
            K::MethodCall {
                target,
                method,
                args,
                ..
            } => {
                if matches!(method.name.as_str(), "has?" | "get" | "get!") {
                    return false;
                }
                if matches!(
                    tir.expr_types.get(&target.span),
                    Some(Ty::Entity(_) | Ty::Scope(_) | Ty::Component(_) | Ty::Viewer) | None
                ) {
                    return false;
                }
                self.residual_ok(target, env, cols) && args_ok(self, args, cols)
            }
            K::Call { callee, args, .. } => match &callee.kind {
                K::TypeRef(n) if n == "Some" => args_ok(self, args, cols),
                K::Var(name) => match tir.def_by_name.get(name) {
                    Some(&d) if def_reads_nothing(tir, d) => args_ok(self, args, cols),
                    _ => false,
                },
                _ => false,
            },
            K::EnumVariant { args, .. } => args_ok(self, args, cols),
            K::Unary { expr, .. } => self.residual_ok(expr, env, cols),
            K::Binary { left, right, .. } => {
                self.residual_ok(left, env, cols) && self.residual_ok(right, env, cols)
            }
            K::Ternary {
                cond,
                then_expr,
                else_expr,
            } => {
                self.residual_ok(cond, env, cols)
                    && self.residual_ok(then_expr, env, cols)
                    && self.residual_ok(else_expr, env, cols)
            }
            K::List(xs) | K::Tuple(xs) => xs.iter().all(|x| self.residual_ok(x, env, cols)),
            K::NamedTuple(xs) => xs.iter().all(|(_, x)| self.residual_ok(x, env, cols)),
            K::Index { target, index } => {
                self.residual_ok(target, env, cols) && self.residual_ok(index, env, cols)
            }
            _ => false,
        }
    }

    fn cond_sql(&mut self, e: &ast::Expr, env: &HashMap<String, VBind>) -> Option<SqlB> {
        use ast::ExprKind as K;
        if self.tir.relational_queries.contains_key(&e.span) {
            return self.chain(e, env);
        }
        match &e.kind {
            K::Bool(b) => Some(if *b { SqlB::True } else { SqlB::False }),
            K::Unary {
                op: UnaryOp::Not,
                expr,
            } => Some(SqlB::Not(Box::new(self.cond(expr, env)?))),
            K::Binary {
                op: BinaryOp::And,
                left,
                right,
            } => Some(SqlB::And(vec![
                self.cond(left, env)?,
                self.cond(right, env)?,
            ])),
            K::Binary {
                op: BinaryOp::Or,
                left,
                right,
            } => Some(SqlB::Or(vec![
                self.cond(left, env)?,
                self.cond(right, env)?,
            ])),
            K::Binary { op, left, right } => {
                let none_l = is_none(left);
                let none_r = is_none(right);
                if matches!(op, BinaryOp::Eq | BinaryOp::Ne) && (none_l || none_r) {
                    let other = if none_l { right } else { left };
                    let neg = *op == BinaryOp::Ne;
                    if let Some(c) = self.comp_presence(other, env) {
                        return Some(if neg { c } else { SqlB::Not(Box::new(c)) });
                    }
                    let (t, _, _) = self.val(other, env)?;
                    return Some(SqlB::IsNull(t, neg));
                }
                let (lt, lnull, lty) = self.val(left, env)?;
                let (rt, rnull, _) = self.val(right, env)?;
                let nullable = lnull || rnull;
                let cop = match op {
                    BinaryOp::Eq if nullable => CmpOp::Is,
                    BinaryOp::Eq => CmpOp::Eq,
                    BinaryOp::Ne if nullable => CmpOp::IsNot,
                    BinaryOp::Ne => CmpOp::Ne,
                    BinaryOp::Lt | BinaryOp::Le | BinaryOp::Gt | BinaryOp::Ge if nullable => {
                        return None;
                    }
                    BinaryOp::Lt => CmpOp::Lt,
                    BinaryOp::Le => CmpOp::Le,
                    BinaryOp::Gt => CmpOp::Gt,
                    BinaryOp::Ge => CmpOp::Ge,
                    _ => return None,
                };
                // Ordered comparisons are exact in SQL only for integers and text.
                if matches!(cop, CmpOp::Lt | CmpOp::Le | CmpOp::Gt | CmpOp::Ge)
                    && matches!(lty, Ty::Float)
                {
                    return None;
                }
                Some(SqlB::Cmp(lt, cop, rt))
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
                let id = self.row_id(target, env)?;
                let l = self.fresh();
                Some(SqlB::Exists {
                    table: sql_table_name(tname),
                    local: l,
                    conds: vec![SqlB::Cmp(
                        Term::Col(RowRef::Local(l), "entity_id".into()),
                        CmpOp::Eq,
                        id,
                    )],
                })
            }
            K::Call { callee, args, .. } => {
                let K::Var(name) = &callee.kind else {
                    return None;
                };
                let &p_idx = self.tir.predicate_by_name.get(name)?;
                self.predicate(p_idx, args, env)
            }
            K::Field { .. } | K::Var(_) | K::Const(_) => {
                let (t, nullable, ty) = self.val(e, env)?;
                if nullable || ty != Ty::Bool {
                    return None;
                }
                Some(SqlB::Truthy(t))
            }
            _ => {
                if self.tir.relational_queries.contains_key(&e.span) {
                    return self.chain(e, env);
                }
                None
            }
        }
    }

    /// `row.get(Comp)` presence as an `EXISTS` on the component table.
    fn comp_presence(&mut self, e: &ast::Expr, env: &HashMap<String, VBind>) -> Option<SqlB> {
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
        let &c_idx = self.tir.component_by_name.get(cname)?;
        if self.tir.components[c_idx].tier != ast::StorageTier::Synced {
            return None;
        }
        let id = self.row_id(target, env)?;
        let l = self.fresh();
        Some(SqlB::Exists {
            table: sql_table_name(cname),
            local: l,
            conds: vec![SqlB::Cmp(
                Term::Col(RowRef::Local(l), "entity_id".into()),
                CmpOp::Eq,
                id,
            )],
        })
    }

    /// The id term of a row-valued expression.
    fn row_id(&mut self, e: &ast::Expr, env: &HashMap<String, VBind>) -> Option<Term> {
        let (t, nullable, ty) = self.val(e, env)?;
        if nullable {
            return None;
        }
        match ty {
            Ty::Id(_) | Ty::Entity(_) | Ty::Scope(_) | Ty::Viewer => Some(t),
            _ => None,
        }
    }

    /// A scalar term: `(term, nullable, type)`.
    fn val(&mut self, e: &ast::Expr, env: &HashMap<String, VBind>) -> Option<(Term, bool, Ty)> {
        use ast::ExprKind as K;
        let tir = self.tir;
        match &e.kind {
            K::Int(n) => Some((Term::Lit(Lit::Int(*n)), false, Ty::Int)),
            K::Bool(b) => Some((Term::Lit(Lit::Bool(*b)), false, Ty::Bool)),
            K::Str(parts) => {
                let mut s = String::new();
                for p in parts {
                    match p {
                        StrPart::Lit(l) => s.push_str(l),
                        StrPart::Expr(..) => return None,
                    }
                }
                Some((Term::Lit(Lit::Str(s)), false, Ty::String))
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
                Some((
                    Term::Lit(Lit::Str(variant.name.clone())),
                    false,
                    Ty::Enum(ei),
                ))
            }
            K::Const(name) => {
                let &ci = tir.const_by_name.get(name)?;
                let ty = tir.consts[ci].ty.clone();
                let (nullable, inner) = match &ty {
                    Ty::Option(i) => (true, (**i).clone()),
                    other => (false, other.clone()),
                };
                if !scalar(tir, &inner) {
                    return None;
                }
                Some((Term::Const(ci, ty.clone()), nullable, inner))
            }
            K::Call { callee, args, .. } => {
                // `Some(x)` compares as `x`.
                if let K::TypeRef(n) = &callee.kind
                    && n == "Some"
                    && args.len() == 1
                {
                    let (t, _, ty) = self.val(&args[0].value, env)?;
                    return Some((t, false, ty));
                }
                None
            }
            K::Var(v) => match env.get(v)? {
                VBind::Viewer => Some((Term::ViewerId, false, Ty::Viewer)),
                VBind::Row(r, t) => Some((Term::Col(*r, "id".into()), false, tir.table_ty(*t))),
                VBind::Id(term, t) => Some((term.clone(), false, tir.table_ty(*t))),
            },
            K::Field { target, field } => {
                if let K::Var(v) = &target.kind {
                    match env.get(v)? {
                        VBind::Viewer => {
                            if field.name == "id" {
                                return Some((Term::ViewerId, false, Ty::Viewer));
                            }
                            let u = tir.auth_user?;
                            let col = tir.entities[u]
                                .columns
                                .iter()
                                .find(|c| c.name == field.name)?;
                            let (nullable, inner) = split_opt(&col.ty);
                            if !scalar(tir, &inner) {
                                return None;
                            }
                            return Some((
                                Term::ViewerCol(col.name.clone(), col.ty.clone()),
                                nullable,
                                inner,
                            ));
                        }
                        VBind::Row(r, t) => {
                            let (r, t) = (*r, *t);
                            return self.row_field(r, t, &field.name);
                        }
                        VBind::Id(term, t) => {
                            if field.name == "id" {
                                let ty = tir.table_ty(*t);
                                return Some((term.clone(), false, ty));
                            }
                            return None;
                        }
                    }
                }
                // `row.fk.id`
                if field.name == "id" {
                    let (t, nullable, ty) = self.val(target, env)?;
                    if matches!(ty, Ty::Entity(_) | Ty::Scope(_) | Ty::Id(_)) {
                        return Some((t, nullable, ty));
                    }
                }
                None
            }
            _ => None,
        }
    }

    fn row_field(&self, r: RowRef, t: TableRef, field: &str) -> Option<(Term, bool, Ty)> {
        let tir = self.tir;
        if field == "id" {
            return Some((Term::Col(r, "id".into()), false, tir.table_ty(t)));
        }
        if field == "scope"
            && let TableRef::Entity(e) = t
            && let Some(s) = tir.entities[e].scope
        {
            return Some((Term::Col(r, "_scope".into()), false, Ty::Scope(s)));
        }
        let col = tir.table_columns(t).iter().find(|c| c.name == field)?;
        let (nullable, inner) = split_opt(&col.ty);
        if !scalar(tir, &inner) {
            return None;
        }
        Some((Term::Col(r, col.name.clone()), nullable, inner))
    }

    /// Inlines a predicate call whose body is one expression.
    fn predicate(
        &mut self,
        p_idx: usize,
        args: &[ast::CallArg],
        env: &HashMap<String, VBind>,
    ) -> Option<SqlB> {
        if self.inlining.contains(&p_idx) {
            return None;
        }
        let tir = self.tir;
        let info = &tir.predicates[p_idx];
        let decl = tir.ast.items.iter().find_map(|it| match &it.kind {
            ast::ItemKind::Predicate(p) if p.name.name == info.name => Some(p),
            _ => None,
        })?;
        if decl.body.stmts.len() != 1 {
            return None;
        }
        let body = match &decl.body.stmts[0].kind {
            ast::StmtKind::Expr(e) => e,
            _ => return None,
        };
        let mut penv: HashMap<String, VBind> = HashMap::new();
        for (i, (pname, pty)) in info.params.iter().enumerate() {
            let arg = args
                .iter()
                .find(|a| a.name.as_ref().is_some_and(|n| &n.name == pname))
                .or_else(|| args.get(i).filter(|a| a.name.is_none()))?;
            let b = match pty {
                Ty::Viewer => match &arg.value.kind {
                    ast::ExprKind::Var(v) if matches!(env.get(v), Some(VBind::Viewer)) => {
                        VBind::Viewer
                    }
                    _ => return None,
                },
                Ty::Entity(_) | Ty::Scope(_) => {
                    let table = match pty {
                        Ty::Entity(e) => TableRef::Entity(*e),
                        Ty::Scope(s) => TableRef::Scope(*s),
                        _ => unreachable!(),
                    };
                    match &arg.value.kind {
                        ast::ExprKind::Var(v) => match env.get(v)? {
                            VBind::Row(r, _) => VBind::Row(*r, table),
                            VBind::Id(t, _) => VBind::Id(t.clone(), table),
                            VBind::Viewer => return None,
                        },
                        _ => {
                            let (t, nullable, _) = self.val(&arg.value, env)?;
                            if nullable {
                                return None;
                            }
                            VBind::Id(t, table)
                        }
                    }
                }
                _ => return None,
            };
            penv.insert(pname.clone(), b);
        }
        self.inlining.push(p_idx);
        let out = self.cond(body, &penv);
        self.inlining.pop();
        out
    }

    /// A relational `.any?` chain as an `EXISTS`.
    fn chain(&mut self, e: &ast::Expr, env: &HashMap<String, VBind>) -> Option<SqlB> {
        let rq = self.tir.relational_queries.get(&e.span)?.clone();
        if !rq.is_any {
            return None;
        }
        let table = match rq.source.kind {
            RelSourceKind::Entity(i) => TableRef::Entity(i),
            RelSourceKind::Scope(i) => TableRef::Scope(i),
            RelSourceKind::Derive { .. } => return None,
        };
        let l = self.fresh();
        let row = RowRef::Local(l);
        let mut conds = Vec::new();
        if let Some(sc) = &rq.source.scope {
            let id = self.row_id(sc, env)?;
            conds.push(SqlB::Cmp(Term::Col(row, "_scope".into()), CmpOp::Eq, id));
        }
        for &wf in &rq.source.with_filters {
            conds.push(self.member_exists(wf, row)?);
        }
        for &wf in &rq.source.without_filters {
            conds.push(SqlB::Not(Box::new(self.member_exists(wf, row)?)));
        }
        for st in &rq.stages {
            match st {
                RelStage::Where { params, cond, .. }
                | RelStage::Any {
                    params,
                    cond: Some(cond),
                    ..
                } => {
                    let mut cenv = env.clone();
                    if let Some(p) = params.first() {
                        cenv.insert(p.clone(), VBind::Row(row, table));
                    }
                    conds.push(self.cond(cond, &cenv)?);
                }
                RelStage::Any { cond: None, .. } | RelStage::Order { .. } => {}
                _ => return None,
            }
        }
        Some(SqlB::Exists {
            table: sql_table_name(self.tir.table_name(table)),
            local: l,
            conds,
        })
    }

    fn member_exists(&mut self, m: TableRef, row: RowRef) -> Option<SqlB> {
        let name = match m {
            TableRef::Tag(t) if self.tir.tags[t].tier == ast::TagTier::Synced => {
                self.tir.tags[t].name.clone()
            }
            TableRef::Component(c) if self.tir.components[c].tier == ast::StorageTier::Synced => {
                self.tir.components[c].name.clone()
            }
            _ => return None,
        };
        let l = self.fresh();
        Some(SqlB::Exists {
            table: sql_table_name(&name),
            local: l,
            conds: vec![SqlB::Cmp(
                Term::Col(RowRef::Local(l), "entity_id".into()),
                CmpOp::Eq,
                Term::Col(row, "id".into()),
            )],
        })
    }
}

pub fn policy_target(t: TableRef) -> PolicyTarget {
    match t {
        TableRef::Scope(i) => PolicyTarget::Scope(i),
        TableRef::Entity(i) => PolicyTarget::Entity(i),
        TableRef::Component(i) => PolicyTarget::Component(i),
        TableRef::Tag(i) => PolicyTarget::Tag(i),
    }
}

fn split_opt(ty: &Ty) -> (bool, Ty) {
    match ty {
        Ty::Option(i) => (true, (**i).clone()),
        other => (false, other.clone()),
    }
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

fn is_none(e: &ast::Expr) -> bool {
    matches!(&e.kind, ast::ExprKind::TypeRef(n) if n == "None")
}

/// Whether a rule body is one `EXISTS` comparing a column with the viewer id
/// (false for a public request without a guard).
fn viewer_null_rejecting(b: &SqlB) -> bool {
    match b {
        SqlB::Exists { conds, .. } => conds.iter().any(|c| {
            matches!(
                c,
                SqlB::Cmp(Term::ViewerId, CmpOp::Eq, _) | SqlB::Cmp(_, CmpOp::Eq, Term::ViewerId)
            )
        }),
        _ => false,
    }
}

fn term_reads(t: &Term, r: RowRef, out: &mut BTreeSet<String>) {
    if let Term::Col(rr, c) = t
        && *rr == r
    {
        out.insert(c.clone());
    }
}

/// The columns of row `r` an expression reads.
pub fn cols_read(b: &SqlB, r: RowRef) -> BTreeSet<String> {
    let mut out = BTreeSet::new();
    walk_terms(b, &mut |t| term_reads(t, r, &mut out));
    out
}

/// Whether an expression reads a viewer column other than `id`.
pub fn reads_viewer_cols(b: &SqlB) -> bool {
    let mut found = false;
    walk_terms(b, &mut |t| {
        if matches!(t, Term::ViewerCol(..)) {
            found = true;
        }
    });
    found
}

fn reads_cols_other_than_id(b: &SqlB, r: RowRef) -> bool {
    cols_read(b, r).iter().any(|c| c != "id")
}

fn walk_terms(b: &SqlB, f: &mut dyn FnMut(&Term)) {
    match b {
        SqlB::Cmp(a, _, c) => {
            f(a);
            f(c);
        }
        SqlB::In(a, xs) => {
            f(a);
            for x in xs {
                f(x);
            }
        }
        SqlB::Truthy(t) | SqlB::IsNull(t, _) => f(t),
        SqlB::Exists { conds, .. } => {
            for c in conds {
                walk_terms(c, f);
            }
        }
        SqlB::And(xs) | SqlB::Or(xs) => {
            for x in xs {
                walk_terms(x, f);
            }
        }
        SqlB::Not(x) => walk_terms(x, f),
        SqlB::True | SqlB::False | SqlB::ViewerPresent | SqlB::Residual(_) => {}
    }
}

fn map_terms(b: SqlB, f: &dyn Fn(Term) -> Term) -> SqlB {
    match b {
        SqlB::Cmp(a, op, c) => SqlB::Cmp(f(a), op, f(c)),
        SqlB::In(a, xs) => SqlB::In(f(a), xs.into_iter().map(f).collect()),
        SqlB::Truthy(t) => SqlB::Truthy(f(t)),
        SqlB::IsNull(t, n) => SqlB::IsNull(f(t), n),
        SqlB::Exists {
            table,
            local,
            conds,
        } => SqlB::Exists {
            table,
            local,
            conds: conds.into_iter().map(|c| map_terms(c, f)).collect(),
        },
        SqlB::And(xs) => SqlB::And(xs.into_iter().map(|x| map_terms(x, f)).collect()),
        SqlB::Or(xs) => SqlB::Or(xs.into_iter().map(|x| map_terms(x, f)).collect()),
        SqlB::Not(x) => SqlB::Not(Box::new(map_terms(*x, f))),
        other => other,
    }
}

fn subst_id(b: SqlB, r: RowRef, id: &Term) -> SqlB {
    map_terms(b, &|t| match t {
        Term::Col(rr, c) if rr == r && c == "id" => id.clone(),
        other => other,
    })
}

/// Flattens `And`/`Or`, drops identities, and folds equalities of one column
/// with literals under `Or` into `IN`.
pub fn simplify(b: SqlB) -> SqlB {
    match b {
        SqlB::And(xs) => {
            let mut out = Vec::new();
            for x in xs {
                match simplify(x) {
                    SqlB::True => {}
                    SqlB::False => return SqlB::False,
                    SqlB::And(ys) => out.extend(ys),
                    y => out.push(y),
                }
            }
            match out.len() {
                0 => SqlB::True,
                1 => out.pop().unwrap(),
                _ => SqlB::And(out),
            }
        }
        SqlB::Or(xs) => {
            let mut out: Vec<SqlB> = Vec::new();
            for x in xs {
                match simplify(x) {
                    SqlB::False => {}
                    SqlB::True => return SqlB::True,
                    SqlB::Or(ys) => out.extend(ys),
                    y => out.push(y),
                }
            }
            // `c = 'a' OR c = 'b'` → `c IN ('a', 'b')`.
            if out.len() > 1
                && let Some(SqlB::Cmp(first, CmpOp::Eq, Term::Lit(_))) = out.first()
            {
                let col = first.clone();
                let mut lits = Vec::new();
                for x in &out {
                    match x {
                        SqlB::Cmp(c, CmpOp::Eq, lit @ Term::Lit(_)) if *c == col => {
                            lits.push(lit.clone())
                        }
                        _ => {
                            lits.clear();
                            break;
                        }
                    }
                }
                if !lits.is_empty() {
                    return SqlB::In(col, lits);
                }
            }
            match out.len() {
                0 => SqlB::False,
                1 => out.pop().unwrap(),
                _ => SqlB::Or(out),
            }
        }
        SqlB::Not(x) => match simplify(*x) {
            SqlB::True => SqlB::False,
            SqlB::False => SqlB::True,
            SqlB::Not(y) => *y,
            y => SqlB::Not(Box::new(y)),
        },
        SqlB::Exists {
            table,
            local,
            conds,
        } => {
            let mut out = Vec::new();
            for c in conds {
                match simplify(c) {
                    SqlB::True => {}
                    SqlB::And(ys) => out.extend(ys),
                    y => out.push(y),
                }
            }
            if out.contains(&SqlB::False) {
                return SqlB::False;
            }
            SqlB::Exists {
                table,
                local,
                conds: out,
            }
        }
        other => other,
    }
}

/// Whether an expression needs no statement: it reads only the subject,
/// the viewer, and constants.
pub fn is_pure(b: &SqlB) -> bool {
    match b {
        SqlB::Exists { .. } | SqlB::Residual(_) => false,
        SqlB::And(xs) | SqlB::Or(xs) => xs.iter().all(is_pure),
        SqlB::Not(x) => is_pure(x),
        _ => {
            let mut ok = true;
            walk_terms(b, &mut |t| {
                if matches!(t, Term::Col(RowRef::Local(_), _)) {
                    ok = false;
                }
            });
            ok
        }
    }
}

/// The tables an expression reads besides the subject (SQL names), plus the
/// subject columns it reads.
pub fn deps(b: &SqlB) -> (BTreeSet<String>, BTreeSet<String>) {
    fn tables(b: &SqlB, out: &mut BTreeSet<String>) {
        match b {
            SqlB::Exists { table, conds, .. } => {
                out.insert(table.clone());
                for c in conds {
                    tables(c, out);
                }
            }
            SqlB::And(xs) | SqlB::Or(xs) => {
                for x in xs {
                    tables(x, out);
                }
            }
            SqlB::Not(x) => tables(x, out),
            _ => {}
        }
    }
    let mut t = BTreeSet::new();
    tables(b, &mut t);
    (t, cols_read(b, RowRef::Subject))
}

/// Renders policy expressions into one statement, numbering `EXISTS`
/// aliases `p1`, `p2`, … in order and collecting binds in text order.
pub struct Render {
    pub subject: SubjectSql,
    pub viewer: ViewerSql,
    pub binds: Vec<Bind>,
    aliases: HashMap<u32, String>,
    next_alias: usize,
    /// Subject column types, for image binds.
    pub subject_cols: Vec<(String, Ty)>,
}

impl Render {
    pub fn new(subject: SubjectSql, viewer: ViewerSql, subject_cols: Vec<(String, Ty)>) -> Render {
        Render {
            subject,
            viewer,
            binds: Vec::new(),
            aliases: HashMap::new(),
            next_alias: 1,
            subject_cols,
        }
    }

    /// Names a local row with a given alias (the join form's policy table).
    pub fn alias_local(&mut self, l: u32, alias: &str) {
        self.aliases.insert(l, alias.to_string());
        self.next_alias = self.next_alias.max(2);
    }

    fn term(&mut self, t: &Term) -> String {
        match t {
            Term::Col(RowRef::Subject, c) => match &self.subject {
                SubjectSql::Alias(a) => format!("{a}.{c}"),
                SubjectSql::Image => {
                    let ty = self
                        .subject_cols
                        .iter()
                        .find(|(n, _)| n == c)
                        .map(|(_, t)| t.clone())
                        .unwrap_or(Ty::String);
                    self.binds.push(Bind::Img(c.clone(), ty));
                    "?".into()
                }
            },
            Term::Col(RowRef::Local(l), c) => {
                let a = self.local_alias(*l);
                format!("{a}.{c}")
            }
            Term::ViewerId => match &self.viewer {
                ViewerSql::Bind => {
                    self.binds.push(Bind::ViewerId);
                    "?".into()
                }
                ViewerSql::Alias(a) => format!("{a}.id"),
            },
            Term::ViewerCol(c, ty) => match &self.viewer {
                ViewerSql::Bind => {
                    self.binds.push(Bind::ViewerCol(c.clone(), ty.clone()));
                    "?".into()
                }
                ViewerSql::Alias(a) => format!("{a}.{c}"),
            },
            Term::Lit(Lit::Str(s)) => format!("'{}'", s.replace('\'', "''")),
            Term::Lit(Lit::Int(n)) => n.to_string(),
            Term::Lit(Lit::Bool(b)) => if *b { "1" } else { "0" }.into(),
            Term::Const(i, ty) => {
                self.binds.push(Bind::Const(*i, ty.clone()));
                "?".into()
            }
        }
    }

    fn local_alias(&mut self, l: u32) -> String {
        if let Some(a) = self.aliases.get(&l) {
            return a.clone();
        }
        let a = format!("p{}", self.next_alias);
        self.next_alias += 1;
        self.aliases.insert(l, a.clone());
        a
    }

    /// Renders `b` as a SQL boolean.
    pub fn sql(&mut self, b: &SqlB) -> String {
        self.sql_prec(b, 0)
    }

    /// Renders `b` as a select-list column: parenthesized unless atomic.
    pub fn column(&mut self, b: &SqlB) -> String {
        let s = self.sql(b);
        match b {
            SqlB::And(_) | SqlB::Or(_) | SqlB::Not(_) | SqlB::Cmp(..) | SqlB::In(..) => {
                format!("({s})")
            }
            SqlB::ViewerPresent | SqlB::Truthy(_) | SqlB::IsNull(..) => format!("({s})"),
            _ => s,
        }
    }

    // `prec`: 0 top level, 1 operand of AND, 2 operand of NOT.
    fn sql_prec(&mut self, b: &SqlB, prec: u8) -> String {
        match b {
            SqlB::True => "1".into(),
            SqlB::False => "0".into(),
            SqlB::Cmp(a, op, c) => {
                let a = self.term(a);
                let c = self.term(c);
                let o = match op {
                    CmpOp::Eq => "=",
                    CmpOp::Ne => "!=",
                    CmpOp::Is => "IS",
                    CmpOp::IsNot => "IS NOT",
                    CmpOp::Lt => "<",
                    CmpOp::Le => "<=",
                    CmpOp::Gt => ">",
                    CmpOp::Ge => ">=",
                };
                let s = format!("{a} {o} {c}");
                if prec >= 2 { format!("({s})") } else { s }
            }
            SqlB::In(a, xs) => {
                let a = self.term(a);
                let xs: Vec<String> = xs.iter().map(|x| self.term(x)).collect();
                let s = format!("{a} IN ({})", xs.join(", "));
                if prec >= 2 { format!("({s})") } else { s }
            }
            SqlB::Truthy(t) => {
                let t = self.term(t);
                let s = format!("{t} = 1");
                if prec >= 2 { format!("({s})") } else { s }
            }
            SqlB::IsNull(t, neg) => {
                let t = self.term(t);
                let s = format!("{t} IS {}NULL", if *neg { "NOT " } else { "" });
                if prec >= 2 { format!("({s})") } else { s }
            }
            SqlB::ViewerPresent => {
                let s = match &self.viewer {
                    ViewerSql::Bind => {
                        self.binds.push(Bind::ViewerId);
                        "? IS NOT NULL".to_string()
                    }
                    ViewerSql::Alias(_) => return "1".into(),
                };
                if prec >= 2 { format!("({s})") } else { s }
            }
            SqlB::Exists {
                table,
                local,
                conds,
            } => {
                // Each EXISTS gets the next alias; its row reference is scoped to it.
                let a = format!("p{}", self.next_alias);
                self.next_alias += 1;
                let saved = self.aliases.insert(*local, a.clone());
                let mut s = format!("EXISTS (SELECT 1 FROM {table} AS {a}");
                if !conds.is_empty() {
                    let parts: Vec<String> = conds.iter().map(|c| self.sql_prec(c, 1)).collect();
                    s.push_str(&format!(" WHERE {}", parts.join(" AND ")));
                }
                s.push_str(" LIMIT 1)");
                match saved {
                    Some(prev) => {
                        self.aliases.insert(*local, prev);
                    }
                    None => {
                        self.aliases.remove(local);
                    }
                }
                s
            }
            SqlB::And(xs) => {
                let parts: Vec<String> = xs.iter().map(|x| self.sql_prec(x, 1)).collect();
                let s = parts.join(" AND ");
                if prec >= 2 { format!("({s})") } else { s }
            }
            SqlB::Or(xs) => {
                let parts: Vec<String> = xs.iter().map(|x| self.sql_prec(x, 0)).collect();
                let s = parts.join(" OR ");
                if prec >= 1 { format!("({s})") } else { s }
            }
            SqlB::Not(x) => format!("NOT {}", self.sql_prec(x, 2)),
            SqlB::Residual(_) => unreachable!("a residual is evaluated in JavaScript"),
        }
    }
}

/// Renders a statement-free expression as JavaScript over the subject image
/// `img`, the viewer `__viewer`, and constants. `None` when an ordered
/// comparison needs text order.
pub fn render_js(tir: &TirProgram, b: &SqlB, img: &str) -> Option<String> {
    fn term(tir: &TirProgram, t: &Term, img: &str) -> Option<(String, bool)> {
        Some(match t {
            Term::Col(RowRef::Subject, c) => (format!("{img}.{c}"), false),
            Term::Col(RowRef::Local(_), _) => return None,
            Term::ViewerId => ("(__viewer ? __viewer.id : null)".into(), false),
            Term::ViewerCol(c, _) => (format!("(__viewer ? __viewer.user.{c} : null)"), false),
            Term::Lit(Lit::Str(s)) => (crate::nir_interp::json_string(s), true),
            Term::Lit(Lit::Int(n)) => (n.to_string(), false),
            Term::Lit(Lit::Bool(b)) => (b.to_string(), false),
            Term::Const(i, _) => (tir.consts[*i].name.clone(), false),
        })
    }
    Some(match b {
        SqlB::True => "true".into(),
        SqlB::False => "false".into(),
        SqlB::Cmp(a, op, c) => {
            let (a, _) = term(tir, a, img)?;
            let (c, _) = term(tir, c, img)?;
            let o = match op {
                CmpOp::Eq | CmpOp::Is => "===",
                CmpOp::Ne | CmpOp::IsNot => "!==",
                // Integers only: text order comparisons stay in SQL.
                CmpOp::Lt => "<",
                CmpOp::Le => "<=",
                CmpOp::Gt => ">",
                CmpOp::Ge => ">=",
            };
            if matches!(op, CmpOp::Lt | CmpOp::Le | CmpOp::Gt | CmpOp::Ge) {
                return None;
            }
            format!("(idOf({a}) {o} idOf({c}))")
        }
        SqlB::In(a, xs) => {
            let (a, _) = term(tir, a, img)?;
            let mut parts = Vec::new();
            for x in xs {
                parts.push(term(tir, x, img)?.0);
            }
            format!("[{}].includes({a})", parts.join(", "))
        }
        SqlB::Truthy(t) => format!("({} === true)", term(tir, t, img)?.0),
        SqlB::IsNull(t, neg) => {
            format!(
                "({} {} null)",
                term(tir, t, img)?.0,
                if *neg { "!==" } else { "===" }
            )
        }
        SqlB::ViewerPresent => "(__viewer !== null)".into(),
        SqlB::Exists { .. } | SqlB::Residual(_) => return None,
        SqlB::And(xs) => {
            let mut parts = Vec::new();
            for x in xs {
                parts.push(render_js(tir, x, img)?);
            }
            format!("({})", parts.join(" && "))
        }
        SqlB::Or(xs) => {
            let mut parts = Vec::new();
            for x in xs {
                parts.push(render_js(tir, x, img)?);
            }
            format!("({})", parts.join(" || "))
        }
        SqlB::Not(x) => format!("!{}", render_js(tir, x, img)?),
    })
}

/// The join form of a slice read filter: the policy is one `EXISTS` on a
/// table with a unique index whose columns are all among the column
/// correlated with the slice row and the column compared with the viewer id.
pub struct JoinForm {
    pub table: String,
    pub local: u32,
    /// The policy table's column equal to `subject_col` of the slice row.
    pub join_col: String,
    pub subject_col: String,
    /// The remaining conditions, rendered in the `WHERE`.
    pub conds: Vec<SqlB>,
}

pub fn join_form(tir: &TirProgram, b: &SqlB) -> Option<JoinForm> {
    let SqlB::Exists {
        table,
        local,
        conds,
    } = b
    else {
        return None;
    };
    let l = RowRef::Local(*local);
    let mut join: Option<(String, String)> = None;
    let mut viewer_col: Option<String> = None;
    let mut rest = Vec::new();
    for c in conds {
        match c {
            SqlB::Cmp(Term::Col(r, pc), CmpOp::Eq, Term::Col(RowRef::Subject, sc))
            | SqlB::Cmp(Term::Col(RowRef::Subject, sc), CmpOp::Eq, Term::Col(r, pc))
                if *r == l && join.is_none() =>
            {
                join = Some((pc.clone(), sc.clone()));
            }
            SqlB::Cmp(Term::Col(r, pc), CmpOp::Eq, Term::ViewerId)
            | SqlB::Cmp(Term::ViewerId, CmpOp::Eq, Term::Col(r, pc))
                if *r == l =>
            {
                viewer_col.get_or_insert(pc.clone());
                rest.push(c.clone());
            }
            other => {
                if !cols_read(other, RowRef::Subject).is_empty() {
                    return None;
                }
                rest.push(other.clone());
            }
        }
    }
    let (join_col, subject_col) = join?;
    let viewer_col = viewer_col?;
    // At most one policy row per (slice row, viewer): a unique index whose
    // columns are all fixed by the join and the viewer comparison.
    let unique = table_indexes(tir, table).iter().any(|(u, cols)| {
        *u && !cols.is_empty() && cols.iter().all(|c| *c == join_col || *c == viewer_col)
    });
    if !unique {
        return None;
    }
    Some(JoinForm {
        table: table.clone(),
        local: *local,
        join_col,
        subject_col,
        conds: rest,
    })
}

/// The indexes of a table by SQL name: `(unique, sql columns)`, including the
/// primary key.
pub fn table_indexes(tir: &TirProgram, sql: &str) -> Vec<(bool, Vec<String>)> {
    let mut out = Vec::new();
    for (i, s) in tir.scopes.iter().enumerate() {
        let _ = i;
        if sql_table_name(&s.name) == sql {
            out.push((true, vec!["id".to_string()]));
            for idx in &s.indexes {
                out.push((idx.unique, canonical_index_sql_cols(idx, false)));
            }
        }
    }
    for e in &tir.entities {
        if sql_table_name(&e.name) == sql {
            out.push((true, vec!["id".to_string()]));
            if e.scope.is_some() {
                out.push((false, vec!["_scope".to_string()]));
            }
            for idx in &e.indexes {
                out.push((idx.unique, canonical_index_sql_cols(idx, e.scope.is_some())));
            }
        }
    }
    for c in &tir.components {
        if sql_table_name(&c.name) == sql {
            out.push((true, vec!["entity_id".to_string()]));
            for idx in &c.indexes {
                out.push((idx.unique, canonical_index_sql_cols(idx, false)));
            }
        }
    }
    for t in &tir.tags {
        if sql_table_name(&t.name) == sql {
            out.push((true, vec!["entity_id".to_string()]));
        }
    }
    out
}

/// The declared name of a table by SQL name.
pub fn table_decl_name(tir: &TirProgram, sql: &str) -> String {
    let names = tir
        .scopes
        .iter()
        .map(|s| &s.name)
        .chain(tir.entities.iter().map(|e| &e.name))
        .chain(tir.components.iter().map(|c| &c.name))
        .chain(tir.tags.iter().map(|t| &t.name));
    for n in names {
        if sql_table_name(n) == sql {
            return n.clone();
        }
    }
    sql.to_string()
}

/// For a slice filter: each policy `EXISTS` (or the join) whose table has no
/// index led by one of its bound equality columns, as `(policy table, the
/// bound equality columns)`. `join_local` names the join form's table, whose
/// join column is not bound.
pub fn unsupported_policy_lookups(
    tir: &TirProgram,
    b: &SqlB,
    join_local: Option<u32>,
) -> Vec<(String, Vec<String>)> {
    let mut out = Vec::new();
    fn visit(
        tir: &TirProgram,
        b: &SqlB,
        join_local: Option<u32>,
        out: &mut Vec<(String, Vec<String>)>,
    ) {
        match b {
            SqlB::Exists {
                table,
                local,
                conds,
            } => {
                let l = RowRef::Local(*local);
                let mut eq: Vec<String> = Vec::new();
                for c in conds {
                    let col = match c {
                        SqlB::Cmp(Term::Col(r, pc), CmpOp::Eq | CmpOp::Is, other)
                        | SqlB::Cmp(other, CmpOp::Eq | CmpOp::Is, Term::Col(r, pc))
                            if *r == l && !matches!(other, Term::Col(rr, _) if *rr == l) =>
                        {
                            if join_local == Some(*local)
                                && matches!(other, Term::Col(RowRef::Subject, _))
                            {
                                None
                            } else {
                                Some(pc.clone())
                            }
                        }
                        SqlB::In(Term::Col(r, pc), _) if *r == l => Some(pc.clone()),
                        _ => None,
                    };
                    if let Some(c) = col
                        && !eq.contains(&c)
                    {
                        eq.push(c);
                    }
                    visit(tir, c, join_local, out);
                }
                let supported = !eq.is_empty()
                    && table_indexes(tir, table)
                        .iter()
                        .any(|(_, cols)| cols.first().is_some_and(|f| eq.contains(f)));
                if !supported {
                    out.push((table.clone(), eq));
                }
            }
            SqlB::And(xs) | SqlB::Or(xs) => {
                for x in xs {
                    visit(tir, x, join_local, out);
                }
            }
            SqlB::Not(x) => visit(tir, x, join_local, out),
            _ => {}
        }
    }
    visit(tir, b, join_local, &mut out);
    out
}

/// The expression with the viewer known to be present (the viewer statement).
pub fn viewer_present(b: SqlB) -> SqlB {
    fn go(b: SqlB) -> SqlB {
        match b {
            SqlB::ViewerPresent => SqlB::True,
            SqlB::And(xs) => SqlB::And(xs.into_iter().map(go).collect()),
            SqlB::Or(xs) => SqlB::Or(xs.into_iter().map(go).collect()),
            SqlB::Not(x) => SqlB::Not(Box::new(go(*x))),
            SqlB::Exists {
                table,
                local,
                conds,
            } => SqlB::Exists {
                table,
                local,
                conds: conds.into_iter().map(go).collect(),
            },
            other => other,
        }
    }
    simplify(go(b))
}
