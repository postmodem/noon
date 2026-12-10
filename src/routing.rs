//! Write routing: for each route and synced table, the routing function that
//! maps a changed row's old and new images to the slice instances it enters,
//! leaves, updates, or re-runs, built as a NIR function; and the routes a
//! mutation's or server action's writes can take, as `noon plan` prints them.

use std::collections::BTreeSet;

use crate::ast::{ColumnModifier, PolicyAction};
use crate::nir::{
    CmpKind, CmpOp, EqKind, Expr, ExprKind, FnOrigin, Function, Local, LocalId, Op, Stmt, Type,
    Value, WriteKind,
};
use crate::rir::{Maintenance, RoutePlan, RouteSlice, RouteSliceKind, SliceScopeBinding};
use crate::sql_predicate::{SqlCmpOp, SqlPredicate, SqlVal};
use crate::tir::{TableRef, TirProgram, Ty, Visibility};

/// A routing function argument besides the two images: a route parameter's
/// value, or a column of the route parameter's row.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum RouteArg {
    Param(String),
    ParamCol(String, String),
}

/// The routing function of one synced table on one route.
pub struct TableRouting {
    /// `(old: Option<row>, new: Option<row>, args…) -> [(s, k, e)]`.
    pub func: Function,
    pub args: Vec<RouteArg>,
}

/// Whether `t` is a synced table (its changes enter the change list).
pub fn is_synced(tir: &TirProgram, t: TableRef) -> bool {
    tir.table_visibility(t) == Visibility::Synced
}

/// The type a column value has in a routed image: references are ids, unit
/// enums their variant names, and `stamped` values plain.
fn image_ty(ty: &Ty) -> Type {
    match ty {
        Ty::Int => Type::Int,
        Ty::Float => Type::Float,
        Ty::Bool => Type::Bool,
        Ty::Instant => Type::Instant,
        Ty::Option(t) => Type::Option(Box::new(image_ty(t))),
        Ty::Stamped(t) => image_ty(t),
        _ => Type::String,
    }
}

fn cmp_kind(t: &Type) -> CmpKind {
    match t {
        Type::Int | Type::Instant => CmpKind::Int,
        Type::Float => CmpKind::Float,
        _ => CmpKind::Str,
    }
}

fn bool_ty() -> Type {
    Type::Bool
}

fn lit_bool(b: bool) -> Expr {
    Expr::lit(Type::Bool, Value::Bool(b))
}

fn and(a: Expr, b: Expr) -> Expr {
    Expr::new(Type::Bool, ExprKind::And(Box::new(a), Box::new(b)))
}

fn or(a: Expr, b: Expr) -> Expr {
    Expr::new(Type::Bool, ExprKind::Or(Box::new(a), Box::new(b)))
}

fn not(a: Expr) -> Expr {
    Expr::op(Type::Bool, Op::Not, vec![a])
}

fn is_some(a: Expr) -> Expr {
    Expr::op(Type::Bool, Op::OptIsSome, vec![a])
}

fn payload(a: Expr) -> Expr {
    let ty = a.ty.option_inner().clone();
    Expr::op(ty, Op::OptPayload, vec![a])
}

fn field(row: &Expr, name: &str, ty: Type) -> Expr {
    Expr::op(ty, Op::RowField(name.to_string()), vec![row.clone()])
}

fn eq(a: Expr, b: Expr) -> Expr {
    Expr::op(Type::Bool, Op::Eq(EqKind::Scalar), vec![a, b])
}

/// Builds the routing functions of a route.
struct Builder<'a> {
    tir: &'a TirProgram,
    locals: Vec<Local>,
    args: Vec<RouteArg>,
    /// Local of each argument, in `args` order.
    arg_locals: Vec<LocalId>,
}

impl<'a> Builder<'a> {
    fn local(&mut self, name: &str, ty: Type, mutable: bool) -> LocalId {
        self.locals.push(Local {
            name: name.to_string(),
            ty,
            mutable,
        });
        self.locals.len() - 1
    }

    fn arg(&mut self, a: RouteArg, ty: Type) -> Expr {
        if let Some(i) = self.args.iter().position(|x| *x == a) {
            let l = self.arg_locals[i];
            return Expr::local(self.locals[l].ty.clone(), l);
        }
        let name = match &a {
            RouteArg::Param(p) => format!("p_{p}"),
            RouteArg::ParamCol(p, c) => format!("p_{p}_{c}"),
        };
        let l = self.local(&name, ty.clone(), false);
        self.args.push(a);
        self.arg_locals.push(l);
        Expr::local(ty, l)
    }

    fn col_ty(&self, t: TableRef, col: &str) -> Type {
        if col == "id" || col == "_scope" {
            return Type::String;
        }
        self.tir
            .table_columns(t)
            .iter()
            .find(|c| c.name == col)
            .map(|c| image_ty(&c.ty))
            .unwrap_or(Type::String)
    }

    /// A predicate value, typed like the column it is compared with; `None`
    /// when it is not available at routing time.
    fn val(&mut self, v: &SqlVal, col_ty: &Type) -> Option<Expr> {
        let inner = match col_ty {
            Type::Option(i) => (**i).clone(),
            other => other.clone(),
        };
        Some(match v {
            SqlVal::Int(n) => match inner {
                Type::Float => Expr::lit(Type::Float, Value::Float(*n as f64)),
                Type::Instant => Expr::lit(Type::Instant, Value::Int(*n)),
                _ => Expr::lit(Type::Int, Value::Int(*n)),
            },
            SqlVal::Float(f) => Expr::lit(Type::Float, Value::Float(*f)),
            SqlVal::Bool(b) => lit_bool(*b),
            SqlVal::Str(s) => Expr::lit(Type::String, Value::Str(s.clone())),
            SqlVal::RouteParam {
                param_name,
                col,
                ty,
            } => {
                let a = match col {
                    Some(c) => RouteArg::ParamCol(param_name.clone(), c.clone()),
                    None => RouteArg::Param(param_name.clone()),
                };
                self.arg(a, image_ty(ty))
            }
            SqlVal::Const { const_idx, ty } => {
                if !matches!(
                    ty,
                    Ty::Int
                        | Ty::Float
                        | Ty::Bool
                        | Ty::String
                        | Ty::Instant
                        | Ty::OrderKey
                        | Ty::Enum(_)
                        | Ty::Option(_)
                ) {
                    return None;
                }
                Expr::new(image_ty(ty), ExprKind::ConstRef(*const_idx))
            }
            // Values computed at load time or read from the viewer are not
            // known to routing; a slice binding them re-runs on every write
            // to its tables instead.
            SqlVal::QueryParam { .. }
            | SqlVal::Computed(_)
            | SqlVal::ViewerId
            | SqlVal::ViewerCol { .. } => return None,
        })
    }

    /// `f(column, value)` with SQL's `NULL` rule: false when either side is
    /// `NULL`.
    fn strict(&self, a: Expr, b: Expr, f: impl FnOnce(Expr, Expr) -> Expr) -> Expr {
        let a_opt = matches!(a.ty, Type::Option(_));
        let b_opt = matches!(b.ty, Type::Option(_));
        let ia = if a_opt { payload(a.clone()) } else { a.clone() };
        let ib = if b_opt { payload(b.clone()) } else { b.clone() };
        let mut e = f(ia, ib);
        if b_opt {
            e = and(is_some(b), e);
        }
        if a_opt {
            e = and(is_some(a), e);
        }
        e
    }

    /// `a IS b`: equal, or both `NULL`.
    fn null_safe_eq(&self, a: Expr, b: Expr) -> Expr {
        match (
            matches!(a.ty, Type::Option(_)),
            matches!(b.ty, Type::Option(_)),
        ) {
            (true, true) => Expr::new(
                Type::Bool,
                ExprKind::Cond(
                    Box::new(is_some(a.clone())),
                    Box::new(and(is_some(b.clone()), eq(payload(a), payload(b.clone())))),
                    Box::new(not(is_some(b))),
                ),
            ),
            _ => self.strict(a, b, eq),
        }
    }

    /// The pushed predicate on the image `row` of `t`, with SQL semantics.
    fn predicate(&mut self, t: TableRef, p: &SqlPredicate, row: &Expr) -> Expr {
        let tir = self.tir;
        match p {
            SqlPredicate::True => lit_bool(true),
            SqlPredicate::False => lit_bool(false),
            SqlPredicate::BoolCol { col, expected, .. } => {
                let ty = self.col_ty(t, col);
                let a = field(row, col, ty);
                self.strict(a, lit_bool(*expected), eq)
            }
            SqlPredicate::Eq { col, val, .. } | SqlPredicate::Neq { col, val, .. } => {
                let ty = self.col_ty(t, col);
                let Some(b) = self.val(val, &ty) else {
                    return lit_bool(true);
                };
                let a = field(row, col, ty);
                match p {
                    SqlPredicate::Eq { .. } => self.strict(a, b, eq),
                    SqlPredicate::Neq { nullable: true, .. } => not(self.null_safe_eq(a, b)),
                    _ => self.strict(a, b, |x, y| {
                        Expr::op(Type::Bool, Op::Ne(EqKind::Scalar), vec![x, y])
                    }),
                }
            }
            SqlPredicate::Is {
                col, val, negated, ..
            } => {
                let ty = self.col_ty(t, col);
                let Some(b) = self.val(val, &ty) else {
                    return lit_bool(true);
                };
                let e = self.null_safe_eq(field(row, col, ty), b);
                if *negated { not(e) } else { e }
            }
            SqlPredicate::Cmp { col, op, val, .. } => {
                let ty = self.col_ty(t, col);
                let Some(b) = self.val(val, &ty) else {
                    return lit_bool(true);
                };
                let inner = match &ty {
                    Type::Option(i) => (**i).clone(),
                    other => other.clone(),
                };
                let k = cmp_kind(&inner);
                let o = match op {
                    SqlCmpOp::Lt => CmpOp::Lt,
                    SqlCmpOp::Le => CmpOp::Le,
                    SqlCmpOp::Gt => CmpOp::Gt,
                    SqlCmpOp::Ge => CmpOp::Ge,
                };
                self.strict(field(row, col, ty), b, |x, y| {
                    Expr::op(Type::Bool, Op::Cmp(k, o), vec![x, y])
                })
            }
            SqlPredicate::In { col, vals, .. } => {
                let ty = self.col_ty(t, col);
                let mut e = lit_bool(false);
                for v in vals.iter().rev() {
                    let Some(b) = self.val(v, &ty) else {
                        return lit_bool(true);
                    };
                    let one = self.strict(field(row, col, ty.clone()), b, eq);
                    e = or(one, e);
                }
                e
            }
            SqlPredicate::IsNull(_, col) => {
                let ty = self.col_ty(t, col);
                not(is_some(field(row, col, ty)))
            }
            SqlPredicate::IsNotNull(_, col) => {
                let ty = self.col_ty(t, col);
                is_some(field(row, col, ty))
            }
            SqlPredicate::HasTag(i) | SqlPredicate::WithoutTag(i) => {
                let f = field(row, &format!("has_{}", tir.tags[*i].name), bool_ty());
                eq(f, lit_bool(matches!(p, SqlPredicate::HasTag(_))))
            }
            SqlPredicate::HasComp(i) | SqlPredicate::WithoutComp(i) => {
                let f = field(row, &format!("has_{}", tir.components[*i].name), bool_ty());
                eq(f, lit_bool(matches!(p, SqlPredicate::HasComp(_))))
            }
            SqlPredicate::CmpCol { .. } | SqlPredicate::Exists { .. } => {
                unreachable!("a slice with a correlated `EXISTS` is not routed by row image")
            }
            SqlPredicate::And(ps) => {
                let mut it = ps.iter().rev();
                let Some(last) = it.next() else {
                    return lit_bool(true);
                };
                let mut e = self.predicate(t, last, row);
                for q in it {
                    let x = self.predicate(t, q, row);
                    e = and(x, e);
                }
                e
            }
            SqlPredicate::Or(ps) => {
                let mut it = ps.iter().rev();
                let Some(last) = it.next() else {
                    return lit_bool(false);
                };
                let mut e = self.predicate(t, last, row);
                for q in it {
                    let x = self.predicate(t, q, row);
                    e = or(x, e);
                }
                e
            }
        }
    }
}

/// The slice's pushed predicate (the key match is separate).
fn slice_predicate(s: &RouteSlice) -> &SqlPredicate {
    if s.pk_param.is_some() {
        &SqlPredicate::True
    } else {
        &s.where_predicate
    }
}

/// The key column of a slice's instances: `_scope`, `id`, or none.
pub fn slice_key(tir: &TirProgram, s: &RouteSlice) -> Option<&'static str> {
    let scoped = matches!(s.table, TableRef::Entity(e) if tir.entities[e].scope.is_some());
    if s.pk_param.is_some() {
        Some("id")
    } else if scoped && s.scope_binding.is_some() {
        Some("_scope")
    } else {
        None
    }
}

/// The tuple type of one routing effect.
fn effect_ty() -> Type {
    Type::Tuple(vec![
        ("s".into(), Type::Int),
        ("k".into(), Type::Option(Box::new(Type::String))),
        ("e".into(), Type::String),
    ])
}

fn effect(s: usize, k: Expr, e: &str) -> Expr {
    Expr::op(
        effect_ty(),
        Op::MakeTuple,
        vec![
            Expr::lit(Type::Int, Value::Int(s as i64)),
            k,
            Expr::lit(Type::String, Value::Str(e.to_string())),
        ],
    )
}

fn none_key() -> Expr {
    Expr::lit(Type::Option(Box::new(Type::String)), Value::None)
}

fn some_key(e: Expr) -> Expr {
    Expr::op(Type::Option(Box::new(Type::String)), Op::OptSome, vec![e])
}

/// The routing function of table `t` on route `rp`, or `None` when no slice
/// of the route reads it.
pub fn table_routing(tir: &TirProgram, rp: &RoutePlan, t: TableRef) -> Option<TableRouting> {
    let tname = tir.table_name(t);
    let reads = rp
        .slices
        .iter()
        .any(|s| s.table == t || s.maintenance.requery_on().iter().any(|x| x == tname));
    if !reads {
        return None;
    }
    let row_ty = Type::row(t);
    let opt_row = Type::Option(Box::new(row_ty.clone()));
    let list_ty = Type::List(Box::new(effect_ty()));
    let mut b = Builder {
        tir,
        locals: Vec::new(),
        args: Vec::new(),
        arg_locals: Vec::new(),
    };
    let o = b.local("o", opt_row.clone(), false);
    let n = b.local("n", opt_row.clone(), false);
    let out = b.local("out", list_ty.clone(), true);
    let oe = Expr::local(opt_row.clone(), o);
    let ne = Expr::local(opt_row, n);
    let po = payload(oe.clone());
    let pn = payload(ne.clone());
    let push = |v: Expr| Stmt::ListPush {
        local: out,
        value: v,
        owned: true,
    };
    let mut body = vec![Stmt::Let(
        out,
        Expr::op(list_ty.clone(), Op::MakeList, Vec::new()),
    )];
    for (i, s) in rp.slices.iter().enumerate() {
        let no = i + 1;
        if s.requeries_on_own_table() {
            // Re-run by the frame builder on any write to its tables.
            continue;
        }
        if s.table == t {
            let mo = {
                let m = b.predicate(t, slice_predicate(s), &po);
                and(is_some(oe.clone()), m)
            };
            let mn = {
                let m = b.predicate(t, slice_predicate(s), &pn);
                and(is_some(ne.clone()), m)
            };
            let key = slice_key(tir, s);
            let (ko, kn, keq) = match key {
                Some(k) => (
                    some_key(field(&po, k, Type::String)),
                    some_key(field(&pn, k, Type::String)),
                    eq(field(&po, k, Type::String), field(&pn, k, Type::String)),
                ),
                None => (none_key(), none_key(), lit_bool(true)),
            };
            match &s.kind {
                RouteSliceKind::Rows => {
                    body.push(Stmt::If(
                        and(mo.clone(), and(mn.clone(), keq)),
                        vec![push(effect(no, kn.clone(), "update"))],
                        vec![
                            Stmt::If(mo, vec![push(effect(no, ko, "leave"))], Vec::new()),
                            Stmt::If(mn, vec![push(effect(no, kn, "enter"))], Vec::new()),
                        ],
                    ));
                }
                RouteSliceKind::Count { .. } => {
                    // A count changes when a row enters or leaves an instance.
                    body.push(Stmt::If(
                        and(mo.clone(), and(mn.clone(), keq)),
                        Vec::new(),
                        vec![
                            Stmt::If(mo, vec![push(effect(no, ko, "requery"))], Vec::new()),
                            Stmt::If(mn, vec![push(effect(no, kn, "requery"))], Vec::new()),
                        ],
                    ));
                }
                RouteSliceKind::Query { .. } => {
                    unreachable!("a `Query` slice is not routed by row image")
                }
            }
        } else if s.maintenance.requery_on().iter().any(|x| x == tname) {
            body.push(push(effect(no, none_key(), "requery")));
        }
    }
    body.push(Stmt::Return(Some(Expr::local(list_ty.clone(), out))));
    let mut params = vec![o, n];
    params.extend(b.arg_locals.iter().copied());
    let func = Function {
        name: format!("__route_{}_{}", rp.view_name, tname),
        origin: FnOrigin::Def(usize::MAX),
        params,
        locals: b.locals,
        ret: list_ty,
        body,
    };
    Some(TableRouting { func, args: b.args })
}

/// Every synced table a route's routing functions cover, in table order.
pub fn routed_tables(tir: &TirProgram) -> Vec<TableRef> {
    let mut out = Vec::new();
    for i in 0..tir.scopes.len() {
        out.push(TableRef::Scope(i));
    }
    for i in 0..tir.entities.len() {
        let t = TableRef::Entity(i);
        if is_synced(tir, t) {
            out.push(t);
        }
    }
    out
}

/// The columns of a slice's rows a change must differ in to matter: the
/// wire columns, the predicate columns, the key, and the columns the read
/// policy reads (every column when that is not known).
pub fn relevant_cols(tir: &TirProgram, s: &RouteSlice) -> Option<BTreeSet<String>> {
    let mut cols: BTreeSet<String> = s.projected_columns.iter().cloned().collect();
    predicate_cols(slice_predicate(s), &mut cols);
    if let Some(k) = slice_key(tir, s) {
        cols.insert(k.to_string());
    }
    if matches!(s.maintenance, Maintenance::PolicyKeyed { .. }) {
        cols.extend(policy_cols(tir, s.table)?);
    }
    Some(cols)
}

/// The subject columns the read question of `t` reads; `None` when unknown.
pub fn policy_cols(tir: &TirProgram, t: TableRef) -> Option<BTreeSet<String>> {
    let mut tr = crate::policy_sql::Translator::new(tir);
    if let Some(q) = tr.question(t, PolicyAction::Read) {
        return Some(crate::policy_sql::deps(&q).1);
    }
    let m = tr.own_mixed(t, PolicyAction::Read)?;
    let mut cols = m.deps().1?;
    if matches!(t, TableRef::Entity(e) if tir.entities[e].scope.is_some()) {
        cols.insert("_scope".into());
    }
    Some(cols)
}

fn predicate_cols(p: &SqlPredicate, out: &mut BTreeSet<String>) {
    match p {
        SqlPredicate::BoolCol { src: 0, col, .. }
        | SqlPredicate::Eq { src: 0, col, .. }
        | SqlPredicate::Neq { src: 0, col, .. }
        | SqlPredicate::Is { src: 0, col, .. }
        | SqlPredicate::Cmp { src: 0, col, .. }
        | SqlPredicate::In { src: 0, col, .. }
        | SqlPredicate::IsNull(0, col)
        | SqlPredicate::IsNotNull(0, col) => {
            out.insert(col.clone());
        }
        SqlPredicate::And(ps) | SqlPredicate::Or(ps) => {
            for q in ps {
                predicate_cols(q, out);
            }
        }
        _ => {}
    }
}

/// Whether a slice reads tag or component `m` of its rows.
pub fn slice_reads_member(tir: &TirProgram, s: &RouteSlice, m: TableRef) -> bool {
    fn in_predicate(p: &SqlPredicate, m: TableRef) -> bool {
        match p {
            SqlPredicate::HasTag(i) | SqlPredicate::WithoutTag(i) => m == TableRef::Tag(*i),
            SqlPredicate::HasComp(i) | SqlPredicate::WithoutComp(i) => m == TableRef::Component(*i),
            SqlPredicate::And(ps) | SqlPredicate::Or(ps) => ps.iter().any(|q| in_predicate(q, m)),
            _ => false,
        }
    }
    let name = tir.table_name(m);
    s.joined_tags.iter().any(|x| x == name)
        || s.joined_components.iter().any(|(x, _)| x == name)
        || in_predicate(slice_predicate(s), m)
}

/// One write of a body: its table, operation, and assigned columns.
#[derive(Clone, Debug)]
pub struct Write {
    pub table: TableRef,
    pub kind: WriteKind,
    pub cols: Vec<String>,
}

/// The writes of a mutation or server action body, cascades included.
pub fn writes_of(tir: &TirProgram, func: &Function) -> Vec<Write> {
    use crate::nir::Effect;
    let mut out: Vec<Write> = Vec::new();
    crate::plan::visit_exprs(&func.body, &mut |e| match &e.kind {
        ExprKind::Effect(Effect::RowWrite { table, kind, cols }, _) => {
            out.push(Write {
                table: *table,
                kind: *kind,
                cols: cols.clone(),
            });
            if *kind == WriteKind::Delete {
                let mut stack = vec![*table];
                let mut visited = BTreeSet::from([*table]);
                while let Some(t) = stack.pop() {
                    for (child, _) in crate::emit::cascade_children(tir, t) {
                        if visited.insert(child) {
                            out.push(Write {
                                table: child,
                                kind: WriteKind::Delete,
                                cols: Vec::new(),
                            });
                            stack.push(child);
                        }
                    }
                }
            }
        }
        ExprKind::Effect(Effect::EnsureRow { table, .. }, _) => out.push(Write {
            table: *table,
            kind: WriteKind::Insert,
            cols: Vec::new(),
        }),
        _ => {}
    });
    out
}

/// One route slice a body's writes route to.
pub struct PlannedRoute {
    pub path: String,
    pub slice: usize,
    pub name: String,
    pub class: String,
    /// The slice re-runs after the write (one statement).
    pub requery: bool,
    pub frame_wire: Vec<String>,
}

/// Every route slice the writes route to, in route and slice order.
pub fn planned_routes(
    tir: &TirProgram,
    routes: &[RoutePlan],
    writes: &[Write],
) -> Vec<PlannedRoute> {
    let mut out = Vec::new();
    for rp in routes {
        for (i, s) in rp.slices.iter().enumerate() {
            let mut routed = false;
            let mut requery = false;
            let relevant = relevant_cols(tir, s);
            if s.requeries_on_own_table() {
                routed = writes.iter().any(|w| {
                    s.maintenance
                        .requery_on()
                        .iter()
                        .any(|x| x == tir.table_name(w.table))
                });
                requery = routed;
            }
            for w in writes.iter().filter(|_| !s.requeries_on_own_table()) {
                let name = tir.table_name(w.table);
                if s.maintenance.requery_on().iter().any(|x| x == name) {
                    let own = w.table == s.table;
                    let count = matches!(s.kind, RouteSliceKind::Count { .. });
                    if !own || !count || changes_rows(tir, s, w, relevant.as_ref()) {
                        routed = true;
                        requery = true;
                    }
                    continue;
                }
                let owner = match w.table {
                    TableRef::Tag(i) => tir.tags[i].target,
                    TableRef::Component(i) => tir.components[i].target,
                    other => other,
                };
                if owner != s.table || !is_synced(tir, w.table) {
                    continue;
                }
                let hit = match w.table {
                    TableRef::Tag(_) | TableRef::Component(_) => {
                        slice_reads_member(tir, s, w.table)
                    }
                    _ => changes_rows(tir, s, w, relevant.as_ref()),
                };
                if hit {
                    routed = true;
                    if matches!(s.kind, RouteSliceKind::Count { .. }) {
                        requery = true;
                    }
                }
            }
            if routed {
                out.push(PlannedRoute {
                    path: rp.path.clone(),
                    slice: i + 1,
                    name: s.name.clone(),
                    class: s.maintenance.to_string(),
                    requery,
                    frame_wire: s.wire_tuple.clone(),
                });
            }
        }
    }
    out
}

/// Whether a write to a slice's own table can change its rows.
fn changes_rows(
    tir: &TirProgram,
    s: &RouteSlice,
    w: &Write,
    relevant: Option<&BTreeSet<String>>,
) -> bool {
    if w.kind != WriteKind::Update {
        return true;
    }
    let cols = tir.table_columns(s.table);
    let server: Vec<&str> = cols
        .iter()
        .filter(|c| c.modifier == ColumnModifier::Server)
        .map(|c| c.name.as_str())
        .collect();
    if w.cols
        .iter()
        .any(|c| !server.contains(&c.as_str()) && relevant.is_none_or(|r| r.contains(c)))
    {
        return true;
    }
    // Every `UPDATE` also refreshes `stamped` columns on the table.
    cols.iter().any(|c| {
        c.modifier == ColumnModifier::Stamped && relevant.is_none_or(|r| r.contains(&c.name))
    })
}

/// The instance key of slice `s` on the route instance, as JavaScript over
/// `matched.params`, or `None` for an unbound slice.
pub fn instance_key_val(s: &RouteSlice) -> Option<InstanceKey> {
    if let Some(p) = &s.pk_param {
        return Some(InstanceKey::Param(p.clone()));
    }
    match &s.scope_binding {
        Some(SliceScopeBinding::RouteParam { param_name }) => {
            Some(InstanceKey::Param(param_name.clone()))
        }
        Some(SliceScopeBinding::Val { val, .. }) => Some(InstanceKey::Val(val.clone())),
        None => None,
    }
}

/// Where a slice instance's key comes from.
pub enum InstanceKey {
    Param(String),
    Val(SqlVal),
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::nir::RowValue;
    use crate::nir_interp::{Interp, NoEffects};
    use std::path::Path;

    fn block(id: &str, scope: &str, kind: &str) -> Value {
        Value::Row(Box::new(RowValue {
            table: TableRef::Entity(0),
            id: id.into(),
            scope: Some(scope.into()),
            cols: vec![
                ("id".into(), Value::Str(id.into())),
                ("_scope".into(), Value::Str(scope.into())),
                ("order_key".into(), Value::Str("a0".into())),
                ("kind".into(), Value::Str(kind.into())),
                ("text".into(), Value::Str("x".into())),
            ],
            comps: Vec::new(),
            tags: Vec::new(),
        }))
    }

    /// Runs a routing function on two images and returns `(s, k, e)` triples.
    fn route(
        nir: &crate::nir::NirProgram,
        tir: &TirProgram,
        r: &TableRouting,
        o: Option<Value>,
        n: Option<Value>,
        args: Vec<Value>,
    ) -> Vec<(i64, Option<String>, String)> {
        let mut prog = nir.clone();
        prog.functions.push(r.func.clone());
        let f = prog.functions.len() - 1;
        let mut fx = NoEffects;
        let mut it = Interp::new(tir, &prog, &mut fx, 100_000);
        let wrap = |v: Option<Value>| match v {
            Some(v) => Value::Some(Box::new(v)),
            None => Value::None,
        };
        let mut all = vec![wrap(o), wrap(n)];
        all.extend(args);
        let out = it.call(f, all).expect("routing function runs");
        out.list()
            .iter()
            .map(|t| {
                let Value::Record(fs) = t else {
                    panic!("effect tuple")
                };
                let k = match &fs[1] {
                    Value::Some(k) => Some(k.str().to_string()),
                    Value::Str(k) => Some(k.clone()),
                    _ => None,
                };
                (fs[0].int(), k, fs[2].str().to_string())
            })
            .collect()
    }

    fn eff(s: i64, k: Option<&str>, e: &str) -> (i64, Option<String>, String) {
        (s, k.map(str::to_string), e.to_string())
    }

    #[test]
    fn v07_routing_scope_change_delete_and_screenplay_slices() {
        let root = Path::new(env!("CARGO_MANIFEST_DIR"));
        let (tir, rir, _vir, nir) =
            crate::emit::server_plan_tests::compile(&root.join("examples/screenplay.noon"));
        let rp = rir
            .routes
            .iter()
            .find(|r| r.path == "/scripts/:script")
            .unwrap();
        let bt = TableRef::Entity(tir.entity_by_name["Block"]);
        let r = table_routing(&tir, rp, bt).expect("Block routes on /scripts/:script");
        // Moving a row to another scope leaves the old key and enters the new one.
        let got = route(
            &nir,
            &tir,
            &r,
            Some(block("b", "s1", "Action")),
            Some(block("b", "s2", "Action")),
            Vec::new(),
        );
        assert_eq!(
            got,
            vec![eff(2, Some("s1"), "leave"), eff(2, Some("s2"), "enter")]
        );
        // A delete leaves with the old image's key.
        let got = route(
            &nir,
            &tir,
            &r,
            Some(block("b", "s1", "Action")),
            None,
            Vec::new(),
        );
        assert_eq!(got, vec![eff(2, Some("s1"), "leave")]);
        // An update in place.
        let got = route(
            &nir,
            &tir,
            &r,
            Some(block("b", "s1", "Action")),
            Some(block("b", "s1", "Dialogue")),
            Vec::new(),
        );
        assert_eq!(got, vec![eff(2, Some("s1"), "update")]);
        let maint: Vec<String> = rp
            .slices
            .iter()
            .map(|s| s.maintenance.to_string())
            .collect();
        assert_eq!(maint, vec!["keyed (id)", "keyed (_scope)"]);
        let home = rir.routes.iter().find(|r| r.path == "/").unwrap();
        assert_eq!(
            home.slices[0].maintenance.to_string(),
            "keyed, policy point check; requery on write to Membership"
        );
        // A write to Membership re-runs the policy-joined slice of `/`.
        let mt = TableRef::Entity(tir.entity_by_name["Membership"]);
        let r = table_routing(&tir, home, mt).expect("Membership re-runs `/`");
        let got = route(&nir, &tir, &r, None, None, Vec::new());
        assert_eq!(got, vec![eff(1, None, "requery")]);
    }

    /// A slice with a pushed predicate: a new image failing it leaves; a
    /// count re-runs when a row enters or leaves it.
    #[test]
    fn v07_routing_pushed_predicate_leave() {
        let root = Path::new(env!("CARGO_MANIFEST_DIR"));
        let (tir, rir, _vir, nir) =
            crate::emit::server_plan_tests::compile(&root.join("tests/plan/v07_routing.noon"));
        let rp = &rir.routes[0];
        let pt = TableRef::Entity(tir.entity_by_name["Para"]);
        let r = table_routing(&tir, rp, pt).expect("Para routes");
        let para = |kind: &str, note: Option<&str>| {
            Value::Row(Box::new(RowValue {
                table: pt,
                id: "p".into(),
                scope: Some("d".into()),
                cols: vec![
                    ("id".into(), Value::Str("p".into())),
                    ("_scope".into(), Value::Str("d".into())),
                    ("kind".into(), Value::Str(kind.into())),
                    (
                        "note".into(),
                        note.map_or(Value::None, |n| Value::Some(Box::new(Value::Str(n.into())))),
                    ),
                    ("text".into(), Value::Str("t".into())),
                ],
                comps: Vec::new(),
                tags: Vec::new(),
            }))
        };
        let h = Some(para("Heading", None));
        let b = Some(para("Body", None));
        // Slice 2 holds headings; slice 3 counts body paragraphs.
        let got = route(&nir, &tir, &r, h.clone(), b.clone(), Vec::new());
        assert_eq!(
            got,
            vec![eff(2, Some("d"), "leave"), eff(3, Some("d"), "requery")]
        );
        let got = route(&nir, &tir, &r, b.clone(), h.clone(), Vec::new());
        assert_eq!(
            got,
            vec![eff(2, Some("d"), "enter"), eff(3, Some("d"), "requery")]
        );
        let got = route(
            &nir,
            &tir,
            &r,
            h,
            Some(para("Heading", Some("n"))),
            Vec::new(),
        );
        assert_eq!(got, vec![eff(2, Some("d"), "update")]);
        let got = route(&nir, &tir, &r, b, None, Vec::new());
        assert_eq!(got, vec![eff(3, Some("d"), "requery")]);
    }

    #[test]
    fn v08_cyclic_cascade_terminates_and_stamped_server_update_routes() {
        let src = r#"
synced entity A {
  title: String
  stamped updated_at: Instant
  server secret: String = ""
}

policy A {
  allow [Action::Read, Action::Update, Action::Delete] for Public
}

synced entity B {
  a_ref: Id<A>
  c_ref: Id<C>
}

policy B {
  allow [Action::Read, Action::Delete] for Public
}

synced entity C {
  b_ref: Id<B>
}

policy C {
  allow [Action::Read, Action::Delete] for Public
}

query AllA() {
  A.all()
}

route "/" to Home {
  when Route::Loading {
    P("Loading")
  }
  when Route::NotFound {
    P("Missing")
  }
}

view Home {
  as_ = AllA()
  Main {
    as_.each { a =>
      P(a.title)
      match a.updated_at {
        Stamped::Confirmed(t) { P(t.to_s()) }
        Stamped::Pending { P("...") }
      }
    }
  }
}

mutation DropA(a: A) {
  a.despawn!()
}

server action TouchSecret(a: A) -> Unit {
  a.update!(secret: "x")
}

policy TouchSecret {
  allow [Action::Call] for Public
}
"#;
        let prog = crate::parser::parse(crate::source::FileId(0), src).expect("parse");
        let tir = crate::check::check(prog).unwrap_or_else(|e| panic!("check: {e:?}"));
        let vir = crate::vir::build(&tir);
        let nir = crate::nir_lower::lower(&tir, &vir).unwrap_or_else(|e| panic!("lower: {e:?}"));
        let rir = crate::rir::build(&tir);

        // Cyclic cascade A -> B -> C -> B must terminate cleanly in `writes_of`.
        let drop_fn = nir
            .functions
            .iter()
            .find(|f| matches!(f.origin, crate::nir::FnOrigin::Mutation(0)))
            .expect("DropA");
        let ws = writes_of(&tir, drop_fn);
        assert!(ws.iter().any(|w| w.table == TableRef::Entity(1)));
        assert!(ws.iter().any(|w| w.table == TableRef::Entity(2)));

        // Updating only a `server` column on `A` still refreshes `stamped updated_at`,
        // so `changes_rows` must return true for Home's `A` slice.
        let touch_fn = nir
            .functions
            .iter()
            .find(|f| matches!(f.origin, crate::nir::FnOrigin::ServerAction(0)))
            .expect("TouchSecret");
        let touch_ws = writes_of(&tir, touch_fn);
        let slice = &rir.routes[0].slices[0];
        assert!(
            changes_rows(&tir, slice, &touch_ws[0], None),
            "server-only update on a stamped table must be detected by changes_rows"
        );
    }
}
