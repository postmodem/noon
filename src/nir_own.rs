//! Ownership: decides which list pushes and map updates may mutate their
//! local's container in place.
//!
//! NIR values have value semantics; the JS printers represent lists and maps
//! as mutable objects. An update on a local mutates in place (`owned`) when
//! no other holder can observe the container: it is not reachable from a
//! parameter (the caller's argument), a constant, or a value read through an
//! effect, it has not been handed to an effect, and no other local that is
//! live afterwards may reach it. Otherwise the local first takes a copy,
//! which it then owns.
//!
//! The analysis is a forward may-points-to pass over abstract container
//! objects (one per allocation site, one per parameter, one for everything
//! external) with a backward liveness pass. A `def` call shares its result
//! with an argument only when the callee may return (part of) that
//! parameter, which is inferred interprocedurally.

use std::collections::{BTreeMap, BTreeSet, HashMap};

use crate::nir::*;
use crate::tir::TirProgram;

/// What a function's result may contain besides fresh containers.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct RetShare {
    /// Parameters whose containers the result may contain.
    pub params: Vec<bool>,
    /// The result may contain a constant or a value read through an effect.
    pub external: bool,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
enum Obj {
    /// Containers from outside the function: constants and effect results.
    Ext,
    /// The containers of parameter `i`.
    Param(usize),
    /// Containers allocated at a site (an expression or statement address
    /// plus a sub-index).
    Alloc(usize, u8),
}

impl Obj {
    fn external(self) -> bool {
        matches!(self, Obj::Ext | Obj::Param(_))
    }
}

type Objs = BTreeSet<Obj>;

#[derive(Clone, Debug, Default, PartialEq)]
struct State {
    pts: BTreeMap<LocalId, Objs>,
    contains: BTreeMap<Obj, Objs>,
    escaped: Objs,
}

impl State {
    fn join(&mut self, other: &State) {
        for (l, os) in &other.pts {
            self.pts.entry(*l).or_default().extend(os.iter().copied());
        }
        for (o, os) in &other.contains {
            self.contains
                .entry(*o)
                .or_default()
                .extend(os.iter().copied());
        }
        self.escaped.extend(other.escaped.iter().copied());
    }

    fn pts(&self, l: LocalId) -> Objs {
        self.pts.get(&l).cloned().unwrap_or_default()
    }

    fn contents(&self, os: &Objs) -> Objs {
        let mut out = Objs::new();
        for o in os {
            match o {
                Obj::Ext | Obj::Param(_) => {
                    out.insert(*o);
                }
                _ => {}
            }
            if let Some(cs) = self.contains.get(o) {
                out.extend(cs.iter().copied());
            }
        }
        out
    }

    /// `os` and every container reachable from them.
    fn reach(&self, os: &Objs) -> Objs {
        let mut out = os.clone();
        let mut work: Vec<Obj> = os.iter().copied().collect();
        while let Some(o) = work.pop() {
            if let Some(cs) = self.contains.get(&o) {
                for c in cs {
                    if out.insert(*c) {
                        work.push(*c);
                    }
                }
            }
        }
        out
    }

    fn add_contents(&mut self, os: &Objs, inner: &Objs) {
        if inner.is_empty() {
            return;
        }
        for o in os {
            self.contains
                .entry(*o)
                .or_default()
                .extend(inner.iter().copied());
        }
    }
}

/// Whether values of `ty` may hold a list or map.
fn has_container(tir: &TirProgram, ty: &Type) -> bool {
    fn go(tir: &TirProgram, ty: &Type, seen: &mut Vec<(bool, usize)>) -> bool {
        match ty {
            Type::List(_) | Type::Map(..) => true,
            Type::Option(t) | Type::Stamped(t) => go(tir, t, seen),
            Type::Result(a, b) => go(tir, a, seen) || go(tir, b, seen),
            Type::Tuple(fs) => fs.iter().any(|(_, t)| go(tir, t, seen)),
            Type::Struct(i) => {
                if seen.contains(&(true, *i)) {
                    return false;
                }
                seen.push((true, *i));
                tir.structs[*i]
                    .fields
                    .iter()
                    .any(|(_, t, _)| go(tir, &crate::nir_lower::nir_type(t), seen))
            }
            Type::Enum(i) => {
                if seen.contains(&(false, *i)) {
                    return false;
                }
                seen.push((false, *i));
                tir.enums[*i].variants.iter().any(|v| {
                    v.fields
                        .iter()
                        .any(|(_, t, _)| go(tir, &crate::nir_lower::nir_type(t), seen))
                })
            }
            _ => false,
        }
    }
    go(tir, ty, &mut Vec::new())
}

fn site(e: &Expr) -> usize {
    e as *const Expr as usize
}

fn stmt_site(s: &Stmt) -> usize {
    s as *const Stmt as usize
}

/// Locals an expression reads.
fn uses(e: &Expr, out: &mut BTreeSet<LocalId>) {
    match &e.kind {
        ExprKind::Lit(_) | ExprKind::ConstRef(_) => {}
        ExprKind::Local(l) => {
            out.insert(*l);
        }
        ExprKind::Op(_, a) | ExprKind::Call(_, a) => a.iter().for_each(|x| uses(x, out)),
        ExprKind::Effect(eff, a) => {
            if let Effect::RelQuery { env, .. } = eff {
                out.extend(env.iter().copied());
            }
            a.iter().for_each(|x| uses(x, out));
        }
        ExprKind::And(a, b) | ExprKind::Or(a, b) => {
            uses(a, out);
            uses(b, out);
        }
        ExprKind::Cond(a, b, c) => {
            uses(a, out);
            uses(b, out);
            uses(c, out);
        }
    }
}

type Live = BTreeSet<LocalId>;

/// Backward liveness; records the locals live after each container update.
struct Liveness {
    after: HashMap<usize, Live>,
    loops: Vec<(Live, Live)>,
}

impl Liveness {
    /// Locals live before `stmts` given the locals live after them.
    fn block(&mut self, stmts: &[Stmt], live_after: &Live) -> Live {
        let mut live = live_after.clone();
        for s in stmts.iter().rev() {
            live = self.stmt(s, &live);
        }
        live
    }

    fn stmt(&mut self, s: &Stmt, after: &Live) -> Live {
        let mut live = after.clone();
        match s {
            Stmt::Decl(l) => {
                live.remove(l);
            }
            Stmt::Let(l, e) | Stmt::Assign(l, e) => {
                live.remove(l);
                uses(e, &mut live);
            }
            Stmt::Expr(e) => uses(e, &mut live),
            Stmt::Return(e) => {
                live.clear();
                if let Some(e) = e {
                    uses(e, &mut live);
                }
            }
            Stmt::ReturnCommit(e) => {
                live.clear();
                uses(e, &mut live);
            }
            Stmt::Trap(_) => live.clear(),
            Stmt::Break => live = self.loops.last().map(|l| l.0.clone()).unwrap_or_default(),
            Stmt::Next => live = self.loops.last().map(|l| l.1.clone()).unwrap_or_default(),
            Stmt::If(c, t, f) => {
                let mut lt = self.block(t, after);
                lt.extend(self.block(f, after));
                uses(c, &mut lt);
                live = lt;
            }
            Stmt::Switch {
                subject,
                arms,
                default,
            } => {
                let mut l = match default {
                    Some(d) => self.block(d, after),
                    None => after.clone(),
                };
                for a in arms {
                    l.extend(self.block(&a.body, after));
                }
                l.insert(*subject);
                live = l;
            }
            Stmt::For {
                var, list, body, ..
            } => {
                let mut head = after.clone();
                loop {
                    self.loops.push((after.clone(), head.clone()));
                    let mut b = self.block(body, &head);
                    self.loops.pop();
                    b.remove(var);
                    let mut next = after.clone();
                    next.extend(b);
                    if next == head {
                        break;
                    }
                    head = next;
                }
                live = head;
                uses(list, &mut live);
            }
            Stmt::While(c, body, _) => {
                let mut head = after.clone();
                uses(c, &mut head);
                loop {
                    self.loops.push((after.clone(), head.clone()));
                    let b = self.block(body, &head);
                    self.loops.pop();
                    let mut next = after.clone();
                    next.extend(b);
                    uses(c, &mut next);
                    if next == head {
                        break;
                    }
                    head = next;
                }
                live = head;
            }
            Stmt::ListPush { local, value, .. } => {
                self.after
                    .entry(stmt_site(s))
                    .or_default()
                    .extend(after.iter().copied());
                live.insert(*local);
                uses(value, &mut live);
            }
            Stmt::MapSet {
                local, key, value, ..
            } => {
                self.after
                    .entry(stmt_site(s))
                    .or_default()
                    .extend(after.iter().copied());
                live.insert(*local);
                uses(key, &mut live);
                uses(value, &mut live);
            }
            Stmt::MapRemove { local, key, .. } => {
                self.after
                    .entry(stmt_site(s))
                    .or_default()
                    .extend(after.iter().copied());
                live.insert(*local);
                uses(key, &mut live);
            }
        }
        live
    }
}

/// The forward points-to pass over one function.
struct Flow<'a> {
    tir: &'a TirProgram,
    summaries: &'a HashMap<FnId, RetShare>,
    func: &'a Function,
    live_after: HashMap<usize, Live>,
    /// Per update statement: whether it may mutate in place.
    owned: HashMap<usize, bool>,
    /// Join of the states at every `return`.
    ret: Objs,
    ret_state: State,
    loops: Vec<(Option<State>, Option<State>)>,
    /// The lists that enclosing `for` loops iterate.
    held: Vec<Objs>,
}

impl Flow<'_> {
    fn eval(&self, e: &Expr, st: &mut State) -> Objs {
        let tir = self.tir;
        let container = has_container(tir, &e.ty);
        match &e.kind {
            ExprKind::Lit(_) => {
                if container {
                    [Obj::Alloc(site(e), 0)].into()
                } else {
                    Objs::new()
                }
            }
            ExprKind::Local(l) => {
                if container {
                    st.pts(*l)
                } else {
                    Objs::new()
                }
            }
            ExprKind::ConstRef(_) => {
                if container {
                    [Obj::Ext].into()
                } else {
                    Objs::new()
                }
            }
            ExprKind::And(a, b) | ExprKind::Or(a, b) => {
                self.eval(a, st);
                self.eval(b, st);
                Objs::new()
            }
            ExprKind::Cond(c, t, f) => {
                self.eval(c, st);
                let mut os = self.eval(t, st);
                os.extend(self.eval(f, st));
                os
            }
            ExprKind::Effect(_, args) => {
                for a in args {
                    let os = self.eval(a, st);
                    let r = st.reach(&os);
                    st.escaped.extend(r);
                }
                if container {
                    [Obj::Ext].into()
                } else {
                    Objs::new()
                }
            }
            ExprKind::Call(f, args) => {
                let arg_objs: Vec<Objs> = args.iter().map(|a| self.eval(a, st)).collect();
                if !container {
                    return Objs::new();
                }
                let fresh = Obj::Alloc(site(e), 0);
                let mut out: Objs = [fresh].into();
                let conservative = RetShare {
                    params: vec![true; args.len()],
                    external: true,
                };
                let sum = self.summaries.get(f).unwrap_or(&conservative);
                for (i, os) in arg_objs.iter().enumerate() {
                    if sum.params.get(i).copied().unwrap_or(true) {
                        out.extend(st.reach(os));
                    }
                }
                if sum.external {
                    out.insert(Obj::Ext);
                }
                out
            }
            ExprKind::Op(op, args) => {
                let a: Vec<Objs> = args.iter().map(|x| self.eval(x, st)).collect();
                if !container {
                    return Objs::new();
                }
                let fresh = |i: u8| Obj::Alloc(site(e), i);
                match op {
                    // `Option` is its payload or null in JS.
                    Op::OptSome | Op::OptPayload => a[0].clone(),
                    Op::MakeList
                    | Op::MakeTuple
                    | Op::MakeStruct(_)
                    | Op::MakeVariant(..)
                    | Op::ResultOk
                    | Op::ResultErr
                    | Op::StampedConfirmed => {
                        let o: Objs = [fresh(0)].into();
                        let inner: Objs = a.iter().flatten().copied().collect();
                        st.add_contents(&o, &inner);
                        o
                    }
                    Op::MapEmpty | Op::StampedPending | Op::StrSplit | Op::RegexFindAll => {
                        [fresh(0)].into()
                    }
                    Op::ResultPayload
                    | Op::StampedPayload
                    | Op::TupleField(_)
                    | Op::StructField(..)
                    | Op::VariantField(..)
                    | Op::ListGet
                    | Op::ListFirst
                    | Op::ListLast
                    | Op::MapGet => st.contents(&a[0]),
                    Op::ListSlice
                    | Op::ListDistinct
                    | Op::ListSortByKeys { .. }
                    | Op::MapValues => {
                        let o: Objs = [fresh(0)].into();
                        let inner = st.contents(&a[0]);
                        st.add_contents(&o, &inner);
                        o
                    }
                    Op::MapEntries | Op::ListGroupByKeys => {
                        let outer: Objs = [fresh(0)].into();
                        let mid: Objs = [fresh(1)].into();
                        let inner = st.contents(&a[0]);
                        st.add_contents(&mid, &inner);
                        st.add_contents(&outer, &mid);
                        outer
                    }
                    _ => {
                        let mut out: Objs = [fresh(0)].into();
                        for os in &a {
                            out.extend(st.reach(os));
                        }
                        out
                    }
                }
            }
        }
    }

    /// Decides an update of `local` and applies the copy it needs.
    fn update(&mut self, s: &Stmt, local: LocalId, st: &mut State) {
        let objs = st.pts(local);
        let live = self
            .live_after
            .get(&stmt_site(s))
            .cloned()
            .unwrap_or_default();
        let mut shared = objs.is_empty();
        for o in &objs {
            if o.external() || st.escaped.contains(o) {
                shared = true;
                break;
            }
        }
        if !shared {
            for h in &self.held {
                let r = st.reach(h);
                if objs.iter().any(|o| r.contains(o)) {
                    shared = true;
                }
            }
        }
        if !shared {
            for y in &live {
                if *y == local || !has_container(self.tir, &self.func.locals[*y].ty) {
                    continue;
                }
                let r = st.reach(&st.pts(*y));
                if objs.iter().any(|o| r.contains(o)) {
                    shared = true;
                    break;
                }
            }
        }
        let prev = self.owned.get(&stmt_site(s)).copied().unwrap_or(true);
        self.owned.insert(stmt_site(s), prev && !shared);
        if shared {
            let copy = Obj::Alloc(stmt_site(s), 0);
            let inner = st.contents(&objs);
            let c: Objs = [copy].into();
            st.add_contents(&c, &inner);
            st.pts.insert(local, c);
        }
    }

    /// Runs `stmts`; `None` when no path falls through.
    fn block(&mut self, stmts: &[Stmt], mut st: State) -> Option<State> {
        for s in stmts {
            st = self.stmt(s, st)?;
        }
        Some(st)
    }

    fn join_into(slot: &mut Option<State>, st: State) {
        match slot {
            Some(s) => s.join(&st),
            None => *slot = Some(st),
        }
    }

    fn stmt(&mut self, s: &Stmt, mut st: State) -> Option<State> {
        match s {
            Stmt::Decl(l) => {
                st.pts.remove(l);
            }
            Stmt::Let(l, e) | Stmt::Assign(l, e) => {
                let os = self.eval(e, &mut st);
                st.pts.insert(*l, os);
            }
            Stmt::Expr(e) => {
                self.eval(e, &mut st);
            }
            Stmt::Return(e) => {
                if let Some(e) = e {
                    let os = self.eval(e, &mut st);
                    let r = st.reach(&os);
                    self.ret.extend(r);
                }
                self.ret_state.join(&st);
                return None;
            }
            Stmt::ReturnCommit(e) => {
                let os = self.eval(e, &mut st);
                let r = st.reach(&os);
                self.ret.extend(r);
                self.ret_state.join(&st);
                return None;
            }
            Stmt::Trap(_) => return None,
            Stmt::Break => {
                if let Some(l) = self.loops.last_mut() {
                    Self::join_into(&mut l.0, st);
                }
                return None;
            }
            Stmt::Next => {
                if let Some(l) = self.loops.last_mut() {
                    Self::join_into(&mut l.1, st);
                }
                return None;
            }
            Stmt::If(c, t, f) => {
                self.eval(c, &mut st);
                let a = self.block(t, st.clone());
                let b = self.block(f, st);
                return match (a, b) {
                    (Some(mut a), Some(b)) => {
                        a.join(&b);
                        Some(a)
                    }
                    (a, b) => a.or(b),
                };
            }
            Stmt::Switch { arms, default, .. } => {
                let mut out: Option<State> = None;
                for a in arms {
                    if let Some(x) = self.block(&a.body, st.clone()) {
                        Self::join_into(&mut out, x);
                    }
                }
                match default {
                    Some(d) => {
                        if let Some(x) = self.block(d, st) {
                            Self::join_into(&mut out, x);
                        }
                    }
                    None => Self::join_into(&mut out, st),
                }
                return out;
            }
            Stmt::For {
                var, list, body, ..
            } => {
                let lo = self.eval(list, &mut st);
                let entry = st;
                let mut head = entry.clone();
                loop {
                    self.loops.push((None, None));
                    let mut it = head.clone();
                    let elems = it.contents(&lo);
                    it.pts.insert(*var, elems);
                    // The loop's iterator holds the list while the body runs.
                    self.held.push(lo.clone());
                    let end = self.block(body, it);
                    self.held.pop();
                    let (brk, nxt) = self.loops.pop().unwrap();
                    let mut next = entry.clone();
                    next.join(&head);
                    if let Some(e) = end {
                        next.join(&e);
                    }
                    if let Some(n) = nxt {
                        next.join(&n);
                    }
                    if next == head {
                        if let Some(b) = brk {
                            head.join(&b);
                        }
                        return Some(head);
                    }
                    head = next;
                }
            }
            Stmt::While(c, body, _) => {
                let entry = st;
                let mut head = entry.clone();
                loop {
                    self.loops.push((None, None));
                    let mut it = head.clone();
                    self.eval(c, &mut it);
                    let end = self.block(body, it);
                    let (brk, nxt) = self.loops.pop().unwrap();
                    let mut next = entry.clone();
                    next.join(&head);
                    if let Some(e) = end {
                        next.join(&e);
                    }
                    if let Some(n) = nxt {
                        next.join(&n);
                    }
                    if next == head {
                        self.eval(c, &mut head);
                        if let Some(b) = brk {
                            head.join(&b);
                        }
                        return Some(head);
                    }
                    head = next;
                }
            }
            Stmt::ListPush { local, value, .. } => {
                let vo = self.eval(value, &mut st);
                self.update(s, *local, &mut st);
                let lo = st.pts(*local);
                st.add_contents(&lo, &vo);
            }
            Stmt::MapSet {
                local, key, value, ..
            } => {
                self.eval(key, &mut st);
                let vo = self.eval(value, &mut st);
                self.update(s, *local, &mut st);
                let lo = st.pts(*local);
                st.add_contents(&lo, &vo);
            }
            Stmt::MapRemove { local, key, .. } => {
                self.eval(key, &mut st);
                self.update(s, *local, &mut st);
            }
        }
        Some(st)
    }
}

/// Runs the analysis over `func`: its update decisions by statement address
/// and what its result shares with its parameters.
fn analyze(
    tir: &TirProgram,
    summaries: &HashMap<FnId, RetShare>,
    func: &Function,
) -> (HashMap<usize, bool>, RetShare) {
    let mut lv = Liveness {
        after: HashMap::new(),
        loops: Vec::new(),
    };
    lv.block(&func.body, &Live::new());
    let mut flow = Flow {
        tir,
        summaries,
        func,
        live_after: lv.after,
        owned: HashMap::new(),
        ret: Objs::new(),
        ret_state: State::default(),
        loops: Vec::new(),
        held: Vec::new(),
    };
    let mut st = State::default();
    for (i, p) in func.params.iter().enumerate() {
        if has_container(tir, &func.locals[*p].ty) {
            st.pts.insert(*p, [Obj::Param(i)].into());
        }
    }
    flow.block(&func.body, st);
    let ret = flow.ret_state.reach(&flow.ret);
    let share = RetShare {
        params: (0..func.params.len())
            .map(|i| ret.contains(&Obj::Param(i)))
            .collect(),
        external: ret.contains(&Obj::Ext),
    };
    (flow.owned, share)
}

fn apply(stmts: &mut [Stmt], owned: &HashMap<usize, bool>, copied: &mut BTreeSet<LocalId>) {
    for s in stmts.iter_mut() {
        let key = stmt_site(s);
        match s {
            Stmt::If(_, t, f) => {
                apply(t, owned, copied);
                apply(f, owned, copied);
            }
            Stmt::Switch { arms, default, .. } => {
                for a in arms {
                    apply(&mut a.body, owned, copied);
                }
                if let Some(d) = default {
                    apply(d, owned, copied);
                }
            }
            Stmt::For { body, .. } | Stmt::While(_, body, _) => apply(body, owned, copied),
            Stmt::ListPush {
                local, owned: o, ..
            }
            | Stmt::MapSet {
                local, owned: o, ..
            }
            | Stmt::MapRemove {
                local, owned: o, ..
            } => {
                *o = owned.get(&key).copied().unwrap_or(false);
                if !*o {
                    copied.insert(*local);
                }
            }
            _ => {}
        }
    }
}

/// Sets `owned` on every update in `func`; a local that takes a copy becomes mutable.
pub fn run(tir: &TirProgram, prog: &NirProgram, func: &mut Function) {
    let (owned, _) = analyze(tir, &prog.ret_shares, func);
    let mut copied = BTreeSet::new();
    apply(&mut func.body, &owned, &mut copied);
    for l in copied {
        func.locals[l].mutable = true;
    }
}

/// Infers what every `def` result shares with its parameters, then decides
/// every update in `prog`.
pub fn run_program(tir: &TirProgram, prog: &mut NirProgram) {
    let defs: Vec<FnId> = prog.def_fns.values().copied().collect();
    let mut summaries: HashMap<FnId, RetShare> = HashMap::new();
    for &f in &defs {
        let func = &prog.functions[f];
        let stub = matches!(func.body.as_slice(), [Stmt::Trap(_)]);
        summaries.insert(
            f,
            RetShare {
                params: vec![stub; func.params.len()],
                external: stub,
            },
        );
    }
    loop {
        let mut changed = false;
        for &f in &defs {
            let func = &prog.functions[f];
            if matches!(func.body.as_slice(), [Stmt::Trap(_)]) {
                continue;
            }
            let (_, share) = analyze(tir, &summaries, func);
            if summaries[&f] != share {
                summaries.insert(f, share);
                changed = true;
            }
        }
        if !changed {
            break;
        }
    }
    prog.ret_shares = summaries;
    for f in 0..prog.functions.len() {
        let mut func = std::mem::replace(
            &mut prog.functions[f],
            Function {
                name: String::new(),
                origin: FnOrigin::Fragment,
                params: Vec::new(),
                locals: Vec::new(),
                ret: Type::Unit,
                body: Vec::new(),
            },
        );
        run(tir, prog, &mut func);
        prog.functions[f] = func;
    }
}
