//! Reference interpreter for pure NIR, static folding, and value printers.
//!
//! The interpreter evaluates NIR with value semantics and named traps. It
//! performs no SQL, clock, RNG, crypto, or DOM work itself: every effect node
//! goes to an [`Effects`] handler, and the folding handler stops at the first
//! one. Folding of user expressions happens only here.

use std::cmp::Ordering;

use crate::diag::Diagnostic;
use crate::nir::*;
use crate::query_codec::QVal;
use crate::tir::TirProgram;

/// Interpreter steps allowed per folded expression.
pub const FOLD_BUDGET: u64 = 100_000;
/// Largest style class table that is folded.
pub const MAX_STYLE_TABLE: usize = 4096;
const MAX_DEPTH: usize = 256;
const MAX_INT: i64 = 9_007_199_254_740_991;

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Stop {
    /// A named trap (`IntOverflow`, `DivByZero`, ...).
    Trap(&'static str),
    /// An effect the handler does not perform.
    Effect,
    /// The step budget or call depth was exhausted.
    Budget,
}

/// Performs effects for the interpreter.
pub trait Effects {
    fn perform(
        &mut self,
        effect: &Effect,
        args: Vec<Value>,
        arg_tys: &[&Type],
        ty: &Type,
    ) -> Result<Value, Stop>;
}

/// The folding handler: every effect stops evaluation.
pub struct NoEffects;

impl Effects for NoEffects {
    fn perform(&mut self, _: &Effect, _: Vec<Value>, _: &[&Type], _: &Type) -> Result<Value, Stop> {
        Err(Stop::Effect)
    }
}

enum Flow {
    Normal,
    Break,
    Next,
    Return(Value),
}

pub struct Interp<'a> {
    pub tir: &'a TirProgram,
    pub prog: &'a NirProgram,
    pub fx: &'a mut dyn Effects,
    pub steps: u64,
    pub budget: u64,
    depth: usize,
}

type Frame = Vec<Option<Value>>;

fn trap<T>(name: &'static str) -> Result<T, Stop> {
    Err(Stop::Trap(name))
}

fn int_check(n: i128) -> Result<Value, Stop> {
    if n > MAX_INT as i128 || n < -(MAX_INT as i128) {
        trap("IntOverflow")
    } else {
        Ok(Value::Int(n as i64))
    }
}

fn float_check(x: f64) -> Result<Value, Stop> {
    if !x.is_finite() {
        trap("NonFiniteFloat")
    } else {
        Ok(Value::Float(if x == 0.0 { 0.0 } else { x }))
    }
}

fn canon(x: f64) -> f64 {
    if x == 0.0 { 0.0 } else { x }
}

fn float_to_int(x: f64) -> Result<Value, Stop> {
    if !x.is_finite() {
        return trap("NonFiniteFloat");
    }
    if x.abs() > MAX_INT as f64 {
        return trap("IntOverflow");
    }
    Ok(Value::Int(x as i64))
}

impl Value {
    pub fn int(&self) -> i64 {
        match self {
            Value::Int(n) => *n,
            other => panic!("expected Int, found {other:?}"),
        }
    }
    pub fn float(&self) -> f64 {
        match self {
            Value::Float(x) => *x,
            other => panic!("expected Float, found {other:?}"),
        }
    }
    pub fn bool(&self) -> bool {
        match self {
            Value::Bool(b) => *b,
            other => panic!("expected Bool, found {other:?}"),
        }
    }
    pub fn str(&self) -> &str {
        match self {
            Value::Str(s) => s,
            other => panic!("expected String, found {other:?}"),
        }
    }
    pub fn list(&self) -> &[Value] {
        match self {
            Value::List(xs) => xs,
            other => panic!("expected list, found {other:?}"),
        }
    }
    pub fn into_list(self) -> Vec<Value> {
        match self {
            Value::List(xs) => xs,
            other => panic!("expected list, found {other:?}"),
        }
    }
    pub fn row(&self) -> &RowValue {
        match self {
            Value::Row(r) => r,
            other => panic!("expected row, found {other:?}"),
        }
    }
}

/// Structural equality on canonical values (rows compare by `id`).
pub fn values_eq(a: &Value, b: &Value) -> bool {
    match (a, b) {
        (Value::Unit, Value::Unit) => true,
        (Value::Int(x), Value::Int(y)) => x == y,
        (Value::Float(x), Value::Float(y)) => x == y,
        (Value::Bool(x), Value::Bool(y)) => x == y,
        (Value::Str(x), Value::Str(y)) => x == y,
        (Value::None, Value::None) | (Value::Pending, Value::Pending) => true,
        (Value::Some(x), Value::Some(y))
        | (Value::Ok(x), Value::Ok(y))
        | (Value::Err(x), Value::Err(y))
        | (Value::Confirmed(x), Value::Confirmed(y)) => values_eq(x, y),
        (Value::List(x), Value::List(y)) | (Value::Record(x), Value::Record(y)) => {
            x.len() == y.len() && x.iter().zip(y).all(|(p, q)| values_eq(p, q))
        }
        (Value::Variant(i, x), Value::Variant(j, y)) => {
            i == j && x.len() == y.len() && x.iter().zip(y).all(|(p, q)| values_eq(p, q))
        }
        (Value::Map(x), Value::Map(y)) => {
            x.len() == y.len()
                && x.iter()
                    .zip(y)
                    .all(|((k1, v1), (k2, v2))| values_eq(k1, k2) && values_eq(v1, v2))
        }
        (Value::Row(x), Value::Row(y)) => x.id == y.id,
        (Value::Regex(x), Value::Regex(y)) => x == y,
        (
            Value::RegexMatch {
                text: t1,
                start: s1,
                end: e1,
                groups: g1,
            },
            Value::RegexMatch {
                text: t2,
                start: s2,
                end: e2,
                groups: g2,
            },
        ) => t1 == t2 && s1 == s2 && e1 == e2 && g1 == g2,
        _ => false,
    }
}

/// Canonical order of map keys and sort keys of type `ty` (unit enums by
/// variant name, strings by code point, `false` before `true`).
pub fn key_cmp(tir: &TirProgram, ty: &Type, a: &Value, b: &Value) -> Ordering {
    match (a, b) {
        (Value::Int(x), Value::Int(y)) => x.cmp(y),
        (Value::Float(x), Value::Float(y)) => x.partial_cmp(y).unwrap_or(Ordering::Equal),
        (Value::Bool(x), Value::Bool(y)) => x.cmp(y),
        (Value::Str(x), Value::Str(y)) => x.cmp(y),
        (Value::Variant(i, _), Value::Variant(j, _)) => {
            let Type::Enum(e) = ty else {
                return i.cmp(j);
            };
            let vs = &tir.enums[*e].variants;
            vs[*i].name.cmp(&vs[*j].name)
        }
        _ => Ordering::Equal,
    }
}

fn str_index_of(s: &str, sub: &str) -> Option<i64> {
    if sub.is_empty() {
        return Some(0);
    }
    s.find(sub).map(|b| s[..b].chars().count() as i64)
}

fn str_slice(s: &str, a: i64, b: i64) -> Result<Value, Stop> {
    let chars: Vec<char> = s.chars().collect();
    if a < 0 || a > b || b as usize > chars.len() {
        return trap("OutOfBounds");
    }
    Ok(Value::Str(chars[a as usize..b as usize].iter().collect()))
}

fn strict_int(s: &str) -> Option<i64> {
    let digits = s.strip_prefix('-').unwrap_or(s);
    if digits.is_empty() || !digits.bytes().all(|b| b.is_ascii_digit()) {
        return None;
    }
    let mut n: i128 = 0;
    for b in digits.bytes() {
        n = n * 10 + (b - b'0') as i128;
        if n > MAX_INT as i128 {
            return None;
        }
    }
    Some(if s.starts_with('-') {
        -(n as i64)
    } else {
        n as i64
    })
}

fn strict_float(s: &str) -> Option<f64> {
    let b = s.as_bytes();
    let mut i = 0;
    if i < b.len() && b[i] == b'-' {
        i += 1;
    }
    let int_start = i;
    while i < b.len() && b[i].is_ascii_digit() {
        i += 1;
    }
    let int_digits = i - int_start;
    if i < b.len() && b[i] == b'.' {
        i += 1;
        let f_start = i;
        while i < b.len() && b[i].is_ascii_digit() {
            i += 1;
        }
        if i == f_start {
            return None;
        }
    } else if int_digits == 0 {
        return None;
    }
    if i < b.len() && (b[i] == b'e' || b[i] == b'E') {
        i += 1;
        if i < b.len() && (b[i] == b'+' || b[i] == b'-') {
            i += 1;
        }
        let e_start = i;
        while i < b.len() && b[i].is_ascii_digit() {
            i += 1;
        }
        if i == e_start {
            return None;
        }
    }
    if i != b.len() {
        return None;
    }
    let text = if int_digits == 0 {
        s.replacen('.', "0.", 1)
    } else {
        s.to_string()
    };
    let x: f64 = text.parse().ok()?;
    if x.is_finite() { Some(canon(x)) } else { None }
}

// ---- PikeVM over a compiled program (same semantics as `pikeMatch`) ----

fn is_ascii_word(cp: u32) -> bool {
    (48..=57).contains(&cp) || (65..=90).contains(&cp) || cp == 95 || (97..=122).contains(&cp)
}

fn pike_match(re: &crate::regex_vm::CompiledRegex, cps: &[u32], start: usize) -> Option<Vec<i64>> {
    use crate::regex_vm::{AssertKind, Inst};
    let insts = &re.insts;
    let nslots = (re.group_count + 1) * 2;
    let mut visited = vec![0u64; insts.len()];
    let mut gen_counter = 0u64;
    let assert_ok = |k: AssertKind, pos: usize| -> bool {
        match k {
            AssertKind::Start => pos == 0,
            AssertKind::End => pos == cps.len(),
            _ => {
                let before = pos > 0 && is_ascii_word(cps[pos - 1]);
                let after = pos < cps.len() && is_ascii_word(cps[pos]);
                if k == AssertKind::WordBoundary {
                    before != after
                } else {
                    before == after
                }
            }
        }
    };
    let add = |list: &mut Vec<(usize, Vec<i64>)>,
               pc0: usize,
               slots0: Vec<i64>,
               pos: usize,
               g: u64,
               visited: &mut Vec<u64>| {
        let mut stack = vec![(pc0, slots0)];
        while let Some((pc, slots)) = stack.pop() {
            if visited[pc] == g {
                continue;
            }
            visited[pc] = g;
            match &insts[pc] {
                Inst::Jmp(t) => stack.push((*t, slots)),
                Inst::Split(a, b) => {
                    stack.push((*b, slots.clone()));
                    stack.push((*a, slots));
                }
                Inst::Save(i) => {
                    let mut ns = slots;
                    ns[*i] = pos as i64;
                    stack.push((pc + 1, ns));
                }
                Inst::Assert(k) => {
                    if assert_ok(*k, pos) {
                        stack.push((pc + 1, slots));
                    }
                }
                _ => list.push((pc, slots)),
            }
        }
    };
    let mut cur: Vec<(usize, Vec<i64>)> = Vec::new();
    gen_counter += 1;
    let mut cur_gen = gen_counter;
    let mut matched: Option<Vec<i64>> = None;
    let mut pos = start;
    while pos <= cps.len() {
        if matched.is_none() {
            add(&mut cur, 0, vec![-1; nslots], pos, cur_gen, &mut visited);
        }
        if cur.is_empty() {
            break;
        }
        let mut next = Vec::new();
        gen_counter += 1;
        let next_gen = gen_counter;
        let has = pos < cps.len();
        let cp = if has { cps[pos] } else { u32::MAX };
        for (pc, slots) in std::mem::take(&mut cur) {
            match &insts[pc] {
                Inst::Match => {
                    matched = Some(slots);
                    break;
                }
                _ if !has => {}
                Inst::Lit(c) if cp == *c => {
                    add(&mut next, pc + 1, slots, pos + 1, next_gen, &mut visited);
                }
                Inst::Any if cp != 10 => {
                    add(&mut next, pc + 1, slots, pos + 1, next_gen, &mut visited);
                }
                Inst::Class { neg, ranges } => {
                    let hit = ranges.iter().any(|(lo, hi)| cp >= *lo && cp <= *hi);
                    if hit != *neg {
                        add(&mut next, pc + 1, slots, pos + 1, next_gen, &mut visited);
                    }
                }
                _ => {}
            }
        }
        cur = next;
        cur_gen = next_gen;
        pos += 1;
    }
    matched
}

fn build_match(chars: &[char], slots: &[i64], groups: usize) -> Value {
    let (s, e) = (slots[0], slots[1]);
    let text: String = chars[s as usize..e as usize].iter().collect();
    let mut gs = Vec::new();
    for g in 1..=groups {
        let (gs0, ge) = (slots[g * 2], slots[g * 2 + 1]);
        gs.push(if gs0 >= 0 && ge >= gs0 {
            Some(chars[gs0 as usize..ge as usize].iter().collect())
        } else {
            None
        });
    }
    Value::RegexMatch {
        text,
        start: s,
        end: e,
        groups: gs,
    }
}

impl<'a> Interp<'a> {
    pub fn new(
        tir: &'a TirProgram,
        prog: &'a NirProgram,
        fx: &'a mut dyn Effects,
        budget: u64,
    ) -> Interp<'a> {
        Interp {
            tir,
            prog,
            fx,
            steps: 0,
            budget,
            depth: 0,
        }
    }

    fn step(&mut self) -> Result<(), Stop> {
        self.steps += 1;
        if self.steps > self.budget {
            Err(Stop::Budget)
        } else {
            Ok(())
        }
    }

    /// Calls function `f` with `args`.
    pub fn call(&mut self, f: FnId, args: Vec<Value>) -> Result<Value, Stop> {
        let func = &self.prog.functions[f];
        if self.depth >= MAX_DEPTH {
            return Err(Stop::Budget);
        }
        self.depth += 1;
        let mut frame: Frame = vec![None; func.locals.len()];
        for (p, v) in func.params.iter().zip(args) {
            frame[*p] = Some(v);
        }
        let r = self.block(&func.body, &mut frame);
        self.depth -= 1;
        match r? {
            Flow::Return(v) => Ok(v),
            _ => Ok(Value::Unit),
        }
    }

    /// Evaluates a closed expression (no locals).
    pub fn eval_closed(&mut self, e: &Expr) -> Result<Value, Stop> {
        let mut frame: Frame = Vec::new();
        self.expr(e, &mut frame)
    }

    fn block(&mut self, stmts: &[Stmt], frame: &mut Frame) -> Result<Flow, Stop> {
        for s in stmts {
            match self.stmt(s, frame)? {
                Flow::Normal => {}
                other => return Ok(other),
            }
        }
        Ok(Flow::Normal)
    }

    fn stmt(&mut self, s: &Stmt, frame: &mut Frame) -> Result<Flow, Stop> {
        self.step()?;
        match s {
            Stmt::Decl(l) => frame[*l] = None,
            Stmt::Let(l, e) | Stmt::Assign(l, e) => {
                let v = self.expr(e, frame)?;
                frame[*l] = Some(v);
            }
            Stmt::If(c, t, f) => {
                let b = self.expr(c, frame)?.bool();
                return self.block(if b { t } else { f }, frame);
            }
            Stmt::Switch {
                subject,
                arms,
                default,
            } => {
                let v = frame[*subject].clone().expect("switch subject");
                for arm in arms {
                    if arm.pats.iter().any(|p| pat_matches(p, &v)) {
                        return self.block(&arm.body, frame);
                    }
                }
                if let Some(d) = default {
                    return self.block(d, frame);
                }
            }
            Stmt::For {
                var, list, body, ..
            } => {
                let xs = self.expr(list, frame)?.into_list();
                for x in xs {
                    frame[*var] = Some(x);
                    match self.block(body, frame)? {
                        Flow::Break => break,
                        Flow::Return(v) => return Ok(Flow::Return(v)),
                        Flow::Normal | Flow::Next => {}
                    }
                    self.step()?;
                }
            }
            Stmt::While(c, body, _) => loop {
                if !self.expr(c, frame)?.bool() {
                    break;
                }
                match self.block(body, frame)? {
                    Flow::Break => break,
                    Flow::Return(v) => return Ok(Flow::Return(v)),
                    Flow::Normal | Flow::Next => {}
                }
                self.step()?;
            },
            Stmt::Break => return Ok(Flow::Break),
            Stmt::Next => return Ok(Flow::Next),
            Stmt::Return(e) => {
                let v = match e {
                    Some(e) => self.expr(e, frame)?,
                    None => Value::Unit,
                };
                return Ok(Flow::Return(v));
            }
            Stmt::ReturnCommit(e) => {
                let v = self.expr(e, frame)?;
                return Ok(Flow::Return(v));
            }
            Stmt::Trap(name) => return trap(name),
            Stmt::Expr(e) => {
                self.expr(e, frame)?;
            }
            Stmt::ListPush { local, value, .. } => {
                let v = self.expr(value, frame)?;
                match frame[*local].as_mut() {
                    Some(Value::List(xs)) => xs.push(v),
                    other => panic!("push on non-list {other:?}"),
                }
            }
            Stmt::MapSet {
                local, key, value, ..
            } => {
                let k = self.expr(key, frame)?;
                let v = self.expr(value, frame)?;
                let kty = key.ty.clone();
                let tir = self.tir;
                match frame[*local].as_mut() {
                    Some(Value::Map(es)) => map_insert(tir, &kty, es, k, v),
                    other => panic!("set on non-map {other:?}"),
                }
            }
            Stmt::MapRemove { local, key, .. } => {
                let k = self.expr(key, frame)?;
                match frame[*local].as_mut() {
                    Some(Value::Map(es)) => es.retain(|(ek, _)| !values_eq(ek, &k)),
                    other => panic!("remove on non-map {other:?}"),
                }
            }
        }
        Ok(Flow::Normal)
    }

    fn expr(&mut self, e: &Expr, frame: &mut Frame) -> Result<Value, Stop> {
        self.step()?;
        match &e.kind {
            ExprKind::Lit(v) => Ok(v.clone()),
            ExprKind::Local(l) => Ok(frame[*l].clone().expect("local read before assignment")),
            ExprKind::ConstRef(i) => match &self.prog.consts[*i].value {
                Some(v) => Ok(v.clone()),
                None => {
                    let init = self.prog.consts[*i].init;
                    self.call(init, Vec::new())
                }
            },
            ExprKind::And(a, b) => {
                if !self.expr(a, frame)?.bool() {
                    return Ok(Value::Bool(false));
                }
                self.expr(b, frame)
            }
            ExprKind::Or(a, b) => {
                if self.expr(a, frame)?.bool() {
                    return Ok(Value::Bool(true));
                }
                self.expr(b, frame)
            }
            ExprKind::Cond(c, t, f) => {
                if self.expr(c, frame)?.bool() {
                    self.expr(t, frame)
                } else {
                    self.expr(f, frame)
                }
            }
            ExprKind::Call(f, args) => {
                let mut vs = Vec::with_capacity(args.len());
                for a in args {
                    vs.push(self.expr(a, frame)?);
                }
                self.call(*f, vs)
            }
            ExprKind::Effect(eff, args) => {
                let mut vs = Vec::with_capacity(args.len());
                for a in args {
                    vs.push(self.expr(a, frame)?);
                }
                let arg_tys: Vec<&Type> = args.iter().map(|a| &a.ty).collect();
                self.fx.perform(eff, vs, &arg_tys, &e.ty)
            }
            ExprKind::Op(op, args) => {
                let mut vs = Vec::with_capacity(args.len());
                for a in args {
                    vs.push(self.expr(a, frame)?);
                }
                self.op(op, vs, &e.ty)
            }
        }
    }

    /// Applies `op` to evaluated operands.
    pub fn op(&mut self, op: &Op, mut a: Vec<Value>, ty: &Type) -> Result<Value, Stop> {
        let tir = self.tir;
        Ok(match op {
            Op::IntAdd => return int_check(a[0].int() as i128 + a[1].int() as i128),
            Op::IntSub => return int_check(a[0].int() as i128 - a[1].int() as i128),
            Op::IntMul => return int_check(a[0].int() as i128 * a[1].int() as i128),
            Op::IntDiv => {
                let (x, y) = (a[0].int(), a[1].int());
                if y == 0 {
                    return trap("DivByZero");
                }
                return int_check((x / y) as i128);
            }
            Op::IntRem => {
                let (x, y) = (a[0].int(), a[1].int());
                if y == 0 {
                    return trap("DivByZero");
                }
                Value::Int(x % y)
            }
            Op::IntNeg => return int_check(-(a[0].int() as i128)),
            Op::IntAbs => Value::Int(a[0].int().abs()),
            Op::IntMin => Value::Int(a[0].int().min(a[1].int())),
            Op::IntMax => Value::Int(a[0].int().max(a[1].int())),
            Op::IntToFloat => Value::Float(canon(a[0].int() as f64)),
            Op::FloatAdd => return float_check(a[0].float() + a[1].float()),
            Op::FloatSub => return float_check(a[0].float() - a[1].float()),
            Op::FloatMul => return float_check(a[0].float() * a[1].float()),
            Op::FloatDiv => return float_check(a[0].float() / a[1].float()),
            Op::FloatRem => return float_check(a[0].float() % a[1].float()),
            Op::FloatNeg => Value::Float(canon(-a[0].float())),
            Op::FloatAbs => Value::Float(canon(a[0].float().abs())),
            Op::FloatMin => {
                let (x, y) = (a[0].float(), a[1].float());
                Value::Float(canon(if x < y { x } else { y }))
            }
            Op::FloatMax => {
                let (x, y) = (a[0].float(), a[1].float());
                Value::Float(canon(if x > y { x } else { y }))
            }
            Op::FloatTrunc => return float_to_int(a[0].float().trunc()),
            Op::FloatFloor => return float_to_int(a[0].float().floor()),
            Op::FloatCeil => return float_to_int(a[0].float().ceil()),
            Op::FloatRound => return float_to_int(a[0].float().round()),
            Op::Not => Value::Bool(!a[0].bool()),
            Op::Cmp(kind, cmp) => {
                let ord = match kind {
                    CmpKind::Int => a[0].int().cmp(&a[1].int()),
                    CmpKind::Str => a[0].str().cmp(a[1].str()),
                    CmpKind::Float => {
                        let (x, y) = (a[0].float(), a[1].float());
                        x.partial_cmp(&y).unwrap_or(Ordering::Equal)
                    }
                };
                Value::Bool(match cmp {
                    CmpOp::Lt => ord == Ordering::Less,
                    CmpOp::Le => ord != Ordering::Greater,
                    CmpOp::Gt => ord == Ordering::Greater,
                    CmpOp::Ge => ord != Ordering::Less,
                })
            }
            Op::Eq(_) => Value::Bool(values_eq(&a[0], &a[1])),
            Op::Ne(_) => Value::Bool(!values_eq(&a[0], &a[1])),
            Op::ToText(k) => Value::Str(to_text(tir, *k, &a[0])),
            Op::StrConcat => {
                let mut s = String::new();
                for v in &a {
                    s.push_str(v.str());
                }
                Value::Str(s)
            }
            Op::StrLen => Value::Int(a[0].str().chars().count() as i64),
            Op::StrSlice => return str_slice(a[0].str(), a[1].int(), a[2].int()),
            Op::StrIndexOf => match str_index_of(a[0].str(), a[1].str()) {
                Some(i) => Value::Some(Box::new(Value::Int(i))),
                None => Value::None,
            },
            Op::StrContains => Value::Bool(a[0].str().contains(a[1].str())),
            Op::StrStartsWith => Value::Bool(a[0].str().starts_with(a[1].str())),
            Op::StrEndsWith => Value::Bool(a[0].str().ends_with(a[1].str())),
            Op::StrSplit => {
                let (s, sep) = (a[0].str(), a[1].str());
                let parts: Vec<Value> = if sep.is_empty() {
                    s.chars().map(|c| Value::Str(c.to_string())).collect()
                } else {
                    s.split(sep).map(|p| Value::Str(p.to_string())).collect()
                };
                Value::List(parts)
            }
            Op::StrReplace => {
                let (s, from, to) = (a[0].str(), a[1].str(), a[2].str());
                if from.is_empty() {
                    if s.is_empty() {
                        Value::Str(to.to_string())
                    } else {
                        let parts: Vec<String> = s.chars().map(|c| c.to_string()).collect();
                        Value::Str(format!("{to}{}{to}", parts.join(to)))
                    }
                } else {
                    Value::Str(s.replace(from, to))
                }
            }
            Op::StrLower => Value::Str(crate::case_map::to_lower(a[0].str())),
            Op::StrUpper => Value::Str(crate::case_map::to_upper(a[0].str())),
            Op::StrTrim => Value::Str(crate::case_map::trim(a[0].str()).to_string()),
            Op::StrParseInt => match strict_int(a[0].str()) {
                Some(n) => Value::Some(Box::new(Value::Int(if n == 0 { 0 } else { n }))),
                None => Value::None,
            },
            Op::StrParseFloat => match strict_float(a[0].str()) {
                Some(x) => Value::Some(Box::new(Value::Float(x))),
                None => Value::None,
            },
            Op::ListJoin => {
                let sep = a[1].str().to_string();
                let parts: Vec<&str> = a[0].list().iter().map(Value::str).collect();
                Value::Str(parts.join(&sep))
            }
            Op::OptSome => Value::Some(Box::new(a.pop().unwrap())),
            Op::OptIsSome => Value::Bool(matches!(a[0], Value::Some(_))),
            Op::OptPayload => match a.pop().unwrap() {
                Value::Some(v) => *v,
                other => panic!("payload of {other:?}"),
            },
            Op::ResultOk => Value::Ok(Box::new(a.pop().unwrap())),
            Op::ResultErr => Value::Err(Box::new(a.pop().unwrap())),
            Op::ResultPayload => match a.pop().unwrap() {
                Value::Ok(v) | Value::Err(v) => *v,
                other => panic!("payload of {other:?}"),
            },
            Op::StampedPending => Value::Pending,
            Op::StampedConfirmed => Value::Confirmed(Box::new(a.pop().unwrap())),
            Op::StampedPayload => match a.pop().unwrap() {
                Value::Confirmed(v) => *v,
                other => panic!("payload of {other:?}"),
            },
            Op::MakeTuple | Op::MakeStruct(_) => Value::Record(a),
            Op::TupleField(i) | Op::StructField(_, i) => match a.pop().unwrap() {
                Value::Record(mut fs) => fs.swap_remove(*i),
                other => panic!("field of {other:?}"),
            },
            Op::MakeVariant(_, v) => Value::Variant(*v, a),
            Op::VariantField(_, _, f) => match a.pop().unwrap() {
                Value::Variant(_, mut fs) => fs.swap_remove(*f),
                other => panic!("variant field of {other:?}"),
            },
            Op::RowField(name) => {
                if name == "entity_id"
                    && matches!(a[0].row().table, crate::tir::TableRef::Component(_))
                {
                    a[0].row()
                        .col("entity_id")
                        .cloned()
                        .unwrap_or_else(|| Value::Str(a[0].row().id.clone()))
                } else {
                    a[0].row().col(name).cloned().unwrap_or(Value::None)
                }
            }
            Op::RowStamped(name) => match a[0].row().col(name) {
                None | Some(Value::None) => Value::Pending,
                Some(Value::Some(v)) => Value::Confirmed(v.clone()),
                Some(v) => Value::Confirmed(Box::new(v.clone())),
            },
            Op::RowId => Value::Str(a[0].row().id.clone()),
            Op::RowScope => Value::Str(a[0].row().scope.clone().unwrap_or_default()),
            Op::MakeList => Value::List(a),
            Op::ListLen => Value::Int(a[0].list().len() as i64),
            Op::ListGet => {
                let i = a[1].int();
                let xs = a.swap_remove(0).into_list();
                if i < 0 || i as usize >= xs.len() {
                    return trap("OutOfBounds");
                }
                xs.into_iter().nth(i as usize).unwrap()
            }
            Op::ListSlice => {
                let (s, e) = (a[1].int(), a[2].int());
                let xs = a[0].list();
                if s < 0 || s > e || e as usize > xs.len() {
                    return trap("OutOfBounds");
                }
                Value::List(xs[s as usize..e as usize].to_vec())
            }
            Op::ListDistinct => {
                let mut out: Vec<Value> = Vec::new();
                for x in a[0].list() {
                    if !out.iter().any(|y| values_eq(x, y)) {
                        out.push(x.clone());
                    }
                }
                Value::List(out)
            }
            Op::ListFirst => match a[0].list().first() {
                Some(v) => Value::Some(Box::new(v.clone())),
                None => Value::None,
            },
            Op::ListLast => match a[0].list().last() {
                Some(v) => Value::Some(Box::new(v.clone())),
                None => Value::None,
            },
            Op::ListContains(_) => Value::Bool(a[0].list().iter().any(|x| values_eq(x, &a[1]))),
            Op::ListSortByKeys { key, nulls_first } => {
                let desc = a[2].bool();
                let keys = a.swap_remove(1).into_list();
                let items = a.swap_remove(0).into_list();
                self.steps += items.len() as u64;
                let mut idx: Vec<usize> = (0..items.len()).collect();
                let key_of = |v: &Value| -> Option<Value> {
                    match v {
                        Value::None => None,
                        Value::Some(x) => Some((**x).clone()),
                        other => Some(other.clone()),
                    }
                };
                let ks: Vec<Option<Value>> = keys.iter().map(key_of).collect();
                idx.sort_by(|&i, &j| match (&ks[i], &ks[j]) {
                    (None, None) => Ordering::Equal,
                    (None, _) => {
                        if *nulls_first {
                            Ordering::Less
                        } else {
                            Ordering::Greater
                        }
                    }
                    (_, None) => {
                        if *nulls_first {
                            Ordering::Greater
                        } else {
                            Ordering::Less
                        }
                    }
                    (Some(x), Some(y)) => {
                        let c = key_cmp(tir, key, x, y);
                        if desc { c.reverse() } else { c }
                    }
                });
                let mut items: Vec<Option<Value>> = items.into_iter().map(Some).collect();
                Value::List(idx.into_iter().map(|i| items[i].take().unwrap()).collect())
            }
            Op::ListSortMulti(specs) => {
                let keys: Vec<Vec<Option<Value>>> = a[1..]
                    .iter()
                    .map(|l| {
                        l.list()
                            .iter()
                            .map(|v| match v {
                                Value::None => None,
                                Value::Some(x) => Some((**x).clone()),
                                other => Some(other.clone()),
                            })
                            .collect()
                    })
                    .collect();
                let items = a.swap_remove(0).into_list();
                self.steps += items.len() as u64;
                let mut idx: Vec<usize> = (0..items.len()).collect();
                idx.sort_by(|&i, &j| {
                    for (k, spec) in specs.iter().enumerate() {
                        let c = match (&keys[k][i], &keys[k][j]) {
                            (None, None) => Ordering::Equal,
                            (None, _) if spec.nulls_first => Ordering::Less,
                            (None, _) => Ordering::Greater,
                            (_, None) if spec.nulls_first => Ordering::Greater,
                            (_, None) => Ordering::Less,
                            (Some(x), Some(y)) => {
                                let c = key_cmp(tir, &spec.ty, x, y);
                                if spec.desc { c.reverse() } else { c }
                            }
                        };
                        if c != Ordering::Equal {
                            return c;
                        }
                    }
                    Ordering::Equal
                });
                let mut items: Vec<Option<Value>> = items.into_iter().map(Some).collect();
                Value::List(idx.into_iter().map(|i| items[i].take().unwrap()).collect())
            }
            Op::CheckLimit | Op::CheckOffset => {
                if a[0].int() < 0 {
                    return trap(if *op == Op::CheckLimit {
                        "InvalidLimit"
                    } else {
                        "InvalidOffset"
                    });
                }
                a.pop().unwrap()
            }
            Op::ListGroupByKeys => {
                let kty = match ty {
                    Type::Map(k, _) => (**k).clone(),
                    _ => Type::String,
                };
                let keys = a.swap_remove(1).into_list();
                let items = a.swap_remove(0).into_list();
                let mut es: Vec<(Value, Value)> = Vec::new();
                for (k, item) in keys.into_iter().zip(items) {
                    match es.binary_search_by(|(ek, _)| key_cmp(tir, &kty, ek, &k)) {
                        Ok(i) => match &mut es[i].1 {
                            Value::List(xs) => xs.push(item),
                            _ => unreachable!(),
                        },
                        Err(i) => es.insert(i, (k, Value::List(vec![item]))),
                    }
                }
                Value::Map(es)
            }
            Op::MapEmpty => Value::Map(Vec::new()),
            Op::MapGet => {
                let Value::Map(es) = &a[0] else { panic!("map") };
                match es.iter().find(|(k, _)| values_eq(k, &a[1])) {
                    Some((_, v)) => Value::Some(Box::new(v.clone())),
                    None => Value::None,
                }
            }
            Op::MapHas => {
                let Value::Map(es) = &a[0] else { panic!("map") };
                Value::Bool(es.iter().any(|(k, _)| values_eq(k, &a[1])))
            }
            Op::MapLen => {
                let Value::Map(es) = &a[0] else { panic!("map") };
                Value::Int(es.len() as i64)
            }
            Op::MapKeys | Op::MapValues | Op::MapEntries => {
                let Value::Map(es) = a.pop().unwrap() else {
                    panic!("map")
                };
                Value::List(
                    es.into_iter()
                        .map(|(k, v)| match op {
                            Op::MapKeys => k,
                            Op::MapValues => v,
                            _ => Value::Record(vec![k, v]),
                        })
                        .collect(),
                )
            }
            Op::OrderKeyFirst => Value::Str(crate::order_key::first()),
            Op::OrderKeyAfter => ok_result(crate::order_key::after(a[0].str()))?,
            Op::OrderKeyBefore => ok_result(crate::order_key::before(a[0].str()))?,
            Op::OrderKeyBetween => ok_result(crate::order_key::between(a[0].str(), a[1].str()))?,
            Op::RegexProgram(i) => Value::Regex(*i),
            Op::RegexTest | Op::RegexFind | Op::RegexFindAll | Op::RegexReplace => {
                let Value::Regex(i) = a[0] else {
                    panic!("regex")
                };
                let re = tir.compiled_regexes.values().nth(i).expect("regex program");
                let chars: Vec<char> = a[1].str().chars().collect();
                let cps: Vec<u32> = chars.iter().map(|c| *c as u32).collect();
                self.steps += cps.len() as u64;
                match op {
                    Op::RegexTest => Value::Bool(pike_match(re, &cps, 0).is_some()),
                    Op::RegexFind => match pike_match(re, &cps, 0) {
                        Some(sl) => Value::Some(Box::new(build_match(&chars, &sl, re.group_count))),
                        None => Value::None,
                    },
                    Op::RegexFindAll => {
                        let mut out = Vec::new();
                        let mut pos = 0;
                        while pos <= cps.len() {
                            let Some(sl) = pike_match(re, &cps, pos) else {
                                break;
                            };
                            let (s, e) = (sl[0], sl[1]);
                            out.push(build_match(&chars, &sl, re.group_count));
                            pos = if e > s { e as usize } else { s as usize + 1 };
                        }
                        Value::List(out)
                    }
                    _ => {
                        let with = a[2].str().to_string();
                        let mut out = String::new();
                        let mut last = 0usize;
                        let mut pos = 0usize;
                        while pos <= cps.len() {
                            let Some(sl) = pike_match(re, &cps, pos) else {
                                break;
                            };
                            let (s, e) = (sl[0] as usize, sl[1] as usize);
                            if s > last {
                                out.extend(&chars[last..s]);
                            }
                            out.push_str(&with);
                            last = e;
                            pos = if e > s { e } else { s + 1 };
                        }
                        if last < chars.len() {
                            out.extend(&chars[last..]);
                        }
                        Value::Str(out)
                    }
                }
            }
            Op::MatchText | Op::MatchStart | Op::MatchEnd | Op::MatchGroup => {
                let Value::RegexMatch {
                    text,
                    start,
                    end,
                    groups,
                } = &a[0]
                else {
                    panic!("regex match")
                };
                match op {
                    Op::MatchText => Value::Str(text.clone()),
                    Op::MatchStart => Value::Int(*start),
                    Op::MatchEnd => Value::Int(*end),
                    _ => {
                        let i = a[1].int();
                        if i < 1 || i as usize > groups.len() {
                            Value::None
                        } else {
                            match &groups[i as usize - 1] {
                                Some(g) => Value::Some(Box::new(Value::Str(g.clone()))),
                                None => Value::None,
                            }
                        }
                    }
                }
            }
            Op::RouteUrl(r) => {
                use crate::query_codec::{format_query, format_scalar, percent_encode};
                let route = &tir.routes[*r];
                let arg_by_name: std::collections::HashMap<&str, QVal> = route
                    .params
                    .iter()
                    .zip(&a)
                    .map(|((pn, _), v)| (pn.as_str(), route_qval(v)))
                    .collect();
                let mut url = String::new();
                for (i, seg) in route.path.split('/').filter(|s| !s.is_empty()).enumerate() {
                    url.push('/');
                    if let Some(pp) = seg.strip_prefix(':') {
                        let ty = &route.params.iter().find(|(n, _)| n == pp).unwrap().1;
                        let (scalar, _) = crate::check::route_scalar(tir, ty);
                        let enc =
                            percent_encode(format_scalar(&scalar, &arg_by_name[pp]).as_bytes());
                        if enc.is_empty() || enc == "." || enc == ".." || (i == 0 && enc == "_noon")
                        {
                            return Err(Stop::Trap("InvalidRoute"));
                        }
                        url.push_str(&enc);
                    } else {
                        url.push_str(&percent_encode(seg.as_bytes()));
                    }
                }
                if url.is_empty() {
                    url.push('/');
                }
                let schema = crate::check::route_query_schema(tir, &route.query);
                let vals: Vec<QVal> = route
                    .query
                    .iter()
                    .map(|q| arg_by_name[q.name.as_str()].clone())
                    .collect();
                url.push_str(&format_query(&schema, &vals));
                Value::Str(url)
            }
            Op::InstantToMs => a.pop().unwrap(),
            // The viewer is the signed-in user's row.
            Op::ViewerId => Value::Str(a[0].row().id.clone()),
            Op::ViewerField(name) => a[0].row().col(name).cloned().unwrap_or(Value::None),
        })
    }
}

/// The codec value of a route argument: a row is its id, a unit `enum` value
/// its variant index, and `Some(v)` the value of `v`.
fn route_qval(v: &Value) -> QVal {
    match v {
        Value::Str(s) => QVal::Str(s.clone()),
        Value::Int(n) => QVal::Int(*n),
        Value::Bool(b) => QVal::Bool(*b),
        Value::Variant(i, _) => QVal::Enum(*i),
        Value::Row(r) => QVal::Str(r.id.clone()),
        Value::Some(x) => route_qval(x),
        _ => QVal::None,
    }
}

fn ok_result(r: Result<String, crate::order_key::OrderKeyTrap>) -> Result<Value, Stop> {
    match r {
        Ok(s) => Ok(Value::Str(s)),
        Err(t) => Err(Stop::Trap(t.name())),
    }
}

fn map_insert(tir: &TirProgram, kty: &Type, es: &mut Vec<(Value, Value)>, k: Value, v: Value) {
    match es.binary_search_by(|(ek, _)| key_cmp(tir, kty, ek, &k)) {
        Ok(i) => es[i].1 = v,
        Err(i) => es.insert(i, (k, v)),
    }
}

fn pat_matches(p: &Pat, v: &Value) -> bool {
    match (p, v) {
        (Pat::Wildcard, _) => true,
        (Pat::Bool(b), Value::Bool(x)) => b == x,
        (Pat::Int(n), Value::Int(x)) => n == x,
        (Pat::Str(s), Value::Str(x)) => s == x,
        (Pat::None, Value::None) => true,
        (Pat::Some, Value::Some(_)) => true,
        (Pat::Ok, Value::Ok(_)) => true,
        (Pat::Err, Value::Err(_)) => true,
        (Pat::Variant(i), Value::Variant(j, _)) => i == j,
        (Pat::Pending, Value::Pending) => true,
        (Pat::Confirmed, Value::Confirmed(_)) => true,
        _ => false,
    }
}

/// Text of a printable value.
pub fn to_text(tir: &TirProgram, k: TextKind, v: &Value) -> String {
    match (k, v) {
        (TextKind::Int, Value::Int(n)) => crate::num_fmt::int_to_string(*n),
        (TextKind::Float, Value::Float(x)) => crate::num_fmt::number_to_string(*x),
        (TextKind::Bool, Value::Bool(b)) => b.to_string(),
        (TextKind::UnitEnum(e), Value::Variant(i, _)) => tir.enums[e].variants[*i].name.clone(),
        (_, Value::Str(s)) => s.clone(),
        (_, Value::Row(r)) => r.id.clone(),
        (_, other) => panic!("no text for {other:?}"),
    }
}

/// Writes `s` as a JSON string literal.
pub fn json_string(s: &str) -> String {
    let mut out = String::with_capacity(s.len() + 2);
    out.push('"');
    for c in s.chars() {
        match c {
            '"' => out.push_str("\\\""),
            '\\' => out.push_str("\\\\"),
            '\n' => out.push_str("\\n"),
            '\r' => out.push_str("\\r"),
            '\t' => out.push_str("\\t"),
            '\u{8}' => out.push_str("\\b"),
            '\u{c}' => out.push_str("\\f"),
            c if (c as u32) < 0x20 => out.push_str(&format!("\\u{:04x}", c as u32)),
            c => out.push(c),
        }
    }
    out.push('"');
    out
}

/// The runtime comparator kind of a map key type.
pub fn map_key_kind(ty: &Type) -> &'static str {
    match ty {
        Type::Int | Type::Instant => "num",
        Type::Bool => "bool",
        _ => "str",
    }
}

/// Prints `v` of type `ty` as a JS expression that evaluates to a fresh value
/// of the runtime representation, or `None` when the type has no literal form.
pub fn js_literal(tir: &TirProgram, ty: &Type, v: &Value) -> Option<String> {
    Some(match (ty, v) {
        (_, Value::Unit) => "null".into(),
        (Type::Float, Value::Float(x)) => crate::num_fmt::number_to_string(*x),
        (_, Value::Int(n)) => crate::num_fmt::int_to_string(*n),
        (_, Value::Bool(b)) => b.to_string(),
        (_, Value::Str(s)) => json_string(s),
        (Type::Option(_), Value::None) => "null".into(),
        (Type::Option(inner), Value::Some(x)) => js_literal(tir, inner, x)?,
        (Type::Result(ok, err), Value::Ok(x) | Value::Err(x)) => {
            let (tag, t) = if matches!(v, Value::Ok(_)) {
                ("Ok", ok)
            } else {
                ("Error", err)
            };
            format!(
                "({{ __tag: \"{tag}\", value: {} }})",
                js_literal(tir, t, x)?
            )
        }
        (Type::Stamped(_), Value::Pending) => "({ __tag: \"Pending\" })".into(),
        (Type::Stamped(inner), Value::Confirmed(x)) => {
            format!(
                "({{ __tag: \"Confirmed\", value: {} }})",
                js_literal(tir, inner, x)?
            )
        }
        (Type::List(elem), Value::List(xs)) => {
            let parts: Option<Vec<String>> = xs.iter().map(|x| js_literal(tir, elem, x)).collect();
            format!("[{}]", parts?.join(", "))
        }
        (Type::Map(k, val), Value::Map(es)) => {
            let mut parts = Vec::new();
            for (ek, ev) in es {
                parts.push(format!(
                    "[{}, {}]",
                    js_literal(tir, k, ek)?,
                    js_literal(tir, val, ev)?
                ));
            }
            format!(
                "NoonMap.fromEntries({:?}, [{}])",
                map_key_kind(k),
                parts.join(", ")
            )
        }
        (Type::Tuple(fs), Value::Record(xs)) => {
            let mut parts = Vec::new();
            for ((n, t), x) in fs.iter().zip(xs) {
                parts.push(format!("{n}: {}", js_literal(tir, t, x)?));
            }
            format!("({{ {} }})", parts.join(", "))
        }
        (Type::Struct(s), Value::Record(xs)) => {
            let mut parts = Vec::new();
            for ((n, t, _), x) in tir.structs[*s].fields.iter().zip(xs) {
                parts.push(format!(
                    "{n}: {}",
                    js_literal(tir, &crate::nir_lower::nir_type(t), x)?
                ));
            }
            format!("({{ {} }})", parts.join(", "))
        }
        (Type::Enum(e), Value::Variant(i, xs)) => {
            let info = &tir.enums[*e];
            let var = &info.variants[*i];
            if info.is_unit {
                json_string(&var.name)
            } else {
                let mut parts = vec![format!("__tag: {}", json_string(&var.name))];
                for ((n, t, _), x) in var.fields.iter().zip(xs) {
                    parts.push(format!(
                        "{n}: {}",
                        js_literal(tir, &crate::nir_lower::nir_type(t), x)?
                    ));
                }
                format!("({{ {} }})", parts.join(", "))
            }
        }
        _ => return None,
    })
}

/// True when a folded value of `ty` may replace an expression.
fn foldable_type(ty: &Type) -> bool {
    match ty {
        Type::Row { .. } | Type::RegexMatch | Type::Regex | Type::Viewer | Type::Never => false,
        Type::Option(t) | Type::List(t) | Type::Stamped(t) => foldable_type(t),
        Type::Result(a, b) | Type::Map(a, b) => foldable_type(a) && foldable_type(b),
        Type::Tuple(fs) => fs.iter().all(|(_, t)| foldable_type(t)),
        _ => true,
    }
}

fn scalar_type(ty: &Type) -> bool {
    matches!(
        ty,
        Type::Int
            | Type::Float
            | Type::Bool
            | Type::String
            | Type::Instant
            | Type::OrderKey
            | Type::Id(_)
    )
}

fn trap_hint(name: &str) -> &'static str {
    match name {
        "DivByZero" => "make the divisor nonzero",
        "IntOverflow" => "keep the result within ±9007199254740991",
        "NonFiniteFloat" => "keep the result finite",
        "OutOfBounds" => "keep the index within bounds",
        "InvalidOrderKeyRange" | "InvalidOrderKey" => "pass keys in increasing order",
        _ => "change the expression so it cannot trap",
    }
}

/// Evaluates every constant, folds constant subexpressions in every function,
/// and resolves style class strings and tables.
pub fn fold_program(tir: &TirProgram, prog: &mut NirProgram) -> Result<(), Vec<Diagnostic>> {
    let mut errors = Vec::new();
    let const_spans: std::collections::HashMap<&str, crate::source::Span> = tir
        .ast
        .items
        .iter()
        .filter_map(|item| match &item.kind {
            crate::ast::ItemKind::Const(c) => Some((c.name.name.as_str(), c.value.span)),
            _ => None,
        })
        .collect();
    let order: Vec<usize> = tir.const_order.clone();
    for c_idx in order {
        let Some(pos) = prog
            .consts
            .iter()
            .position(|c| c.name == tir.consts[c_idx].name)
        else {
            continue;
        };
        let init = prog.consts[pos].init;
        let r = {
            let mut fx = NoEffects;
            let mut it = Interp::new(tir, prog, &mut fx, FOLD_BUDGET);
            it.call(init, Vec::new())
        };
        match r {
            Ok(v) => {
                if foldable_type(&prog.consts[pos].ty)
                    && js_literal(tir, &prog.consts[pos].ty, &v).is_some()
                {
                    prog.consts[pos].value = Some(v);
                }
            }
            Err(Stop::Trap(name)) => {
                let cname = &prog.consts[pos].name;
                let span = const_spans[cname.as_str()];
                errors.push(
                    Diagnostic::new(format!("constant `{cname}` traps with `{name}`"), span)
                        .label(trap_hint(name)),
                );
            }
            Err(_) => {}
        }
    }
    if !errors.is_empty() {
        return Err(errors);
    }

    for f in 0..prog.functions.len() {
        let fold_consts = !matches!(prog.functions[f].origin, crate::nir::FnOrigin::Predicate(_))
            && !prog.rule_fns.values().any(|&id| id == f);
        let mut body = std::mem::take(&mut prog.functions[f].body);
        fold_stmts(tir, prog, &mut body, fold_consts);
        prog.functions[f].body = body;
    }

    for s in 0..prog.styles.len() {
        let func = prog.styles[s].func;
        let ptys: Vec<Type> = prog.functions[func]
            .params
            .iter()
            .map(|p| prog.functions[func].locals[*p].ty.clone())
            .collect();
        let mut radices = Vec::new();
        for t in &ptys {
            match t {
                Type::Bool => radices.push(2),
                Type::Enum(e) if tir.enums[*e].is_unit => {
                    radices.push(tir.enums[*e].variants.len())
                }
                _ => {
                    radices.clear();
                    radices.push(0);
                    break;
                }
            }
        }
        let total: usize = radices.iter().product();
        if total == 0 || total > MAX_STYLE_TABLE {
            continue;
        }
        let mut table = Vec::with_capacity(total);
        let mut ok = true;
        for n in 0..total {
            let mut args = vec![Value::Unit; ptys.len()];
            let mut rest = n;
            for i in (0..ptys.len()).rev() {
                let d = rest % radices[i];
                rest /= radices[i];
                args[i] = match ptys[i] {
                    Type::Bool => Value::Bool(d == 1),
                    _ => Value::Variant(d, Vec::new()),
                };
            }
            let mut fx = NoEffects;
            let mut it = Interp::new(tir, prog, &mut fx, FOLD_BUDGET);
            match it.call(func, args) {
                Ok(Value::Str(s)) => table.push(s),
                _ => {
                    ok = false;
                    break;
                }
            }
        }
        if ok {
            prog.styles[s].classes = if ptys.is_empty() {
                StyleClasses::Fixed(table.pop().unwrap())
            } else {
                StyleClasses::Table(table)
            };
        }
    }
    Ok(())
}

/// Folds the constant subexpressions of a function that is not part of `prog`.
pub fn fold_function(tir: &TirProgram, prog: &NirProgram, f: &mut Function) {
    fold_stmts(tir, prog, &mut f.body, true);
}

fn fold_stmts(tir: &TirProgram, prog: &NirProgram, stmts: &mut [Stmt], fold_consts: bool) {
    for s in stmts {
        match s {
            Stmt::Decl(_) | Stmt::Break | Stmt::Next | Stmt::Trap(_) => {}
            Stmt::Let(_, e)
            | Stmt::Assign(_, e)
            | Stmt::Expr(e)
            | Stmt::ListPush { value: e, .. } => fold_expr(tir, prog, e, fold_consts),
            Stmt::Return(e) => {
                if let Some(e) = e {
                    fold_expr(tir, prog, e, fold_consts);
                }
            }
            Stmt::ReturnCommit(e) => fold_expr(tir, prog, e, fold_consts),
            Stmt::If(c, t, f) => {
                fold_expr(tir, prog, c, fold_consts);
                fold_stmts(tir, prog, t, fold_consts);
                fold_stmts(tir, prog, f, fold_consts);
            }
            Stmt::Switch { arms, default, .. } => {
                for a in arms {
                    fold_stmts(tir, prog, &mut a.body, fold_consts);
                }
                if let Some(d) = default {
                    fold_stmts(tir, prog, d, fold_consts);
                }
            }
            Stmt::For { list, body, .. } => {
                fold_expr(tir, prog, list, fold_consts);
                fold_stmts(tir, prog, body, fold_consts);
            }
            Stmt::While(c, body, _) => {
                fold_expr(tir, prog, c, fold_consts);
                fold_stmts(tir, prog, body, fold_consts);
            }
            Stmt::MapSet { key, value, .. } => {
                fold_expr(tir, prog, key, fold_consts);
                fold_expr(tir, prog, value, fold_consts);
            }
            Stmt::MapRemove { key, .. } => fold_expr(tir, prog, key, fold_consts),
        }
    }
}

/// Folds `e` bottom-up: a pure node whose operands are all literals is
/// replaced by the interpreter's result when evaluation succeeds within
/// budget and the result has a literal form.
fn fold_expr(tir: &TirProgram, prog: &NirProgram, e: &mut Expr, fold_consts: bool) {
    let all_lit = match &mut e.kind {
        ExprKind::Lit(_) | ExprKind::Local(_) => return,
        ExprKind::ConstRef(i) => {
            if fold_consts
                && scalar_type(&e.ty)
                && let Some(v) = &prog.consts[*i].value
            {
                e.kind = ExprKind::Lit(v.clone());
            }
            return;
        }
        ExprKind::Effect(_, args) => {
            for a in args.iter_mut() {
                fold_expr(tir, prog, a, fold_consts);
            }
            return;
        }
        ExprKind::Op(Op::RegexProgram(_) | Op::MapEmpty | Op::MakeList, args)
            if args.is_empty() =>
        {
            return;
        }
        ExprKind::Op(_, args) | ExprKind::Call(_, args) => {
            for a in args.iter_mut() {
                fold_expr(tir, prog, a, fold_consts);
            }
            args.iter().all(|a| a.as_lit().is_some())
        }
        ExprKind::And(a, b) | ExprKind::Or(a, b) => {
            fold_expr(tir, prog, a, fold_consts);
            fold_expr(tir, prog, b, fold_consts);
            a.as_lit().is_some() && b.as_lit().is_some()
        }
        ExprKind::Cond(c, t, f) => {
            fold_expr(tir, prog, c, fold_consts);
            fold_expr(tir, prog, t, fold_consts);
            fold_expr(tir, prog, f, fold_consts);
            c.as_lit().is_some() && t.as_lit().is_some() && f.as_lit().is_some()
        }
    };
    if !all_lit || !foldable_type(&e.ty) {
        return;
    }
    let mut fx = NoEffects;
    let mut it = Interp::new(tir, prog, &mut fx, FOLD_BUDGET);
    if let Ok(v) = it.eval_closed(e)
        && js_literal(tir, &e.ty, &v).is_some()
    {
        e.kind = ExprKind::Lit(v);
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::source::FileId;

    fn lower_src(src: &str) -> Result<(TirProgram, NirProgram), Vec<Diagnostic>> {
        let prog = crate::parser::parse(FileId(0), src).expect("parse");
        let tir = crate::check::check(prog).unwrap_or_else(|e| panic!("{e:?}"));
        let vir = crate::vir::build(&tir);
        let nir = crate::nir_lower::lower(&tir, &vir)?;
        Ok((tir, nir))
    }

    fn const_literal(src: &str, name: &str) -> String {
        let (tir, nir) = lower_src(src).unwrap_or_else(|e| panic!("{e:?}"));
        let c = nir
            .consts
            .iter()
            .find(|c| c.name == name)
            .expect("constant");
        js_literal(&tir, &c.ty, c.value.as_ref().expect("folded")).expect("literal")
    }

    #[test]
    fn folds_constants_through_the_interpreter() {
        let src = "AA = 7 * 6\nBB = \"#{AA} #{1.5e-7} #{-0.0}\"\nCC = [1, 2].map { x => x * 10 }\nDD = \"ΑΣ\".to_lower()\nEE = Some(3).map { x => x + 1 }\n";
        assert_eq!(const_literal(src, "AA"), "42");
        assert_eq!(const_literal(src, "BB"), "\"42 1.5e-7 0\"");
        assert_eq!(const_literal(src, "CC"), "[10, 20]");
        assert_eq!(const_literal(src, "DD"), "\"ας\"");
        assert_eq!(const_literal(src, "EE"), "4");
    }

    #[test]
    fn constant_traps_are_errors() {
        for (src, trap) in [
            ("BAD = 10 / 0\n", "DivByZero"),
            ("BAD = 9007199254740991 + 1\n", "IntOverflow"),
            ("BAD = 1e308 * 10.0\n", "NonFiniteFloat"),
            ("BAD = [1][3]\n", "OutOfBounds"),
        ] {
            let errs = lower_src(src).err().expect("trap error");
            assert_eq!(
                errs[0].message,
                format!("constant `BAD` traps with `{trap}`")
            );
        }
    }

    #[test]
    fn strict_parsers_and_json_strings() {
        assert_eq!(strict_int("-0"), Some(0));
        assert_eq!(strict_int("9007199254740992"), None);
        assert_eq!(strict_int("1e3"), None);
        assert_eq!(strict_float(".5"), Some(0.5));
        assert_eq!(strict_float("-.5e1"), Some(-5.0));
        assert_eq!(strict_float("5."), None);
        assert_eq!(strict_float("1e400"), None);
        assert_eq!(json_string("a\"\\\n\u{1}"), "\"a\\\"\\\\\\n\\u0001\"");
    }
}
