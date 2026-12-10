//! Interpreter-vs-JS differential harness.
//!
//! For every `def`, `client def`, compute derive, style, relational derive
//! evaluator (its stages over given source rows), and policy rule function
//! (a rule's condition over the viewer, the target row, and a server
//! action's arguments), the harness draws seeded random arguments, evaluates
//! the function in the NIR interpreter, and records the result (or trap name)
//! and every effect the function performed, with the answers the scripted
//! world gave. The emitted `harness.mjs` runs the emitted JS of the same
//! functions on the same arguments against a mock store or host that replays
//! those answers (predicate calls and server tag and component reads
//! included), and compares results and effect logs.

use super::js::{EmitSide, JsEmitter};
use super::nir_js::FxCtx;
use crate::ast;
use crate::ast::ColumnModifier;
use crate::nir::*;
use crate::nir_interp::{Effects, Interp, Stop, json_string, key_cmp, map_key_kind};
use crate::nir_lower::nir_type;
use crate::rir::RirProgram;
use crate::tir::{PolicyTarget, TableRef, TirProgram, Ty};
use crate::vir::VirProgram;

/// Interpreter steps allowed per harness case.
const CASE_BUDGET: u64 = 1_000_000;

/// SplitMix64.
pub struct Rng(u64);

impl Rng {
    pub fn new(seed: u64) -> Rng {
        Rng(seed)
    }

    pub fn next(&mut self) -> u64 {
        self.0 = self.0.wrapping_add(0x9E37_79B9_7F4A_7C15);
        let mut z = self.0;
        z = (z ^ (z >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94D0_49BB_1331_11EB);
        z ^ (z >> 31)
    }

    pub fn below(&mut self, n: u64) -> u64 {
        self.next() % n
    }

    fn pick<'a, T>(&mut self, xs: &'a [T]) -> &'a T {
        &xs[self.below(xs.len() as u64) as usize]
    }
}

const MAX_INT: i64 = 9_007_199_254_740_991;
const CHARS: &[char] = &[
    'a', 'b', 'Z', ' ', '0', '9', '-', '.', 'é', 'ß', 'Σ', 'ς', 'İ', 'ǅ', '😀', '𖺠', '\u{3000}',
    '\u{feff}', '\u{85}', '\t', '\n', '"', '\\', '<', '&',
];
const ORDER_KEYS: &[&str] = &[
    "a0", "a1", "a0V", "az", "b00", "Zz", "Z0", "9", "0", "z", "A", "a",
];

/// Draws random values of NIR types.
pub struct Gen<'a> {
    pub tir: &'a TirProgram,
    pub rng: Rng,
}

impl Gen<'_> {
    fn int(&mut self) -> i64 {
        match self.rng.below(10) {
            0 => *self.rng.pick(&[MAX_INT, -MAX_INT, MAX_INT - 1, 0, 1, -1]),
            1 | 2 => (self.rng.next() % (2 * MAX_INT as u64 + 1)) as i64 - MAX_INT,
            3..=5 => (self.rng.below(2_000_001) as i64) - 1_000_000,
            _ => (self.rng.below(41) as i64) - 20,
        }
    }

    fn float(&mut self) -> f64 {
        let x = match self.rng.below(10) {
            0 => {
                let f = f64::from_bits(self.rng.next());
                if f.is_finite() { f } else { 1.5 }
            }
            1 => *self.rng.pick(&[
                0.0,
                0.5,
                -0.5,
                1e21,
                1e-7,
                1.7976931348623157e308,
                5e-324,
                2.5,
                -2.5,
            ]),
            2..=4 => {
                let m = (self.rng.below(2_000_001) as f64 - 1_000_000.0) / 1000.0;
                let e = self.rng.below(41) as i32 - 20;
                m * 10f64.powi(e)
            }
            _ => (self.rng.below(81) as f64 - 40.0) / 4.0,
        };
        if x == 0.0 { 0.0 } else { x }
    }

    fn string(&mut self) -> String {
        let n = self.rng.below(7);
        (0..n).map(|_| *self.rng.pick(CHARS)).collect()
    }

    fn id(&mut self, prefix: &str) -> String {
        format!("{prefix}-{}", self.rng.below(3))
    }

    pub fn value(&mut self, ty: &Type, depth: usize) -> Value {
        match ty {
            Type::Unit => Value::Unit,
            Type::Int => Value::Int(self.int()),
            Type::Instant => Value::Int(self.rng.below(2_000_000_000_000) as i64),
            Type::Float => Value::Float(self.float()),
            Type::Bool => Value::Bool(self.rng.below(2) == 1),
            Type::String | Type::Route => Value::Str(self.string()),
            Type::Id(t) => {
                Value::Str(self.id(&crate::rir::sql_table_name(self.tir.table_name(*t))))
            }
            Type::OrderKey => {
                if self.rng.below(5) == 0 {
                    const B62: &[u8] =
                        b"0123456789ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz";
                    let n = 1 + self.rng.below(4);
                    Value::Str((0..n).map(|_| *self.rng.pick(B62) as char).collect())
                } else {
                    Value::Str(self.rng.pick(ORDER_KEYS).to_string())
                }
            }
            Type::Option(inner) => {
                if self.rng.below(4) == 0 {
                    Value::None
                } else {
                    Value::Some(Box::new(self.value(inner, depth + 1)))
                }
            }
            Type::Result(ok, err) => {
                if self.rng.below(2) == 0 {
                    Value::Ok(Box::new(self.value(ok, depth + 1)))
                } else {
                    Value::Err(Box::new(self.value(err, depth + 1)))
                }
            }
            Type::Stamped(inner) => {
                if self.rng.below(4) == 0 {
                    Value::Pending
                } else {
                    Value::Confirmed(Box::new(self.value(inner, depth + 1)))
                }
            }
            Type::List(inner) => {
                let n = if depth > 2 {
                    self.rng.below(2)
                } else {
                    self.rng.below(5)
                };
                Value::List((0..n).map(|_| self.value(inner, depth + 1)).collect())
            }
            Type::Map(k, v) => {
                let n = if depth > 2 {
                    self.rng.below(2)
                } else {
                    self.rng.below(5)
                };
                let mut es: Vec<(Value, Value)> = Vec::new();
                for _ in 0..n {
                    let key = self.value(k, depth + 1);
                    let val = self.value(v, depth + 1);
                    match es.binary_search_by(|(ek, _)| key_cmp(self.tir, k, ek, &key)) {
                        Ok(i) => es[i].1 = val,
                        Err(i) => es.insert(i, (key, val)),
                    }
                }
                Value::Map(es)
            }
            Type::Tuple(fs) => {
                Value::Record(fs.iter().map(|(_, t)| self.value(t, depth + 1)).collect())
            }
            Type::Struct(s) => {
                let tys: Vec<Type> = self.tir.structs[*s]
                    .fields
                    .iter()
                    .map(|(_, t, _)| nir_type(t))
                    .collect();
                Value::Record(tys.iter().map(|t| self.value(t, depth + 1)).collect())
            }
            Type::Enum(e) => {
                let info = &self.tir.enums[*e];
                let v = self.rng.below(info.variants.len() as u64) as usize;
                let tys: Vec<Type> = info.variants[v]
                    .fields
                    .iter()
                    .map(|(_, t, _)| nir_type(t))
                    .collect();
                Value::Variant(v, tys.iter().map(|t| self.value(t, depth + 1)).collect())
            }
            Type::Row { table, .. } => Value::Row(Box::new(self.row(*table, depth))),
            // The viewer is the signed-in user's row.
            Type::Viewer => match self.tir.auth_user {
                Some(u) => Value::Row(Box::new(self.row(TableRef::Entity(u), depth))),
                None => Value::Unit,
            },
            Type::Regex | Type::RegexMatch | Type::Never => Value::Unit,
        }
    }

    fn row(&mut self, table: TableRef, depth: usize) -> RowValue {
        let tir = self.tir;
        let id = self.id(&crate::rir::sql_table_name(tir.table_name(table)));
        let scope = match table {
            TableRef::Entity(i) => tir.entities[i]
                .scope
                .map(|s| self.id(&crate::rir::sql_table_name(&tir.scopes[s].name))),
            _ => None,
        };
        let mut cols = Vec::new();
        if depth < 3 {
            for c in tir.table_columns(table) {
                let ty = nir_type(&c.ty);
                let v = match &ty {
                    Type::Row { table: t, .. } => Value::Row(Box::new(RowValue {
                        table: *t,
                        id: self.id(&crate::rir::sql_table_name(tir.table_name(*t))),
                        scope: None,
                        cols: Vec::new(),
                        comps: Vec::new(),
                        tags: Vec::new(),
                    })),
                    _ if c.modifier == ColumnModifier::Stamped && self.rng.below(4) == 0 => {
                        Value::None
                    }
                    _ => self.value(&ty, depth + 1),
                };
                cols.push((c.name.clone(), v));
            }
        }
        let mut comps = Vec::new();
        if depth < 2 {
            for (ci, comp) in tir.components.iter().enumerate() {
                if comp.target == table {
                    let r = if self.rng.below(2) == 0 {
                        Some(self.row(TableRef::Component(ci), depth + 2))
                    } else {
                        None
                    };
                    comps.push((ci, r));
                }
            }
        }
        let mut tags = Vec::new();
        for (ti, tag) in tir.tags.iter().enumerate() {
            if tag.target == table && tag.tier == ast::TagTier::Synced {
                tags.push((ti, self.rng.below(2) == 1));
            }
        }
        RowValue {
            table,
            id,
            scope,
            cols,
            comps,
            tags,
        }
    }
}

fn num(x: f64) -> String {
    crate::num_fmt::number_to_string(x)
}

/// The JSON text `JSON.stringify` gives for the JS representation of `v`
/// (with rows written as `"row:<id>"`).
pub fn json_like(tir: &TirProgram, ty: &Type, v: &Value) -> String {
    match (ty, v) {
        (_, Value::Unit) => "null".into(),
        (Type::Float, Value::Float(x)) => num(*x),
        (_, Value::Int(n)) => crate::num_fmt::int_to_string(*n),
        (_, Value::Bool(b)) => b.to_string(),
        (_, Value::Str(s)) => json_string(s),
        (_, Value::None) => "null".into(),
        (Type::Option(inner), Value::Some(x)) => json_like(tir, inner, x),
        (Type::Result(ok, err), Value::Ok(x) | Value::Err(x)) => {
            let (tag, t) = if matches!(v, Value::Ok(_)) {
                ("Ok", ok)
            } else {
                ("Error", err)
            };
            format!("{{\"__tag\":\"{tag}\",\"value\":{}}}", json_like(tir, t, x))
        }
        (_, Value::Pending) => "{\"__tag\":\"Pending\"}".into(),
        (Type::Stamped(inner), Value::Confirmed(x)) => {
            format!(
                "{{\"__tag\":\"Confirmed\",\"value\":{}}}",
                json_like(tir, inner, x)
            )
        }
        (Type::List(inner), Value::List(xs)) => {
            let parts: Vec<String> = xs.iter().map(|x| json_like(tir, inner, x)).collect();
            format!("[{}]", parts.join(","))
        }
        (Type::Map(k, val), Value::Map(es)) => {
            let parts: Vec<String> = es
                .iter()
                .map(|(ek, ev)| format!("[{},{}]", json_like(tir, k, ek), json_like(tir, val, ev)))
                .collect();
            format!("[{}]", parts.join(","))
        }
        (Type::Tuple(fs), Value::Record(xs)) => {
            let parts: Vec<String> = fs
                .iter()
                .zip(xs)
                .map(|((n, t), x)| format!("{}:{}", json_string(n), json_like(tir, t, x)))
                .collect();
            format!("{{{}}}", parts.join(","))
        }
        (Type::Struct(s), Value::Record(xs)) => {
            let parts: Vec<String> = tir.structs[*s]
                .fields
                .iter()
                .zip(xs)
                .map(|((n, t, _), x)| {
                    format!("{}:{}", json_string(n), json_like(tir, &nir_type(t), x))
                })
                .collect();
            format!("{{{}}}", parts.join(","))
        }
        (Type::Enum(e), Value::Variant(i, xs)) => {
            let info = &tir.enums[*e];
            let var = &info.variants[*i];
            if info.is_unit {
                json_string(&var.name)
            } else {
                let mut parts = vec![format!("\"__tag\":{}", json_string(&var.name))];
                for ((n, t, _), x) in var.fields.iter().zip(xs) {
                    parts.push(format!(
                        "{}:{}",
                        json_string(n),
                        json_like(tir, &nir_type(t), x)
                    ));
                }
                format!("{{{}}}", parts.join(","))
            }
        }
        (_, Value::Row(r)) => json_string(&format!("row:{}", r.id)),
        (
            _,
            Value::RegexMatch {
                text,
                start,
                end,
                groups,
            },
        ) => {
            let gs: Vec<String> = groups
                .iter()
                .map(|g| {
                    g.as_deref()
                        .map(json_string)
                        .unwrap_or_else(|| "null".into())
                })
                .collect();
            format!(
                "{{\"text\":{},\"start\":{start},\"end\":{end},\"_groups\":[{}]}}",
                json_string(text),
                gs.join(",")
            )
        }
        (_, other) => panic!("no JSON form for {other:?}"),
    }
}

/// A JS expression for the runtime representation of `v`, rows included.
pub fn harness_js(tir: &TirProgram, ty: &Type, v: &Value) -> String {
    match (ty, v) {
        // The server's viewer: the user's id and row.
        (Type::Viewer, Value::Row(r)) => format!(
            "{{ __noon_row: true, id: {}, user: {} }}",
            json_string(&r.id),
            row_js(tir, r)
        ),
        (_, Value::Row(r)) => row_js(tir, r),
        (_, Value::Unit) => "null".into(),
        (Type::Float, Value::Float(x)) => num(*x),
        (_, Value::Int(n)) => crate::num_fmt::int_to_string(*n),
        (_, Value::Bool(b)) => b.to_string(),
        (_, Value::Str(s)) => json_string(s),
        (_, Value::None) => "null".into(),
        (Type::Option(inner), Value::Some(x)) => harness_js(tir, inner, x),
        (Type::Result(ok, err), Value::Ok(x) | Value::Err(x)) => {
            let (tag, t) = if matches!(v, Value::Ok(_)) {
                ("Ok", ok)
            } else {
                ("Error", err)
            };
            format!("{{ __tag: \"{tag}\", value: {} }}", harness_js(tir, t, x))
        }
        (_, Value::Pending) => "{ __tag: \"Pending\" }".into(),
        (Type::Stamped(inner), Value::Confirmed(x)) => {
            format!(
                "{{ __tag: \"Confirmed\", value: {} }}",
                harness_js(tir, inner, x)
            )
        }
        (Type::List(inner), Value::List(xs)) => {
            let parts: Vec<String> = xs.iter().map(|x| harness_js(tir, inner, x)).collect();
            format!("[{}]", parts.join(", "))
        }
        (Type::Map(k, val), Value::Map(es)) => {
            let parts: Vec<String> = es
                .iter()
                .map(|(ek, ev)| {
                    format!("[{}, {}]", harness_js(tir, k, ek), harness_js(tir, val, ev))
                })
                .collect();
            format!(
                "NoonMap.fromEntries({:?}, [{}])",
                map_key_kind(k),
                parts.join(", ")
            )
        }
        (Type::Tuple(fs), Value::Record(xs)) => {
            let parts: Vec<String> = fs
                .iter()
                .zip(xs)
                .map(|((n, t), x)| format!("{n}: {}", harness_js(tir, t, x)))
                .collect();
            format!("{{ {} }}", parts.join(", "))
        }
        (Type::Struct(s), Value::Record(xs)) => {
            let parts: Vec<String> = tir.structs[*s]
                .fields
                .iter()
                .zip(xs)
                .map(|((n, t, _), x)| format!("{n}: {}", harness_js(tir, &nir_type(t), x)))
                .collect();
            format!("{{ {} }}", parts.join(", "))
        }
        (Type::Enum(e), Value::Variant(i, xs)) => {
            let info = &tir.enums[*e];
            let var = &info.variants[*i];
            if info.is_unit {
                json_string(&var.name)
            } else {
                let mut parts = vec![format!("__tag: {}", json_string(&var.name))];
                for ((n, t, _), x) in var.fields.iter().zip(xs) {
                    parts.push(format!("{n}: {}", harness_js(tir, &nir_type(t), x)));
                }
                format!("{{ {} }}", parts.join(", "))
            }
        }
        (_, other) => panic!("no JS form for {other:?}"),
    }
}

fn row_js(tir: &TirProgram, r: &RowValue) -> String {
    let mut parts = vec![
        "__noon_row: true".to_string(),
        format!("id: {}", json_string(&r.id)),
    ];
    if let Some(s) = &r.scope {
        parts.push(format!("_scope: {}", json_string(s)));
    }
    let cols = tir.table_columns(r.table);
    for (name, v) in &r.cols {
        let ty = cols
            .iter()
            .find(|c| &c.name == name)
            .map(|c| nir_type(&c.ty))
            .unwrap_or(Type::Unit);
        let js = match v {
            Value::Row(fk) => json_string(&fk.id),
            Value::None if !matches!(ty, Type::Option(_)) => "null".into(),
            _ => harness_js(tir, &ty, v),
        };
        parts.push(format!("{name}: {js}"));
    }
    for (c, comp) in &r.comps {
        let js = comp
            .as_ref()
            .map(|cr| row_js(tir, cr))
            .unwrap_or_else(|| "null".into());
        parts.push(format!("__comp_{}: {js}", tir.components[*c].name));
    }
    for (t, has) in &r.tags {
        parts.push(format!("has_{}: {has}", tir.tags[*t].name));
    }
    format!("{{ {} }}", parts.join(", "))
}

/// The scripted world: reads draw random answers, writes are logged.
struct World<'a, 'g> {
    tir: &'a TirProgram,
    draw: &'g mut Gen<'a>,
    answers: Vec<String>,
    log: Vec<String>,
    /// Server code: tag and component reads go through the host.
    host: bool,
}

impl World<'_, '_> {
    fn args_json(&self, args: &[Value], tys: &[&Type]) -> String {
        let parts: Vec<String> = args
            .iter()
            .zip(tys)
            .map(|(v, t)| json_like(self.tir, t, v))
            .collect();
        format!("[{}]", parts.join(","))
    }
}

impl Effects for World<'_, '_> {
    fn perform(
        &mut self,
        effect: &Effect,
        args: Vec<Value>,
        arg_tys: &[&Type],
        ty: &Type,
    ) -> Result<Value, Stop> {
        let tir = self.tir;
        let tag = match effect {
            Effect::CompGet(c) if self.host => {
                let id = json_string(&args[0].row().id);
                self.log
                    .push(format!("srvGetComp:{}[{id}]", tir.components[*c].name));
                String::new()
            }
            Effect::TagHas(t) if self.host && tir.tags[*t].tier == ast::TagTier::Synced => {
                let id = json_string(&args[0].row().id);
                let sql = crate::rir::sql_table_name(&tir.tags[*t].name);
                self.log.push(format!("srvHasTag:{sql}[{id}]"));
                String::new()
            }
            // Rows and foreign keys reach a predicate as rows or ids; both log the id.
            Effect::PredicateCall(p) => {
                let parts: Vec<String> = args
                    .iter()
                    .zip(arg_tys)
                    .map(|(v, t)| match v {
                        Value::Row(r) => json_string(&r.id),
                        _ => json_like(tir, t, v),
                    })
                    .collect();
                self.log.push(format!(
                    "predicate:{}[{}]",
                    tir.predicates[*p].name,
                    parts.join(",")
                ));
                String::new()
            }
            Effect::CompGet(c) => {
                let row = args[0].row();
                let comp = row
                    .comps
                    .iter()
                    .find(|(ci, _)| ci == c)
                    .and_then(|(_, r)| r.clone());
                return Ok(match comp {
                    Some(r) => Value::Some(Box::new(Value::Row(Box::new(r)))),
                    None => Value::None,
                });
            }
            Effect::TagHas(t) if tir.tags[*t].tier == ast::TagTier::Synced => {
                let has = args[0].row().tags.iter().any(|(ti, h)| ti == t && *h);
                return Ok(Value::Bool(has));
            }
            Effect::NextId
            | Effect::ViewerRequired
            | Effect::RelQuery { .. }
            | Effect::RowWrite { .. }
            | Effect::EnsureRow { .. }
            | Effect::SeedCall(_)
            | Effect::NamedId(_)
            | Effect::PasswordHash
            | Effect::PasswordVerify
            | Effect::Session(_) => return Err(Stop::Effect),
            Effect::TagHas(t) => {
                let id = json_string(&args[0].row().id);
                self.log.push(format!("hasTag:{}[{id}]", tir.tags[*t].name));
                String::new()
            }
            Effect::Now => "now".into(),
            Effect::StoreGetRow { table, .. } => format!("getRow:{}", tir.table_name(*table)),
            Effect::ViewerCurrent => "viewer".into(),
            Effect::DeriveCall(d) => format!("derive:{}", tir.derives[*d].name),
            Effect::QueryCall(q) => format!("query:{}", tir.queries[*q].name),
            Effect::ResourceRead { resource, field } => {
                format!("res:{}.{field}", tir.client_resources[*resource].name)
            }
            Effect::ActionPending(a) => format!("pending:{}", tir.server_actions[*a].name),
            Effect::TagAdd(t) => format!("tagAdd:{}", tir.tags[*t].name),
            Effect::TagRemove(t) => format!("tagRemove:{}", tir.tags[*t].name),
            Effect::TagClear(t) => format!("tagClear:{}", tir.tags[*t].name),
            Effect::ResourceWrite { resource, field } => {
                format!("resWrite:{}.{field}", tir.client_resources[*resource].name)
            }
            Effect::Enqueue { mutation, keys }
            | Effect::CallAction {
                action: mutation,
                keys,
            } => {
                let name = if matches!(effect, Effect::Enqueue { .. }) {
                    format!("enqueue:{}", tir.mutations[*mutation].name)
                } else {
                    format!("call:{}", tir.server_actions[*mutation].name)
                };
                let parts: Vec<String> = keys
                    .iter()
                    .zip(args.iter().zip(arg_tys))
                    .map(|(k, (v, t))| format!("{}:{}", json_string(k), json_like(tir, t, v)))
                    .collect();
                self.log.push(format!("{name}[{{{}}}]", parts.join(",")));
                String::new()
            }
            Effect::Navigate => "navigate".into(),
        };
        if !tag.is_empty() {
            let a = self.args_json(&args, arg_tys);
            self.log.push(format!("{tag}{a}"));
        }
        let v = if *ty == Type::Unit {
            Value::Unit
        } else {
            self.draw.value(ty, 0)
        };
        self.answers.push(harness_js(tir, ty, &v));
        Ok(v)
    }
}

fn harness_type_ok(ty: &Type) -> bool {
    match ty {
        Type::Regex | Type::RegexMatch | Type::Never => false,
        Type::Option(t) | Type::List(t) | Type::Stamped(t) => harness_type_ok(t),
        Type::Result(a, b) | Type::Map(a, b) => harness_type_ok(a) && harness_type_ok(b),
        Type::Tuple(fs) => fs.iter().all(|(_, t)| harness_type_ok(t)),
        _ => true,
    }
}

fn uses_unscripted_effect(stmts: &[Stmt]) -> bool {
    fn expr(e: &Expr) -> bool {
        match &e.kind {
            ExprKind::Effect(
                Effect::NextId
                | Effect::ViewerRequired
                | Effect::RelQuery { .. }
                | Effect::RowWrite { .. }
                | Effect::EnsureRow { .. }
                | Effect::SeedCall(_)
                | Effect::NamedId(_)
                | Effect::PasswordHash
                | Effect::PasswordVerify
                | Effect::Session(_),
                _,
            ) => true,
            ExprKind::Effect(_, a) | ExprKind::Op(_, a) | ExprKind::Call(_, a) => {
                a.iter().any(expr)
            }
            ExprKind::And(a, b) | ExprKind::Or(a, b) => expr(a) || expr(b),
            ExprKind::Cond(a, b, c) => expr(a) || expr(b) || expr(c),
            _ => false,
        }
    }
    stmts.iter().any(|s| match s {
        Stmt::Let(_, e) | Stmt::Assign(_, e) | Stmt::Expr(e) | Stmt::ListPush { value: e, .. } => {
            expr(e)
        }
        Stmt::Return(Some(e)) | Stmt::ReturnCommit(e) => expr(e),
        Stmt::If(c, t, f) => expr(c) || uses_unscripted_effect(t) || uses_unscripted_effect(f),
        Stmt::Switch { arms, default, .. } => {
            arms.iter().any(|a| uses_unscripted_effect(&a.body))
                || default.as_ref().is_some_and(|d| uses_unscripted_effect(d))
        }
        Stmt::For { list, body, .. } => expr(list) || uses_unscripted_effect(body),
        Stmt::While(c, body, _) => expr(c) || uses_unscripted_effect(body),
        Stmt::MapSet { key, value, .. } => expr(key) || expr(value),
        Stmt::MapRemove { key, .. } => expr(key),
        _ => false,
    })
}

const RUNNER_JS: &str = r##"
let __answers = [];
let __log = [];
function __j(v) {
  return JSON.stringify(v, function (_k, x) {
    if (typeof x === "number") return Object.is(x, -0) ? "#-0" : Number.isFinite(x) ? x : "#" + String(x);
    if (x === undefined) return "#undefined";
    if (x !== null && typeof x === "object" && x.__noon_row === true) return "row:" + x.id;
    return x;
  });
}
function __take(tag, args) {
  __log.push(tag + __j(args));
  if (__answers.length === 0) throw new Error("no scripted answer for " + tag);
  return __answers.shift();
}
function __resources() {
  return new Proxy({}, { get: (_t, r) => new Proxy({}, { get: (_u, f) => __take("res:" + String(r) + "." + String(f), []) }) });
}
const __store = {
  getRow: (n, id) => __take("getRow:" + n, [id]),
  getViewer: () => __take("viewer", []),
  resources: __resources(),
  isActionPending: (a) => __take("pending:" + a, []),
  hasLocalTag: (t, id) => __take("hasTag:" + t, [id]),
  addLocalTag: (t, id) => __take("tagAdd:" + t, [id]),
  removeLocalTag: (t, id) => __take("tagRemove:" + t, [id]),
  clearLocalTag: (t) => __take("tagClear:" + t, []),
  setResourceField: (r, f, v) => __take("resWrite:" + r + "." + f, [v]),
};
const __ctx = {
  store: __store,
  get instant() { return __take("now", []); },
  host: {
    dispatchMutation: async (m, a) => __take("enqueue:" + m, [a]),
    dispatchAction: async (n, a) => __take("call:" + n, [a]),
    navigate: async (u) => __take("navigate", [u]),
  },
};
let __failures = 0;
for (const [name, fn, mode, unitRet, cases] of __CASES) {
  const pre = mode === "ctx" ? [__ctx] : mode === "store" ? [__store] : mode === "host" ? [{}] : [];
  let n = 0;
  for (const [args, answers, expected] of cases) {
    __answers = answers;
    __log = [];
    let r;
    try {
      const v = await fn(...pre, ...args);
      r = "ok:" + (unitRet ? "null" : __j(v));
    } catch (e) {
      r = e instanceof NoonTrap ? "trap:" + e.code : "error:" + String(e && e.message);
    }
    if (__answers.length) r += "|unused";
    r += "|" + __log.join(";");
    if (r !== expected) {
      __failures++;
      if (__failures <= 20) {
        console.log("mismatch " + name + " args=" + __j(args) + "\n  interp: " + expected + "\n  js:     " + r);
      }
    }
    n++;
  }
  console.log("checked " + name + " " + n);
}
if (__failures) {
  console.log("failures " + __failures);
  process.exit(1);
}
"##;

struct Target {
    js_name: String,
    func: FnId,
    source: String,
    /// Server code called with a mock `__host`.
    host: bool,
}

/// Builds `harness.mjs` for `inputs` cases per function from `seed`.
pub fn build_harness(
    tir: &TirProgram,
    rir: &RirProgram,
    nir: &NirProgram,
    inputs: usize,
    seed: u64,
) -> String {
    // Relational derive evaluators over given rows join the program's functions.
    let mut prog = nir.clone();
    let mut rel_fns: Vec<(String, FnId)> = Vec::new();
    let mut rel_derives: Vec<usize> = (0..tir.derives.len())
        .filter(|&d| tir.derives[d].kind == crate::tir::DeriveKind::Relational)
        .collect();
    rel_derives.sort_by(|a, b| tir.derives[*a].name.cmp(&tir.derives[*b].name));
    for d in rel_derives {
        let Some(rq) = super::js::find_derive_or_query_rq(tir, d) else {
            continue;
        };
        // A nested `.any?()` reads tables beyond the given rows.
        if !super::js::nested_any_tables(tir, rq).is_empty() {
            continue;
        }
        let row_ty = match &rq.source.kind {
            crate::tir::RelSourceKind::Entity(e) => crate::tir::Ty::Entity(*e),
            crate::tir::RelSourceKind::Scope(s) => crate::tir::Ty::Scope(*s),
            crate::tir::RelSourceKind::Derive { idx, .. } => match &tir.derives[*idx].ret {
                crate::tir::Ty::List(inner) => (**inner).clone(),
                other => other.clone(),
            },
        };
        let ret = tir.expr_types[&rq.span].clone();
        let f = crate::nir_lower::lower_rel_eval(
            tir,
            nir,
            &tir.derives[d].params,
            rq,
            &row_ty,
            &ret,
            false,
        );
        rel_fns.push((tir.derives[d].name.clone(), prog.functions.len()));
        prog.functions.push(f);
    }
    // Policy rule functions: each rule's condition over the viewer, the
    // target row, and a server action's arguments, lowered as the policy
    // emitter lowers it.
    let mut rule_fns: Vec<(String, FnId)> = Vec::new();
    let mut policies: Vec<(String, PolicyTarget)> = tir
        .policies
        .keys()
        .filter_map(|t| {
            let name = match t {
                PolicyTarget::Scope(i) => &tir.scopes[*i].name,
                PolicyTarget::Entity(i) => &tir.entities[*i].name,
                PolicyTarget::Component(i) => &tir.components[*i].name,
                PolicyTarget::Tag(i) => &tir.tags[*i].name,
                PolicyTarget::ServerAction(i) => &tir.server_actions[*i].name,
                PolicyTarget::Query(_) => return None,
            };
            Some((name.clone(), *t))
        })
        .collect();
    policies.sort_by(|a, b| a.0.cmp(&b.0));
    for (pname, target) in policies {
        let (target_ty, mut base) = match target {
            PolicyTarget::Scope(i) => (Some(Ty::Scope(i)), Vec::new()),
            PolicyTarget::Entity(i) => (Some(Ty::Entity(i)), Vec::new()),
            PolicyTarget::Component(i) => (Some(Ty::Component(i)), Vec::new()),
            PolicyTarget::Tag(i) => (Some(tir.table_ty(tir.tags[i].target)), Vec::new()),
            PolicyTarget::ServerAction(i) => (None, tir.server_actions[i].params.clone()),
            PolicyTarget::Query(_) => continue,
        };
        base.sort_by(|a, b| a.0.cmp(&b.0));
        for (ri, rule) in tir.policies[&target].rules.iter().enumerate() {
            let Some(cond) = &rule.condition else {
                continue;
            };
            let mut env = base.clone();
            let mut bind = |p: Option<&ast::Ident>, ty: Ty| {
                if let Some(p) = p
                    && p.name != "_"
                {
                    env.push((p.name.clone(), ty));
                }
            };
            let user = rule.audience == ast::PolicyAudience::User;
            match &target_ty {
                Some(tt) if user => {
                    bind(rule.params.first(), Ty::Viewer);
                    bind(rule.params.get(1), tt.clone());
                }
                Some(tt) => bind(rule.params.first(), tt.clone()),
                None if user => bind(rule.params.first(), Ty::Viewer),
                None => {}
            }
            let f = crate::nir_lower::lower_fragment(
                tir,
                nir,
                &env,
                crate::nir_lower::Fragment::Expr(cond),
            );
            rule_fns.push((format!("policy {pname} rule {ri}"), prog.functions.len()));
            prog.functions.push(f);
        }
    }
    let nir = &prog;

    let mut js = JsEmitter::new(tir, rir, nir, EmitSide::Client);
    let mut code = String::new();
    let mut targets: Vec<Target> = Vec::new();

    let mut defs: Vec<&ast::DefDecl> = tir
        .ast
        .items
        .iter()
        .filter_map(|item| match &item.kind {
            ast::ItemKind::Def(d) if d.tier != ast::DefTier::Server => Some(d),
            _ => None,
        })
        .collect();
    defs.sort_by(|a, b| a.name.name.cmp(&b.name.name));
    defs.dedup_by(|a, b| a.name.name == b.name.name);
    for d in defs {
        let idx = tir.def_by_name[&d.name.name];
        code.push_str(&js.emit_def(d, false));
        code.push('\n');
        if d.tier == ast::DefTier::Shared {
            code.push_str(&js.emit_def(d, true));
            code.push('\n');
        }
        targets.push(Target {
            js_name: format!("fn_{}", super::js::js_ident(&d.name.name)),
            func: nir.def_fns[&idx],
            source: format!("def {}", d.name.name),
            host: false,
        });
    }
    let mut derives: Vec<(usize, FnId)> = nir.derive_fns.iter().map(|(d, f)| (*d, *f)).collect();
    derives.sort_by(|a, b| tir.derives[a.0].name.cmp(&tir.derives[b.0].name));
    for (d, f) in derives {
        let func = &nir.functions[f];
        let params: Vec<String> = func
            .params
            .iter()
            .map(|p| super::js::js_var(&func.locals[*p].name))
            .collect();
        let body = js.nir_body(f, FxCtx::Store, 2);
        let name = &tir.derives[d].name;
        code.push_str(&format!(
            "function __cd_{name}({}) {{\n{body}\n}}\n\n",
            std::iter::once("__store".to_string())
                .chain(params)
                .collect::<Vec<_>>()
                .join(", ")
        ));
        targets.push(Target {
            js_name: format!("__cd_{name}"),
            func: f,
            source: format!("derive {name}"),
            host: false,
        });
    }
    let mut styles: Vec<usize> = (0..nir.styles.len()).collect();
    styles.sort_by(|a, b| nir.styles[*a].name.cmp(&nir.styles[*b].name));
    for s in styles {
        code.push_str(&js.emit_nir_style(s));
        code.push('\n');
        targets.push(Target {
            js_name: format!("style_{}", nir.styles[s].name),
            func: nir.styles[s].func,
            source: format!("style {}", nir.styles[s].name),
            host: false,
        });
    }
    for (name, f) in &rel_fns {
        let func = &nir.functions[*f];
        let params: Vec<String> = func
            .params
            .iter()
            .map(|p| super::js::js_var(&func.locals[*p].name))
            .collect();
        let body = js.nir_fn_stmts(func, FxCtx::Store, 2);
        code.push_str(&format!(
            "function __rel_{name}(__store, {}) {{\n{body}}}\n\n",
            params.join(", ")
        ));
        targets.push(Target {
            js_name: format!("__rel_{name}"),
            func: *f,
            source: format!("relational derive {name}"),
            host: false,
        });
    }
    for (i, (source, f)) in rule_fns.iter().enumerate() {
        let func = &nir.functions[*f];
        let params: Vec<String> = func
            .params
            .iter()
            .map(|p| super::js::js_var(&func.locals[*p].name))
            .collect();
        let body = js.nir_fn_stmts(func, FxCtx::Host, 2);
        code.push_str(&format!(
            "function __rule_{i}({}) {{\n{body}}}\n\n",
            std::iter::once("__host".to_string())
                .chain(params)
                .collect::<Vec<_>>()
                .join(", ")
        ));
        targets.push(Target {
            js_name: format!("__rule_{i}"),
            func: *f,
            source: source.clone(),
            host: true,
        });
    }
    if !rule_fns.is_empty() {
        code.push_str(
            "function __srvHasTag(__h, t, id) { return __take(\"srvHasTag:\" + t, [id]); }\n",
        );
        code.push_str(
            "function __srvGetComp(__h, t, n, id) { return __take(\"srvGetComp:\" + n, [id]); }\n",
        );
        for p in &tir.predicates {
            code.push_str(&format!(
                "function predicate_{0}(__h, ...a) {{ return __take(\"predicate:{1}\", a.map((x) => x !== null && typeof x === \"object\" && x.__noon_row === true ? x.id : x)); }}\n",
                super::js::js_ident(&p.name),
                p.name
            ));
        }
    }
    for d in &tir.derives {
        code.push_str(&format!(
            "function derive_{0}(__s, ...a) {{ return __take(\"derive:{0}\", a); }}\n",
            d.name
        ));
    }
    for q in &tir.queries {
        code.push_str(&format!(
            "function query_{0}(__s, ...a) {{ return __take(\"query:{0}\", a); }}\n",
            q.name
        ));
    }

    let consts = js.emit_nir_consts();
    let routes = js.emit_routes();
    let helpers = js.emit_nir_helpers();

    let mut cases_js = String::from("const __CASES = [\n");
    let mut skipped = Vec::new();
    let mut draw = Gen {
        tir,
        rng: Rng::new(seed),
    };
    for t in &targets {
        let func = &nir.functions[t.func];
        let ptys: Vec<Type> = func
            .params
            .iter()
            .map(|p| func.locals[*p].ty.clone())
            .collect();
        if !ptys.iter().all(harness_type_ok)
            || !harness_type_ok(&func.ret)
            || uses_unscripted_effect(&func.body)
        {
            skipped.push(format!(
                "console.log({});\n",
                json_string(&format!("skipped {}", t.source))
            ));
            continue;
        }
        let unit_ret = func.ret == Type::Unit;
        let mode = match func.origin {
            _ if t.host => "host",
            FnOrigin::ClientDef(_) => "ctx",
            FnOrigin::ComputeDerive(_) | FnOrigin::RelEval => "store",
            _ => "none",
        };
        cases_js.push_str(&format!(
            "  [{}, {}, {:?}, {unit_ret}, [\n",
            json_string(&t.source),
            t.js_name,
            mode
        ));
        let mut emitted = 0;
        let mut attempts = 0;
        while emitted < inputs && attempts < inputs * 4 {
            attempts += 1;
            let args: Vec<Value> = ptys.iter().map(|t| draw.value(t, 0)).collect();
            let mut world = World {
                tir,
                draw: &mut draw,
                answers: Vec::new(),
                log: Vec::new(),
                host: t.host,
            };
            let r = {
                let mut it = Interp::new(tir, nir, &mut world, CASE_BUDGET);
                it.call(t.func, args.clone())
            };
            let head = match r {
                Ok(v) => format!(
                    "ok:{}",
                    if unit_ret {
                        "null".into()
                    } else {
                        json_like(tir, &func.ret, &v)
                    }
                ),
                Err(Stop::Trap(name)) => format!("trap:{name}"),
                Err(_) => continue,
            };
            let expected = format!("{head}|{}", world.log.join(";"));
            let args_js: Vec<String> = ptys
                .iter()
                .zip(&args)
                .map(|(t, v)| harness_js(tir, t, v))
                .collect();
            cases_js.push_str(&format!(
                "    [[{}], [{}], {}],\n",
                args_js.join(", "),
                world.answers.join(", "),
                json_string(&expected)
            ));
            emitted += 1;
        }
        cases_js.push_str("  ]],\n");
    }
    cases_js.push_str("];\n");

    let mut out = String::new();
    out.push_str(super::CORE_IMPORTS);
    out.push_str(super::TEXT_IMPORTS);
    out.push('\n');
    out.push_str(js.emit_case_table());
    out.push_str(&js.emit_regexes());
    out.push_str(&consts);
    out.push_str(&routes);
    out.push_str(&code);
    out.push_str(&helpers);
    out.push_str(&cases_js);
    out.push_str(&skipped.concat());
    out.push_str(RUNNER_JS);
    out
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::path::{Path, PathBuf};

    /// Compiles `path` through NIR lowering.
    fn compile(path: &Path) -> (TirProgram, RirProgram, VirProgram, NirProgram) {
        let mut sources = crate::source::SourceMap::new();
        let (program, _) = crate::loader::load_program(&mut sources, path, None)
            .unwrap_or_else(|_| panic!("load `{}`", path.display()));
        let tir =
            crate::check::check(program).unwrap_or_else(|_| panic!("check `{}`", path.display()));
        let vir = crate::vir::build(&tir);
        let nir = crate::nir_lower::lower(&tir, &vir)
            .unwrap_or_else(|_| panic!("lower `{}`", path.display()));
        let rir = crate::rir::build(&tir);
        (tir, rir, vir, nir)
    }

    #[test]
    fn v07_interp_vs_js() {
        let root = Path::new(env!("CARGO_MANIFEST_DIR"));
        let base = std::env::temp_dir().join(format!("noon_interp_vs_js_{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&base);
        let mut programs: Vec<PathBuf> = Vec::new();
        for dir in ["examples", "tests/drive"] {
            for entry in std::fs::read_dir(root.join(dir)).unwrap() {
                let path = entry.unwrap().path();
                if path.extension().is_some_and(|e| e == "noon") {
                    programs.push(path);
                }
            }
        }
        programs.sort();
        let node = std::env::var("NOON_NODE").unwrap_or_else(|_| "node".into());
        let mut functions = 0;
        for prog in &programs {
            let dir = base.join(prog.file_stem().unwrap());
            let (tir, rir, _, nir) = compile(prog);
            crate::emit::emit_harness(&tir, &rir, &nir, 5000, &dir)
                .unwrap_or_else(|e| panic!("harness for `{}`: {e}", prog.display()));
            let run = std::process::Command::new(&node)
                .arg(dir.join("harness.mjs"))
                .env_remove("LD_LIBRARY_PATH")
                .output()
                .expect("run harness in node");
            let stdout = String::from_utf8_lossy(&run.stdout);
            assert!(
                run.status.success(),
                "interpreter and JS disagree on `{}`:\n{stdout}{}",
                prog.display(),
                String::from_utf8_lossy(&run.stderr)
            );
            for line in stdout.lines() {
                let parts: Vec<&str> = line.rsplitn(2, ' ').collect();
                assert!(
                    line.starts_with("checked ") && parts[0] == "5000",
                    "`{}`: {line}",
                    prog.display()
                );
                functions += 1;
            }
        }
        eprintln!("checked {functions} functions");
        assert_eq!(functions, 219, "functions checked");
        let _ = std::fs::remove_dir_all(&base);
    }
}
