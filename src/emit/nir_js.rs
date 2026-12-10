//! Prints NIR functions as JavaScript with type-specialized primitives.

use std::collections::BTreeMap;

use super::js::{EmitSide, JsEmitter, js_var};
use crate::ast::TagTier;
use crate::nir::*;
use crate::nir_interp::{js_literal, json_string, map_key_kind};
use crate::rir::sql_table_name;
use crate::sqlterm::q_ident;
use crate::tir::{TableRef, Ty};

/// Where a printed function runs, which decides how its effects read state.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum FxCtx {
    /// Client and SSR code over hydrated rows and `__store`.
    Store,
    /// Server code reading through `__host` (`srvfn_`, policies, queries,
    /// predicates, route loads).
    Host,
    /// A mutation body: reads and writes check policies.
    Mutation,
    /// A server action, seed, or backfill body: writes open the transaction.
    Action,
    /// A `client def` or handler with `__ctx`.
    Client,
}

impl FxCtx {
    /// Whether the code runs on the server and reads through `__host`.
    pub fn server(self) -> bool {
        matches!(self, FxCtx::Host | FxCtx::Mutation | FxCtx::Action)
    }
}

/// How an entity/scope `RowWrite` (`spawn`) delivers its created row handle.
#[derive(Clone, Copy)]
pub(super) enum WriteBind<'a> {
    /// Standalone statement (`Stmt::Expr`), discard handle.
    None,
    /// `const <var> = <row>;` emitted after the write block.
    Const(&'a str),
    /// `let <var> = <row>;` emitted after the write block.
    Let(&'a str),
    /// `<var> = <row>;` emitted after the write block.
    Assign(&'a str),
    /// Return `<row>` from an expression IIFE.
    Return,
}

/// Module-local helpers that NIR emission may call.
const SORT_BY_KEYS_JS: &str = r#"function __sortByKeys(items, keys, desc, nullsFirst, kind) {
  const idx = new Array(items.length);
  for (let i = 0; i < items.length; i++) idx[i] = i;
  idx.sort((i, j) => {
    const a = keys[i];
    const b = keys[j];
    if (a === null && b === null) return i - j;
    if (a === null) return nullsFirst ? -1 : 1;
    if (b === null) return nullsFirst ? 1 : -1;
    let c;
    if (kind === "str") c = strCmp(a, b);
    else c = a < b ? -1 : a > b ? 1 : 0;
    if (c !== 0) return desc ? -c : c;
    return i - j;
  });
  const out = new Array(items.length);
  for (let i = 0; i < idx.length; i++) out[i] = items[idx[i]];
  return out;
}
"#;

const SORT_MULTI_JS: &str = r#"function __sortMulti(items, keys, specs) {
  const idx = new Array(items.length);
  for (let i = 0; i < items.length; i++) idx[i] = i;
  idx.sort((i, j) => {
    for (let k = 0; k < keys.length; k++) {
      const a = keys[k][i];
      const b = keys[k][j];
      if (a === b) continue;
      const [str, desc, nullsFirst] = specs[k];
      if (a === null) return nullsFirst ? -1 : 1;
      if (b === null) return nullsFirst ? 1 : -1;
      const c = str ? strCmp(a, b) : a < b ? -1 : 1;
      if (c !== 0) return desc ? -c : c;
    }
    return i - j;
  });
  const out = new Array(items.length);
  for (let i = 0; i < idx.length; i++) out[i] = items[idx[i]];
  return out;
}
"#;

const GROUP_BY_KEYS_JS: &str = r#"function __groupByKeys(items, keys, kind) {
  const m = NoonMap.empty(kind);
  for (let i = 0; i < items.length; i++) {
    const leaf = m._leafFor(keys[i]);
    const at = m._search(leaf.keys, keys[i]);
    if (at >= 0) leaf.vals[at].push(items[i]);
    else m.setOwned(keys[i], [items[i]]);
  }
  return m;
}
"#;

fn pad(n: usize) -> String {
    " ".repeat(n)
}

/// A short stable name fragment for a type.
fn mangle(t: &Type) -> String {
    match t {
        Type::Unit => "U".into(),
        Type::Int => "I".into(),
        Type::Float => "F".into(),
        Type::Bool => "B".into(),
        Type::String => "S".into(),
        Type::Instant => "T".into(),
        Type::OrderKey => "K".into(),
        Type::Id(_) => "D".into(),
        Type::Route => "R".into(),
        Type::Option(i) => format!("O{}", mangle(i)),
        Type::Result(a, b) => format!("Res{}_{}", mangle(a), mangle(b)),
        Type::Stamped(i) => format!("P{}", mangle(i)),
        Type::List(i) => format!("L{}", mangle(i)),
        Type::Map(k, v) => format!("M{}_{}", mangle(k), mangle(v)),
        Type::Tuple(fs) => {
            let parts: Vec<String> = fs
                .iter()
                .map(|(n, t)| format!("{n}_{}", mangle(t)))
                .collect();
            format!("Tup{}_{}", fs.len(), parts.join("_"))
        }
        Type::Struct(i) => format!("St{i}"),
        Type::Enum(i) => format!("E{i}"),
        Type::Regex => "Rx".into(),
        Type::RegexMatch => "X".into(),
        Type::Row { .. } | Type::Viewer => "W".into(),
        Type::Never => "N".into(),
    }
}

impl JsEmitter<'_> {
    fn local_name(&self, f: &Function, l: LocalId) -> String {
        js_var(&f.locals[l].name)
    }

    /// Prints the body of function `f` for context `ctx`.
    pub fn nir_body(&mut self, f: FnId, ctx: FxCtx, indent: usize) -> String {
        let func = self.nir.functions[f].clone();
        let mut out = String::new();
        self.cf_push();
        self.nir_stmts(&func, &func.body, ctx, indent, &mut out);
        let b = self.cf_pop();
        self.cf_node(crate::nir::CountNode::Body(Box::new(b)));
        if out.ends_with('\n') {
            out.pop();
        }
        out
    }

    /// Prints the body of a function that is not part of the program.
    pub fn nir_fn_stmts(&mut self, func: &Function, ctx: FxCtx, indent: usize) -> String {
        let mut out = String::new();
        self.cf_push();
        self.nir_stmts(func, &func.body, ctx, indent, &mut out);
        let b = self.cf_pop();
        self.cf_node(crate::nir::CountNode::Body(Box::new(b)));
        out
    }

    /// Prints a closed function body as one JS expression.
    pub fn nir_value_expr(&mut self, f: FnId, ctx: FxCtx) -> String {
        let func = self.nir.functions[f].clone();
        if let [Stmt::Return(Some(e))] = func.body.as_slice() {
            return self.nir_expr(&func, e, ctx);
        }
        let body = self.nir_body(f, ctx, 2);
        format!("(() => {{\n{body}\n}})()")
    }

    fn nir_stmts(
        &mut self,
        f: &Function,
        stmts: &[Stmt],
        ctx: FxCtx,
        ind: usize,
        out: &mut String,
    ) {
        for s in stmts {
            self.nir_stmt(f, s, ctx, ind, out);
        }
    }

    fn nir_block(&mut self, f: &Function, stmts: &[Stmt], ctx: FxCtx, ind: usize) -> String {
        let mut out = String::new();
        self.nir_stmts(f, stmts, ctx, ind, &mut out);
        out
    }

    fn nir_stmt(&mut self, f: &Function, s: &Stmt, ctx: FxCtx, ind: usize, out: &mut String) {
        let p = pad(ind);
        match s {
            Stmt::Decl(l) => out.push_str(&format!("{p}let {};\n", self.local_name(f, *l))),
            Stmt::Let(l, e) => {
                if let ExprKind::Effect(
                    eff @ Effect::RowWrite {
                        table: TableRef::Scope(_) | TableRef::Entity(_),
                        kind: WriteKind::Insert,
                        ..
                    },
                    args,
                ) = &e.kind
                {
                    let a = self.nir_args(f, args, ctx);
                    let vname = self.local_name(f, *l);
                    let bind = if f.locals[*l].mutable {
                        WriteBind::Let(&vname)
                    } else {
                        WriteBind::Const(&vname)
                    };
                    if let Some(tx) = self.tx.as_mut() {
                        tx.stmt_write = true;
                        if !f.locals[*l].mutable {
                            tx.binding = Some(*l);
                        }
                    }
                    let block = self.nir_row_write(f, eff, &a, args, ctx, ind, bind);
                    if let Some(tx) = self.tx.as_mut() {
                        tx.stmt_write = false;
                        tx.binding = None;
                    }
                    out.push_str(&block);
                    out.push('\n');
                    return;
                }
                let kw = if f.locals[*l].mutable { "let" } else { "const" };
                if let ExprKind::Effect(Effect::StoreGetRow { .. }, _) = &e.kind
                    && let Some(tx) = self.tx.as_mut()
                {
                    tx.binding = Some(*l);
                }
                let v = self.nir_expr(f, e, ctx);
                if let Some(tx) = self.tx.as_mut() {
                    tx.binding = None;
                }
                out.push_str(&format!("{p}{kw} {} = {v};\n", self.local_name(f, *l)));
            }
            Stmt::Assign(l, e) => {
                if let ExprKind::Effect(
                    eff @ Effect::RowWrite {
                        table: TableRef::Scope(_) | TableRef::Entity(_),
                        kind: WriteKind::Insert,
                        ..
                    },
                    args,
                ) = &e.kind
                {
                    let a = self.nir_args(f, args, ctx);
                    let vname = self.local_name(f, *l);
                    if let Some(tx) = self.tx.as_mut() {
                        tx.stmt_write = true;
                    }
                    let block =
                        self.nir_row_write(f, eff, &a, args, ctx, ind, WriteBind::Assign(&vname));
                    if let Some(tx) = self.tx.as_mut() {
                        tx.stmt_write = false;
                    }
                    out.push_str(&block);
                    out.push('\n');
                    return;
                }
                let v = self.nir_expr(f, e, ctx);
                out.push_str(&format!("{p}{} = {v};\n", self.local_name(f, *l)));
            }
            Stmt::If(c, t, e) => {
                let c = self.nir_expr(f, c, ctx);
                let before = self.tx_snap();
                self.cf_push();
                let t = self.nir_block(f, t, ctx, ind + 2);
                let ct = self.cf_pop();
                let after_t = self.tx_snap();
                self.tx_restore(&before);
                self.cf_push();
                let eb = self.nir_block(f, e, ctx, ind + 2);
                let ce = self.cf_pop();
                let after_e = self.tx_snap();
                self.tx_meet(&[after_t, after_e]);
                self.cf_node(crate::nir::CountNode::Alt(vec![ct, ce]));
                if e.is_empty() {
                    out.push_str(&format!("{p}if ({c}) {{\n{t}{p}}}\n"));
                } else {
                    let e = eb;
                    out.push_str(&format!("{p}if ({c}) {{\n{t}{p}}} else {{\n{e}{p}}}\n"));
                }
            }
            Stmt::Switch {
                subject,
                arms,
                default,
            } => {
                let subj = self.local_name(f, *subject);
                let sty = f.locals[*subject].ty.clone();
                let mut first = true;
                let before = self.tx_snap();
                let mut ends = Vec::new();
                let mut alts = Vec::new();
                for arm in arms {
                    let conds: Vec<String> = arm
                        .pats
                        .iter()
                        .map(|pt| self.pat_cond(&subj, &sty, pt))
                        .collect();
                    let kw = if first {
                        format!("{p}if")
                    } else {
                        " else if".to_string()
                    };
                    first = false;
                    self.tx_restore(&before);
                    self.cf_push();
                    let body = self.nir_block(f, &arm.body, ctx, ind + 2);
                    alts.push(self.cf_pop());
                    ends.push(self.tx_snap());
                    out.push_str(&format!("{kw} ({}) {{\n{body}{p}}}", conds.join(" || ")));
                }
                if let Some(d) = default {
                    self.tx_restore(&before);
                    self.cf_push();
                    let body = self.nir_block(f, d, ctx, ind + 2);
                    alts.push(self.cf_pop());
                    ends.push(self.tx_snap());
                    if first {
                        out.push_str(&format!("{p}{{\n{body}{p}}}"));
                    } else {
                        out.push_str(&format!(" else {{\n{body}{p}}}"));
                    }
                } else {
                    alts.push(crate::nir::CountNode::Seq(Vec::new()));
                    ends.push(before.clone());
                }
                self.tx_meet(&ends);
                self.cf_node(crate::nir::CountNode::Alt(alts));
                out.push('\n');
            }
            Stmt::For {
                var,
                list,
                body,
                span,
            } => {
                let l = self.nir_expr(f, list, ctx);
                self.tx_loop_enter(body);
                let before = self.tx_snap();
                self.cf_push();
                let b = self.nir_block(f, body, ctx, ind + 2);
                let cb = self.cf_pop();
                let after = self.tx_snap();
                self.tx_meet(&[before, after]);
                let node = match &list.kind {
                    ExprKind::Local(x) if f.params.contains(x) => {
                        crate::nir::CountNode::LoopParam(f.locals[*x].name.clone(), Box::new(cb))
                    }
                    _ => crate::nir::CountNode::LoopUnbounded(
                        crate::nir::LoopAt {
                            span: *span,
                            func: f.name.clone(),
                            row_by_row_slice: None,
                        },
                        Box::new(cb),
                    ),
                };
                self.cf_node(node);
                let kw = if f.locals[*var].mutable {
                    "let"
                } else {
                    "const"
                };
                out.push_str(&format!(
                    "{p}for ({kw} {} of {l}) {{\n{b}{p}}}\n",
                    self.local_name(f, *var)
                ));
            }
            Stmt::While(c, body, span) => {
                self.tx_loop_enter(body);
                let before = self.tx_snap();
                self.cf_push();
                let c = self.nir_expr(f, c, ctx);
                let b = self.nir_block(f, body, ctx, ind + 2);
                let cb = self.cf_pop();
                let after = self.tx_snap();
                self.tx_meet(&[before, after]);
                self.cf_node(crate::nir::CountNode::LoopUnbounded(
                    crate::nir::LoopAt {
                        span: *span,
                        func: f.name.clone(),
                        row_by_row_slice: None,
                    },
                    Box::new(cb),
                ));
                out.push_str(&format!("{p}while ({c}) {{\n{b}{p}}}\n"));
            }
            Stmt::Break => out.push_str(&format!("{p}break;\n")),
            Stmt::Next => out.push_str(&format!("{p}continue;\n")),
            Stmt::Return(None) => {
                self.cf_node(crate::nir::CountNode::Exit);
                out.push_str(&format!("{p}return;\n"))
            }
            Stmt::Return(Some(e)) => {
                let v = self.nir_expr(f, e, ctx);
                self.cf_node(crate::nir::CountNode::Exit);
                out.push_str(&format!("{p}return {v};\n"));
            }
            Stmt::ReturnCommit(e) => {
                let v = self.nir_expr(f, e, ctx);
                self.cf_node(crate::nir::CountNode::Exit);
                out.push_str(&format!(
                    "{p}const __rv = {v};\n{p}__rt.markCommitError();\n{p}return __rv;\n"
                ));
            }
            Stmt::Trap(name) => {
                self.cf_node(crate::nir::CountNode::Exit);
                out.push_str(&format!("{p}throw new NoonTrap({});\n", json_string(name)))
            }
            Stmt::Expr(e) => {
                if let ExprKind::Effect(eff @ Effect::RowWrite { .. }, args) = &e.kind {
                    let a = self.nir_args(f, args, ctx);
                    if let Some(tx) = self.tx.as_mut() {
                        tx.stmt_write = true;
                    }
                    let block = self.nir_row_write(f, eff, &a, args, ctx, ind, WriteBind::None);
                    if let Some(tx) = self.tx.as_mut() {
                        tx.stmt_write = false;
                    }
                    out.push_str(&block);
                    out.push('\n');
                    return;
                }
                if let ExprKind::Lit(_) | ExprKind::Local(_) = e.kind {
                    return;
                }
                let v = self.nir_expr(f, e, ctx);
                out.push_str(&format!("{p}{v};\n"));
            }
            Stmt::ListPush {
                local,
                value,
                owned,
            } => {
                let n = self.local_name(f, *local);
                let v = self.nir_expr(f, value, ctx);
                if !*owned {
                    out.push_str(&format!("{p}{n} = {n}.slice();\n"));
                }
                out.push_str(&format!("{p}{n}.push({v});\n"));
            }
            Stmt::MapSet {
                local,
                key,
                value,
                owned,
            } => {
                let n = self.local_name(f, *local);
                let k = self.nir_expr(f, key, ctx);
                let v = self.nir_expr(f, value, ctx);
                if !*owned {
                    out.push_str(&format!("{p}{n} = {n}.copy();\n"));
                }
                out.push_str(&format!("{p}{n}.setOwned({k}, {v});\n"));
            }
            Stmt::MapRemove { local, key, owned } => {
                let n = self.local_name(f, *local);
                let k = self.nir_expr(f, key, ctx);
                if !*owned {
                    out.push_str(&format!("{p}{n} = {n}.copy();\n"));
                }
                out.push_str(&format!("{p}{n}.removeOwned({k});\n"));
            }
        }
    }

    pub(crate) fn pat_cond(&self, subj: &str, sty: &Type, pt: &Pat) -> String {
        match pt {
            Pat::Wildcard => "true".into(),
            Pat::Bool(b) => format!("{subj} === {b}"),
            Pat::Int(n) => format!("{subj} === {n}"),
            Pat::Str(s) => format!("{subj} === {}", json_string(s)),
            Pat::None => format!("{subj} === null"),
            Pat::Some => format!("{subj} !== null"),
            Pat::Ok => format!("{subj}.__tag === \"Ok\""),
            Pat::Err => format!("{subj}.__tag === \"Error\""),
            Pat::Pending => format!("{subj}.__tag === \"Pending\""),
            Pat::Confirmed => format!("{subj}.__tag === \"Confirmed\""),
            Pat::Variant(v) => {
                let Type::Enum(e) = sty else {
                    panic!("variant pattern on non-enum")
                };
                let info = &self.tir.enums[*e];
                let name = json_string(&info.variants[*v].name);
                if info.is_unit {
                    format!("{subj} === {name}")
                } else {
                    format!("{subj}.__tag === {name}")
                }
            }
        }
    }

    fn nir_args(&mut self, f: &Function, args: &[Expr], ctx: FxCtx) -> Vec<String> {
        args.iter().map(|a| self.nir_expr(f, a, ctx)).collect()
    }

    /// Prints an expression.
    pub fn nir_expr(&mut self, f: &Function, e: &Expr, ctx: FxCtx) -> String {
        match &e.kind {
            ExprKind::Lit(v) => match js_literal(self.tir, &e.ty, v) {
                Some(s) => s,
                None => panic!("no literal form for {v:?}"),
            },
            ExprKind::Local(l) => self.local_name(f, *l),
            ExprKind::ConstRef(i) => self.nir.consts[*i].name.clone(),
            ExprKind::And(a, b) => {
                let a = self.nir_expr(f, a, ctx);
                let b = self.nir_expr(f, b, ctx);
                format!("(({a}) && ({b}))")
            }
            ExprKind::Or(a, b) => {
                let a = self.nir_expr(f, a, ctx);
                let b = self.nir_expr(f, b, ctx);
                format!("(({a}) || ({b}))")
            }
            ExprKind::Cond(c, t, el) => {
                let c = self.nir_expr(f, c, ctx);
                let t = self.nir_expr(f, t, ctx);
                let el = self.nir_expr(f, el, ctx);
                format!("(({c}) ? ({t}) : ({el}))")
            }
            ExprKind::Call(callee, args) => {
                let target = &self.nir.functions[*callee];
                if let FnOrigin::ServerDef(d_idx) = target.origin {
                    let n = self.tir.defs[d_idx].name.clone();
                    let jn = crate::emit::js::js_ident(&n);
                    let mut xs = vec![
                        "__host".to_string(),
                        "__viewer".to_string(),
                        "__rt".to_string(),
                    ];
                    xs.extend(self.nir_args(f, args, ctx));
                    self.count_call(crate::nir::OwnerKind::Def, &n);
                    return format!("(await srvfn_{jn}({}))", xs.join(", "));
                }
                let name = crate::emit::js::js_ident(&target.name);
                let client = matches!(target.origin, FnOrigin::ClientDef(_));
                let mut xs = Vec::new();
                if client {
                    xs.push("__ctx".to_string());
                }
                let host = !client && ctx.server();
                if host {
                    xs.push("__host".to_string());
                }
                xs.extend(self.nir_args(f, args, ctx));
                if host {
                    let n = target.name.clone();
                    self.count_call(crate::nir::OwnerKind::Def, &n);
                }
                let prefix = if host { "srvfn_" } else { "fn_" };
                let call = format!("{prefix}{name}({})", xs.join(", "));
                if client {
                    format!("(await {call})")
                } else {
                    call
                }
            }
            ExprKind::Effect(eff, args) => self.nir_effect(f, eff, args, ctx),
            ExprKind::Op(op, args) => self.nir_op(f, op, args, &e.ty, ctx),
        }
    }

    fn nir_effect(&mut self, f: &Function, eff: &Effect, args: &[Expr], ctx: FxCtx) -> String {
        let a = self.nir_args(f, args, ctx);
        match eff {
            Effect::Now => match ctx {
                FxCtx::Client => "__ctx.instant".into(),
                _ => "__host.instant".into(),
            },
            Effect::NextId => match ctx {
                FxCtx::Client => "newUuidV7(__ctx.host, __ctx.instant)".into(),
                _ => "newUuidV7(__host, __host.instant)".into(),
            },
            Effect::StoreGetRow { table, bang } => {
                let name = self.tir.table_name(*table).to_string();
                let sql = sql_table_name(&name);
                let id = &a[0];
                if self.table_mode() && ctx.server() {
                    return self.tx_get_row(f, *table, *bang, &args[0], id, ctx);
                }
                match ctx {
                    FxCtx::Host => format!("__srvGetRow(__host, {sql:?}, {name:?}, {id})"),
                    FxCtx::Action if *bang => format!(
                        "(() => {{ const __r = __srvGetRow(__host, {sql:?}, {name:?}, {id}); if (!__r) throw new __NoonNotFound(); return __r; }})()"
                    ),
                    FxCtx::Action => format!("__srvGetRow(__host, {sql:?}, {name:?}, {id})"),
                    FxCtx::Mutation => {
                        let miss = if *bang {
                            "throw new __NoonNotFound();"
                        } else {
                            "return null;"
                        };
                        format!(
                            "(() => {{ const __r = __srvGetRow(__host, {sql:?}, {name:?}, {id}); if (!__r || !policy_{name}(__host, __viewer, \"read\", __r)) {miss} return __r; }})()"
                        )
                    }
                    FxCtx::Store | FxCtx::Client => format!("__store.getRow({name:?}, idOf({id}))"),
                }
            }
            Effect::CompGet(c) => {
                let cname = self.tir.components[*c].name.clone();
                if ctx.server() && self.table_mode() {
                    let get = self.get_comp_js(*c, &a[0]);
                    if ctx == FxCtx::Mutation && self.tir.components[*c].has_policy {
                        let tref = TableRef::Component(*c);
                        let q = self.own_q(tref, crate::ast::PolicyAction::Read);
                        let check = self.existing_own_check_js(
                            tref,
                            crate::ast::PolicyAction::Read,
                            q,
                            "__c",
                        );
                        format!("((__c) => __c !== null && ({check}) ? __c : null)({get})")
                    } else {
                        get
                    }
                } else if ctx.server() {
                    let get = format!(
                        "__srvGetComp(__host, {:?}, {cname:?}, idOf({}))",
                        sql_table_name(&cname),
                        a[0]
                    );
                    if ctx == FxCtx::Mutation && self.tir.components[*c].has_policy {
                        format!(
                            "((__c) => __c !== null && policy_{cname}(__host, __viewer, \"read\", __c.entity_id, __c) ? __c : null)({get})"
                        )
                    } else {
                        get
                    }
                } else {
                    format!("(({}).__comp_{cname} ?? null)", a[0])
                }
            }
            Effect::TagHas(t) => {
                let tname = self.tir.tags[*t].name.clone();
                if self.tir.tags[*t].tier == TagTier::Client {
                    if self.ssr {
                        "false".into()
                    } else {
                        format!("__store.hasLocalTag({tname:?}, idOf({}))", a[0])
                    }
                } else if ctx.server() && self.table_mode() {
                    if ctx == FxCtx::Mutation && self.tir.tags[*t].has_policy {
                        let has = self.has_tag_js(*t, "__r.id");
                        let tref = TableRef::Tag(*t);
                        let q = self.own_q(tref, crate::ast::PolicyAction::Read);
                        let check = self.existing_own_check_js(
                            tref,
                            crate::ast::PolicyAction::Read,
                            q,
                            "__r",
                        );
                        format!("((__r) => {has} && ({check}))({})", a[0])
                    } else {
                        self.has_tag_js(*t, &a[0])
                    }
                } else if ctx.server() {
                    if ctx == FxCtx::Mutation && self.tir.tags[*t].has_policy {
                        let has = format!(
                            "__srvHasTag(__host, {:?}, idOf(__r))",
                            sql_table_name(&tname)
                        );
                        format!(
                            "((__r) => {has} && policy_{tname}(__host, __viewer, \"read\", __r.id, __r))({})",
                            a[0]
                        )
                    } else {
                        format!(
                            "__srvHasTag(__host, {:?}, idOf({}))",
                            sql_table_name(&tname),
                            a[0]
                        )
                    }
                } else {
                    format!("Boolean(({}).has_{tname})", a[0])
                }
            }
            Effect::ViewerCurrent => {
                if ctx.server() {
                    "(__viewer ? __viewer.user : null)".into()
                } else {
                    "__store.getViewer()".into()
                }
            }
            Effect::ViewerRequired => "__viewer.user".into(),
            Effect::DeriveCall(d) => {
                let name = self.tir.derives[*d].name.clone();
                if ctx.server() {
                    self.count_call(crate::nir::OwnerKind::Derive, &name);
                    let mut xs = vec!["__host".to_string(), "__viewer".to_string()];
                    xs.extend(a);
                    format!("srv_derive_{name}({})", xs.join(", "))
                } else {
                    let mut xs = vec!["__store".to_string()];
                    xs.extend(a);
                    let prefix = if self.ssr { "ssr_" } else { "" };
                    format!("{prefix}derive_{name}({})", xs.join(", "))
                }
            }
            Effect::QueryCall(q) => {
                let name = self.tir.queries[*q].name.clone();
                if ctx.server() {
                    self.count_call(crate::nir::OwnerKind::Query, &name);
                    let mut xs = vec!["__host".to_string(), "__viewer".to_string()];
                    xs.extend(a);
                    format!("srv_query_{name}({})", xs.join(", "))
                } else {
                    let mut xs = vec!["__store".to_string()];
                    xs.extend(a);
                    let prefix = if self.ssr { "ssr_" } else { "" };
                    format!("{prefix}query_{name}({})", xs.join(", "))
                }
            }
            Effect::ResourceRead { resource, field } => {
                let r = &self.tir.client_resources[*resource].name;
                format!("__store.resources.{r}.{field}")
            }
            Effect::ActionPending(_) if self.ssr => "false".into(),
            Effect::ActionPending(i) => {
                format!(
                    "__store.isActionPending({:?})",
                    self.tir.server_actions[*i].name
                )
            }
            Effect::TagAdd(t) => format!(
                "__ctx.store.addLocalTag({:?}, {})",
                self.tir.tags[*t].name, a[0]
            ),
            Effect::TagRemove(t) => {
                format!(
                    "__ctx.store.removeLocalTag({:?}, {})",
                    self.tir.tags[*t].name, a[0]
                )
            }
            Effect::TagClear(t) => {
                format!("__ctx.store.clearLocalTag({:?})", self.tir.tags[*t].name)
            }
            Effect::ResourceWrite { resource, field } => {
                let r = &self.tir.client_resources[*resource].name;
                format!("__ctx.store.setResourceField({r:?}, {field:?}, {})", a[0])
            }
            Effect::Enqueue { mutation, keys } => {
                let pairs: Vec<String> = keys
                    .iter()
                    .zip(&a)
                    .map(|(k, v)| format!("{k}: {v}"))
                    .collect();
                format!(
                    "await __ctx.host.dispatchMutation({:?}, {{ {} }})",
                    self.tir.mutations[*mutation].name,
                    pairs.join(", ")
                )
            }
            Effect::CallAction { action, keys } => {
                let pairs: Vec<String> = keys
                    .iter()
                    .zip(&a)
                    .map(|(k, v)| format!("{k}: {v}"))
                    .collect();
                let info = &self.tir.server_actions[*action];
                let call = format!(
                    "(await __ctx.host.dispatchAction({:?}, {{ {} }}))",
                    info.name,
                    pairs.join(", ")
                );
                if self.ty_contains_map(&info.ret) {
                    let spec = self.emit_ty_spec(&info.ret);
                    format!("hydrateWireVal({call}, {spec})")
                } else {
                    call
                }
            }
            Effect::Navigate => format!("await __ctx.host.navigate({})", a[0]),
            Effect::RelQuery { span, env } => {
                let rq = self.tir.relational_queries[span].clone();
                self.push_vars();
                for l in env {
                    let local = &f.locals[*l];
                    let ty = crate::nir_lower::ty_of(&local.ty);
                    self.bind_var(&local.name, ty);
                }
                let saved = self.enter_ctx(ctx);
                let s = self.emit_server_relational_query(&rq);
                self.leave_ctx(saved);
                self.pop_vars();
                s
            }
            Effect::RowWrite { .. } => {
                let body = self.nir_row_write(f, eff, &a, args, ctx, 2, WriteBind::Return);
                format!("(() => {{\n{body}\n}})()")
            }
            Effect::EnsureRow { span, table, cols } if self.table_mode() => {
                self.tx_ensure(*span, *table, cols, &a)
            }
            Effect::EnsureRow { span, table, cols } => self.nir_ensure(*span, *table, cols, &a),
            Effect::SeedCall(s) => {
                let params = &self.tir.seeds[*s].params;
                let pairs: Vec<String> = params
                    .iter()
                    .zip(&a)
                    .map(|((n, _, _), v)| format!("{n}: {v}"))
                    .collect();
                format!(
                    "(await seed_{}(__host, __rt, {{ {} }}))",
                    self.tir.seeds[*s].name,
                    pairs.join(", ")
                )
            }
            Effect::NamedId(table) => {
                let sql = table
                    .map(|t| sql_table_name(self.tir.table_name(t)))
                    .unwrap_or_default();
                format!("__host.crypto.uuidV5({sql:?}, {})", a[0])
            }
            Effect::PasswordHash => {
                self.cf_action(crate::nir::CountNode::Await);
                format!(
                    "(__markAwait(), await __host.crypto.hashPassword({}))",
                    a[0]
                )
            }
            Effect::PasswordVerify => {
                self.cf_action(crate::nir::CountNode::Await);
                format!(
                    "(__markAwait(), await __host.crypto.verifyPassword({}, {}))",
                    a[0], a[1]
                )
            }
            Effect::Session(op) => {
                self.cf_action(crate::nir::CountNode::TxOpen);
                let viewer = *op == SessionOp::RevokeAll && self.is_viewer_row(&args[0]);
                self.cf_action(crate::nir::CountNode::Session(*op, viewer));
                match op {
                    SessionOp::Create => format!("__sessionCreate({})", a[0]),
                    SessionOp::Revoke => "__sessionRevoke()".into(),
                    SessionOp::RevokeAll => format!("__sessionRevokeAll({})", a[0]),
                }
            }
            Effect::PredicateCall(p) => {
                let pn = self.tir.predicates[*p].name.clone();
                self.count_call(crate::nir::OwnerKind::Predicate, &pn);
                let mut xs = vec!["__host".to_string()];
                xs.extend(a);
                format!(
                    "predicate_{}({})",
                    crate::emit::js::js_ident(&self.tir.predicates[*p].name),
                    xs.join(", ")
                )
            }
        }
    }

    /// Sets the emitter flags the relational query emitter reads for `ctx`;
    /// returns the previous flags.
    pub fn enter_ctx(&mut self, ctx: FxCtx) -> (EmitSide, bool, bool, bool) {
        let saved = (
            self.side,
            self.in_view_or_compute,
            self.in_mutation,
            self.in_server_action,
        );
        if ctx.server() {
            self.side = EmitSide::Server;
            self.in_view_or_compute = false;
        } else {
            self.in_view_or_compute = true;
        }
        self.in_mutation = ctx == FxCtx::Mutation;
        self.in_server_action = ctx == FxCtx::Action;
        saved
    }

    pub fn leave_ctx(&mut self, saved: (EmitSide, bool, bool, bool)) {
        (
            self.side,
            self.in_view_or_compute,
            self.in_mutation,
            self.in_server_action,
        ) = saved;
    }

    /// The effect context the emitter flags describe.
    pub fn cur_ctx(&self) -> FxCtx {
        if self.side == EmitSide::Server && !self.in_view_or_compute {
            if self.in_mutation {
                FxCtx::Mutation
            } else if self.in_server_action {
                FxCtx::Action
            } else {
                FxCtx::Host
            }
        } else {
            FxCtx::Store
        }
    }

    /// A block performing row write `eff` with operands `ops` printed as `a`.
    #[allow(clippy::too_many_arguments)]
    fn nir_row_write(
        &mut self,
        f: &Function,
        eff: &Effect,
        a: &[String],
        ops: &[Expr],
        ctx: FxCtx,
        ind: usize,
        bind_out: WriteBind<'_>,
    ) -> String {
        let Effect::RowWrite { table, kind, cols } = eff else {
            unreachable!()
        };
        if self.table_mode() {
            return self.tx_row_write(f, *table, *kind, cols, a, ops, ctx, ind, bind_out);
        }
        let p = pad(ind);
        let action = ctx != FxCtx::Mutation;
        let tir = self.tir;
        let tname = tir.table_name(*table).to_string();
        let sql_tbl = sql_table_name(&tname);
        let col_info = |n: &str| tir.table_columns(*table).iter().find(|c| c.name == n);
        let ref_val = |n: &str, raw: String| -> String {
            match col_info(n).map(|c| &c.ty) {
                Some(Ty::Scope(_) | Ty::Entity(_) | Ty::Id(_)) => format!("idOf({raw})"),
                Some(Ty::Option(inner))
                    if matches!(inner.as_ref(), Ty::Scope(_) | Ty::Entity(_) | Ty::Id(_)) =>
                {
                    format!("((__v) => __v === null ? null : idOf(__v))({raw})")
                }
                _ => raw,
            }
        };
        let null_lit = |i: usize| {
            ops.get(i)
                .is_some_and(|e| matches!(e.kind, ExprKind::Lit(Value::None)))
        };
        let bind = |i: usize, n: &str| -> String {
            if null_lit(i) {
                return "null".into();
            }
            match col_info(n) {
                Some(c) => JsEmitter::sql_bind_expr(&c.ty, &a[i]),
                None => a[i].clone(),
            }
        };
        match (table, kind) {
            (TableRef::Scope(_) | TableRef::Entity(_), WriteKind::Insert) => {
                let scoped =
                    matches!(table, TableRef::Entity(e) if tir.entities[*e].scope.is_some());
                let mut names = vec!["id".to_string()];
                let mut vals = vec![format!("idOf({})", a[0])];
                let mut obj = vec![format!("id: idOf({})", a[0])];
                let mut i = 1;
                if scoped {
                    let sc = format!("idOf({})", a[1]);
                    names.push("_scope".into());
                    vals.push(sc.clone());
                    obj.push(format!("_scope: {sc}"));
                    i = 2;
                }
                for (k, c) in cols.iter().enumerate() {
                    let j = i + k;
                    names.push(c.clone());
                    vals.push(bind(j, c));
                    let raw = if null_lit(j) {
                        "null".to_string()
                    } else {
                        a[j].clone()
                    };
                    let ov = ref_val(c, raw);
                    obj.push(format!("{c}: {ov}"));
                }
                let ph = vec!["?"; names.len()].join(", ");
                let qnames: Vec<String> = names.iter().map(|c| q_ident(c)).collect();
                let sql = format!(
                    "INSERT INTO {}({}) VALUES ({ph})",
                    q_ident(&sql_tbl),
                    qnames.join(", ")
                );
                let make_row = format!("{{ __noon_table: {tname:?}, {} }}", obj.join(", "));
                let body = if action {
                    format!(
                        "{p}  __ensureTx();\n{p}  const __newRow = {make_row};\n{p}  __host.sql.run({sql:?}, [{}]);\n",
                        vals.join(", ")
                    )
                } else {
                    format!(
                        "{p}  const __newRow = {make_row};\n{p}  if (!policy_{tname}(__host, __viewer, \"insert\", __newRow)) throw new __NoonDenied();\n{p}  __host.sql.run({sql:?}, [{}]);\n",
                        vals.join(", ")
                    )
                };
                match bind_out {
                    WriteBind::None => format!("{p}{{\n{body}{p}}}"),
                    WriteBind::Const(v) => {
                        format!("{p}const {v} = (() => {{\n{body}{p}  return __newRow;\n{p}}})();")
                    }
                    WriteBind::Let(v) => {
                        format!("{p}let {v} = (() => {{\n{body}{p}  return __newRow;\n{p}}})();")
                    }
                    WriteBind::Assign(v) => {
                        format!("{p}{v} = (() => {{\n{body}{p}  return __newRow;\n{p}}})();")
                    }
                    WriteBind::Return => format!("{body}{p}  return __newRow;"),
                }
            }
            (TableRef::Scope(_) | TableRef::Entity(_), WriteKind::Update) => {
                let target = &a[0];
                let mut sets = Vec::new();
                let mut vals = Vec::new();
                let mut patch = Vec::new();
                for (k, c) in cols.iter().enumerate() {
                    sets.push(format!("{} = ?", q_ident(c)));
                    vals.push(bind(k + 1, c));
                    let raw = if null_lit(k + 1) {
                        "null".to_string()
                    } else {
                        a[k + 1].clone()
                    };
                    patch.push(format!("{c}: {}", ref_val(c, raw)));
                }
                let sql = format!(
                    "UPDATE {} SET {} WHERE \"id\" = ?",
                    q_ident(&sql_tbl),
                    sets.join(", ")
                );
                if action {
                    format!(
                        "{p}{{\n{p}  __ensureTx();\n{p}  const __cur = __srvGetRow(__host, {sql_tbl:?}, {tname:?}, idOf({target}));\n{p}  if (!__cur) throw new __NoonNotFound();\n{p}  __host.sql.run({sql:?}, [{}, __cur.id]);\n{p}}}",
                        vals.join(", ")
                    )
                } else {
                    format!(
                        "{p}{{\n{p}  const __cur = __srvGetRow(__host, {sql_tbl:?}, {tname:?}, idOf({target}));\n{p}  if (!__cur || !policy_{tname}(__host, __viewer, \"read\", __cur)) throw new __NoonNotFound();\n{p}  if (!policy_{tname}(__host, __viewer, \"update\", __cur)) throw new __NoonDenied();\n{p}  const __next = {{ ...__cur, {} }};\n{p}  if (!policy_{tname}(__host, __viewer, \"update\", __next)) throw new __NoonDenied();\n{p}  __host.sql.run({sql:?}, [{}, __cur.id]);\n{p}}}",
                        patch.join(", "),
                        vals.join(", ")
                    )
                }
            }
            (TableRef::Scope(_) | TableRef::Entity(_), WriteKind::Delete) => {
                let target = &a[0];
                let sql = format!("DELETE FROM {} WHERE \"id\" = ?", q_ident(&sql_tbl));
                if action {
                    format!(
                        "{p}{{\n{p}  __ensureTx();\n{p}  const __cur = __srvGetRow(__host, {sql_tbl:?}, {tname:?}, idOf({target}));\n{p}  if (!__cur) throw new __NoonNotFound();\n{p}  __host.sql.run({sql:?}, [__cur.id]);\n{p}}}"
                    )
                } else {
                    format!(
                        "{p}{{\n{p}  const __cur = __srvGetRow(__host, {sql_tbl:?}, {tname:?}, idOf({target}));\n{p}  if (!__cur || !policy_{tname}(__host, __viewer, \"read\", __cur)) throw new __NoonNotFound();\n{p}  if (!policy_{tname}(__host, __viewer, \"delete\", __cur)) throw new __NoonDenied();\n{p}  __host.sql.run({sql:?}, [__cur.id]);\n{p}}}"
                    )
                }
            }
            (TableRef::Component(c_idx), _) | (TableRef::Tag(c_idx), _) => {
                let (target_ref, member_sql) = match table {
                    TableRef::Component(_) => (tir.components[*c_idx].target, sql_tbl.clone()),
                    _ => (tir.tags[*c_idx].target, sql_tbl.clone()),
                };
                let target_name = tir.table_name(target_ref).to_string();
                let target_sql = sql_table_name(&target_name);
                let target = &a[0];
                let fetch = format!(
                    "{p}  const __tRow = __srvGetRow(__host, {target_sql:?}, {target_name:?}, idOf({target}));\n"
                );
                let guard = if action {
                    format!("{p}  if (!__tRow) throw new __NoonNotFound();\n")
                } else {
                    format!(
                        "{p}  if (!__tRow || !policy_{target_name}(__host, __viewer, \"read\", __tRow)) throw new __NoonNotFound();\n"
                    )
                };
                let tx = if action {
                    format!("{p}  __ensureTx();\n")
                } else {
                    String::new()
                };
                let body = match (table, kind) {
                    (TableRef::Component(_), WriteKind::Insert) => {
                        let mut names = vec!["entity_id".to_string()];
                        let mut vals = vec!["__tRow.id".to_string()];
                        let mut obj = vec!["entity_id: __tRow.id".to_string()];
                        let mut ups = Vec::new();
                        for (k, c) in cols.iter().enumerate() {
                            names.push(c.clone());
                            vals.push(bind(k + 1, c));
                            let raw = if null_lit(k + 1) {
                                "null".to_string()
                            } else {
                                a[k + 1].clone()
                            };
                            obj.push(format!("{c}: {raw}"));
                            let qc = q_ident(c);
                            ups.push(format!("{qc} = excluded.{qc}"));
                        }
                        let ph = vec!["?"; names.len()].join(", ");
                        let qnames: Vec<String> = names.iter().map(|c| q_ident(c)).collect();
                        let qmem = q_ident(&member_sql);
                        let sql = if ups.is_empty() {
                            format!(
                                "INSERT OR IGNORE INTO {qmem}({}) VALUES ({ph})",
                                qnames.join(", ")
                            )
                        } else {
                            format!(
                                "INSERT INTO {qmem}({}) VALUES ({ph}) ON CONFLICT(\"entity_id\") DO UPDATE SET {}",
                                qnames.join(", "),
                                ups.join(", ")
                            )
                        };
                        if action {
                            format!("{p}  __host.sql.run({sql:?}, [{}]);\n", vals.join(", "))
                        } else {
                            format!(
                                "{p}  const __existing = __srvGetComp(__host, {member_sql:?}, {tname:?}, __tRow.id);\n{p}  const __cRow = {{ {} }};\n{p}  const __act = __existing ? \"update\" : \"insert\";\n{p}  if (!policy_{tname}(__host, __viewer, __act, __tRow.id, __cRow)) throw new __NoonDenied();\n{p}  __host.sql.run({sql:?}, [{}]);\n",
                                obj.join(", "),
                                vals.join(", ")
                            )
                        }
                    }
                    (TableRef::Component(_), _) => {
                        let sql = format!(
                            "DELETE FROM {} WHERE \"entity_id\" = ?",
                            q_ident(&member_sql)
                        );
                        if action {
                            format!("{p}  __host.sql.run({sql:?}, [__tRow.id]);\n")
                        } else {
                            format!(
                                "{p}  const __existing = __srvGetComp(__host, {member_sql:?}, {tname:?}, __tRow.id);\n{p}  if (!__existing) {{\n{p}    if (!policy_{target_name}(__host, __viewer, \"update\", __tRow)) throw new __NoonDenied();\n{p}  }} else {{\n{p}    if (!policy_{tname}(__host, __viewer, \"delete\", __tRow.id, __existing)) throw new __NoonDenied();\n{p}    __host.sql.run({sql:?}, [__tRow.id]);\n{p}  }}\n"
                            )
                        }
                    }
                    (_, WriteKind::Insert) => {
                        let sql = format!(
                            "INSERT OR IGNORE INTO {}(\"entity_id\") VALUES (?)",
                            q_ident(&member_sql)
                        );
                        let check = if action {
                            String::new()
                        } else {
                            format!(
                                "{p}  if (!policy_{tname}(__host, __viewer, \"insert\", __tRow.id, __tRow)) throw new __NoonDenied();\n"
                            )
                        };
                        format!("{check}{p}  __host.sql.run({sql:?}, [__tRow.id]);\n")
                    }
                    _ => {
                        let sql = format!(
                            "DELETE FROM {} WHERE \"entity_id\" = ?",
                            q_ident(&member_sql)
                        );
                        let check = if action {
                            String::new()
                        } else {
                            format!(
                                "{p}  if (!policy_{tname}(__host, __viewer, \"delete\", __tRow.id, __tRow)) throw new __NoonDenied();\n"
                            )
                        };
                        format!("{check}{p}  __host.sql.run({sql:?}, [__tRow.id]);\n")
                    }
                };
                format!("{p}{{\n{tx}{fetch}{guard}{body}{p}}}")
            }
        }
    }

    /// `ensure`: the existing row by its lookup, or a newly inserted one.
    fn nir_ensure(
        &mut self,
        span: crate::source::Span,
        table: TableRef,
        cols: &[String],
        a: &[String],
    ) -> String {
        let op = self.tir.ensure_ops[&span].clone();
        let tname = self.tir.table_name(table).to_string();
        let sql_tbl = sql_table_name(&tname);
        let arg = |n: &str| cols.iter().position(|c| c == n).map(|i| a[i].clone());
        let mut stmts = vec!["__ensureTx();".to_string()];
        let (where_sql, params): (String, Vec<String>) = match &op.lookup {
            crate::tir::EnsureLookup::Id => (
                "\"id\" = ?".into(),
                vec![format!(
                    "idOf({})",
                    arg("id").unwrap_or_else(|| "null".into())
                )],
            ),
            crate::tir::EnsureLookup::UniqueIndex { key_cols, .. } => {
                let mut clauses = Vec::new();
                let mut ps = Vec::new();
                for (arg_name, sql_col, col_ty) in key_cols {
                    clauses.push(format!("{} = ?", q_ident(sql_col)));
                    let v = arg(arg_name).unwrap_or_else(|| "null".into());
                    ps.push(JsEmitter::sql_bind_expr(col_ty, &v));
                }
                (clauses.join(" AND "), ps)
            }
        };
        let select = format!("SELECT * FROM {} WHERE {where_sql}", q_ident(&sql_tbl));
        stmts.push(format!(
            "const __existing = __host.sql.get({select:?}, [{}]);",
            params.join(", ")
        ));
        stmts.push(format!(
            "if (__existing) {{ __existing.__noon_table = {tname:?}; return __normBools({tname:?}, __existing); }}"
        ));
        let id = match arg("id") {
            Some(v) => format!("idOf({v})"),
            None => "newUuidV7(__host, __host.instant)".into(),
        };
        stmts.push(format!("const __ins_id = {id};"));
        let mut names = vec!["id".to_string()];
        let mut vals = vec!["__ins_id".to_string()];
        if matches!(table, TableRef::Entity(e) if self.tir.entities[e].scope.is_some()) {
            names.push("_scope".into());
            vals.push(format!(
                "idOf({})",
                arg("scope").unwrap_or_else(|| "null".into())
            ));
        }
        for col in self.tir.table_columns(table) {
            let v = if col.modifier == crate::ast::ColumnModifier::Stamped {
                "__host.instant".to_string()
            } else if let Some(v) = arg(&col.name) {
                JsEmitter::sql_bind_expr(&col.ty, &v)
            } else {
                "null".to_string()
            };
            names.push(col.name.clone());
            vals.push(v);
        }
        let ph = vec!["?"; names.len()].join(", ");
        let qnames: Vec<String> = names.iter().map(|c| q_ident(c)).collect();
        let insert = format!(
            "INSERT INTO {}({}) VALUES ({ph})",
            q_ident(&sql_tbl),
            qnames.join(", ")
        );
        stmts.push(format!(
            "__host.sql.run({insert:?}, [{}]);",
            vals.join(", ")
        ));
        stmts.push(format!(
            "return __srvGetRow(__host, {sql_tbl:?}, {tname:?}, __ins_id);"
        ));
        format!("((() => {{ {} }})())", stmts.join(" "))
    }

    fn nir_op(&mut self, f: &Function, op: &Op, args: &[Expr], ty: &Type, ctx: FxCtx) -> String {
        let a = self.nir_args(f, args, ctx);
        let call = |name: &str, a: &[String]| format!("{name}({})", a.join(", "));
        match op {
            Op::IntAdd => call("intAdd", &a),
            Op::IntSub => call("intSub", &a),
            Op::IntMul => call("intMul", &a),
            Op::IntDiv => call("intDiv", &a),
            Op::IntRem => call("intRem", &a),
            Op::IntNeg => call("intNeg", &a),
            Op::IntAbs => call("intAbs", &a),
            Op::IntMin => call("intMin", &a),
            Op::IntMax => call("intMax", &a),
            Op::IntToFloat | Op::InstantToMs | Op::OptSome | Op::OptPayload => {
                format!("({})", a[0])
            }
            // Float operands are never `-0.0`, so their sum and difference are
            // never `-0.0` either.
            Op::FloatAdd => call("floatAddNoNegZero", &a),
            Op::FloatSub => call("floatSubNoNegZero", &a),
            Op::FloatMul => call("floatMul", &a),
            Op::FloatDiv => call("floatDiv", &a),
            Op::FloatRem => call("floatRem", &a),
            Op::FloatNeg => format!("floatCanon(-({}))", a[0]),
            Op::FloatAbs => call("floatAbs", &a),
            Op::FloatMin => call("floatMin", &a),
            Op::FloatMax => call("floatMax", &a),
            Op::FloatTrunc => call("floatToInt", &a),
            Op::FloatFloor => call("floatFloor", &a),
            Op::FloatCeil => call("floatCeil", &a),
            Op::FloatRound => call("floatRound", &a),
            Op::Not => format!("!({})", a[0]),
            Op::Cmp(kind, c) => {
                let sym = match c {
                    CmpOp::Lt => "<",
                    CmpOp::Le => "<=",
                    CmpOp::Gt => ">",
                    CmpOp::Ge => ">=",
                };
                if *kind == CmpKind::Str {
                    format!("(strCmp({}, {}) {sym} 0)", a[0], a[1])
                } else {
                    format!("(({}) {sym} ({}))", a[0], a[1])
                }
            }
            Op::Eq(k) => self.eq_js(k, &a[0], &a[1]),
            Op::Ne(k) => format!("!{}", self.eq_js(k, &a[0], &a[1])),
            Op::ToText(k) => match k {
                TextKind::Str | TextKind::UnitEnum(_) => format!("({})", a[0]),
                _ => format!("String({})", a[0]),
            },
            Op::StrConcat => format!("({})", a.join(" + ")),
            Op::StrLen => call("strLen", &a),
            Op::StrSlice => call("strSlice", &a),
            Op::StrIndexOf => call("strIndexOf", &a),
            Op::StrContains => format!("({}).includes({})", a[0], a[1]),
            Op::StrStartsWith => format!("({}).startsWith({})", a[0], a[1]),
            Op::StrEndsWith => format!("({}).endsWith({})", a[0], a[1]),
            Op::StrSplit => call("strSplit", &a),
            Op::StrReplace => call("strReplace", &a),
            Op::StrLower => {
                self.uses_case_table = true;
                format!("__NOON_CASE.lower({})", a[0])
            }
            Op::StrUpper => {
                self.uses_case_table = true;
                format!("__NOON_CASE.upper({})", a[0])
            }
            Op::StrTrim => call("strTrim", &a),
            Op::StrParseInt => call("parseIntStrict", &a),
            Op::StrParseFloat => call("parseFloatStrict", &a),
            Op::ListJoin => format!("({}).join({})", a[0], a[1]),
            Op::OptIsSome => format!("(({}) !== null)", a[0]),
            Op::ResultOk => format!("({{ __tag: \"Ok\", value: {} }})", a[0]),
            Op::ResultErr => format!("({{ __tag: \"Error\", value: {} }})", a[0]),
            Op::ResultPayload | Op::StampedPayload => format!("({}).value", a[0]),
            Op::StampedPending => "({ __tag: \"Pending\" })".into(),
            Op::StampedConfirmed => format!("({{ __tag: \"Confirmed\", value: {} }})", a[0]),
            Op::MakeTuple => {
                let Type::Tuple(fs) = ty else {
                    panic!("tuple type")
                };
                let parts: Vec<String> = fs
                    .iter()
                    .zip(&a)
                    .map(|((n, _), v)| format!("{n}: {v}"))
                    .collect();
                format!("({{ {} }})", parts.join(", "))
            }
            Op::MakeStruct(s) => {
                let parts: Vec<String> = self.tir.structs[*s]
                    .fields
                    .iter()
                    .zip(&a)
                    .map(|((n, _, _), v)| format!("{n}: {v}"))
                    .collect();
                format!("({{ {} }})", parts.join(", "))
            }
            Op::TupleField(i) => {
                let Type::Tuple(fs) = &args[0].ty else {
                    panic!("tuple type")
                };
                format!("({}).{}", a[0], fs[*i].0)
            }
            Op::StructField(s, i) => {
                format!("({}).{}", a[0], self.tir.structs[*s].fields[*i].0)
            }
            Op::MakeVariant(e, v) => {
                let var = &self.tir.enums[*e].variants[*v];
                let mut parts = vec![format!("__tag: {}", json_string(&var.name))];
                for ((n, _, _), x) in var.fields.iter().zip(&a) {
                    parts.push(format!("{n}: {x}"));
                }
                format!("({{ {} }})", parts.join(", "))
            }
            Op::VariantField(e, v, i) => format!(
                "({}).{}",
                a[0], self.tir.enums[*e].variants[*v].fields[*i].0
            ),
            Op::RowField(name) => format!("({}).{name}", a[0]),
            Op::RowStamped(name) => format!(
                "(({0}).{1} != null ? {{ __tag: \"Confirmed\", value: ({0}).{1} }} : {{ __tag: \"Pending\" }})",
                a[0], name
            ),
            Op::RowId => format!("idOf({})", a[0]),
            Op::RowScope => format!("({})._scope", a[0]),
            Op::MakeList => format!("[{}]", a.join(", ")),
            Op::ListLen => format!("({}).length", a[0]),
            Op::ListGet => call("listGet", &a),
            Op::ListSlice => call("listSlice", &a),
            Op::ListDistinct => call("listDistinct", &a),
            Op::ListFirst => call("listFirst", &a),
            Op::ListLast => call("listLast", &a),
            Op::ListContains(k) => match k {
                EqKind::Scalar => format!("({}).includes({})", a[0], a[1]),
                _ => {
                    let eq = self.eq_js(k, "__x", "__y");
                    format!("((__y) => ({}).some((__x) => {eq}))({})", a[0], a[1])
                }
            },
            Op::ListSortByKeys { key, nulls_first } => {
                self.nir_helpers
                    .insert("__sortByKeys".into(), SORT_BY_KEYS_JS.into());
                let kind = match key {
                    Type::Int | Type::Instant | Type::Float | Type::Bool => "num",
                    _ => "str",
                };
                format!(
                    "__sortByKeys({}, {}, {}, {nulls_first}, {kind:?})",
                    a[0], a[1], a[2]
                )
            }
            Op::ListSortMulti(specs) => {
                self.nir_helpers
                    .insert("__sortMulti".into(), SORT_MULTI_JS.into());
                let flags: Vec<String> = specs
                    .iter()
                    .map(|s| {
                        let str_key =
                            !matches!(s.ty, Type::Int | Type::Instant | Type::Float | Type::Bool);
                        format!("[{str_key}, {}, {}]", s.desc, s.nulls_first)
                    })
                    .collect();
                format!(
                    "__sortMulti({}, [{}], [{}])",
                    a[0],
                    a[1..].join(", "),
                    flags.join(", ")
                )
            }
            Op::CheckLimit => call("checkLimit", &a),
            Op::CheckOffset => call("checkOffset", &a),
            Op::ListGroupByKeys => {
                self.nir_helpers
                    .insert("__groupByKeys".into(), GROUP_BY_KEYS_JS.into());
                let Type::Map(k, _) = ty else {
                    panic!("map type")
                };
                format!("__groupByKeys({}, {}, {:?})", a[0], a[1], map_key_kind(k))
            }
            Op::MapEmpty => {
                let Type::Map(k, _) = ty else {
                    panic!("map type")
                };
                format!("NoonMap.empty({:?})", map_key_kind(k))
            }
            Op::MapGet => format!("({}).get({})", a[0], a[1]),
            Op::MapHas => format!("({}).has({})", a[0], a[1]),
            Op::MapLen => format!("({}).length", a[0]),
            Op::MapKeys => format!("({}).keys()", a[0]),
            Op::MapValues => format!("({}).values()", a[0]),
            Op::MapEntries => format!("({}).entries()", a[0]),
            Op::OrderKeyFirst => "OrderKey.first()".into(),
            Op::OrderKeyAfter => call("OrderKey.after", &a),
            Op::OrderKeyBefore => call("OrderKey.before", &a),
            Op::OrderKeyBetween => call("OrderKey.between", &a),
            Op::RegexProgram(i) => format!("__NOON_REGEXES[{i}]"),
            Op::RegexTest => format!("({}).test({})", a[0], a[1]),
            Op::RegexFind => format!("({}).find({})", a[0], a[1]),
            Op::RegexFindAll => format!("({}).findAll({})", a[0], a[1]),
            Op::RegexReplace => format!("({}).replace({}, {})", a[0], a[1], a[2]),
            Op::MatchText => format!("({}).text", a[0]),
            Op::MatchStart => format!("({}).start", a[0]),
            Op::MatchEnd => format!("({}).end", a[0]),
            Op::MatchGroup => format!("({}).group({})", a[0], a[1]),
            Op::RouteUrl(r) => {
                let view = &self.tir.views[self.tir.routes[*r].view_idx].name;
                format!("Routes.{view}({})", a.join(", "))
            }
            Op::ViewerId => format!("({}).id", a[0]),
            Op::ViewerField(name) => format!("({}).user.{name}", a[0]),
        }
    }

    /// JS for `a == b` under comparator `k`.
    fn eq_js(&mut self, k: &EqKind, a: &str, b: &str) -> String {
        match k {
            EqKind::Scalar => format!("(({a}) === ({b}))"),
            EqKind::Row => format!("(idOf({a}) === idOf({b}))"),
            EqKind::Option(Type::Option(inner)) if self.scalar_eq(inner) => {
                format!("(({a}) === ({b}))")
            }
            EqKind::Struct(i) => {
                let name = self.comparator(&Type::Struct(*i));
                format!("{name}({a}, {b})")
            }
            EqKind::Enum(i) => {
                let name = self.comparator(&Type::Enum(*i));
                format!("{name}({a}, {b})")
            }
            EqKind::RegexMatch => {
                let name = self.comparator(&Type::RegexMatch);
                format!("{name}({a}, {b})")
            }
            EqKind::List(t)
            | EqKind::Tuple(t)
            | EqKind::Option(t)
            | EqKind::Result(t)
            | EqKind::Stamped(t)
            | EqKind::Map(t) => {
                let name = self.comparator(t);
                format!("{name}({a}, {b})")
            }
        }
    }

    fn scalar_eq(&self, t: &Type) -> bool {
        matches!(crate::nir_lower::eq_kind(self.tir, t), EqKind::Scalar)
    }

    /// Equality of two JS values `a` and `b` of type `t`, as an expression.
    fn eq_of(&mut self, t: &Type, a: &str, b: &str) -> String {
        let k = crate::nir_lower::eq_kind(self.tir, t);
        self.eq_js(&k, a, b)
    }

    /// Name of the generated comparator for `t`, generating it once per module.
    fn comparator(&mut self, t: &Type) -> String {
        let name = format!("__eq_{}", mangle(t));
        if self.nir_helpers.contains_key(&name) {
            return name;
        }
        self.nir_helpers.insert(name.clone(), String::new());
        let body = match t {
            Type::Option(inner) => {
                let e = self.eq_of(inner, "a", "b");
                format!("  if (a === null || b === null) return a === b;\n  return {e};\n")
            }
            Type::Result(ok, err) => {
                let eo = self.eq_of(ok, "a.value", "b.value");
                let ee = self.eq_of(err, "a.value", "b.value");
                format!("  if (a.__tag !== b.__tag) return false;\n  return a.__tag === \"Ok\" ? {eo} : {ee};\n")
            }
            Type::Stamped(inner) => {
                let e = self.eq_of(inner, "a.value", "b.value");
                format!("  if (a.__tag !== b.__tag) return false;\n  return a.__tag === \"Pending\" || {e};\n")
            }
            Type::List(inner) => {
                let e = self.eq_of(inner, "a[i]", "b[i]");
                format!(
                    "  if (a.length !== b.length) return false;\n  for (let i = 0; i < a.length; i++) if (!{e}) return false;\n  return true;\n"
                )
            }
            Type::Map(_, v) => {
                let e = self.eq_of(v, "x", "y");
                format!("  return NoonMap.equal(a, b, (x, y) => {e});\n")
            }
            Type::Tuple(fs) => {
                let parts: Vec<String> = fs
                    .clone()
                    .iter()
                    .map(|(n, ft)| self.eq_of(ft, &format!("a.{n}"), &format!("b.{n}")))
                    .collect();
                format!("  return {};\n", if parts.is_empty() { "true".into() } else { parts.join(" && ") })
            }
            Type::Struct(s) => {
                let fields: Vec<(String, Ty)> = self.tir.structs[*s]
                    .fields
                    .iter()
                    .map(|(n, t, _)| (n.clone(), t.clone()))
                    .collect();
                let parts: Vec<String> = fields
                    .iter()
                    .map(|(n, ft)| {
                        self.eq_of(&crate::nir_lower::nir_type(ft), &format!("a.{n}"), &format!("b.{n}"))
                    })
                    .collect();
                format!("  return {};\n", if parts.is_empty() { "true".into() } else { parts.join(" && ") })
            }
            Type::Enum(e) => {
                let variants: Vec<(String, Vec<(String, Ty)>)> = self.tir.enums[*e]
                    .variants
                    .iter()
                    .map(|v| (v.name.clone(), v.fields.iter().map(|(n, t, _)| (n.clone(), t.clone())).collect()))
                    .collect();
                let mut s = String::from("  if (a.__tag !== b.__tag) return false;\n  switch (a.__tag) {\n");
                for (vn, fields) in variants {
                    if fields.is_empty() {
                        continue;
                    }
                    let parts: Vec<String> = fields
                        .iter()
                        .map(|(n, ft)| {
                            self.eq_of(&crate::nir_lower::nir_type(ft), &format!("a.{n}"), &format!("b.{n}"))
                        })
                        .collect();
                    s.push_str(&format!("    case {}: return {};\n", json_string(&vn), parts.join(" && ")));
                }
                s.push_str("    default: return true;\n  }\n");
                s
            }
            Type::RegexMatch => "  if (a.start !== b.start || a.end !== b.end || a.text !== b.text) return false;\n  for (let i = 0; i < a._groups.length; i++) if (a._groups[i] !== b._groups[i]) return false;\n  return a._groups.length === b._groups.length;\n".into(),
            other => format!("  return {};\n", {
                let k = crate::nir_lower::eq_kind(self.tir, other);
                self.eq_js(&k, "a", "b")
            }),
        };
        self.nir_helpers.insert(
            name.clone(),
            format!("function {name}(a, b) {{\n{body}}}\n"),
        );
        name
    }

    /// Helper functions the printed NIR calls, in name order.
    pub fn emit_nir_helpers(&self) -> String {
        let mut out = String::new();
        let sorted: BTreeMap<&String, &String> = self.nir_helpers.iter().collect();
        for (_, body) in sorted {
            out.push_str(body);
            out.push('\n');
        }
        out
    }

    /// `export const` declarations for every constant.
    pub fn emit_nir_consts(&mut self) -> String {
        let mut out = String::new();
        let order = self.tir.const_order.clone();
        for idx in order {
            let name = &self.tir.consts[idx].name;
            let Some(c) = self.nir.consts.iter().find(|c| &c.name == name).cloned() else {
                continue;
            };
            let val = match &c.value {
                Some(v) => js_literal(self.tir, &c.ty, v).expect("folded constant literal"),
                None => self.nir_value_expr(c.init, FxCtx::Store),
            };
            out.push_str(&format!("export const {} = {val};\n", c.name));
        }
        if !out.is_empty() {
            out.push('\n');
        }
        out
    }

    /// The `style_<Name>` class resolver for style `s`.
    pub fn emit_nir_style(&mut self, s: usize) -> String {
        let entry = self.nir.styles[s].clone();
        let func = self.nir.functions[entry.func].clone();
        let params: Vec<String> = func
            .params
            .iter()
            .map(|p| js_var(&func.locals[*p].name))
            .collect();
        let name = &entry.name;
        match &entry.classes {
            StyleClasses::Fixed(c) => format!(
                "function style_{name}() {{\n  return {};\n}}\n",
                json_string(c)
            ),
            StyleClasses::Table(table) => {
                let entries: Vec<String> = table.iter().map(|c| json_string(c)).collect();
                let mut idx = String::new();
                for (i, p) in func.params.iter().enumerate() {
                    let pn = &params[i];
                    let (digit, radix) = match &func.locals[*p].ty {
                        Type::Bool => (format!("({pn} ? 1 : 0)"), 2),
                        Type::Enum(e) => {
                            let vs = &self.tir.enums[*e].variants;
                            let map: Vec<String> = vs
                                .iter()
                                .enumerate()
                                .map(|(j, v)| format!("{}: {j}", json_string(&v.name)))
                                .collect();
                            (format!("({{ {} }})[{pn}]", map.join(", ")), vs.len())
                        }
                        other => panic!("style table parameter of type {other:?}"),
                    };
                    idx = if i == 0 {
                        digit
                    } else {
                        format!("({idx}) * {radix} + {digit}")
                    };
                }
                format!(
                    "const __style_{name} = [{}];\nfunction style_{name}({}) {{\n  return __style_{name}[{idx}];\n}}\n",
                    entries.join(", "),
                    params.join(", ")
                )
            }
            StyleClasses::Dynamic => {
                let body = self.nir_body(entry.func, FxCtx::Store, 2);
                format!(
                    "function style_{name}({}) {{\n{body}\n}}\n",
                    params.join(", ")
                )
            }
        }
    }
}
