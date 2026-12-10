//! Shared `.noon` → ESM JavaScript emitter for policies, mutations, server
//! actions, queries, and incremental client derives; code prints from NIR.

use std::collections::{BTreeSet, HashMap, HashSet};

use super::nir_js::FxCtx;
use crate::ast::{
    self, CallArg, ColumnModifier, Expr, ExprKind, NullsOrder, PolicyAction, PolicyAudience,
    PolicyDecl, PolicyEffect, Stmt, StmtKind, StorageTier, TagTier,
};
use crate::nir::NirProgram;
use crate::nir_lower::{Fragment, lower_fragment};
use crate::rir::{RirProgram, RouteSliceKind, sql_table_name};
use crate::sql_predicate::{
    ExistsMode, SqlPredicate, SqlVal, SubstEnv, SubstVal, collect_predicate_joins,
    extract_sql_predicate_in, simplify_predicate,
};
use crate::sqlterm;
use crate::tir::{
    CheckedStyle, DeriveKind, PolicyTarget, RelOrderKey, RelSourceKind, RelStage, RelationalQuery,
    TableRef, TirProgram, Ty,
};

/// Wire argument checks: `__checkVal` returns the canonical value (`-0` read as
/// `0`) or `__BAD`; strings must be well-formed UTF-16 and objects must carry
/// exactly their declared keys.
const WIRE_CHECK_JS: &str = r#"const __BAD = Symbol("bad_request");
function __exactKeys(v, n) { return v !== null && typeof v === "object" && !Array.isArray(v) && Object.keys(v).length === n; }
function __checkFields(v, fields, out) {
  for (const [n, s] of fields) {
    if (!Object.prototype.hasOwnProperty.call(v, n)) return false;
    const c = __checkVal(v[n], s);
    if (c === __BAD) return false;
    out[n] = c;
  }
  return true;
}
function __checkVal(v, spec) {
  if (!spec) return v;
  switch (spec.k) {
    case "int": case "instant": return __isSafeInt(v) ? (v === 0 ? 0 : v) : __BAD;
    case "float": return typeof v === "number" && Number.isFinite(v) ? (v === 0 ? 0 : v) : __BAD;
    case "bool": return typeof v === "boolean" ? v : __BAD;
    case "string": case "id": case "table": return typeof v === "string" && v.isWellFormed() && !v.includes("\u0000") ? v : __BAD;
    case "order_key": return typeof v === "string" && __ORDER_KEY_RE.test(v) ? v : __BAD;
    case "unit": return v === null ? null : __BAD;
    case "option": return v === null ? null : __checkVal(v, spec.inner);
    case "result": {
      if (!__exactKeys(v, 2) || (v.__tag !== "Ok" && v.__tag !== "Error")) return __BAD;
      const c = __checkVal(v.value, v.__tag === "Ok" ? spec.ok : spec.err);
      return c === __BAD ? __BAD : { __tag: v.__tag, value: c };
    }
    case "list": {
      if (!Array.isArray(v)) return __BAD;
      const out = [];
      for (const x of v) {
        const c = __checkVal(x, spec.inner);
        if (c === __BAD) return __BAD;
        out.push(c);
      }
      return out;
    }
    case "map": {
      if (!Array.isArray(v)) return __BAD;
      const out = [];
      const seen = new Set();
      for (const pair of v) {
        if (!Array.isArray(pair) || pair.length !== 2) return __BAD;
        const k = __checkVal(pair[0], spec.key);
        const x = __checkVal(pair[1], spec.val);
        if (k === __BAD || x === __BAD || seen.has(k)) return __BAD;
        seen.add(k);
        out.push([k, x]);
      }
      return out;
    }
    case "record": {
      const out = {};
      return __exactKeys(v, spec.fields.length) && __checkFields(v, spec.fields, out) ? out : __BAD;
    }
    case "unit_enum": return typeof v === "string" && spec.variants.includes(v) ? v : __BAD;
    case "payload_enum": {
      if (v === null || typeof v !== "object" || typeof v.__tag !== "string" || !Object.prototype.hasOwnProperty.call(spec.variants, v.__tag)) return __BAD;
      const fields = spec.variants[v.__tag];
      const out = { __tag: v.__tag };
      return __exactKeys(v, fields.length + 1) && __checkFields(v, fields, out) ? out : __BAD;
    }
    default: return __BAD;
  }
}
function __validateVal(v, spec) { return __checkVal(v, spec) !== __BAD; }
function __checkArgs(args, params) {
  if (!__exactKeys(args, params.length)) return __BAD;
  const out = {};
  return __checkFields(args, params, out) ? out : __BAD;
}
function __checkPath(p) {
  if (p === null) return true;
  const m = matchRoute(p);
  return m === null || !m.badRequest;
}
function __checkEnvelope(p, keys) {
  if (p === null || typeof p !== "object" || Array.isArray(p)) return false;
  let n = 0;
  for (const k of Object.keys(p)) {
    if (k === "path" && keys.includes(k)) {
      if (!__checkPath(p.path)) return false;
      n += 1;
    } else if (keys.includes(k)) {
      n += 1;
    } else {
      return false;
    }
  }
  return n === keys.length;
}

"#;

#[derive(Clone, Copy, PartialEq, Eq)]
pub enum EmitSide {
    Server,
    Client,
}

pub struct JsEmitter<'a> {
    pub tir: &'a TirProgram,
    pub rir: &'a RirProgram,
    pub side: EmitSide,
    pub in_mutation: bool,
    pub in_server_action: bool,
    pub in_view_or_compute: bool,
    /// Tracks local variable types in current scope for exact operator/method lowering.
    pub var_types: Vec<HashMap<String, Ty>>,
    /// Set once emitted code calls `.to_lower` or `.to_upper` (reads `__NOON_CASE`).
    pub uses_case_table: bool,
    pub nir: &'a NirProgram,
    /// Module-local helper functions (comparators, sort and group helpers) by name.
    pub nir_helpers: HashMap<String, String>,
    /// Whether store reads print for server rendering over a `SliceReader`.
    pub ssr: bool,
    /// The statement table being collected while `server.mjs` prints; `None`
    /// prints statement text (migration backfills, the harness, the oracle).
    pub stmts: Option<super::stmts::StmtRegistry>,
    /// Transaction memory of the mutation, action, or seed body printing.
    pub tx: Option<super::server::TxState>,
    /// Server relational chains fetch whole tables and filter in JavaScript.
    pub no_pushdown: bool,
    /// Prints the policy oracle's checks after each SQL policy decision.
    #[cfg(test)]
    pub oracle: bool,
}

/// The `__NOON_CASE` table declaration embedded in modules that call `.to_lower` or `.to_upper`.
pub const CASE_TABLE_JS: &str = include_str!("case_table.js");

impl<'a> JsEmitter<'a> {
    pub fn new(
        tir: &'a TirProgram,
        rir: &'a RirProgram,
        nir: &'a NirProgram,
        side: EmitSide,
    ) -> JsEmitter<'a> {
        JsEmitter {
            tir,
            rir,
            side,
            in_mutation: false,
            in_server_action: false,
            in_view_or_compute: false,
            var_types: vec![HashMap::new()],
            uses_case_table: false,
            nir,
            nir_helpers: HashMap::new(),
            ssr: false,
            stmts: None,
            tx: None,
            no_pushdown: false,
            #[cfg(test)]
            oracle: false,
        }
    }

    /// The case table declaration when emitted code reads it, otherwise nothing.
    pub fn emit_case_table(&self) -> &'static str {
        if self.uses_case_table {
            CASE_TABLE_JS
        } else {
            ""
        }
    }

    pub fn push_vars(&mut self) {
        self.var_types.push(HashMap::new());
    }

    pub fn pop_vars(&mut self) {
        self.var_types.pop();
    }

    pub fn bind_var(&mut self, name: &str, ty: Ty) {
        if let Some(top) = self.var_types.last_mut() {
            top.insert(name.to_string(), ty);
        }
    }

    pub fn emit_regexes(&self) -> String {
        if self.tir.compiled_regexes.is_empty() {
            return String::new();
        }
        let mut out = String::from("const __NOON_REGEXES = Object.freeze([\n");
        for compiled in self.tir.compiled_regexes.values() {
            out.push_str(&format!("  new NoonRegex({}),\n", compiled.to_js_literal()));
        }
        out.push_str("]);\n\n");
        out
    }

    pub fn emit_consts(&mut self) -> String {
        self.emit_nir_consts()
    }

    pub fn emit_shared_header(&mut self) -> String {
        let mut out = String::new();

        // Pure `function` and `server function` declarations, sorted canonically by name.
        // Shared `fn_<name>` reads hydrated rows and is byte-identical on server (SSR,
        // compute derives) and client; the server also gets `srvfn_<name>(__host, ...)`
        // for shared functions and `async function srvfn_<name>(__host, __viewer, __rawRt, ...)`
        // for `server function`s (never emitted on the client).
        let mut shared_defs: Vec<&ast::DefDecl> = self
            .tir
            .ast
            .items
            .iter()
            .filter_map(|item| match &item.kind {
                ast::ItemKind::Def(d) if d.tier == ast::DefTier::Shared => Some(d),
                ast::ItemKind::Def(d)
                    if d.tier == ast::DefTier::Server && self.side == EmitSide::Server =>
                {
                    Some(d)
                }
                _ => None,
            })
            .collect();
        shared_defs.sort_by(|a, b| a.name.name.cmp(&b.name.name));
        for d in shared_defs {
            let prev_side = self.side;
            let prev_vc = self.in_view_or_compute;
            if d.tier == ast::DefTier::Shared {
                self.side = EmitSide::Client;
                self.in_view_or_compute = false;
                out.push_str(&self.emit_def(d, false));
                self.side = prev_side;
                out.push('\n');
            }
            if self.side == EmitSide::Server {
                self.in_view_or_compute = false;
                self.begin_owner(crate::nir::OwnerKind::Def, &d.name.name);
                let def = self.emit_def(d, true);
                self.end_owner();
                out.push_str(&def);
                out.push('\n');
            }
            self.in_view_or_compute = prev_vc;
        }

        out.push_str(&self.emit_routes());

        // Style class resolvers (shared between SSR and client DOM), sorted canonically by name.
        let mut styles = self.tir.styles.styles.clone();
        styles.sort_by(|a, b| a.name.cmp(&b.name));
        for st in &styles {
            out.push_str(&self.emit_style_fn(st));
            out.push('\n');
        }

        // Incremental client derives, or on the server the derives SSR reads.
        if self.side == EmitSide::Server {
            out.push_str(&self.emit_ssr_derives());
        } else {
            out.push_str(&self.emit_client_derives());
        }

        out
    }

    /// The route table in specificity order (`__ROUTE_TABLE`: each route's
    /// name, path segments, and query schema) and the route URL builders
    /// (`Routes.<ViewName>(args)`), sorted canonically by view name.
    pub(super) fn emit_routes(&self) -> String {
        let tir = self.tir;
        let mut out = String::from("const __ROUTE_TABLE = [\n");
        for route in &tir.routes {
            let vname = &tir.views[route.view_idx].name;
            let segs: Vec<String> = route
                .path
                .split('/')
                .filter(|s| !s.is_empty())
                .map(|seg| match seg.strip_prefix(':') {
                    Some(pp) => {
                        let ty = &route.params.iter().find(|(n, _)| n == pp).unwrap().1;
                        format!("{{ p: {}, t: {} }}", json_str(pp), route_type_js(tir, ty))
                    }
                    None => json_str(seg),
                })
                .collect();
            let query: Vec<String> = route
                .query
                .iter()
                .map(|q| {
                    format!(
                        "{{ n: {}, t: {}, o: {}, d: {} }}",
                        json_str(&q.name),
                        route_type_js(tir, &q.ty),
                        matches!(q.ty, Ty::Option(_)),
                        route_default_js(tir, &q.ty, &q.default)
                    )
                })
                .collect();
            out.push_str(&format!(
                "  {{ name: {}, segs: [{}], query: [{}] }},\n",
                json_str(vname),
                segs.join(", "),
                query.join(", ")
            ));
        }
        out.push_str("];\n\nexport const Routes = {\n");
        let mut route_idxs: Vec<usize> = (0..tir.routes.len()).collect();
        route_idxs.sort_by(|a, b| {
            let va = &tir.views[tir.routes[*a].view_idx].name;
            let vb = &tir.views[tir.routes[*b].view_idx].name;
            va.cmp(vb)
        });
        for r_idx in route_idxs {
            let route = &tir.routes[r_idx];
            let vname = &tir.views[route.view_idx].name;
            let pnames: Vec<String> = route.params.iter().map(|(n, _)| js_var(n)).collect();
            let path_args: Vec<String> = route
                .path
                .split('/')
                .filter_map(|s| s.strip_prefix(':'))
                .map(js_var)
                .collect();
            let query_args: Vec<String> = route.query.iter().map(|q| js_var(&q.name)).collect();
            out.push_str(&format!(
                "  {vname}({}) {{ return routeUrl(__ROUTE_TABLE[{r_idx}], [{}], [{}]); }},\n",
                pnames.join(", "),
                path_args.join(", "),
                query_args.join(", ")
            ));
        }
        out.push_str("};\n\n");
        out
    }

    pub fn emit_local_defs(&mut self) -> String {
        let mut out = String::new();
        let mut client_defs: Vec<&ast::DefDecl> = self
            .tir
            .ast
            .items
            .iter()
            .filter_map(|item| match &item.kind {
                ast::ItemKind::Def(d) if d.tier == ast::DefTier::Client => Some(d),
                _ => None,
            })
            .collect();
        client_defs.sort_by(|a, b| a.name.name.cmp(&b.name.name));
        for d in client_defs {
            out.push_str(&self.emit_def(d, false));
            out.push('\n');
        }
        out
    }

    pub fn emit_initial_resources(&mut self) -> String {
        let mut out = String::from("export const INITIAL_RESOURCES = {\n");
        let mut resources: Vec<&ast::ClientResourceDecl> = self
            .tir
            .ast
            .items
            .iter()
            .filter_map(|item| match &item.kind {
                ast::ItemKind::ClientResource(r) => Some(r),
                _ => None,
            })
            .collect();
        resources.sort_by(|a, b| a.name.name.cmp(&b.name.name));
        for r in resources {
            out.push_str(&format!("  {}: {{ ", r.name.name));
            let parts: Vec<String> = r
                .fields
                .iter()
                .map(|f| {
                    let v = f
                        .default
                        .as_ref()
                        .map(|e| self.emit_expr(e))
                        .unwrap_or_else(|| "null".into());
                    format!("{}: {v}", f.name.name)
                })
                .collect();
            out.push_str(&parts.join(", "));
            out.push_str(" },\n");
        }
        out.push_str("};\n");
        out
    }

    pub(super) fn emit_def(&mut self, d: &ast::DefDecl, host: bool) -> String {
        let idx = self.tir.def_by_name[&d.name.name];
        let f = self.nir.def_fns[&idx];
        if d.tier == ast::DefTier::Server {
            let mut params = vec![
                "__host".to_string(),
                "__viewer".to_string(),
                "__rawRt".to_string(),
            ];
            let func = &self.nir.functions[f];
            for p in &func.params {
                params.push(js_var(&func.locals[*p].name));
            }
            let prev_sa = self.in_server_action;
            self.in_server_action = true;
            self.begin_tx_body(f, false);
            let body = self.nir_body(f, FxCtx::Action, 2);
            let decls = self.take_decls();
            self.tx = None;
            self.in_server_action = prev_sa;
            return format!(
                "async function srvfn_{}({}) {{\n  const {{ markAwait: __markAwait, sessionCreate: __sessionCreate, sessionRevoke: __sessionRevoke, sessionRevokeAll: __sessionRevokeAll }} = __rawRt;\n  const __tx = __rawRt.tx;\n  const __ensureTx = () => {{ __viewer = __rawRt.ensureTx(); return __viewer; }};\n  const __rt = {{ ...__rawRt, ensureTx: __ensureTx }};\n{decls}{body}\n}}\n",
                js_ident(&d.name.name),
                params.join(", ")
            );
        }
        let is_client = d.tier == ast::DefTier::Client;
        let mut params = Vec::new();
        if is_client {
            params.push("__ctx".to_string());
        }
        if host {
            params.push("__host".to_string());
        }
        let func = &self.nir.functions[f];
        for p in &func.params {
            params.push(js_var(&func.locals[*p].name));
        }
        let ctx = if is_client {
            FxCtx::Client
        } else if host {
            FxCtx::Host
        } else {
            FxCtx::Store
        };
        let body = self.nir_body(f, ctx, 2);
        let async_kw = if is_client { "async " } else { "" };
        let store_bind = if is_client {
            "  const __store = __ctx.store;\n"
        } else {
            ""
        };
        let prefix = if host { "srvfn_" } else { "fn_" };
        format!(
            "{async_kw}function {prefix}{}({}) {{\n{store_bind}{body}\n}}\n",
            js_ident(&d.name.name),
            params.join(", ")
        )
    }

    fn emit_style_fn(&mut self, st: &CheckedStyle) -> String {
        let s = self.nir.style_by_name[&st.name];
        self.emit_nir_style(s)
    }

    /// For a query some route loads as `Query` slices: whether it returns
    /// one row (`.first()`) and whether its rows are tuples.
    pub(super) fn query_slice_derive(&self, name: &str) -> Option<(bool, bool)> {
        self.rir
            .routes
            .iter()
            .flat_map(|r| &r.slices)
            .find_map(|s| match &s.kind {
                RouteSliceKind::Query {
                    derive_name,
                    first,
                    tuple,
                    ..
                } if derive_name == name => Some((*first, *tuple)),
                _ => None,
            })
    }

    fn client_reachable_derives(&self) -> HashSet<usize> {
        let mut reached = HashSet::new();
        let mut stack: Vec<usize> = Vec::new();
        for v in &self.tir.views {
            for &d_idx in &v.called_derives {
                if reached.insert(d_idx) {
                    stack.push(d_idx);
                }
            }
        }
        // Also collect derives called from client functions or view/handler/route fragments.
        for f in &self.nir.functions {
            if matches!(
                f.origin,
                crate::nir::FnOrigin::ClientDef(_) | crate::nir::FnOrigin::Fragment
            ) {
                fn walk_stmts(
                    stmts: &[crate::nir::Stmt],
                    reached: &mut HashSet<usize>,
                    stack: &mut Vec<usize>,
                ) {
                    fn walk_expr(
                        e: &crate::nir::Expr,
                        reached: &mut HashSet<usize>,
                        stack: &mut Vec<usize>,
                    ) {
                        match &e.kind {
                            crate::nir::ExprKind::Effect(
                                crate::nir::Effect::DeriveCall(d),
                                args,
                            ) => {
                                if reached.insert(*d) {
                                    stack.push(*d);
                                }
                                for a in args {
                                    walk_expr(a, reached, stack);
                                }
                            }
                            crate::nir::ExprKind::Effect(_, args)
                            | crate::nir::ExprKind::Op(_, args)
                            | crate::nir::ExprKind::Call(_, args) => {
                                for a in args {
                                    walk_expr(a, reached, stack);
                                }
                            }
                            crate::nir::ExprKind::And(a, b) | crate::nir::ExprKind::Or(a, b) => {
                                walk_expr(a, reached, stack);
                                walk_expr(b, reached, stack);
                            }
                            crate::nir::ExprKind::Cond(c, t, f) => {
                                walk_expr(c, reached, stack);
                                walk_expr(t, reached, stack);
                                walk_expr(f, reached, stack);
                            }
                            crate::nir::ExprKind::Lit(_)
                            | crate::nir::ExprKind::Local(_)
                            | crate::nir::ExprKind::ConstRef(_) => {}
                        }
                    }
                    for s in stmts {
                        match s {
                            crate::nir::Stmt::Let(_, e)
                            | crate::nir::Stmt::Assign(_, e)
                            | crate::nir::Stmt::Expr(e)
                            | crate::nir::Stmt::Return(Some(e))
                            | crate::nir::Stmt::ReturnCommit(e)
                            | crate::nir::Stmt::ListPush { value: e, .. }
                            | crate::nir::Stmt::MapRemove { key: e, .. } => {
                                walk_expr(e, reached, stack);
                            }
                            crate::nir::Stmt::MapSet { key, value, .. } => {
                                walk_expr(key, reached, stack);
                                walk_expr(value, reached, stack);
                            }
                            crate::nir::Stmt::If(c, a, b) => {
                                walk_expr(c, reached, stack);
                                walk_stmts(a, reached, stack);
                                walk_stmts(b, reached, stack);
                            }
                            crate::nir::Stmt::Switch { arms, default, .. } => {
                                for a in arms {
                                    walk_stmts(&a.body, reached, stack);
                                }
                                if let Some(d) = default {
                                    walk_stmts(d, reached, stack);
                                }
                            }
                            crate::nir::Stmt::For { list, body, .. } => {
                                walk_expr(list, reached, stack);
                                walk_stmts(body, reached, stack);
                            }
                            crate::nir::Stmt::While(c, body, _) => {
                                walk_expr(c, reached, stack);
                                walk_stmts(body, reached, stack);
                            }
                            crate::nir::Stmt::Decl(_)
                            | crate::nir::Stmt::Break
                            | crate::nir::Stmt::Next
                            | crate::nir::Stmt::Return(None)
                            | crate::nir::Stmt::Trap(_) => {}
                        }
                    }
                }
                walk_stmts(&f.body, &mut reached, &mut stack);
            }
        }
        while let Some(d_idx) = stack.pop() {
            for &dep in &self.tir.derives[d_idx].deps {
                if reached.insert(dep) {
                    stack.push(dep);
                }
            }
        }
        reached
    }

    fn emit_client_derives(&mut self) -> String {
        let mut out = String::new();
        let prev_vc = self.in_view_or_compute;
        self.in_view_or_compute = true;
        let reachable = if self.tir.views.is_empty() {
            None
        } else {
            Some(self.client_reachable_derives())
        };

        for &d_idx in &self.tir.derive_order {
            if let Some(ref set) = reachable
                && !set.contains(&d_idx)
            {
                continue;
            }
            let info = self.tir.derives[d_idx].clone();

            self.push_vars();
            let mut param_names = vec!["__store".to_string()];
            let mut key_parts = vec![format!("{:?}", info.name)];
            for (pname, pty) in &info.params {
                self.bind_var(pname, pty.clone());
                let jp = js_var(pname);
                param_names.push(jp.clone());
                key_parts.push(format!("idOf({jp})"));
            }

            let key_expr = format!("JSON.stringify([{}])", key_parts.join(", "));
            if let Some((first, tuple)) = self.query_slice_derive(&info.name) {
                // Loaded as `Query` slices: only the server's rows.
                out.push_str(&format!(
                    "function derive_{}({}) {{\n  const __key = {key_expr};\n  return __store.evalQuerySliceDerive({:?}, __key, {first}, {tuple});\n}}\n\n",
                    info.name,
                    param_names.join(", "),
                    info.name
                ));
            } else if info.kind == DeriveKind::Relational {
                if let Some(rq) = find_derive_or_query_rq(self.tir, d_idx).cloned() {
                    let can_incremental_count = rq.is_count
                        && !rq.stages.iter().any(|s| matches!(s, RelStage::Join { .. }))
                        && nested_any_tables(self.tir, &rq).is_empty()
                        && self.upstream_emits_row_deltas(&rq.source.kind);
                    if can_incremental_count {
                        let spec_js = self.emit_client_relational_count_spec(&rq, info.uses_viewer);
                        out.push_str(&format!(
                            "function derive_{}({}) {{\n  const __key = {key_expr};\n  if (__store.hasAggregate(__key)) return __store.evalAggregateDerive({:?}, __key);\n  return __store.evalRelationalCountDerive({:?}, __key, {spec_js});\n}}\n\n",
                            info.name,
                            param_names.join(", "),
                            info.name,
                            info.name
                        ));
                    } else {
                        let spec_js =
                            self.emit_client_relational_derive_spec(&rq, info.uses_viewer);
                        let agg_check = if rq.is_count {
                            format!(
                                "  if (__store.hasAggregate(__key)) return __store.evalAggregateDerive({:?}, __key);\n",
                                info.name
                            )
                        } else {
                            String::new()
                        };
                        out.push_str(&format!(
                            "function derive_{}({}) {{\n  const __key = {key_expr};\n{agg_check}  return __store.evalRelationalDerive({:?}, __key, {spec_js});\n}}\n\n",
                            info.name,
                            param_names.join(", "),
                            info.name
                        ));
                    }
                }
            } else {
                // Compute derive: collect upstream derive keys used by this derive.
                let mut dep_keys = Vec::new();
                for &dep_idx in &info.deps {
                    let dep_name = &self.tir.derives[dep_idx].name;
                    let dep_params = &self.tir.derives[dep_idx].params;
                    if dep_params.is_empty() {
                        dep_keys.push(format!("JSON.stringify([{dep_name:?}])"));
                    } else if dep_params.len() == info.params.len() {
                        let mut dk = vec![format!("{dep_name:?}")];
                        for (pn, _) in &info.params {
                            dk.push(format!("idOf({})", js_var(pn)));
                        }
                        dep_keys.push(format!("JSON.stringify([{}])", dk.join(", ")));
                    }
                }
                let body = self.nir_body(self.nir.derive_fns[&d_idx], FxCtx::Store, 6);
                let uses_viewer = info.uses_viewer;
                let sources = self.compute_derive_sources(self.nir.derive_fns[&d_idx]);
                out.push_str(&format!(
                    "function derive_{}({}) {{\n  const __key = {key_expr};\n  return __store.evalComputeDerive({:?}, __key, {{\n    usesLocal: true,\n    usesViewer: {uses_viewer},\n    depKeys: [{}],\n{sources}    compute(__store) {{\n{body}\n    }},\n  }});\n}}\n\n",
                    info.name,
                    param_names.join(", "),
                    info.name,
                    dep_keys.join(", ")
                ));
            }
            self.pop_vars();
        }

        // Client/SSR `query` evaluators over `__store`.
        for item in &self.tir.ast.items {
            if let ast::ItemKind::Query(q) = &item.kind
                && let Some(&q_idx) = self.tir.query_by_name.get(&q.name.name)
            {
                let info = self.tir.queries[q_idx].clone();
                self.push_vars();
                let mut param_names = vec!["__store".to_string()];
                for (pname, pty) in &info.params {
                    self.bind_var(pname, pty.clone());
                    param_names.push(js_var(pname));
                }
                let body = self.nir_body(self.nir.query_fns[&q_idx], FxCtx::Store, 2);
                self.pop_vars();
                out.push_str(&format!(
                    "function query_{}({}) {{\n{body}\n}}\n\n",
                    info.name,
                    param_names.join(", ")
                ));
            }
        }

        self.in_view_or_compute = prev_vc;
        out
    }

    /// Server-rendering derives and queries over a `SliceReader`: relational
    /// derives evaluate their chain over the slice rows, compute derives run
    /// their body; each derive instance is evaluated once per render.
    fn emit_ssr_derives(&mut self) -> String {
        let mut out = String::new();
        let prev_vc = self.in_view_or_compute;
        let prev_ssr = self.ssr;
        self.in_view_or_compute = true;
        self.ssr = true;

        for &d_idx in &self.tir.derive_order.clone() {
            let info = self.tir.derives[d_idx].clone();
            self.push_vars();
            let mut param_names = vec!["__store".to_string()];
            let mut key_parts = vec![format!("{:?}", info.name)];
            for (pname, pty) in &info.params {
                self.bind_var(pname, pty.clone());
                let jp = js_var(pname);
                param_names.push(jp.clone());
                key_parts.push(format!("idOf({jp})"));
            }
            let key_expr = format!("JSON.stringify([{}])", key_parts.join(", "));
            let head = format!(
                "function ssr_derive_{}({}) {{\n  const __key = {key_expr};\n",
                info.name,
                param_names.join(", ")
            );
            if let Some((first, _)) = self.query_slice_derive(&info.name) {
                // Loaded as `Query` slices: the server's rows, never the
                // chain over slice rows.
                let one = if first { "__r[0] ?? null" } else { "__r" };
                out.push_str(&format!(
                    "{head}  return __store.memo(__key, () => {{\n    const __r = __store.hasQuerySlice(__key) ? __store.getQuerySlice(__key) : [];\n    return {one};\n  }});\n}}\n\n"
                ));
            } else if info.kind == DeriveKind::Relational {
                if let Some(rq) = find_derive_or_query_rq(self.tir, d_idx).cloned() {
                    let agg = if rq.is_count {
                        "  if (__store.hasAggregate(__key)) return __store.getAggregate(__key);\n"
                    } else {
                        ""
                    };
                    let presorted = self.ssr_presorted(&rq);
                    let q = self.emit_relational_query(&rq, presorted);
                    out.push_str(&format!(
                        "{head}{agg}  return __store.memo(__key, () => {q});\n}}\n\n"
                    ));
                }
            } else {
                let body = self.nir_body(self.nir.derive_fns[&d_idx], FxCtx::Store, 4);
                out.push_str(&format!(
                    "{head}  return __store.memo(__key, () => {{\n{body}\n  }});\n}}\n\n"
                ));
            }
            self.pop_vars();
        }

        for item in &self.tir.ast.items {
            if let ast::ItemKind::Query(q) = &item.kind
                && let Some(&q_idx) = self.tir.query_by_name.get(&q.name.name)
            {
                let info = self.tir.queries[q_idx].clone();
                self.push_vars();
                let mut param_names = vec!["__store".to_string()];
                for (pname, pty) in &info.params {
                    self.bind_var(pname, pty.clone());
                    param_names.push(js_var(pname));
                }
                let body = self.nir_body(self.nir.query_fns[&q_idx], FxCtx::Store, 2);
                self.pop_vars();
                out.push_str(&format!(
                    "function ssr_query_{}({}) {{\n{body}\n}}\n\n",
                    info.name,
                    param_names.join(", ")
                ));
            }
        }

        self.ssr = prev_ssr;
        self.in_view_or_compute = prev_vc;
        out
    }

    /// Whether every route's row slice of `rq`'s source table arrives in the
    /// order `rq` sorts by (its single `.order`, preceded only by `.where`,
    /// then `id`), so its evaluator over slice rows need not sort.
    fn ssr_presorted(&self, rq: &RelationalQuery) -> bool {
        let tref = match rq.source.kind {
            RelSourceKind::Entity(i) => TableRef::Entity(i),
            RelSourceKind::Scope(i) => TableRef::Scope(i),
            RelSourceKind::Derive { .. } => return false,
        };
        if rq.stages.iter().any(|s| matches!(s, RelStage::Join { .. })) {
            return false;
        }
        let orders: Vec<usize> = rq
            .stages
            .iter()
            .enumerate()
            .filter(|(_, s)| matches!(s, RelStage::Order { .. }))
            .map(|(i, _)| i)
            .collect();
        if orders.len() > 1 {
            return false;
        }
        let cols = self.tir.table_columns(tref);
        let mut expected: Vec<crate::rir::OrderByKey> = Vec::new();
        if let Some(&at) = orders.first() {
            if !rq.stages[..at]
                .iter()
                .all(|s| matches!(s, RelStage::Where { .. }))
            {
                return false;
            }
            let RelStage::Order { keys, .. } = &rq.stages[at] else {
                unreachable!()
            };
            for k in keys {
                let ExprKind::Field { target, field } = &k.expr.kind else {
                    return false;
                };
                let ExprKind::Var(p) = &target.kind else {
                    return false;
                };
                if k.params.first() != Some(p) {
                    return false;
                }
                let nullable = if field.name == "id" {
                    false
                } else {
                    match cols.iter().find(|c| c.name == field.name) {
                        Some(c) => matches!(c.ty, Ty::Option(_)),
                        None => return false,
                    }
                };
                let dir = if k.desc {
                    ast::SortDir::Desc
                } else {
                    ast::SortDir::Asc
                };
                let nulls = k.nulls.or(if nullable {
                    Some(NullsOrder::Last)
                } else {
                    None
                });
                expected.push((field.name.clone(), dir, nulls));
            }
        }
        if expected.last().is_none_or(|(c, _, _)| c != "id") {
            expected.push(("id".to_string(), ast::SortDir::Asc, None));
        }
        self.rir.routes.iter().all(|r| {
            r.slices.iter().all(|s| {
                s.table != tref
                    || !matches!(s.kind, RouteSliceKind::Rows)
                    || s.pk_param.is_some()
                    || s.order_by == expected
            })
        })
    }

    fn emit_client_relational_derive_spec(
        &mut self,
        rq: &RelationalQuery,
        uses_viewer: bool,
    ) -> String {
        let (source_table_js, source_derive_key_js, fetch_rows_js, row_ty) = match &rq.source.kind {
            RelSourceKind::Entity(e_idx) => {
                let ename = self.tir.entities[*e_idx].name.clone();
                (
                    format!("{ename:?}"),
                    "null".to_string(),
                    format!("__store.getRows({ename:?})"),
                    Ty::Entity(*e_idx),
                )
            }
            RelSourceKind::Scope(s_idx) => {
                let sname = self.tir.scopes[*s_idx].name.clone();
                (
                    format!("{sname:?}"),
                    "null".to_string(),
                    format!("__store.getRows({sname:?})"),
                    Ty::Scope(*s_idx),
                )
            }
            RelSourceKind::Derive { idx, args } => {
                let target = self.tir.derives[*idx].name.clone();
                let params = self.tir.derives[*idx].params.clone();
                let ordered = self.order_call_args(&params, args);
                let mut key_parts = vec![format!("{target:?}")];
                for a in &ordered {
                    key_parts.push(format!("idOf({a})"));
                }
                let mut call_args = vec!["__store".to_string()];
                call_args.extend(ordered);
                let inner_ty = match &self.tir.derives[*idx].ret {
                    Ty::List(inner) => (**inner).clone(),
                    other => other.clone(),
                };
                (
                    "null".to_string(),
                    format!("JSON.stringify([{}])", key_parts.join(", ")),
                    format!("derive_{target}({})", call_args.join(", ")),
                    inner_ty,
                )
            }
        };

        let mut uses_local = false;
        let mut source_filters = Vec::new();

        if let Some(sc_expr) = &rq.source.scope {
            let sc_js = self.emit_expr(sc_expr);
            source_filters.push(format!(
                "(__row._scope === undefined || __row._scope === idOf({sc_js}))"
            ));
        }

        for &wf in &rq.source.with_filters {
            match wf {
                TableRef::Tag(t_idx) => {
                    let tname = &self.tir.tags[t_idx].name;
                    if self.tir.tags[t_idx].tier == TagTier::Client {
                        uses_local = true;
                        source_filters.push(format!("__store.hasLocalTag({tname:?}, __row.id)"));
                    } else {
                        source_filters.push(format!("Boolean(__row.has_{tname})"));
                    }
                }
                TableRef::Component(c_idx) => {
                    let cname = &self.tir.components[c_idx].name;
                    source_filters.push(format!("__row.__comp_{cname} != null"));
                }
                _ => {}
            }
        }
        for &wof in &rq.source.without_filters {
            match wof {
                TableRef::Tag(t_idx) => {
                    let tname = &self.tir.tags[t_idx].name;
                    if self.tir.tags[t_idx].tier == TagTier::Client {
                        uses_local = true;
                        source_filters.push(format!("!__store.hasLocalTag({tname:?}, __row.id)"));
                    } else {
                        source_filters.push(format!("!__row.has_{tname}"));
                    }
                }
                TableRef::Component(c_idx) => {
                    let cname = &self.tir.components[c_idx].name;
                    source_filters.push(format!("__row.__comp_{cname} == null"));
                }
                _ => {}
            }
        }

        let has_own_order = rq
            .stages
            .iter()
            .any(|s| matches!(s, RelStage::Order { .. }));
        // Comparator of the upstream derive's order, which a chain with no `.order` keeps.
        let inherited_compare = match &rq.source.kind {
            RelSourceKind::Derive { idx, args } if !has_own_order => {
                let params = self.tir.derives[*idx].params.clone();
                let arg_js = self.order_call_args(&params, args);
                Some(self.derive_row_compare_js(*idx, &arg_js))
            }
            _ => None,
        };

        // A nested `.any?()` reads its inner tables, whose writes the
        // incremental path does not see.
        let nested_tables = nested_any_tables(self.tir, rq);
        let needs_full = matches!(inherited_compare, Some(None))
            || !nested_tables.is_empty()
            || !self.upstream_emits_row_deltas(&rq.source.kind)
            || rq.stages.iter().any(|s| {
                matches!(
                    s,
                    RelStage::Join { .. }
                        | RelStage::Offset { .. }
                        | RelStage::Limit { .. }
                        | RelStage::Select { .. }
                        | RelStage::First { .. }
                        | RelStage::Distinct { .. }
                        | RelStage::Any { .. }
                        | RelStage::Count { .. }
                )
            });

        if !needs_full {
            // Fast O(delta) path for single-table filter/sort derives.
            let mut filter_conds = source_filters;
            let mut cmp_lines = Vec::new();

            for st in &rq.stages {
                match st {
                    RelStage::Where { params, cond, .. } => {
                        let p = params.first().map(String::as_str).unwrap_or("__r");
                        let jp = js_var(p);
                        self.push_vars();
                        self.bind_var(p, row_ty.clone());
                        let c_js = self.emit_expr(cond);
                        self.pop_vars();
                        filter_conds.push(format!("(({jp}) => ({c_js}))(__row)"));
                    }
                    RelStage::Order { keys, .. } => {
                        cmp_lines = self.emit_single_row_order_lines(keys, &row_ty);
                    }
                    _ => {}
                }
            }

            let match_expr = if filter_conds.is_empty() {
                "true".to_string()
            } else {
                filter_conds.join(" && ")
            };

            if let Some(Some(compare_js)) = inherited_compare {
                return format!(
                    "{{\n    sourceTable: {source_table_js},\n    sourceDeriveKey: {source_derive_key_js},\n    usesLocal: {uses_local},\n    usesViewer: {uses_viewer},\n    fullRecompute: false,\n    noIdRows: false,\n    matches(__row, __store) {{ return {match_expr}; }},\n    compare: {compare_js},\n    computeFull(__store) {{\n      const __src = {fetch_rows_js};\n      return __src.filter((__row) => {match_expr});\n    }},\n  }}"
                );
            }

            let compare_js = if cmp_lines.is_empty() {
                "(__a, __b) => strCmp(__a.id, __b.id)".to_string()
            } else {
                format!(
                    "(__a, __b) => {{\n{}\n    return 0;\n  }}",
                    cmp_lines.join("\n")
                )
            };

            return format!(
                "{{\n    sourceTable: {source_table_js},\n    sourceDeriveKey: {source_derive_key_js},\n    usesLocal: {uses_local},\n    usesViewer: {uses_viewer},\n    fullRecompute: false,\n    noIdRows: false,\n    matches(__row, __store) {{ return {match_expr}; }},\n    compare: {compare_js},\n    computeFull(__store) {{\n      const __src = {fetch_rows_js};\n      const __res = __src.filter((__row) => {match_expr});\n      __res.sort({compare_js});\n      return __res;\n    }},\n  }}"
            );
        }

        // General full-pipeline path (.join, .limit, .select, .first, .any?).
        let mut extra_tables = Vec::new();
        for st in &rq.stages {
            if let RelStage::Join { target, .. } = st {
                extra_tables.push(format!("{:?}", self.tir.table_name(*target)));
            }
        }
        for t in nested_tables {
            let q = format!("{t:?}");
            if !extra_tables.contains(&q) {
                extra_tables.push(q);
            }
        }
        let has_select = rq
            .stages
            .iter()
            .any(|s| matches!(s, RelStage::Select { .. }));
        let has_join = rq.stages.iter().any(|s| matches!(s, RelStage::Join { .. }));
        let no_id_rows = rq.is_first
            || rq.is_any
            || rq.is_count
            || has_select
            || has_join
            || !self.upstream_emits_row_deltas(&rq.source.kind);
        let compute_body = self.emit_relational_pipeline_body(
            rq,
            &fetch_rows_js,
            &source_filters,
            &row_ty,
            false,
            false,
        );

        format!(
            "{{\n    sourceTable: {source_table_js},\n    sourceDeriveKey: {source_derive_key_js},\n    extraTables: [{}],\n    usesLocal: {uses_local},\n    usesViewer: {uses_viewer},\n    fullRecompute: true,\n    noIdRows: {no_id_rows},\n    matches() {{ return true; }},\n    compare: null,\n    computeFull(__store) {{\n{compute_body}\n    }},\n  }}",
            extra_tables.join(", ")
        )
    }

    fn upstream_emits_row_deltas(&self, kind: &RelSourceKind) -> bool {
        match kind {
            RelSourceKind::Entity(_) | RelSourceKind::Scope(_) => true,
            RelSourceKind::Derive { idx, .. } => {
                let Some(up_rq) = find_derive_or_query_rq(self.tir, *idx) else {
                    return false;
                };
                let up_has_no_id = up_rq.is_first
                    || up_rq.is_any
                    || up_rq.is_count
                    || up_rq
                        .stages
                        .iter()
                        .any(|s| matches!(s, RelStage::Join { .. } | RelStage::Select { .. }));
                !up_has_no_id && self.upstream_emits_row_deltas(&up_rq.source.kind)
            }
        }
    }

    /// Comparator JS for the total row order of relational derive `d_idx` called with `arg_js`,
    /// or `None` when its rows are not ordered by a single-row comparator.
    fn derive_row_compare_js(&mut self, d_idx: usize, arg_js: &[String]) -> Option<String> {
        let rq = find_derive_or_query_rq(self.tir, d_idx)?.clone();
        if rq.is_first
            || rq.is_any
            || rq.is_count
            || rq
                .stages
                .iter()
                .any(|s| matches!(s, RelStage::Join { .. } | RelStage::Select { .. }))
        {
            return None;
        }
        let params = self.tir.derives[d_idx].params.clone();
        self.push_vars();
        for (pn, pt) in &params {
            self.bind_var(pn, pt.clone());
        }
        let inner = self.rel_chain_compare_js(&rq);
        self.pop_vars();
        let inner = inner?;
        if params.is_empty() {
            return Some(inner);
        }
        let names: Vec<String> = params.iter().map(|(n, _)| js_var(n)).collect();
        Some(format!(
            "(({}) => {inner})({})",
            names.join(", "),
            arg_js.join(", ")
        ))
    }

    /// Comparator JS for a single-row relational chain: its `.order` keys then `id`, or the
    /// order of the derive it is rooted in.
    fn rel_chain_compare_js(&mut self, rq: &RelationalQuery) -> Option<String> {
        let row_ty = match &rq.source.kind {
            RelSourceKind::Entity(e_idx) => Ty::Entity(*e_idx),
            RelSourceKind::Scope(s_idx) => Ty::Scope(*s_idx),
            RelSourceKind::Derive { idx, args } => {
                let has_order = rq
                    .stages
                    .iter()
                    .any(|s| matches!(s, RelStage::Order { .. }));
                if !has_order {
                    let params = self.tir.derives[*idx].params.clone();
                    let arg_js = self.order_call_args(&params, args);
                    return self.derive_row_compare_js(*idx, &arg_js);
                }
                match &self.tir.derives[*idx].ret {
                    Ty::List(inner) => (**inner).clone(),
                    other => other.clone(),
                }
            }
        };
        for st in &rq.stages {
            if let RelStage::Order { keys, .. } = st {
                let cmp_lines = self.emit_single_row_order_lines(keys, &row_ty);
                return Some(format!(
                    "(__a, __b) => {{\n{}\n    return 0;\n  }}",
                    cmp_lines.join("\n")
                ));
            }
        }
        Some("(__a, __b) => strCmp(__a.id, __b.id)".to_string())
    }

    fn emit_client_relational_count_spec(
        &mut self,
        rq: &RelationalQuery,
        uses_viewer: bool,
    ) -> String {
        let (source_table_js, source_derive_key_js, fetch_rows_js, row_ty) = match &rq.source.kind {
            RelSourceKind::Entity(e_idx) => {
                let ename = self.tir.entities[*e_idx].name.clone();
                (
                    format!("{ename:?}"),
                    "null".to_string(),
                    format!("__store.getRows({ename:?})"),
                    Ty::Entity(*e_idx),
                )
            }
            RelSourceKind::Scope(s_idx) => {
                let sname = self.tir.scopes[*s_idx].name.clone();
                (
                    format!("{sname:?}"),
                    "null".to_string(),
                    format!("__store.getRows({sname:?})"),
                    Ty::Scope(*s_idx),
                )
            }
            RelSourceKind::Derive { idx, args } => {
                let target = self.tir.derives[*idx].name.clone();
                let params = self.tir.derives[*idx].params.clone();
                let ordered = self.order_call_args(&params, args);
                let mut key_parts = vec![format!("{target:?}")];
                for a in &ordered {
                    key_parts.push(format!("idOf({a})"));
                }
                let mut call_args = vec!["__store".to_string()];
                call_args.extend(ordered);
                let inner_ty = match &self.tir.derives[*idx].ret {
                    Ty::List(inner) => (**inner).clone(),
                    other => other.clone(),
                };
                (
                    "null".to_string(),
                    format!("JSON.stringify([{}])", key_parts.join(", ")),
                    format!("derive_{target}({})", call_args.join(", ")),
                    inner_ty,
                )
            }
        };

        let mut uses_local = false;
        let mut filter_conds = Vec::new();
        if let Some(sc_expr) = &rq.source.scope {
            let sc_js = self.emit_expr(sc_expr);
            filter_conds.push(format!(
                "(__row._scope === undefined || __row._scope === idOf({sc_js}))"
            ));
        }
        for &wf in &rq.source.with_filters {
            match wf {
                TableRef::Tag(t_idx) => {
                    let tname = &self.tir.tags[t_idx].name;
                    if self.tir.tags[t_idx].tier == TagTier::Client {
                        uses_local = true;
                        filter_conds.push(format!("__store.hasLocalTag({tname:?}, __row.id)"));
                    } else {
                        filter_conds.push(format!("Boolean(__row.has_{tname})"));
                    }
                }
                TableRef::Component(c_idx) => {
                    let cname = &self.tir.components[c_idx].name;
                    filter_conds.push(format!("__row.__comp_{cname} != null"));
                }
                _ => {}
            }
        }
        for &wof in &rq.source.without_filters {
            match wof {
                TableRef::Tag(t_idx) => {
                    let tname = &self.tir.tags[t_idx].name;
                    if self.tir.tags[t_idx].tier == TagTier::Client {
                        uses_local = true;
                        filter_conds.push(format!("!__store.hasLocalTag({tname:?}, __row.id)"));
                    } else {
                        filter_conds.push(format!("!__row.has_{tname}"));
                    }
                }
                TableRef::Component(c_idx) => {
                    let cname = &self.tir.components[c_idx].name;
                    filter_conds.push(format!("__row.__comp_{cname} == null"));
                }
                _ => {}
            }
        }
        for st in &rq.stages {
            if let RelStage::Where { params, cond, .. } = st {
                let p = params.first().map(String::as_str).unwrap_or("__r");
                let jp = js_var(p);
                self.push_vars();
                self.bind_var(p, row_ty.clone());
                let c_js = self.emit_expr(cond);
                self.pop_vars();
                filter_conds.push(format!("(({jp}) => ({c_js}))(__row)"));
            }
        }
        let match_expr = if filter_conds.is_empty() {
            "true".to_string()
        } else {
            filter_conds.join(" && ")
        };

        format!(
            "{{\n    sourceTable: {source_table_js},\n    sourceDeriveKey: {source_derive_key_js},\n    usesLocal: {uses_local},\n    usesViewer: {uses_viewer},\n    matches(__row, __store) {{ return {match_expr}; }},\n    fetchSource(__store) {{ return {fetch_rows_js}; }},\n  }}"
        )
    }

    fn emit_single_row_order_lines(&mut self, keys: &[RelOrderKey], row_ty: &Ty) -> Vec<String> {
        let mut cmp_lines = Vec::new();
        for k in keys {
            let p = k.params.first().map(String::as_str).unwrap_or("__r");
            let jp = js_var(p);
            self.push_vars();
            self.bind_var(p, row_ty.clone());
            let key_js = self.emit_expr(&k.expr);
            self.pop_vars();
            let dir = if k.desc { -1 } else { 1 };
            let (null_a, null_b) = match k.nulls {
                Some(NullsOrder::First) => (-1, 1),
                None | Some(NullsOrder::Last) => (1, -1),
            };
            cmp_lines.push(format!(
                "    {{ const __kf = ({jp}) => ({key_js}); const __va = __kf(__a), __vb = __kf(__b); if (__va !== __vb) {{ if (__va == null && __vb == null) {{}} else if (__va == null) return {null_a}; else if (__vb == null) return {null_b}; else {{ const __c = typeof __va === \"string\" ? strCmp(__va, __vb) : (__va < __vb ? -1 : 1); if (__c !== 0) return __c * {dir}; }} }} }}"
            ));
        }
        cmp_lines.push(
            "    { const __c = strCmp(__a.id, __b.id); if (__c !== 0) return __c; }".to_string(),
        );
        cmp_lines
    }

    /// The statements that evaluate relational chain `rq` over the rows that
    /// `fetch_rows_js` returns (filtered by `source_filters`): the chain's
    /// stages run as its NIR evaluator. With `presorted`, the fetched rows
    /// already arrive in the chain's order.
    fn emit_relational_pipeline_body(
        &mut self,
        rq: &RelationalQuery,
        fetch_rows_js: &str,
        source_filters: &[String],
        row_ty: &Ty,
        is_server: bool,
        presorted: bool,
    ) -> String {
        let mut out = String::new();
        if source_filters.is_empty() {
            out.push_str(&format!("      const __rows = {fetch_rows_js};\n"));
        } else {
            out.push_str(&format!(
                "      const __rows = ({fetch_rows_js}).filter((__row) => {});\n",
                source_filters.join(" && ")
            ));
        }
        let mut k = 0;
        for st in &rq.stages {
            if let RelStage::Join { target, .. } = st {
                let name = self.tir.table_name(*target).to_string();
                let fetch = if is_server {
                    self.all_rows_js(*target)
                } else {
                    format!("__store.getRows({name:?})")
                };
                out.push_str(&format!("      const __right{k} = {fetch};\n"));
                k += 1;
            }
        }
        let env = self.env();
        let ret = self.expr_ty_at(rq.span);
        let f =
            crate::nir_lower::lower_rel_eval(self.tir, self.nir, &env, rq, row_ty, &ret, presorted);
        let ctx = self.cur_ctx();
        out.push_str(&self.nir_fn_stmts(&f, ctx, 6));
        if out.ends_with('\n') {
            out.pop();
        }
        out
    }

    pub(super) fn emit_sql_val_raw_js(&self, sv: &SqlVal) -> String {
        match sv {
            SqlVal::Int(n) => n.to_string(),
            SqlVal::Float(f) => format!("floatCanon({f:?})"),
            SqlVal::Bool(b) => if *b { "true" } else { "false" }.to_string(),
            SqlVal::Str(s) => format!("{s:?}"),
            SqlVal::RouteParam {
                param_name, col, ..
            } => match col {
                None => format!("__param_{param_name}"),
                Some(c) => format!("__param_{param_name}.{c}"),
            },
            SqlVal::QueryParam { name, col, .. } => {
                let jn = js_var(name);
                match col {
                    None => jn,
                    Some(c) => format!("{jn}.{c}"),
                }
            }
            SqlVal::Const { const_idx, .. } => self.tir.consts[*const_idx].name.clone(),
            SqlVal::Computed(e) => route_bind_js(self.tir, e, "matched.params"),
            SqlVal::ViewerId => "__viewer.id".into(),
            SqlVal::ViewerCol { col, .. } => format!("__viewer.user.{col}"),
        }
    }

    pub(super) fn emit_sql_val_bind_js(&self, sv: &SqlVal) -> String {
        if let SqlVal::RouteParam {
            param_name,
            col: None,
            ty: Ty::Entity(_) | Ty::Scope(_) | Ty::Id(_),
        } = sv
        {
            return format!("matched.params[{param_name:?}]");
        }
        let raw = self.emit_sql_val_raw_js(sv);
        let ty = match sv {
            SqlVal::Int(_) => return raw,
            SqlVal::Float(_) => return raw,
            SqlVal::Bool(b) => return if *b { "1".to_string() } else { "0".to_string() },
            SqlVal::Str(_) | SqlVal::Computed(_) | SqlVal::ViewerId => return raw,
            SqlVal::RouteParam { ty, .. }
            | SqlVal::QueryParam { ty, .. }
            | SqlVal::Const { ty, .. }
            | SqlVal::ViewerCol { ty, .. } => ty,
        };
        match ty {
            Ty::Bool => format!("(({raw}) ? 1 : 0)"),
            Ty::Option(inner) if matches!(inner.as_ref(), Ty::Bool) => {
                format!("((__v) => __v === null ? null : (__v ? 1 : 0))({raw})")
            }
            Ty::Entity(_) | Ty::Scope(_) | Ty::Id(_) => format!("idOf({raw})"),
            Ty::Option(inner)
                if matches!(inner.as_ref(), Ty::Entity(_) | Ty::Scope(_) | Ty::Id(_)) =>
            {
                format!("((__v) => __v === null ? null : idOf(__v))({raw})")
            }
            _ => raw,
        }
    }

    pub(super) fn emit_server_relational_query(&mut self, rq: &RelationalQuery) -> String {
        self.emit_relational_query(rq, false)
    }

    /// Prints relational chain `rq` for the current side. With `presorted`,
    /// store rows of the chain's source table already arrive in its order.
    fn emit_relational_query(&mut self, rq: &RelationalQuery, presorted: bool) -> String {
        let is_server = self.side == EmitSide::Server && !self.in_view_or_compute;

        // Server-side SQL pushdown for direct Scope/Entity relational queries.
        if is_server
            && !self.no_pushdown
            && matches!(
                rq.source.kind,
                RelSourceKind::Entity(_) | RelSourceKind::Scope(_)
            )
        {
            return self.emit_server_sql_lowered_query(rq);
        }

        let (fetch_rows_js, row_ty) = match &rq.source.kind {
            RelSourceKind::Entity(e_idx) => {
                let ename = self.tir.entities[*e_idx].name.clone();
                if is_server {
                    (
                        self.all_rows_js(TableRef::Entity(*e_idx)),
                        Ty::Entity(*e_idx),
                    )
                } else {
                    (format!("__store.getRows({ename:?})"), Ty::Entity(*e_idx))
                }
            }
            RelSourceKind::Scope(s_idx) => {
                let sname = self.tir.scopes[*s_idx].name.clone();
                if is_server {
                    (self.all_rows_js(TableRef::Scope(*s_idx)), Ty::Scope(*s_idx))
                } else {
                    (format!("__store.getRows({sname:?})"), Ty::Scope(*s_idx))
                }
            }
            RelSourceKind::Derive { idx, args } => {
                let dname = self.tir.derives[*idx].name.clone();
                let params = self.tir.derives[*idx].params.clone();
                let inner_ty = match &self.tir.derives[*idx].ret {
                    Ty::List(inner) => (**inner).clone(),
                    other => other.clone(),
                };
                if is_server {
                    let mut call_args = vec!["__host".to_string(), "__viewer".to_string()];
                    call_args.extend(self.order_call_args(&params, args));
                    (
                        format!("srv_derive_{dname}({})", call_args.join(", ")),
                        inner_ty,
                    )
                } else {
                    let mut call_args = vec!["__store".to_string()];
                    call_args.extend(self.order_call_args(&params, args));
                    let prefix = if self.ssr { "ssr_" } else { "" };
                    (
                        format!("{prefix}derive_{dname}({})", call_args.join(", ")),
                        inner_ty,
                    )
                }
            }
        };

        let mut source_filters = Vec::new();
        if let Some(sc_expr) = &rq.source.scope {
            let sc_js = self.emit_expr(sc_expr);
            if is_server {
                source_filters.push(format!("(__row._scope === idOf({sc_js}))"));
            } else {
                source_filters.push(format!(
                    "(__row._scope === undefined || __row._scope === idOf({sc_js}))"
                ));
            }
        }
        for &wf in &rq.source.with_filters {
            match wf {
                TableRef::Tag(t_idx) => {
                    let tname = &self.tir.tags[t_idx].name;
                    if self.tir.tags[t_idx].tier == TagTier::Client {
                        source_filters.push(format!("__store.hasLocalTag({tname:?}, __row.id)"));
                    } else if is_server {
                        let c = self.has_tag_js(t_idx, "__row.id");
                        source_filters.push(c);
                    } else {
                        source_filters.push(format!("Boolean(__row.has_{tname})"));
                    }
                }
                TableRef::Component(c_idx) => {
                    let cname = &self.tir.components[c_idx].name;
                    if is_server {
                        let c = self.get_comp_js(c_idx, "__row.id");
                        source_filters.push(format!("({c} !== null)"));
                    } else {
                        source_filters.push(format!("__row.__comp_{cname} != null"));
                    }
                }
                _ => {}
            }
        }
        for &wof in &rq.source.without_filters {
            match wof {
                TableRef::Tag(t_idx) => {
                    let tname = &self.tir.tags[t_idx].name;
                    if self.tir.tags[t_idx].tier == TagTier::Client {
                        source_filters.push(format!("!__store.hasLocalTag({tname:?}, __row.id)"));
                    } else if is_server {
                        let c = self.has_tag_js(t_idx, "__row.id");
                        source_filters.push(format!("!{c}"));
                    } else {
                        source_filters.push(format!("!__row.has_{tname}"));
                    }
                }
                TableRef::Component(c_idx) => {
                    let cname = &self.tir.components[c_idx].name;
                    if is_server {
                        let c = self.get_comp_js(c_idx, "__row.id");
                        source_filters.push(format!("({c} === null)"));
                    } else {
                        source_filters.push(format!("__row.__comp_{cname} == null"));
                    }
                }
                _ => {}
            }
        }

        let body = self.emit_relational_pipeline_body(
            rq,
            &fetch_rows_js,
            &source_filters,
            &row_ty,
            is_server,
            presorted && !is_server,
        );
        format!("(() => {{\n{body}\n    }})()")
    }

    fn emit_server_sql_lowered_query(&mut self, rq: &RelationalQuery) -> String {
        let (tref, _table_name, sql_tbl, row_ty) = match rq.source.kind {
            RelSourceKind::Entity(e_idx) => {
                let name = self.tir.entities[e_idx].name.clone();
                let sql = sql_table_name(&name);
                (TableRef::Entity(e_idx), name, sql, Ty::Entity(e_idx))
            }
            RelSourceKind::Scope(s_idx) => {
                let name = self.tir.scopes[s_idx].name.clone();
                let sql = sql_table_name(&name);
                (TableRef::Scope(s_idx), name, sql, Ty::Scope(s_idx))
            }
            _ => unreachable!(),
        };

        // Build `SubstEnv` from all in-scope variables (enclosing query/action/seed/backfill params & locals).
        let mut env = SubstEnv::new();
        for scope in &self.var_types {
            for (vname, vty) in scope {
                env.insert(
                    vname.clone(),
                    SubstVal::Sql(SqlVal::QueryParam {
                        name: vname.clone(),
                        col: None,
                        ty: vty.clone(),
                    }),
                );
            }
        }

        let mut predicates = Vec::new();
        let mut exact_all_filters = true;
        for &wf in &rq.source.with_filters {
            match wf {
                TableRef::Tag(t_idx) if self.tir.tags[t_idx].tier == TagTier::Synced => {
                    predicates.push(SqlPredicate::HasTag(t_idx));
                }
                TableRef::Component(c_idx)
                    if self.tir.components[c_idx].tier == StorageTier::Synced =>
                {
                    predicates.push(SqlPredicate::HasComp(c_idx));
                }
                _ => {
                    exact_all_filters = false;
                }
            }
        }
        for &wof in &rq.source.without_filters {
            match wof {
                TableRef::Tag(t_idx) if self.tir.tags[t_idx].tier == TagTier::Synced => {
                    predicates.push(SqlPredicate::WithoutTag(t_idx));
                }
                TableRef::Component(c_idx)
                    if self.tir.components[c_idx].tier == StorageTier::Synced =>
                {
                    predicates.push(SqlPredicate::WithoutComp(c_idx));
                }
                _ => {
                    exact_all_filters = false;
                }
            }
        }

        let has_join = rq.stages.iter().any(|s| matches!(s, RelStage::Join { .. }));
        for st in &rq.stages {
            match st {
                RelStage::Join { .. } => break,
                RelStage::Where { params, cond, .. } => {
                    let row_param = params.first().map(String::as_str).unwrap_or("__r");
                    let (p, ex) = extract_sql_predicate_in(
                        self.tir,
                        row_param,
                        tref,
                        &env,
                        cond,
                        ExistsMode::Plain,
                    );
                    predicates.push(p);
                    if !ex {
                        exact_all_filters = false;
                    }
                }
                _ => {}
            }
        }
        let pushed_predicate = simplify_predicate(SqlPredicate::And(predicates));

        let mut predicate_tags = BTreeSet::new();
        let mut predicate_comps = BTreeSet::new();
        collect_predicate_joins(&pushed_predicate, &mut predicate_tags, &mut predicate_comps);

        let mut base = sqlterm::Select::from(&sql_tbl, Some(sqlterm::Alias::T));
        let mut members: Vec<(bool, usize)> = Vec::new();
        for t_idx in predicate_tags {
            let t_sql = sql_table_name(&self.tir.tags[t_idx].name);
            base.joins.push(sqlterm::Join {
                left: true,
                tbl: t_sql.clone(),
                alias: sqlterm::Alias::Tag(t_sql),
                col: "entity_id".into(),
                on_src: 0,
                on_col: "id".into(),
            });
            members.push((true, t_idx));
        }
        for c_idx in predicate_comps {
            let c_sql = sql_table_name(&self.tir.components[c_idx].name);
            base.joins.push(sqlterm::Join {
                left: true,
                tbl: c_sql.clone(),
                alias: sqlterm::Alias::Comp(c_sql),
                col: "entity_id".into(),
                on_src: 0,
                on_col: "id".into(),
            });
            members.push((false, c_idx));
        }
        let member_src = |is_tag: bool, idx: usize| {
            1 + members
                .iter()
                .position(|m| *m == (is_tag, idx))
                .expect("a joined member")
        };

        let mut bind_exprs = Vec::new();
        if let Some(sc_expr) = &rq.source.scope {
            let sc_js = self.emit_expr(sc_expr);
            base = base.where_eq(0, "_scope", bind_exprs.len());
            bind_exprs.push(format!("idOf({sc_js})"));
        }
        if !pushed_predicate.is_true() {
            let mut next = bind_exprs.len();
            let mut vals = Vec::new();
            let at = sqlterm::PredicateSrcs {
                tir: self.tir,
                base: 0,
                outer: base.joins.len() + 1,
                member_src: &member_src,
            };
            let p = sqlterm::predicate_term(&pushed_predicate, &at, &mut next, &mut vals);
            base.wheres.push(sqlterm::WherePart::Predicate(p));
            for b in vals {
                bind_exprs.push(self.emit_sql_val_bind_js(&b));
            }
        }

        // Case 1: Pure SQL `SELECT COUNT(*)` when 100% of filters lowered and no `.join`.
        if rq.is_count && exact_all_filters && !has_join {
            let mut q = base.clone();
            q.projs.push(sqlterm::Proj::Count("count".into()));
            let stmt = q.stmt();
            let sql = stmt.sql();
            if self.table_mode() {
                let s = self.stmt(stmt);
                return format!(
                    "(() => {{ const __c = __host.sql.get({s}, [{}]); return __c ? __c[0] : 0; }})()",
                    bind_exprs.join(", ")
                );
            }
            return format!(
                "(() => {{ const __c = __host.sql.get({sql:?}, [{}]); return __c ? Number(__c.count) : 0; }})()",
                bind_exprs.join(", ")
            );
        }

        // `.select { ... }.distinct()`: `SELECT DISTINCT` over the projected
        // columns, ordered by its keys and then the other projected columns.
        if rq
            .stages
            .iter()
            .any(|s| matches!(s, RelStage::Distinct { .. }))
            && exact_all_filters
            && !has_join
            && self.table_mode()
            && let Some(js) = self.emit_server_distinct_query(rq, tref, base.clone(), &bind_exprs)
        {
            return js;
        }

        // Check if all `.order` keys (if any) lower cleanly to SQL columns.
        let cols = self.tir.table_columns(tref);
        let mut all_order_sql = true;
        let mut sql_order_parts: Vec<sqlterm::OrderKey> = Vec::new();
        let mut offset_expr: Option<&Expr> = None;
        let mut limit_expr: Option<&Expr> = None;
        type SelectStageRef<'s> = (&'s [String], &'s [(String, Expr)]);
        let mut select_stage: Option<SelectStageRef<'_>> = None;
        let mut any_stage: Option<(&[String], Option<&Expr>)> = None;

        for st in &rq.stages {
            match st {
                RelStage::Order { keys, .. } => {
                    for k in keys {
                        if let ExprKind::Field { target, field } = &k.expr.kind
                            && let ExprKind::Var(p) = &target.kind
                            && k.params.first().is_some_and(|fp| fp == p)
                            && (field.name == "id" || cols.iter().any(|c| c.name == field.name))
                        {
                            let nullable = cols
                                .iter()
                                .find(|c| c.name == field.name)
                                .is_some_and(|c| matches!(c.ty, Ty::Option(_)));
                            let is_str = field.name == "id"
                                || cols.iter().any(|c| {
                                    if c.name != field.name {
                                        return false;
                                    }
                                    let inner = match &c.ty {
                                        Ty::Option(i) => i.as_ref(),
                                        other => other,
                                    };
                                    matches!(
                                        inner,
                                        Ty::String | Ty::OrderKey | Ty::Id(_) | Ty::Enum(_)
                                    )
                                });
                            let nulls = k
                                .nulls
                                .or(if nullable {
                                    Some(NullsOrder::Last)
                                } else {
                                    None
                                })
                                .map(|n| n == NullsOrder::First);
                            sql_order_parts.push(sqlterm::OrderKey {
                                src: 0,
                                col: field.name.clone(),
                                collate: is_str,
                                desc: k.desc,
                                nulls,
                            });
                        } else {
                            all_order_sql = false;
                        }
                    }
                }
                RelStage::Offset { count, .. } => offset_expr = Some(count),
                RelStage::Limit { count, .. } => limit_expr = Some(count),
                RelStage::Select { params, fields, .. } => select_stage = Some((params, fields)),
                RelStage::Any { params, cond, .. } => any_stage = Some((params, cond.as_ref())),
                _ => {}
            }
        }

        // Case 2: Zero-residual-filter full SQL pushdown (`WHERE` + `ORDER BY` + `LIMIT`/`OFFSET`)!
        if exact_all_filters && !has_join && all_order_sql {
            // Fast path for `.any?` with no residual condition
            if let Some((any_params, any_cond)) = any_stage {
                let mut any_exact = true;
                let mut extra: Option<sqlterm::Predicate> = None;
                let mut extra_binds = Vec::new();
                if let Some(ac) = any_cond {
                    let row_param = any_params.first().map(String::as_str).unwrap_or("__r");
                    let (ap, ex) = extract_sql_predicate_in(
                        self.tir,
                        row_param,
                        tref,
                        &env,
                        ac,
                        ExistsMode::Plain,
                    );
                    if ex && !ap.is_true() {
                        let mut a_tags = BTreeSet::new();
                        let mut a_comps = BTreeSet::new();
                        collect_predicate_joins(&ap, &mut a_tags, &mut a_comps);
                        if a_tags.is_empty() && a_comps.is_empty() {
                            let mut next = bind_exprs.len();
                            let mut vals = Vec::new();
                            let at = sqlterm::PredicateSrcs {
                                tir: self.tir,
                                base: 0,
                                outer: base.joins.len() + 1,
                                member_src: &member_src,
                            };
                            extra = Some(sqlterm::predicate_term(&ap, &at, &mut next, &mut vals));
                            for b in vals {
                                extra_binds.push(self.emit_sql_val_bind_js(&b));
                            }
                        } else {
                            any_exact = false;
                        }
                    } else if !ex {
                        any_exact = false;
                    }
                }
                if any_exact {
                    let mut q = base.clone();
                    if let Some(p) = extra {
                        q.wheres.push(sqlterm::WherePart::Predicate(p));
                    }
                    let mut all_binds = bind_exprs.clone();
                    all_binds.extend(extra_binds);
                    q.projs.push(sqlterm::Proj::One(Some("ok".into())));
                    q.limit = Some(sqlterm::Lim::Lit(1));
                    let get = self.sql_get_js(q.stmt(), &all_binds);
                    return format!("({get} !== null)");
                }
            }

            // `ORDER BY ... , t.id COLLATE BINARY ASC`
            let mut order_parts = sql_order_parts;
            if order_parts.last().is_none_or(|k| k.col != "id") {
                order_parts.push(id_order_key());
            }

            // Build `LIMIT` / `OFFSET` clauses (always validating via `checkOffset`/`checkLimit`!).
            let mut q = base.clone();
            q.order = order_parts;
            let mut slice_binds = Vec::new();
            let n = bind_exprs.len();
            match (limit_expr, offset_expr) {
                (Some(lim), Some(off)) => {
                    let off_js = self.emit_expr(off);
                    let lim_js = self.emit_expr(lim);
                    q.limit = Some(sqlterm::Lim::Bind(n));
                    q.offset = Some(sqlterm::Lim::Bind(n + 1));
                    slice_binds.push(format!("checkLimit({lim_js})"));
                    slice_binds.push(format!("checkOffset({off_js})"));
                }
                (Some(lim), None) => {
                    let lim_js = self.emit_expr(lim);
                    q.limit = Some(sqlterm::Lim::Bind(n));
                    slice_binds.push(format!("checkLimit({lim_js})"));
                }
                (None, Some(off)) => {
                    let off_js = self.emit_expr(off);
                    q.limit = Some(sqlterm::Lim::Lit(-1));
                    q.offset = Some(sqlterm::Lim::Bind(n));
                    slice_binds.push(format!("checkOffset({off_js})"));
                }
                (None, None) => {
                    if rq.is_first {
                        q.limit = Some(sqlterm::Lim::Lit(1));
                    }
                }
            }

            let mut all_binds = bind_exprs;
            all_binds.extend(slice_binds);
            let query_call = self.query_rows_js(tref, q, &all_binds);

            if let Some((params, fields)) = select_stage {
                let p = params.first().map(String::as_str).unwrap_or("__r");
                let jp = js_var(p);
                self.push_vars();
                self.bind_var(p, row_ty);
                let fs: Vec<String> = fields
                    .iter()
                    .map(|(k, e)| format!("{k}: {}", self.emit_expr(e)))
                    .collect();
                self.pop_vars();
                let mapped = format!("({query_call}).map(({jp}) => ({{ {} }}))", fs.join(", "));
                if rq.is_first {
                    return format!("((__r) => __r.length > 0 ? __r[0] : null)({mapped})");
                }
                return mapped;
            }
            if rq.is_first {
                return format!("((__r) => __r.length > 0 ? __r[0] : null)({query_call})");
            }
            if let Some((any_params, Some(ac))) = any_stage {
                let p = any_params.first().map(String::as_str).unwrap_or("__r");
                let jp = js_var(p);
                self.push_vars();
                self.bind_var(p, row_ty);
                let c_js = self.emit_expr(ac);
                self.pop_vars();
                return format!("({query_call}).some(({jp}) => ({c_js}))");
            }
            return query_call;
        }

        // Case 3: Residual JS filter, non-SQL sort key, or `.join` remains.
        // Push only the sound `WHERE` prefix into SQLite and execute residual stages in JS.
        // When the chain's order is its only `.order` (preceded by `.where` stages alone)
        // and lowers to SQL, the statement sorts and the evaluator does not.
        let order_at = rq
            .stages
            .iter()
            .position(|s| matches!(s, RelStage::Order { .. }));
        let presorted = !has_join
            && all_order_sql
            && rq
                .stages
                .iter()
                .filter(|s| matches!(s, RelStage::Order { .. }))
                .count()
                <= 1
            && rq.stages[..order_at.unwrap_or(0)]
                .iter()
                .all(|s| matches!(s, RelStage::Where { .. }));
        let mut q = base;
        if presorted {
            let mut parts = sql_order_parts.clone();
            if parts.last().is_none_or(|k| k.col != "id") {
                parts.push(id_order_key());
            }
            q.order = parts;
        }
        let fetch_rows_js = self.query_rows_js(tref, q, &bind_exprs);
        // Keep residual source filters only if needed (e.g. client tag or unpushed with/without).
        let mut source_filters = Vec::new();
        for &wf in &rq.source.with_filters {
            if let TableRef::Tag(t_idx) = wf
                && self.tir.tags[t_idx].tier != TagTier::Synced
            {
                let tname = &self.tir.tags[t_idx].name;
                source_filters.push(format!("__store.hasLocalTag({tname:?}, __row.id)"));
            }
        }
        let body = self.emit_relational_pipeline_body(
            rq,
            &fetch_rows_js,
            &source_filters,
            &row_ty,
            true,
            presorted,
        );
        format!("(() => {{\n{body}\n    }})()")
    }

    /// A `.select { ... }.distinct()` chain over `tref` as one `SELECT
    /// DISTINCT` of the projected columns from `base` (its `FROM` and
    /// `WHERE`, bound by `binds`): `.order` keys name projected fields, the
    /// other projected columns follow ascending, then `LIMIT`/`OFFSET`. The
    /// rows are the projected tuples. `None` when a field or key is not a
    /// column.
    fn emit_server_distinct_query(
        &mut self,
        rq: &RelationalQuery,
        tref: TableRef,
        mut base: sqlterm::Select,
        binds: &[String],
    ) -> Option<String> {
        let cols = self.tir.table_columns(tref).to_vec();
        let col_ty = |c: &str| -> Option<Ty> {
            if c == "id" {
                return Some(Ty::Id(tref));
            }
            cols.iter().find(|x| x.name == c).map(|x| x.ty.clone())
        };
        let text_family = |ty: &Ty| {
            let inner = match ty {
                Ty::Option(i) => i.as_ref(),
                other => other,
            };
            matches!(inner, Ty::String | Ty::OrderKey | Ty::Id(_) | Ty::Enum(_))
        };
        // The projected fields: (field, column, type).
        let mut fields: Vec<(String, String, Ty)> = Vec::new();
        let mut keys: Vec<(String, bool, Option<NullsOrder>)> = Vec::new();
        let mut offset_expr: Option<&Expr> = None;
        let mut limit_expr: Option<&Expr> = None;
        for st in &rq.stages {
            match st {
                RelStage::Select {
                    params, fields: fs, ..
                } => {
                    let p = params.first()?;
                    for (name, e) in fs {
                        let ExprKind::Field { target, field } = &e.kind else {
                            return None;
                        };
                        if !matches!(&target.kind, ExprKind::Var(v) if v == p) {
                            return None;
                        }
                        let ty = col_ty(&field.name)?;
                        fields.push((name.clone(), field.name.clone(), ty));
                    }
                }
                RelStage::Order { keys: ks, .. } => {
                    for k in ks {
                        let ExprKind::Field { target, field } = &k.expr.kind else {
                            return None;
                        };
                        if !matches!(&target.kind, ExprKind::Var(v) if k.params.first() == Some(v))
                        {
                            return None;
                        }
                        keys.push((field.name.clone(), k.desc, k.nulls));
                    }
                }
                RelStage::Offset { count, .. } => offset_expr = Some(count),
                RelStage::Limit { count, .. } => limit_expr = Some(count),
                _ => {}
            }
        }
        let mut order = Vec::new();
        let mut named = Vec::new();
        for (f, desc, nulls) in &keys {
            let (_, col, ty) = fields.iter().find(|(n, _, _)| n == f)?;
            let nullable = matches!(ty, Ty::Option(_));
            order.push(sqlterm::OrderKey {
                src: 0,
                col: col.clone(),
                collate: text_family(ty),
                desc: *desc,
                nulls: nulls
                    .or(if nullable {
                        Some(NullsOrder::Last)
                    } else {
                        None
                    })
                    .map(|n| n == NullsOrder::First),
            });
            named.push(f.clone());
        }
        for (f, col, ty) in &fields {
            if named.contains(f) {
                continue;
            }
            order.push(sqlterm::OrderKey {
                src: 0,
                col: col.clone(),
                collate: text_family(ty),
                desc: false,
                nulls: matches!(ty, Ty::Option(_)).then_some(false),
            });
        }
        base.projs = fields
            .iter()
            .map(|(f, col, _)| sqlterm::Proj::ColAs(0, col.clone(), f.clone()))
            .collect();
        base.distinct = true;
        base.order = order;
        let mut all_binds = binds.to_vec();
        let n = all_binds.len();
        match (limit_expr, offset_expr) {
            (Some(lim), Some(off)) => {
                let lim_js = self.emit_expr(lim);
                let off_js = self.emit_expr(off);
                base.limit = Some(sqlterm::Lim::Bind(n));
                base.offset = Some(sqlterm::Lim::Bind(n + 1));
                all_binds.push(format!("checkLimit({lim_js})"));
                all_binds.push(format!("checkOffset({off_js})"));
            }
            (Some(lim), None) => {
                let lim_js = self.emit_expr(lim);
                base.limit = Some(sqlterm::Lim::Bind(n));
                all_binds.push(format!("checkLimit({lim_js})"));
            }
            (None, Some(off)) => {
                let off_js = self.emit_expr(off);
                base.limit = Some(sqlterm::Lim::Lit(-1));
                base.offset = Some(sqlterm::Lim::Bind(n));
                all_binds.push(format!("checkOffset({off_js})"));
            }
            (None, None) => {
                if rq.is_first {
                    base.limit = Some(sqlterm::Lim::Lit(1));
                }
            }
        }
        let tuple: Vec<String> = fields
            .iter()
            .enumerate()
            .map(|(i, (f, _, ty))| format!("{f}: {}", Self::col_value_js("__r", i, ty)))
            .collect();
        let s = self.stmt(base.stmt());
        let rows = format!(
            "__host.sql.all({s}, [{}]).map((__r) => ({{ {} }}))",
            all_binds.join(", "),
            tuple.join(", ")
        );
        if rq.is_first {
            return Some(format!("((__r) => __r.length > 0 ? __r[0] : null)({rows})"));
        }
        Some(rows)
    }

    /// Emits server-side predicates, policies, route snapshot loaders, and mutations.
    pub fn emit_server_logic(&mut self) -> String {
        let mut out = String::new();

        // 0. Per-table row constructors over positional statement rows.
        out.push_str(&self.emit_row_ctors());

        // 1. Predicates (sorted canonically by name)
        let mut predicates: Vec<&ast::PredicateDecl> = self
            .tir
            .ast
            .items
            .iter()
            .filter_map(|item| match &item.kind {
                ast::ItemKind::Predicate(p) => Some(p),
                _ => None,
            })
            .collect();
        predicates.sort_by(|a, b| a.name.name.cmp(&b.name.name));
        for p in predicates {
            let idx = self.tir.predicate_by_name[&p.name.name];
            let params = self.tir.predicates[idx].params.clone();
            self.push_vars();
            let mut pnames = vec!["__host".to_string()];
            for (pn, pt) in &params {
                self.bind_var(pn, pt.clone());
                pnames.push(js_var(pn));
            }
            self.begin_owner(crate::nir::OwnerKind::Predicate, &p.name.name);
            let body = self.nir_body(self.nir.predicate_fns[&idx], FxCtx::Host, 2);
            self.end_owner();
            self.pop_vars();
            out.push_str(&format!(
                "function predicate_{}({}) {{\n{body}\n}}\n\n",
                js_ident(&p.name.name),
                pnames.join(", ")
            ));
        }

        // 3. Policy evaluation functions for every scope, synced entity, synced component, synced tag.
        let policies = self.emit_policies();
        out.push_str(&policies);

        // 4. Server-side pure-synced relational derives, queries, auth loader, wire projection/validation, server actions, and seeds.
        out.push_str(&self.emit_server_queries_and_derives());
        out.push_str(&self.emit_viewer());
        out.push_str(&self.emit_wire_helpers());
        out.push_str(&self.emit_server_actions());
        out.push_str(&self.emit_seeds());

        // 5. Mutation functions + idempotent envelope executor.
        out.push_str(&self.emit_mutations_table());

        // 6. Route matching, auth gates, & snapshot loaders.
        out.push_str(&self.emit_route_auth_gates());
        out.push_str(&self.emit_route_loaders());

        // 7. Write routing and reply frames.
        out.push_str(&self.emit_reply_builders());

        out
    }

    fn emit_policies(&mut self) -> String {
        let mut out = String::new();

        // Scope policies (sorted canonically by name)
        let mut scope_idxs: Vec<usize> = (0..self.tir.scopes.len()).collect();
        scope_idxs.sort_by(|a, b| self.tir.scopes[*a].name.cmp(&self.tir.scopes[*b].name));
        for s_idx in scope_idxs {
            let sname = self.tir.scopes[s_idx].name.clone();
            let pol = self.tir.policy_for(PolicyTarget::Scope(s_idx)).cloned();
            self.begin_owner(crate::nir::OwnerKind::Policy, &sname);
            out.push_str(&self.emit_policy_fn(
                &format!("policy_{sname}"),
                Ty::Scope(s_idx),
                pol.as_ref(),
                None,
            ));
            self.end_owner();
        }

        // Synced entity policies (sorted canonically by name, with scope inheritance)
        let mut ent_idxs: Vec<usize> = (0..self.tir.entities.len())
            .filter(|&i| self.tir.entities[i].tier == StorageTier::Synced)
            .collect();
        ent_idxs.sort_by(|a, b| self.tir.entities[*a].name.cmp(&self.tir.entities[*b].name));
        for e_idx in ent_idxs {
            let ename = self.tir.entities[e_idx].name.clone();
            let parent = self.tir.entities[e_idx].scope.map(|sc_idx| {
                let sc_name = self.tir.scopes[sc_idx].name.clone();
                let sc_sql = sql_table_name(&sc_name);
                (sc_name, sc_sql)
            });
            let pol = self.tir.policy_for(PolicyTarget::Entity(e_idx)).cloned();
            self.begin_owner(crate::nir::OwnerKind::Policy, &ename);
            out.push_str(&self.emit_policy_fn(
                &format!("policy_{ename}"),
                Ty::Entity(e_idx),
                pol.as_ref(),
                parent,
            ));
            self.end_owner();
        }

        // Synced component policies (sorted canonically by name)
        let mut comp_idxs: Vec<usize> = (0..self.tir.components.len())
            .filter(|&i| self.tir.components[i].tier == StorageTier::Synced)
            .collect();
        comp_idxs.sort_by(|a, b| {
            self.tir.components[*a]
                .name
                .cmp(&self.tir.components[*b].name)
        });
        for c_idx in comp_idxs {
            let cname = self.tir.components[c_idx].name.clone();
            let target_ref = self.tir.components[c_idx].target;
            let target_name = self.tir.table_name(target_ref).to_string();
            let target_sql = sql_table_name(&target_name);
            let pol = self.tir.policy_for(PolicyTarget::Component(c_idx)).cloned();
            self.begin_owner(crate::nir::OwnerKind::Policy, &cname);
            out.push_str(&self.emit_member_policy_fn(
                &format!("policy_{cname}"),
                &target_name,
                &target_sql,
                Ty::Component(c_idx),
                pol.as_ref(),
            ));
            self.end_owner();
        }

        // Synced tag policies (sorted canonically by name)
        let mut tag_idxs: Vec<usize> = (0..self.tir.tags.len())
            .filter(|&i| self.tir.tags[i].tier == TagTier::Synced)
            .collect();
        tag_idxs.sort_by(|a, b| self.tir.tags[*a].name.cmp(&self.tir.tags[*b].name));
        for t_idx in tag_idxs {
            let tname = self.tir.tags[t_idx].name.clone();
            let target_ref = self.tir.tags[t_idx].target;
            let target_name = self.tir.table_name(target_ref).to_string();
            let target_sql = sql_table_name(&target_name);
            let target_ty = self.tir.table_ty(target_ref);
            let pol = self.tir.policy_for(PolicyTarget::Tag(t_idx)).cloned();
            self.begin_owner(crate::nir::OwnerKind::Policy, &tname);
            out.push_str(&self.emit_member_policy_fn(
                &format!("policy_{tname}"),
                &target_name,
                &target_sql,
                target_ty,
                pol.as_ref(),
            ));
            self.end_owner();
        }

        out
    }

    fn emit_policy_rules_js(&mut self, pol: &PolicyDecl, target_ty: &Ty, out: &mut String) {
        out.push_str("  let __allowed = false;\n  let __forbidden = false;\n");
        for rule in &pol.rules {
            let acts: Vec<String> = rule
                .actions
                .iter()
                .map(|a| match a {
                    PolicyAction::Read => "\"read\"".into(),
                    PolicyAction::Insert => "\"insert\"".into(),
                    PolicyAction::Update => "\"update\"".into(),
                    PolicyAction::Delete => "\"delete\"".into(),
                    PolicyAction::Call => "\"call\"".into(),
                })
                .collect();
            let act_check = format!("[{}].includes(action)", acts.join(", "));
            let aud_check = match rule.audience {
                PolicyAudience::User => "__viewer !== null",
                PolicyAudience::Public | PolicyAudience::Any => "true",
            };
            let flag = match rule.effect {
                PolicyEffect::Allow => "__allowed = true;",
                PolicyEffect::Forbid => "__forbidden = true;",
            };

            if let Some(cond) = &rule.condition {
                self.push_vars();
                let mut bindings = Vec::new();
                if rule.audience == PolicyAudience::User {
                    if let Some(p0) = rule.params.first()
                        && p0.name != "_"
                    {
                        self.bind_var(&p0.name, Ty::Viewer);
                        bindings.push(format!("const {} = __viewer;", js_var(&p0.name)));
                    }
                    if let Some(p1) = rule.params.get(1)
                        && p1.name != "_"
                    {
                        self.bind_var(&p1.name, target_ty.clone());
                        bindings.push(format!("const {} = __target;", js_var(&p1.name)));
                    }
                } else if let Some(p0) = rule.params.first()
                    && p0.name != "_"
                {
                    self.bind_var(&p0.name, target_ty.clone());
                    bindings.push(format!("const {} = __target;", js_var(&p0.name)));
                }
                let cond_js = self.emit_expr(cond);
                self.pop_vars();
                let bind_str = if bindings.is_empty() {
                    String::new()
                } else {
                    format!("{} ", bindings.join(" "))
                };
                out.push_str(&format!(
                    "  if ({act_check} && ({aud_check})) {{ {bind_str}if ({cond_js}) {{ {flag} }} }}\n"
                ));
            } else {
                out.push_str(&format!(
                    "  if ({act_check} && ({aud_check})) {{ {flag} }}\n"
                ));
            }
        }
    }

    fn emit_policy_fn(
        &mut self,
        fn_name: &str,
        target_ty: Ty,
        policy: Option<&PolicyDecl>,
        parent_scope: Option<(String, String)>,
    ) -> String {
        let mut out = format!("function {fn_name}(__host, __viewer, action, __target) {{\n");
        if let Some((sc_name, _sc_sql)) = parent_scope {
            let s_idx = self
                .tir
                .scopes
                .iter()
                .position(|s| s.name == sc_name)
                .unwrap();
            let get = self.get_row_js(TableRef::Scope(s_idx), "__target._scope");
            self.count_call(crate::nir::OwnerKind::Policy, &sc_name);
            out.push_str(&format!("  const __scopeRow = {get};\n"));
            out.push_str("  if (!__scopeRow) return false;\n");
            out.push_str(&format!(
                "  const __parentAction = action === \"read\" ? \"read\" : \"update\";\n  if (!policy_{sc_name}(__host, __viewer, __parentAction, __scopeRow)) return false;\n"
            ));
            if policy.is_none() {
                out.push_str("  return true;\n}\n\n");
                return out;
            }
        }

        if let Some(pol) = policy {
            self.emit_policy_rules_js(pol, &target_ty, &mut out);
            out.push_str("  return __allowed && !__forbidden;\n}\n\n");
        } else {
            out.push_str("  return false;\n}\n\n");
        }
        out
    }

    fn emit_member_policy_fn(
        &mut self,
        fn_name: &str,
        target_name: &str,
        target_sql: &str,
        bind_ty: Ty,
        policy: Option<&PolicyDecl>,
    ) -> String {
        let mut out =
            format!("function {fn_name}(__host, __viewer, action, targetId, __target) {{\n");
        let _ = target_sql;
        let t_ref = [
            self.tir
                .scopes
                .iter()
                .position(|s| s.name == target_name)
                .map(TableRef::Scope),
            self.tir
                .entities
                .iter()
                .position(|e| e.name == target_name)
                .map(TableRef::Entity),
        ]
        .into_iter()
        .flatten()
        .next()
        .unwrap();
        let get = self.get_row_js(t_ref, "targetId");
        self.count_call(crate::nir::OwnerKind::Policy, target_name);
        out.push_str(&format!(
            "  const __targetRow = {get};\n  if (!__targetRow) return false;\n  const __parentAction = action === \"read\" ? \"read\" : \"update\";\n  if (!policy_{target_name}(__host, __viewer, __parentAction, __targetRow)) return false;\n"
        ));
        if let Some(pol) = policy {
            self.emit_policy_rules_js(pol, &bind_ty, &mut out);
            out.push_str("  return __allowed && !__forbidden;\n}\n\n");
        } else {
            out.push_str("  return true;\n}\n\n");
        }
        out
    }

    fn emit_server_queries_and_derives(&mut self) -> String {
        let mut out = String::new();
        let prev_vc = self.in_view_or_compute;
        self.in_view_or_compute = false;

        for &d_idx in &self.tir.derive_order {
            let info = self.tir.derives[d_idx].clone();
            if info.kind != DeriveKind::Relational || info.uses_client {
                continue;
            }
            let mut pnames = vec!["__host".to_string(), "__viewer".to_string()];
            for (pn, _) in &info.params {
                pnames.push(js_var(pn));
            }
            self.begin_owner(crate::nir::OwnerKind::Derive, &info.name);
            let body = self.nir_body(self.nir.rel_derive_fns[&d_idx], FxCtx::Host, 2);
            self.end_owner();
            out.push_str(&format!(
                "function srv_derive_{}({}) {{\n{body}\n}}\n\n",
                info.name,
                pnames.join(", ")
            ));
        }

        let mut query_decls: Vec<&ast::QueryDecl> = self
            .tir
            .ast
            .items
            .iter()
            .filter_map(|item| match &item.kind {
                ast::ItemKind::Query(q) => Some(q),
                _ => None,
            })
            .collect();
        query_decls.sort_by(|a, b| a.name.name.cmp(&b.name.name));
        for q in query_decls {
            let Some(&q_idx) = self.tir.query_by_name.get(&q.name.name) else {
                continue;
            };
            let info = self.tir.queries[q_idx].clone();
            self.push_vars();
            let mut pnames = vec!["__host".to_string(), "__viewer".to_string()];
            for (pn, pt) in &info.params {
                self.bind_var(pn, pt.clone());
                pnames.push(js_var(pn));
            }
            self.begin_owner(crate::nir::OwnerKind::Query, &info.name);
            let body = self.nir_body(self.nir.query_fns[&q_idx], FxCtx::Host, 2);
            self.end_owner();
            self.pop_vars();
            out.push_str(&format!(
                "function srv_query_{}({}) {{\n{body}\n}}\n\n",
                info.name,
                pnames.join(", ")
            ));
        }

        self.in_view_or_compute = prev_vc;
        out
    }

    fn emit_wire_helpers(&mut self) -> String {
        let mut out = String::new();
        // Fail-closed per-table non-server column allowlist projectors (sorted canonically).
        out.push_str("const __TABLE_PROJECTORS = {\n");
        let mut scope_idxs: Vec<usize> = (0..self.tir.scopes.len()).collect();
        scope_idxs.sort_by(|a, b| self.tir.scopes[*a].name.cmp(&self.tir.scopes[*b].name));
        for s_idx in scope_idxs {
            let s = &self.tir.scopes[s_idx];
            let mut fields = vec!["id: r.id".to_string()];
            for col in &s.columns {
                if col.modifier != ColumnModifier::Server {
                    fields.push(format!("{0}: r.{0}", col.name));
                }
            }
            out.push_str(&format!(
                "  {}: (r) => (r == null ? null : ({{ {} }})),\n",
                s.name,
                fields.join(", ")
            ));
        }
        let mut ent_idxs: Vec<usize> = (0..self.tir.entities.len())
            .filter(|&i| self.tir.entities[i].tier == StorageTier::Synced)
            .collect();
        ent_idxs.sort_by(|a, b| self.tir.entities[*a].name.cmp(&self.tir.entities[*b].name));
        for e_idx in ent_idxs {
            let e = &self.tir.entities[e_idx];
            let mut fields = vec!["id: r.id".to_string()];
            if e.scope.is_some() {
                fields.push("_scope: r._scope".to_string());
            }
            for col in &e.columns {
                if col.modifier != ColumnModifier::Server {
                    fields.push(format!("{0}: r.{0}", col.name));
                }
            }
            out.push_str(&format!(
                "  {}: (r) => (r == null ? null : ({{ {} }})),\n",
                e.name,
                fields.join(", ")
            ));
        }
        out.push_str("};\n\n");

        // Enum/Struct metadata for recursive wire validation and projection.
        out.push_str("const __ORDER_KEY_RE = /^[0-9A-Za-z]+$/;\n");
        out.push_str("function __isSafeInt(v) { return typeof v === \"number\" && Number.isInteger(v) && v >= -9007199254740991 && v <= 9007199254740991; }\n");
        out.push_str(WIRE_CHECK_JS);

        out.push_str("function __projectVal(v, spec) {\n");
        out.push_str("  if (v === null || v === undefined || !spec) return v ?? null;\n");
        out.push_str("  switch (spec.k) {\n");
        out.push_str("    case \"table\": return __TABLE_PROJECTORS[spec.name] ? __TABLE_PROJECTORS[spec.name](v) : v;\n");
        out.push_str(
            "    case \"option\": return v === null ? null : __projectVal(v, spec.inner);\n",
        );
        out.push_str("    case \"result\": return v.__tag === \"Ok\" ? { __tag: \"Ok\", value: __projectVal(v.value, spec.ok) } : { __tag: \"Error\", value: __projectVal(v.value, spec.err) };\n");
        out.push_str("    case \"list\": return v.map((x) => __projectVal(x, spec.inner));\n");
        out.push_str("    case \"map\": {\n");
        out.push_str("      if (v instanceof NoonMap) {\n");
        out.push_str("        return v.toWire((val) => __projectVal(val, spec.val));\n");
        out.push_str("      }\n");
        out.push_str("      return Array.isArray(v) ? v.map(([k, val]) => [k, __projectVal(val, spec.val)]) : [];\n");
        out.push_str("    }\n");
        out.push_str("    case \"record\": {\n");
        out.push_str("      const o = {};\n");
        out.push_str("      for (const [n, s] of spec.fields) o[n] = __projectVal(v[n], s);\n");
        out.push_str("      return o;\n");
        out.push_str("    }\n");
        out.push_str("    case \"payload_enum\": {\n");
        out.push_str("      const fields = spec.variants[v.__tag] || [];\n");
        out.push_str("      const o = { __tag: v.__tag };\n");
        out.push_str("      for (const [n, s] of fields) o[n] = __projectVal(v[n], s);\n");
        out.push_str("      return o;\n");
        out.push_str("    }\n");
        out.push_str("    default: return v;\n");
        out.push_str("  }\n}\n\n");

        out.push_str("function __serializeSeedResult(v, spec) {\n");
        out.push_str("  if (v === null || v === undefined || !spec) return v ?? null;\n");
        out.push_str("  switch (spec.k) {\n");
        out.push_str("    case \"table\": return idOf(v);\n");
        out.push_str(
            "    case \"option\": return v === null ? null : __serializeSeedResult(v, spec.inner);\n",
        );
        out.push_str(
            "    case \"list\": return v.map((x) => __serializeSeedResult(x, spec.inner));\n",
        );
        out.push_str("    case \"map\": {\n");
        out.push_str("      if (v instanceof NoonMap) {\n");
        out.push_str("        return v.toWire((val) => __serializeSeedResult(val, spec.val));\n");
        out.push_str("      }\n");
        out.push_str("      return Array.isArray(v) ? v.map(([k, val]) => [k, __serializeSeedResult(val, spec.val)]) : [];\n");
        out.push_str("    }\n");
        out.push_str("    case \"record\": {\n");
        out.push_str("      const o = {};\n");
        out.push_str(
            "      for (const [n, s] of spec.fields) o[n] = __serializeSeedResult(v[n], s);\n",
        );
        out.push_str("      return o;\n");
        out.push_str("    }\n");
        out.push_str("    case \"payload_enum\": {\n");
        out.push_str("      const fields = spec.variants[v.__tag] || [];\n");
        out.push_str("      const o = { __tag: v.__tag };\n");
        out.push_str("      for (const [n, s] of fields) o[n] = __serializeSeedResult(v[n], s);\n");
        out.push_str("      return o;\n");
        out.push_str("    }\n");
        out.push_str("    default: return v;\n");
        out.push_str("  }\n}\n\n");

        self.begin_owner(crate::nir::OwnerKind::Seed, "");
        out.push_str("const __GET_ROW = {\n");
        let mut tables: Vec<TableRef> = (0..self.tir.scopes.len()).map(TableRef::Scope).collect();
        tables.extend((0..self.tir.entities.len()).map(TableRef::Entity));
        tables.sort_by(|a, b| self.tir.table_name(*a).cmp(self.tir.table_name(*b)));
        for t in tables {
            let get = self.get_row_js(t, "id");
            out.push_str(&format!(
                "  {}: (__host, id) => {get},\n",
                self.tir.table_name(t)
            ));
        }
        out.push_str("};\n\n");
        self.end_owner();

        out.push_str("function __resolveSeedVal(__host, v, spec, seedName, pname) {\n");
        out.push_str("  if (v === null || v === undefined || !spec) return v ?? null;\n");
        out.push_str("  switch (spec.k) {\n");
        out.push_str("    case \"table\": {\n");
        out.push_str("      if (typeof v === \"object\" && v !== null && typeof v.id === \"string\") return v;\n");
        out.push_str("      const row = __GET_ROW[spec.name](__host, v);\n");
        out.push_str("      if (!row) throw new Error(`seed \\`${seedName}\\` parameter \\`${pname}\\`: ${spec.name} \\`${v}\\` not found`);\n");
        out.push_str("      return row;\n");
        out.push_str("    }\n");
        out.push_str("    case \"option\": return v === null ? null : __resolveSeedVal(__host, v, spec.inner, seedName, pname);\n");
        out.push_str("    case \"list\": return v.map((x) => __resolveSeedVal(__host, x, spec.inner, seedName, pname));\n");
        out.push_str("    case \"map\": {\n");
        out.push_str("      if (v instanceof NoonMap) return v;\n");
        out.push_str("      const entries = v.map(([k, val]) => [k, __resolveSeedVal(__host, val, spec.val, seedName, pname)]);\n");
        out.push_str("      return NoonMap.fromEntries(spec.key_kind, entries);\n");
        out.push_str("    }\n");
        out.push_str("    case \"record\": {\n");
        out.push_str("      const o = {};\n");
        out.push_str("      for (const [n, s] of spec.fields) o[n] = __resolveSeedVal(__host, v[n], s, seedName, pname);\n");
        out.push_str("      return o;\n");
        out.push_str("    }\n");
        out.push_str("    case \"payload_enum\": {\n");
        out.push_str("      const fields = spec.variants[v.__tag] || [];\n");
        out.push_str("      const o = { __tag: v.__tag };\n");
        out.push_str("      for (const [n, s] of fields) o[n] = __resolveSeedVal(__host, v[n], s, seedName, pname);\n");
        out.push_str("      return o;\n");
        out.push_str("    }\n");
        out.push_str("    default: return v;\n");
        out.push_str("  }\n}\n\n");
        out
    }

    pub(super) fn ty_contains_map(&self, ty: &Ty) -> bool {
        let mut visited_s = HashSet::new();
        let mut visited_e = HashSet::new();
        self.ty_contains_map_rec(ty, &mut visited_s, &mut visited_e)
    }

    fn ty_contains_map_rec(
        &self,
        ty: &Ty,
        visited_s: &mut HashSet<usize>,
        visited_e: &mut HashSet<usize>,
    ) -> bool {
        match ty {
            Ty::Map(_, _) => true,
            Ty::Option(i) | Ty::List(i) | Ty::Stamped(i) => {
                self.ty_contains_map_rec(i, visited_s, visited_e)
            }
            Ty::Result(a, b) => {
                self.ty_contains_map_rec(a, visited_s, visited_e)
                    || self.ty_contains_map_rec(b, visited_s, visited_e)
            }
            Ty::NamedTuple(fs) => fs
                .iter()
                .any(|(_, t)| self.ty_contains_map_rec(t, visited_s, visited_e)),
            Ty::Struct(i) => {
                if !visited_s.insert(*i) {
                    return false;
                }
                self.tir.structs[*i]
                    .fields
                    .iter()
                    .any(|(_, t, _)| self.ty_contains_map_rec(t, visited_s, visited_e))
            }
            Ty::Enum(i) => {
                if !visited_e.insert(*i) {
                    return false;
                }
                self.tir.enums[*i].variants.iter().any(|v| {
                    v.fields
                        .iter()
                        .any(|(_, t, _)| self.ty_contains_map_rec(t, visited_s, visited_e))
                })
            }
            _ => false,
        }
    }

    pub(super) fn emit_ty_spec(&self, ty: &Ty) -> String {
        match ty {
            Ty::Int => "{ k: \"int\" }".into(),
            Ty::Float => "{ k: \"float\" }".into(),
            Ty::Bool => "{ k: \"bool\" }".into(),
            Ty::String => "{ k: \"string\" }".into(),
            Ty::Instant => "{ k: \"instant\" }".into(),
            Ty::OrderKey => "{ k: \"order_key\" }".into(),
            Ty::Unit => "{ k: \"unit\" }".into(),
            Ty::Id(_) => "{ k: \"id\" }".into(),
            Ty::Scope(i) => format!("{{ k: \"table\", name: {:?} }}", self.tir.scopes[*i].name),
            Ty::Entity(i) => format!("{{ k: \"table\", name: {:?} }}", self.tir.entities[*i].name),
            Ty::Option(inner) => {
                format!("{{ k: \"option\", inner: {} }}", self.emit_ty_spec(inner))
            }
            Ty::Result(ok, err) => format!(
                "{{ k: \"result\", ok: {}, err: {} }}",
                self.emit_ty_spec(ok),
                self.emit_ty_spec(err)
            ),
            Ty::List(inner) => format!("{{ k: \"list\", inner: {} }}", self.emit_ty_spec(inner)),
            Ty::Map(k, v) => format!(
                "{{ k: \"map\", key_kind: {:?}, key: {}, val: {} }}",
                k.map_key_kind(),
                self.emit_ty_spec(k),
                self.emit_ty_spec(v)
            ),
            Ty::NamedTuple(fs) => {
                let parts: Vec<String> = fs
                    .iter()
                    .map(|(n, t)| format!("[{n:?}, {}]", self.emit_ty_spec(t)))
                    .collect();
                format!("{{ k: \"record\", fields: [{}] }}", parts.join(", "))
            }
            Ty::Struct(i) => {
                let parts: Vec<String> = self.tir.structs[*i]
                    .fields
                    .iter()
                    .map(|(n, t, _)| format!("[{n:?}, {}]", self.emit_ty_spec(t)))
                    .collect();
                format!("{{ k: \"record\", fields: [{}] }}", parts.join(", "))
            }
            Ty::Enum(i) => {
                let e = &self.tir.enums[*i];
                if e.is_unit {
                    let mut names: Vec<&str> = e.variants.iter().map(|v| v.name.as_str()).collect();
                    names.sort();
                    let quoted: Vec<String> = names.iter().map(|n| format!("{n:?}")).collect();
                    format!("{{ k: \"unit_enum\", variants: [{}] }}", quoted.join(", "))
                } else {
                    let vparts: Vec<String> = e
                        .variants
                        .iter()
                        .map(|v| {
                            let fparts: Vec<String> = v
                                .fields
                                .iter()
                                .map(|(n, t, _)| format!("[{n:?}, {}]", self.emit_ty_spec(t)))
                                .collect();
                            format!("{}: [{}]", v.name, fparts.join(", "))
                        })
                        .collect();
                    format!(
                        "{{ k: \"payload_enum\", variants: {{ {} }} }}",
                        vparts.join(", ")
                    )
                }
            }
            _ => "{ k: \"unit\" }".into(),
        }
    }

    fn emit_server_actions(&mut self) -> String {
        let mut out = String::new();
        let mut action_entries = Vec::new();
        let prev_sa = self.in_server_action;
        self.in_server_action = true;

        let mut action_decls: Vec<&ast::ServerActionDecl> = self
            .tir
            .ast
            .items
            .iter()
            .filter_map(|item| match &item.kind {
                ast::ItemKind::ServerAction(a) => Some(a),
                _ => None,
            })
            .collect();
        action_decls.sort_by(|a, b| a.name.name.cmp(&b.name.name));
        for a in action_decls {
            let a_idx = self.tir.server_action_by_name[&a.name.name];
            let info = self.tir.server_actions[a_idx].clone();

            self.begin_owner(crate::nir::OwnerKind::ServerAction, &info.name);
            // Emit policy function for this server action.
            out.push_str(&format!(
                "function policy_action_{}(__host, __viewer, action, __args) {{\n",
                info.name
            ));
            if let Some(pol) = self
                .tir
                .policy_for(PolicyTarget::ServerAction(a_idx))
                .cloned()
            {
                out.push_str("  let __allowed = false;\n  let __forbidden = false;\n");
                for rule in &pol.rules {
                    let act_check = "action === \"call\"";
                    let aud_check = match rule.audience {
                        PolicyAudience::User => "__viewer !== null",
                        PolicyAudience::Public | PolicyAudience::Any => "true",
                    };
                    let flag = match rule.effect {
                        PolicyEffect::Allow => "__allowed = true;",
                        PolicyEffect::Forbid => "__forbidden = true;",
                    };
                    if let Some(cond) = &rule.condition {
                        self.push_vars();
                        let mut bindings = Vec::new();
                        for (pname, pty) in &info.params {
                            self.bind_var(pname, pty.clone());
                            bindings.push(format!("const {} = __args[{pname:?}];", js_var(pname)));
                        }
                        if rule.audience == PolicyAudience::User
                            && let Some(p0) = rule.params.first()
                            && p0.name != "_"
                        {
                            self.bind_var(&p0.name, Ty::Viewer);
                            bindings.push(format!("const {} = __viewer;", js_var(&p0.name)));
                        }
                        let prev_in_sa = self.in_server_action;
                        self.in_server_action = false;
                        let cond_js = self.emit_expr(cond);
                        self.in_server_action = prev_in_sa;
                        self.pop_vars();
                        out.push_str(&format!(
                                "  if ({act_check} && ({aud_check})) {{ {} if ({cond_js}) {{ {flag} }} }}\n",
                                bindings.join(" ")
                            ));
                    } else {
                        out.push_str(&format!(
                            "  if ({act_check} && ({aud_check})) {{ {flag} }}\n"
                        ));
                    }
                }
                out.push_str("  return __allowed && !__forbidden;\n}\n\n");
            } else {
                out.push_str("  return false;\n}\n\n");
            }

            // Emit async server action body function.
            self.push_vars();
            out.push_str(&format!(
                "async function act_{}(__host, __viewer, __args, __rawRt) {{\n",
                info.name
            ));
            out.push_str("  const { markAwait: __markAwait, sessionCreate: __sessionCreate, sessionRevoke: __sessionRevoke, sessionRevokeAll: __sessionRevokeAll } = __rawRt;\n");
            out.push_str("  const __tx = __rawRt.tx;\n");
            let mut refresh_lines = String::new();
            for (pname, pty) in &info.params {
                self.bind_var(pname, pty.clone());
                let jp = js_var(pname);
                if matches!(pty, Ty::Scope(_) | Ty::Entity(_)) {
                    out.push_str(&format!("  let {jp} = __args[{pname:?}];\n"));
                    refresh_lines.push_str(&format!("    {jp} = __args[{pname:?}];\n"));
                } else {
                    out.push_str(&format!("  const {jp} = __args[{pname:?}];\n"));
                }
            }
            out.push_str(&format!(
                "  const __ensureTx = () => {{\n    __viewer = __rawRt.ensureTx();\n{refresh_lines}    return __viewer;\n  }};\n"
            ));
            out.push_str("  const __rt = { ...__rawRt, ensureTx: __ensureTx };\n");
            let fid = self.nir.action_fns[&a_idx];
            self.begin_tx_body(fid, false);
            let body = self.nir_body(fid, FxCtx::Action, 2);
            let decls = self.take_decls();
            self.tx = None;
            out.push_str(&decls);
            out.push_str(&body);
            out.push_str("\n}\n\n");
            self.pop_vars();

            // Emit action metadata descriptor (param specs, table resolvers, return spec).
            let mut param_specs = Vec::new();
            let mut table_resolvers = Vec::new();
            for (pname, pty) in &info.params {
                param_specs.push(format!("[{pname:?}, {}]", self.emit_ty_spec(pty)));
                match pty {
                    Ty::Scope(s_idx) => {
                        let r = self.resolver_js(TableRef::Scope(*s_idx));
                        table_resolvers.push(format!("{{ name: {pname:?}, resolve: {r} }}"));
                    }
                    Ty::Entity(e_idx) => {
                        let r = self.resolver_js(TableRef::Entity(*e_idx));
                        table_resolvers.push(format!("{{ name: {pname:?}, resolve: {r} }}"));
                    }
                    _ => {}
                }
            }
            self.end_owner();
            let ret_spec = self.emit_ty_spec(&info.ret);
            action_entries.push(format!(
                "  {0}: {{ fn: act_{0}, policy: policy_action_{0}, params: [{1}], resolvers: [{2}], ret: {ret_spec} }},",
                info.name,
                param_specs.join(", "),
                table_resolvers.join(", ")
            ));
        }
        self.in_server_action = prev_sa;

        out.push_str("const __SERVER_ACTIONS = {\n");
        for entry in &action_entries {
            out.push_str(entry);
            out.push('\n');
        }
        out.push_str("};\n\n");

        self.begin_owner(crate::nir::OwnerKind::System, "");
        let envelope = self.subst_sql(
            r#"export async function executeServerAction(__host, __viewer, payload, reqOpts = {}) {
  if (!__checkEnvelope(payload, ["schema_version", "path", "action", "args"]) || typeof payload.action !== "string") {
    return { httpStatus: 400, body: { status: "bad_request" } };
  }
  const { schema_version, action, args } = payload;
  if (schema_version !== SCHEMA_VERSION) {
    return { httpStatus: 409, body: { status: "schema_mismatch" } };
  }
  const desc = Object.prototype.hasOwnProperty.call(__SERVER_ACTIONS, action) ? __SERVER_ACTIONS[action] : null;
  if (!desc) {
    return { httpStatus: 400, body: { status: "bad_request" } };
  }
  const rawArgs = __checkArgs(args, desc.params);
  if (rawArgs === __BAD) {
    return { httpStatus: 400, body: { status: "bad_request" } };
  }

  // Hydrate validated wire arguments (e.g. NoonMap) and resolve synced entity/scope parameters BEFORE policy ActionName.
  const resolvedArgs = {};
  for (const [pname, pspec] of desc.params) {
    resolvedArgs[pname] = hydrateWireVal(rawArgs[pname], pspec);
  }
  for (const r of desc.resolvers) {
    const row = r.resolve(__host, __viewer, rawArgs[r.name]);
    if (row === null) {
      return { httpStatus: 404, body: { status: "not_found" } };
    }
    resolvedArgs[r.name] = row;
  }

  if (!desc.policy(__host, __viewer, "call", resolvedArgs)) {
    return { httpStatus: 403, body: { status: "denied", reason: "policy" } };
  }

  const secureCookies = reqOpts.secureCookies === true;
  let txOpen = false;
  let didAwait = false;
  let commitError = false;
  let sessionEffect = null;
  let sessionChanged = false;
  let currentViewer = __viewer;
  let activeTokenHash = __viewer ? __viewer.tokenHash : null;
  let instant = __host.instant;
  let instantPending = false;

  // Returns the action instant: the request instant until the action suspends,
  // then one fresh clock reading taken at the first use after the suspension
  // (at the latest when the write transaction opens).
  function txInstant() {
    if (instantPending) {
      instant = __host.clock.now();
      instantPending = false;
    }
    return instant;
  }
  const actHost = Object.create(__host, { instant: { get: txInstant } });

  function ensureTx() {
    if (txOpen) return currentViewer;
    __host.sql.exec("BEGIN IMMEDIATE");
    txOpen = true;
    txInstant();
    if (didAwait) {
      const freshViewer =
        currentViewer && currentViewer.tokenHash
          ? resolveViewer(actHost, { tokenHash: currentViewer.tokenHash }, false)
          : null;
      for (const r of desc.resolvers) {
        const row = r.resolve(actHost, freshViewer, rawArgs[r.name]);
        if (row === null) {
          throw new __NoonNotFound();
        }
        resolvedArgs[r.name] = row;
      }
      if (!desc.policy(actHost, freshViewer, "call", resolvedArgs)) {
        throw new __NoonDenied();
      }
      currentViewer = freshViewer;
      activeTokenHash = currentViewer ? currentViewer.tokenHash : null;
    }
    return currentViewer;
  }

  function markAwait() {
    didAwait = true;
    if (!txOpen) instantPending = true;
  }

  function sessionCreate(user) {
    ensureTx();
    const uid = idOf(user);
    if (activeTokenHash) {
      __host.sql.run("DELETE FROM noon_sessions WHERE token_hash = ?", [activeTokenHash]);
    }
    const token = __host.crypto.randomBytes(32).toString("base64url");
    const tokenHash = __host.crypto.sha256Hex(token);
    const now = txInstant();
    const expiresAt = now + SESSION_IDLE_TTL_MS;
    __host.sql.run(
      "INSERT INTO noon_sessions(token_hash, user_id, created_at, expires_at) VALUES (?, ?, ?, ?)",
      [tokenHash, uid, now, expiresAt]
    );
    activeTokenHash = tokenHash;
    sessionEffect = {
      setCookie: formatSessionCookie(token, expiresAt, now, secureCookies),
      clearSiteData: false,
    };
    sessionChanged = true;
  }

  function sessionRevoke() {
    ensureTx();
    if (activeTokenHash) {
      __host.sql.run("DELETE FROM noon_sessions WHERE token_hash = ?", [activeTokenHash]);
      activeTokenHash = null;
    }
    sessionEffect = {
      setCookie: formatClearSessionCookie(secureCookies),
      clearSiteData: true,
    };
    sessionChanged = true;
  }

  function sessionRevokeAll(user) {
    ensureTx();
    const uid = idOf(user);
    __host.sql.run("DELETE FROM noon_sessions WHERE user_id = ?", [uid]);
    if (currentViewer && currentViewer.id === uid) {
      activeTokenHash = null;
      sessionEffect = {
        setCookie: formatClearSessionCookie(secureCookies),
        clearSiteData: true,
      };
      sessionChanged = true;
    }
  }

  const rt = { ensureTx, markAwait, markCommitError: () => { commitError = true; }, sessionCreate, sessionRevoke, sessionRevokeAll, tx: __txNew() };
  try {
    const rawVal = await desc.fn(actHost, currentViewer, resolvedArgs, rt);
    if (desc.ret.k === "result" && rawVal && rawVal.__tag === "Error" && !commitError) {
      if (txOpen) {
        __host.sql.exec("ROLLBACK");
        txOpen = false;
      }
      sessionEffect = null;
      sessionChanged = false;
      const value = __projectVal(rawVal, desc.ret);
      return {
        httpStatus: 200,
        body: { status: "ok", value },
        sessionEffect: null,
      };
    }
    const reply = txOpen && !sessionChanged ? __replyFrames(__host, currentViewer, rt.tx, payload.path) : null;
    if (txOpen) {
      __host.sql.exec("COMMIT");
      txOpen = false;
    }
    const value = __projectVal(rawVal === undefined ? null : rawVal, desc.ret);
    const body = { status: "ok", value };
    if (sessionChanged) body.session_changed = true;
    return {
      httpStatus: 200,
      body: __withReply(body, reply),
      sessionEffect,
    };
  } catch (err) {
    if (txOpen) {
      try { __host.sql.exec("ROLLBACK"); } catch {}
      txOpen = false;
    }
    if (err instanceof __NoonNotFound) {
      return { httpStatus: 404, body: { status: "not_found" } };
    }
    if (err instanceof __NoonDenied) {
      return { httpStatus: 403, body: { status: "denied", reason: "policy" } };
    }
    if (err && err.httpStatus === 503) {
      return { httpStatus: 503, retryAfter: err.retryAfter || "1", body: { status: "unavailable" } };
    }
    if (err && (err.errcode === 2067 || err.errcode === 1555)) {
      return { httpStatus: 409, body: { status: "conflict", reason: "unique_violation" } };
    }
    if (err && err.errcode === 787) {
      return { httpStatus: 409, body: { status: "conflict", reason: "foreign_key_violation" } };
    }
    return {
      httpStatus: 500,
      body: {
        status: "error",
        message: (err && (err.noonTrap || (err instanceof NoonTrap ? err.code : null))) || "internal error",
      },
    };
  }
}

"#,
        );
        self.end_owner();
        out.push_str(&envelope);

        out
    }

    fn emit_seeds(&mut self) -> String {
        let mut out = String::new();
        let mut seed_entries = Vec::new();
        let prev_sa = self.in_server_action;
        self.in_server_action = true;

        let mut seed_decls: Vec<&ast::SeedDecl> = self
            .tir
            .ast
            .items
            .iter()
            .filter_map(|item| match &item.kind {
                ast::ItemKind::Seed(s) => Some(s),
                _ => None,
            })
            .collect();
        seed_decls.sort_by(|a, b| a.name.name.cmp(&b.name.name));
        for s in seed_decls {
            let s_idx = self.tir.seed_by_name[&s.name.name];
            let info = self.tir.seeds[s_idx].clone();

            self.push_vars();
            out.push_str(&format!(
                "async function seed_{}(__host, __rt, __args) {{\n",
                info.name
            ));
            out.push_str("  const __viewer = null;\n");
            out.push_str("  const { ensureTx: __ensureTx, markAwait: __markAwait } = __rt;\n");
            out.push_str("  const __tx = __rt.tx;\n");
            for (pname, pty, _) in &info.params {
                self.bind_var(pname, pty.clone());
                let pspec = self.emit_ty_spec(pty);
                out.push_str(&format!(
                    "  const {} = __resolveSeedVal(__host, __args[{pname:?}], {pspec}, {:?}, {pname:?});\n",
                    js_var(pname),
                    info.name
                ));
            }
            let fid = self.nir.seed_fns[&s_idx];
            self.begin_owner(crate::nir::OwnerKind::Seed, &info.name);
            self.begin_tx_body(fid, false);
            let body = self.nir_body(fid, FxCtx::Action, 2);
            let decls = self.take_decls();
            self.tx = None;
            self.end_owner();
            out.push_str(&decls);
            out.push_str(&body);
            out.push_str("\n}\n\n");
            self.pop_vars();

            let mut param_descs = Vec::new();
            for (pname, pty, has_def) in &info.params {
                let pspec = self.emit_ty_spec(pty);
                let def_fn = "null";
                param_descs.push(format!(
                    "{{ name: {pname:?}, spec: {pspec}, hasDefault: {has_def}, defaultVal: {def_fn} }}"
                ));
            }
            let ret_spec = self.emit_ty_spec(&info.ret);
            seed_entries.push(format!(
                "  {0}: {{ name: {0:?}, isBootstrap: {1}, fn: seed_{0}, params: [{2}], ret: {ret_spec} }},",
                info.name,
                info.is_bootstrap,
                param_descs.join(", ")
            ));
        }
        self.in_server_action = prev_sa;

        out.push_str("export const seeds = {\n");
        for entry in &seed_entries {
            out.push_str(entry);
            out.push('\n');
        }
        out.push_str("};\n\n");

        self.begin_owner(crate::nir::OwnerKind::System, "");
        let envelope = self.subst_sql(
            r#"export async function executeSeed(__host, seedName, rawArgs = {}, opts = {}) {
  __host = Object.create(__host, { instant: { value: __host.clock.now() } });
  const desc = typeof seedName === "string" ? seeds[seedName] : null;
  if (!desc) {
    throw new Error(`unknown seed \`${seedName}\``);
  }
  let dbEnv = null;
  if (__host.sql.get("SELECT 1 AS ok FROM sqlite_schema WHERE type = 'table' AND name = 'noon_meta'")) {
    const row = __host.sql.get("SELECT value FROM noon_meta WHERE key = 'env'");
    if (row) dbEnv = row[0];
  }
  if (!desc.isBootstrap && (opts.env === "prod" || dbEnv === "prod")) {
    throw new Error(
      `cannot run dev/test seed \`${seedName}\` against a production database\n  hint: only \`bootstrap seed\` declarations may run in production`
    );
  }
  const input = rawArgs === undefined || rawArgs === null ? {} : rawArgs;
  if (typeof input !== "object" || Array.isArray(input)) {
    throw new Error(`seed \`${seedName}\` arguments must be a JSON object`);
  }
  const known = new Set(desc.params.map((p) => p.name));
  for (const k of Object.keys(input)) {
    if (!known.has(k)) {
      throw new Error(`unknown argument \`${k}\` for seed \`${seedName}\``);
    }
  }
  const resolvedArgs = {};
  for (const p of desc.params) {
    if (Object.prototype.hasOwnProperty.call(input, p.name)) {
      const val = input[p.name];
      if (!__validateVal(val, p.spec)) {
        throw new Error(`invalid value for parameter \`${p.name}\` of seed \`${seedName}\``);
      }
      resolvedArgs[p.name] = __resolveSeedVal(__host, val, p.spec, seedName, p.name);
    } else if (p.hasDefault && p.defaultVal) {
      resolvedArgs[p.name] = p.defaultVal();
    } else {
      throw new Error(`missing required parameter \`${p.name}\` for seed \`${seedName}\``);
    }
  }

  let txOpen = false;
  function ensureTx() {
    if (txOpen) return null;
    __host.sql.exec("BEGIN IMMEDIATE");
    txOpen = true;
    return null;
  }
  function markAwait() {}
  const rt = { ensureTx, markAwait, tx: __txNew() };
  try {
    const rawVal = await desc.fn(__host, rt, resolvedArgs);
    if (txOpen) {
      __host.sql.exec("COMMIT");
      txOpen = false;
    }
    const result = __serializeSeedResult(rawVal === undefined ? null : rawVal, desc.ret);
    return { seed: seedName, result };
  } catch (err) {
    if (txOpen) {
      try { __host.sql.exec("ROLLBACK"); } catch {}
      txOpen = false;
    }
    throw err;
  }
}

"#,
        );
        self.end_owner();
        out.push_str(&envelope);
        out
    }

    pub fn emit_backfill_function(
        synth_tir: &TirProgram,
        block: &ast::Block,
        fn_name: &str,
    ) -> String {
        let rir = crate::rir::build(synth_tir);
        let vir = crate::vir::build(synth_tir);
        let nir = crate::nir_lower::lower(synth_tir, &vir).unwrap_or_default();
        let mut js = JsEmitter::new(synth_tir, &rir, &nir, EmitSide::Server);
        js.in_server_action = true;

        let mut out = String::new();
        out.push_str(&format!("async function {fn_name}(__host, __rt) {{\n"));
        out.push_str("  const __viewer = null;\n");
        out.push_str("  const { ensureTx: __ensureTx, markAwait: __markAwait } = __rt;\n");
        if !synth_tir.compiled_regexes.is_empty() {
            out.push_str("  const __NOON_REGEXES = Object.freeze([\n");
            for compiled in synth_tir.compiled_regexes.values() {
                out.push_str(&format!(
                    "    new NoonRegex({}),\n",
                    compiled.to_js_literal()
                ));
            }
            out.push_str("  ]);\n");
        }

        // Intermediate-schema `__BOOL_COLS` and row helpers scoped strictly to this backfill (S_i).
        out.push_str("  const __BOOL_COLS = {\n");
        for s in &synth_tir.scopes {
            let bcols: Vec<String> = s
                .columns
                .iter()
                .filter(|c| {
                    matches!(&c.ty, Ty::Bool) || matches!(&c.ty, Ty::Option(i) if **i == Ty::Bool)
                })
                .map(|c| format!("{:?}", c.name))
                .collect();
            if !bcols.is_empty() {
                out.push_str(&format!("    {}: [{}],\n", s.name, bcols.join(", ")));
            }
        }
        for e in &synth_tir.entities {
            let bcols: Vec<String> = e
                .columns
                .iter()
                .filter(|c| {
                    matches!(&c.ty, Ty::Bool) || matches!(&c.ty, Ty::Option(i) if **i == Ty::Bool)
                })
                .map(|c| format!("{:?}", c.name))
                .collect();
            if !bcols.is_empty() {
                out.push_str(&format!("    {}: [{}],\n", e.name, bcols.join(", ")));
            }
        }
        for c in &synth_tir.components {
            let bcols: Vec<String> = c
                .columns
                .iter()
                .filter(|col| {
                    matches!(&col.ty, Ty::Bool)
                        || matches!(&col.ty, Ty::Option(i) if **i == Ty::Bool)
                })
                .map(|col| format!("{:?}", col.name))
                .collect();
            if !bcols.is_empty() {
                out.push_str(&format!("    {}: [{}],\n", c.name, bcols.join(", ")));
            }
        }
        out.push_str("  };\n");
        out.push_str("  function __normBools(tableName, row) {\n");
        out.push_str("    if (!row) return null;\n");
        out.push_str("    const cols = __BOOL_COLS[tableName];\n");
        out.push_str("    if (cols) { for (const c of cols) { if (row[c] !== null && row[c] !== undefined) row[c] = Boolean(row[c]); } }\n");
        out.push_str("    return row;\n");
        out.push_str("  }\n");
        out.push_str("  function __srvHasTag(__h, tagTable, entityId) {\n");
        out.push_str("    return __h.sql.get(`SELECT 1 AS ok FROM \"${tagTable}\" WHERE \"entity_id\" = ?`, [idOf(entityId)]) !== null;\n");
        out.push_str("  }\n");
        out.push_str("  function __srvGetComp(__h, compTable, compName, entityId) {\n");
        out.push_str("    const row = __h.sql.get(`SELECT * FROM \"${compTable}\" WHERE \"entity_id\" = ?`, [idOf(entityId)]);\n");
        out.push_str("    return __normBools(compName, row);\n");
        out.push_str("  }\n");
        out.push_str("  function __srvGetRow(__h, sqlTable, tableName, id) {\n");
        out.push_str(
            "    const row = __h.sql.get(`SELECT * FROM \"${sqlTable}\" WHERE \"id\" = ?`, [idOf(id)]);\n",
        );
        out.push_str("    if (!row) return null;\n");
        out.push_str("    row.__noon_table = tableName;\n");
        out.push_str("    return __normBools(tableName, row);\n");
        out.push_str("  }\n");
        out.push_str("  function __srvAllRows(__h, sqlTable, tableName) {\n");
        out.push_str("    return __h.sql.all(`SELECT * FROM \"${sqlTable}\"`).map((row) => {\n");
        out.push_str("      row.__noon_table = tableName;\n");
        out.push_str("      return __normBools(tableName, row);\n");
        out.push_str("    });\n");
        out.push_str("  }\n");
        out.push_str("  function __srvQueryRows(__h, sql, params, tableName) {\n");
        out.push_str("    return __h.sql.all(sql, params).map((row) => {\n");
        out.push_str("      row.__noon_table = tableName;\n");
        out.push_str("      return __normBools(tableName, row);\n");
        out.push_str("    });\n");
        out.push_str("  }\n");

        let body = js.emit_stmts_in(&block.stmts, FxCtx::Action, 2);
        out.push_str(js.emit_case_table());
        out.push_str(&body);
        out.push_str("\n}\n");
        out
    }

    fn emit_route_auth_gates(&self) -> String {
        let mut out = String::from("export function checkRouteAuthGate(matched, __viewer) {\n");
        for route in &self.tir.routes {
            let text = route_guard_text(self.tir, route);
            if !text.is_empty() {
                out.push_str(&text);
                out.push('\n');
            }
        }
        out.push_str("  return null;\n}\n\n");
        out
    }

    fn emit_route_loaders(&mut self) -> String {
        let mut out = String::new();

        // The one request-target check: page requests, envelopes, and reply
        // frames all reach a route through it.
        out.push_str("export function matchRoute(target) {\n  return matchRouteTable(__ROUTE_TABLE, target);\n}\n\n");
        out.push_str(&self.emit_route_loads());
        out
    }

    /// The variables in scope at the emission site: the innermost binding of
    /// each name, in name order.
    fn env(&self) -> Vec<(String, Ty)> {
        let mut seen = HashSet::new();
        let mut out = Vec::new();
        for scope in self.var_types.iter().rev() {
            for (n, t) in scope {
                if seen.insert(n.clone()) {
                    out.push((n.clone(), t.clone()));
                }
            }
        }
        out.sort_by(|a, b| a.0.cmp(&b.0));
        out
    }

    /// Prints `expr`, lowered to NIR over the variables in scope, for the
    /// emitter's current context.
    pub fn emit_expr(&mut self, expr: &Expr) -> String {
        let ctx = self.cur_ctx();
        self.emit_expr_in(expr, ctx)
    }

    pub fn emit_expr_in(&mut self, expr: &Expr, ctx: FxCtx) -> String {
        let env = self.env();
        let f = lower_fragment(self.tir, self.nir, &env, Fragment::Expr(expr));
        if let [crate::nir::Stmt::Return(Some(v))] = f.body.as_slice() {
            return self.nir_expr(&f, v, ctx);
        }
        let body = self.nir_fn_stmts(&f, ctx, 2);
        if body.contains("await ") {
            format!("(await (async () => {{\n{body}}})())")
        } else {
            format!("(() => {{\n{body}}})()")
        }
    }

    /// Prints statements, lowered to NIR over the variables in scope, at
    /// `indent` for `ctx`. Locals they declare are scoped to the printed code.
    pub fn emit_stmts_in(&mut self, stmts: &[Stmt], ctx: FxCtx, indent: usize) -> String {
        let env = self.env();
        let f = lower_fragment(self.tir, self.nir, &env, Fragment::Stmts(stmts));
        let mut s = self.nir_fn_stmts(&f, ctx, indent);
        if s.ends_with('\n') {
            s.pop();
        }
        s
    }

    pub(super) fn sql_bind_expr(ty: &Ty, v_js: &str) -> String {
        match ty {
            Ty::Scope(_) | Ty::Entity(_) | Ty::Id(_) => format!("idOf({v_js})"),
            Ty::Bool => format!("({v_js}) ? 1 : 0"),
            Ty::Option(inner) => match inner.as_ref() {
                Ty::Scope(_) | Ty::Entity(_) | Ty::Id(_) => {
                    format!("(({v_js}) === null ? null : idOf({v_js}))")
                }
                Ty::Bool => format!("(({v_js}) === null ? null : (({v_js}) ? 1 : 0))"),
                _ => v_js.to_string(),
            },
            _ => v_js.to_string(),
        }
    }

    pub fn order_call_args(&mut self, params: &[(String, Ty)], args: &[CallArg]) -> Vec<String> {
        let mut slots: Vec<Option<String>> = vec![None; params.len()];
        for (i, arg) in args.iter().enumerate() {
            let val = self.emit_expr(&arg.value);
            if let Some(k) = &arg.name {
                if let Some(pos) = params.iter().position(|(n, _)| n == &k.name) {
                    slots[pos] = Some(val);
                }
            } else if i < params.len() {
                slots[i] = Some(val);
            }
        }
        slots
            .into_iter()
            .map(|s| s.unwrap_or_else(|| "null".into()))
            .collect()
    }

    /// The type the checker recorded for the expression at `span`.
    fn expr_ty_at(&self, span: crate::source::Span) -> Ty {
        self.tir.expr_types.get(&span).cloned().unwrap_or(Ty::Error)
    }
}

/// The tables of every nested `.any?()` chain in a `.where` (or `.any?`)
/// block of `rq`, nested ones included, in name order.
pub(super) fn nested_any_tables(tir: &TirProgram, rq: &RelationalQuery) -> Vec<String> {
    let mut blocks = Vec::new();
    for st in &rq.stages {
        match st {
            RelStage::Where { cond, .. }
            | RelStage::Any {
                cond: Some(cond), ..
            } => blocks.push(cond.span),
            _ => {}
        }
    }
    let mut out: BTreeSet<String> = BTreeSet::new();
    for (span, inner) in &tir.relational_queries {
        if inner.is_any
            && blocks
                .iter()
                .any(|b| b.file == span.file && b.start <= span.start && span.end <= b.end)
        {
            out.extend(
                inner
                    .active_tables
                    .iter()
                    .map(|t| tir.table_name(*t).to_string()),
            );
        }
    }
    out.into_iter().collect()
}

pub(super) fn find_derive_or_query_rq(tir: &TirProgram, d_idx: usize) -> Option<&RelationalQuery> {
    let target_name = &tir.derives[d_idx].name;
    let stmts = tir.ast.items.iter().find_map(|item| match &item.kind {
        ast::ItemKind::Derive(d) if &d.name.name == target_name => Some(&d.body.stmts),
        ast::ItemKind::Query(q) if &q.name.name == target_name => Some(&q.body.stmts),
        _ => None,
    })?;
    if let Some(Stmt {
        kind: StmtKind::Expr(expr),
        ..
    }) = stmts.first()
    {
        return tir.relational_queries.get(&expr.span);
    }
    None
}

pub(super) fn js_ident(name: &str) -> String {
    name.replace('?', "$q").replace('!', "$b")
}

fn json_str(s: &str) -> String {
    crate::nir_interp::json_string(s)
}

/// A route guard condition as JavaScript over `matched.params`, constants by
/// name, `intNeg`, and `strCmp`, with every compound operand parenthesized
/// (`renderRouteGuard` in `proofs/Noon/Cert.lean` prints the same text).
pub(crate) fn guard_js(tir: &TirProgram, e: &crate::tir::GuardExpr) -> String {
    guard_js_in(tir, e, "matched.params")
}

/// `guard_js` with route parameters read from the object `params`.
pub(crate) fn guard_js_in(tir: &TirProgram, e: &crate::tir::GuardExpr, params: &str) -> String {
    use crate::tir::{GuardCmp, GuardExpr as G};
    let operand = |x: &G| {
        if matches!(x, G::Not(_) | G::And(..) | G::Or(..) | G::Cmp(..)) {
            format!("({})", guard_js_in(tir, x, params))
        } else {
            guard_js_in(tir, x, params)
        }
    };
    match e {
        G::Int(n) => n.to_string(),
        G::Bool(b) => b.to_string(),
        G::Str(s) => json_str(s),
        G::Variant(ei, vi) => json_str(&tir.enums[*ei].variants[*vi].name),
        G::None => "null".into(),
        G::Param(n) => format!("{params}[{}]", json_str(n)),
        G::Const(i) => tir.consts[*i].name.clone(),
        G::Neg(x) => format!("intNeg({})", guard_js_in(tir, x, params)),
        G::Not(x) => format!("!{}", operand(x)),
        G::And(a, b) => format!("{} && {}", operand(a), operand(b)),
        G::Or(a, b) => format!("{} || {}", operand(a), operand(b)),
        G::Cmp(op, s, a, b) => {
            let js_op = match op {
                GuardCmp::Eq => "===",
                GuardCmp::Ne => "!==",
                GuardCmp::Lt => "<",
                GuardCmp::Le => "<=",
                GuardCmp::Gt => ">",
                GuardCmp::Ge => ">=",
            };
            if *s && !matches!(op, GuardCmp::Eq | GuardCmp::Ne) {
                format!("(strCmp({}, {}) {js_op} 0)", operand(a), operand(b))
            } else {
                format!("{} {js_op} {}", operand(a), operand(b))
            }
        }
    }
}

/// A route bind expression as JavaScript with route parameters read from
/// `params`: checked `intAdd`/`intSub`/`intMul`/`intNeg` and `?:` over
/// guard expressions.
pub(crate) fn route_bind_js(
    tir: &TirProgram,
    e: &crate::sql_predicate::RouteBindExpr,
    params: &str,
) -> String {
    use crate::sql_predicate::RouteBindExpr as R;
    match e {
        R::Val(SqlVal::Int(n)) => n.to_string(),
        R::Val(SqlVal::RouteParam { param_name, .. }) => {
            format!("{params}[{}]", json_str(param_name))
        }
        R::Val(SqlVal::Const { const_idx, .. }) => tir.consts[*const_idx].name.clone(),
        R::Val(SqlVal::Computed(x)) => route_bind_js(tir, x, params),
        R::Val(_) => "null".into(),
        R::Neg(x) => format!("intNeg({})", route_bind_js(tir, x, params)),
        R::Add(a, b) => format!(
            "intAdd({}, {})",
            route_bind_js(tir, a, params),
            route_bind_js(tir, b, params)
        ),
        R::Sub(a, b) => format!(
            "intSub({}, {})",
            route_bind_js(tir, a, params),
            route_bind_js(tir, b, params)
        ),
        R::Mul(a, b) => format!(
            "intMul({}, {})",
            route_bind_js(tir, a, params),
            route_bind_js(tir, b, params)
        ),
        R::If(c, a, b) => format!(
            "(({}) ? {} : {})",
            guard_js_in(tir, c, params),
            route_bind_js(tir, a, params),
            route_bind_js(tir, b, params)
        ),
    }
}

/// A slice's branch condition as JavaScript over `matched.params` and the
/// server's `__viewer` (present when it resolved and may read its own row).
pub(crate) fn branch_cond_js(tir: &TirProgram, c: &crate::sql_predicate::BranchCond) -> String {
    use crate::sql_predicate::BranchCond as C;
    match c {
        C::Guard(g) => format!("({})", guard_js(tir, g)),
        C::ViewerPresent => "(__viewer !== null && __viewer.readOk)".into(),
        C::ViewerAbsent => "!(__viewer !== null && __viewer.readOk)".into(),
        C::And(xs) => {
            let parts: Vec<String> = xs.iter().map(|x| branch_cond_js(tir, x)).collect();
            format!("({})", parts.join(" && "))
        }
        C::Or(xs) => {
            let parts: Vec<String> = xs.iter().map(|x| branch_cond_js(tir, x)).collect();
            format!("({})", parts.join(" || "))
        }
    }
}

/// The lines of `checkRouteAuthGate` for a route's gates, the public gate
/// first, joined by newlines; empty for a route with no gate.
pub(crate) fn route_guard_text(tir: &TirProgram, route: &crate::tir::RouteInfo) -> String {
    let vname = json_str(&tir.views[route.view_idx].name);
    let mut lines = Vec::new();
    for (gate, viewer) in [
        (&route.unauth_gate, "__viewer === null"),
        (&route.auth_gate, "__viewer !== null"),
    ] {
        let Some(g) = gate else {
            continue;
        };
        let cond = match &g.cond {
            Some(c) if *c != crate::tir::GuardExpr::Bool(true) => {
                format!(" && ({})", guard_js(tir, c))
            }
            _ => String::new(),
        };
        lines.push(format!(
            "  if (matched.name === {vname} && ({viewer}){cond}) return {};",
            json_str(&g.target_url)
        ));
    }
    lines.join("\n")
}

/// The route codec type of a route parameter type (`runtime/core.mjs`): "s",
/// "d", "i", "b", or a unit `enum`'s variant and wire names; an `Option`
/// has its inner type.
fn route_type_js(tir: &TirProgram, ty: &Ty) -> String {
    match ty {
        Ty::Option(inner) => route_type_js(tir, inner),
        Ty::Int => "\"i\"".into(),
        Ty::Bool => "\"b\"".into(),
        Ty::Id(_) | Ty::Entity(_) | Ty::Scope(_) => "\"d\"".into(),
        Ty::Enum(e) => {
            let names: Vec<String> = tir.enums[*e]
                .variants
                .iter()
                .map(|v| json_str(&v.name))
                .collect();
            let wires: Vec<String> = tir.enums[*e]
                .variants
                .iter()
                .map(|v| json_str(&crate::query_codec::to_kebab(&v.name)))
                .collect();
            format!("{{ e: [{}], w: [{}] }}", names.join(", "), wires.join(", "))
        }
        _ => "\"s\"".into(),
    }
}

/// The run-time value of a query parameter's default.
fn route_default_js(tir: &TirProgram, ty: &Ty, v: &crate::query_codec::QVal) -> String {
    use crate::query_codec::QVal;
    match v {
        QVal::Str(s) => json_str(s),
        QVal::Int(n) => n.to_string(),
        QVal::Bool(b) => b.to_string(),
        QVal::Enum(i) => match ty {
            Ty::Enum(e) => json_str(&tir.enums[*e].variants[*i].name),
            _ => "null".into(),
        },
        QVal::None => "null".into(),
    }
}

/// Maps a Noon identifier to a valid JavaScript variable or parameter name,
/// escaping `?`/`!` and mangling JavaScript reserved words so user identifiers
/// such as `class`, `default`, or `delete` never produce a JS syntax error.
pub(crate) fn js_var(name: &str) -> String {
    let s = name.replace('?', "$q").replace('!', "$b");
    if is_js_reserved(&s) {
        format!("{s}$")
    } else {
        s
    }
}

fn is_js_reserved(s: &str) -> bool {
    matches!(
        s,
        "arguments"
            | "await"
            | "break"
            | "case"
            | "catch"
            | "class"
            | "const"
            | "continue"
            | "debugger"
            | "default"
            | "delete"
            | "do"
            | "else"
            | "enum"
            | "eval"
            | "export"
            | "extends"
            | "false"
            | "finally"
            | "for"
            | "function"
            | "if"
            | "implements"
            | "import"
            | "in"
            | "instanceof"
            | "interface"
            | "let"
            | "new"
            | "null"
            | "package"
            | "private"
            | "protected"
            | "public"
            | "return"
            | "static"
            | "super"
            | "switch"
            | "this"
            | "throw"
            | "true"
            | "try"
            | "typeof"
            | "var"
            | "void"
            | "while"
            | "with"
            | "yield"
    )
}

/// `t.id COLLATE BINARY ASC`, the tie-breaking last key of every order.
fn id_order_key() -> sqlterm::OrderKey {
    sqlterm::OrderKey {
        src: 0,
        col: "id".into(),
        collate: true,
        desc: false,
        nulls: None,
    }
}
