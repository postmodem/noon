//! Shared `.12pm` → ESM JavaScript emitter for expressions, statements, policies,
//! mutations, server queries, and incremental client derives.

use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet};

use crate::ast::{
    self, AssignOp, AssignTarget, BinaryOp, CallArg, ColumnModifier, Expr, ExprKind, NullsOrder,
    Pattern, PatternBinding, PatternKind, PolicyAction, PolicyAudience, PolicyDecl, PolicyEffect,
    Stmt, StmtKind, StorageTier, StyleEntry, TagTier, UnaryOp,
};
use crate::rir::{RirProgram, RouteSliceKind, SliceScopeBinding, find_derive_rq, sql_table_name};
use crate::sql_pred::{
    SqlPred, SqlVal, SubstEnv, SubstVal, collect_pred_joins, extract_sql_pred, render_sql_pred,
    simplify_pred,
};
use crate::tir::{
    CheckedStyle, ColumnInfo, DeriveKind, EnsureLookup, EntityOp, MapMutOp, PolicyTarget,
    RelOrderKey, RelSourceKind, RelStage, RelationalQuery, TableRef, TirProgram, Ty,
};
use crate::vir::{CssLayer, VirProgram, class_for, prop_to_css_decls, style_state_layer_pseudo};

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
    case "string": case "id": case "table": return typeof v === "string" && v.isWellFormed() ? v : __BAD;
    case "order_key": return typeof v === "string" && __ORDER_KEY_RE.test(v) ? v : __BAD;
    case "unit": return v === null ? null : __BAD;
    case "option": return v === null ? null : __checkVal(v, spec.inner);
    case "result": {
      if (!__exactKeys(v, 2) || (v.__tag !== "Ok" && v.__tag !== "Err")) return __BAD;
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
const __PATH_FORBIDDEN_RE = /[?#\u0000-\u001f\u007f-\u009f]/;
function __checkPath(p) {
  return p === null || (typeof p === "string" && p.startsWith("/") && p.isWellFormed() && !__PATH_FORBIDDEN_RE.test(p) && Buffer.byteLength(p, "utf8") <= 2048);
}
function __checkEnvelope(p, keys) {
  if (p === null || typeof p !== "object" || Array.isArray(p)) return false;
  let n = 0;
  for (const k of Object.keys(p)) {
    if (k === "path") {
      if (!__checkPath(p.path)) return false;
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
    pub vir: &'a VirProgram,
    pub side: EmitSide,
    pub in_mutation: bool,
    pub in_server_action: bool,
    pub in_view_or_compute: bool,
    /// Names of unit enums (represented at runtime and in SQLite as variant-name strings).
    pub unit_enums: HashSet<String>,
    /// Tracks local variable types in current scope for exact operator/method lowering.
    pub var_types: Vec<HashMap<String, Ty>>,
    /// Set once emitted code calls `.to_lower` or `.to_upper` (reads `__NOON_CASE`).
    pub uses_case_table: bool,
}

/// The `__NOON_CASE` table declaration embedded in modules that call `.to_lower` or `.to_upper`.
pub const CASE_TABLE_JS: &str = include_str!("case_table.js");

impl<'a> JsEmitter<'a> {
    pub fn new(
        tir: &'a TirProgram,
        rir: &'a RirProgram,
        vir: &'a VirProgram,
        side: EmitSide,
    ) -> JsEmitter<'a> {
        let mut unit_enums = HashSet::new();
        for e in &tir.enums {
            if e.is_unit {
                unit_enums.insert(e.name.clone());
            }
        }
        JsEmitter {
            tir,
            rir,
            vir,
            side,
            in_mutation: false,
            in_server_action: false,
            in_view_or_compute: false,
            unit_enums,
            var_types: vec![HashMap::new()],
            uses_case_table: false,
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

    fn lookup_var_ty(&self, name: &str) -> Option<&Ty> {
        for scope in self.var_types.iter().rev() {
            if let Some(t) = scope.get(name) {
                return Some(t);
            }
        }
        None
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
        let mut out = String::new();
        let mut const_decls: HashMap<&str, &ast::ConstDecl> = HashMap::new();
        for item in &self.tir.ast.items {
            if let ast::ItemKind::Const(c) = &item.kind {
                const_decls.entry(c.name.name.as_str()).or_insert(c);
            }
        }
        let order = self.tir.const_order.clone();
        for idx in order {
            let name = self.tir.consts[idx].name.as_str();
            if let Some(c) = const_decls.get(name) {
                let val = self.emit_expr(&c.value);
                out.push_str(&format!("export const {} = {val};\n", c.name.name));
            }
        }
        if !out.is_empty() {
            out.push('\n');
        }
        out
    }

    pub fn emit_shared_header(&mut self) -> String {
        let mut out = String::new();

        // Pure `def` functions, sorted canonically by name. `fn_<name>` reads hydrated
        // rows and is byte-identical on server (SSR, compute derives) and client; the
        // server also gets `srvfn_<name>(__host, ...)`, which reads through the host for
        // actions, mutations, policies, queries, and seeds.
        let mut shared_defs: Vec<&ast::DefDecl> = self
            .tir
            .ast
            .items
            .iter()
            .filter_map(|item| match &item.kind {
                ast::ItemKind::Def(d) if !d.client => Some(d),
                _ => None,
            })
            .collect();
        shared_defs.sort_by(|a, b| a.name.name.cmp(&b.name.name));
        for d in shared_defs {
            let prev_side = self.side;
            let prev_vc = self.in_view_or_compute;
            self.side = EmitSide::Client;
            self.in_view_or_compute = false;
            out.push_str(&self.emit_def(d, false));
            self.side = prev_side;
            out.push('\n');
            if self.side == EmitSide::Server {
                out.push_str(&self.emit_def(d, true));
                out.push('\n');
            }
            self.in_view_or_compute = prev_vc;
        }

        // Route URL builders (`Routes.<ViewName>(args)`), sorted canonically by view name.
        out.push_str("export const Routes = {\n");
        let mut route_idxs: Vec<usize> = (0..self.tir.routes.len()).collect();
        route_idxs.sort_by(|a, b| {
            let va = &self.tir.views[self.tir.routes[*a].view_idx].name;
            let vb = &self.tir.views[self.tir.routes[*b].view_idx].name;
            va.cmp(vb)
        });
        for r_idx in route_idxs {
            let route = &self.tir.routes[r_idx];
            let vname = &self.tir.views[route.view_idx].name;
            let pnames: Vec<String> = route.params.iter().map(|(n, _)| n.clone()).collect();
            let mut expr = format!("{:?}", route.path);
            for pp in &route.path_params {
                expr = format!("{expr}.replace(\":{pp}\", encodeURIComponent(idOf({pp})))");
            }
            out.push_str(&format!(
                "  {vname}({}) {{ return {expr}; }},\n",
                pnames.join(", ")
            ));
        }
        out.push_str("};\n\n");

        // Style class resolvers (shared between SSR and client DOM), sorted canonically by name.
        let mut styles = self.tir.styles.styles.clone();
        styles.sort_by(|a, b| a.name.cmp(&b.name));
        for st in &styles {
            out.push_str(&self.emit_style_fn(st));
            out.push('\n');
        }

        // Incremental client derives (used by both SSR store and client store).
        out.push_str(&self.emit_client_derives());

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
                ast::ItemKind::Def(d) if d.client => Some(d),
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

    fn emit_def(&mut self, d: &ast::DefDecl, host: bool) -> String {
        let idx = self.tir.def_by_name[&d.name.name];
        let info = self.tir.defs[idx].clone();
        self.push_vars();
        let mut params = Vec::new();
        if d.client {
            params.push("__ctx".to_string());
        }
        if host {
            params.push("__host".to_string());
        }
        for (pname, pty) in &info.params {
            self.bind_var(pname, pty.clone());
            params.push(pname.clone());
        }
        let body = self.emit_block_returning(&d.body, info.ret != Ty::Unit);
        self.pop_vars();
        let async_kw = if d.client { "async " } else { "" };
        let store_bind = if d.client {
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
        self.push_vars();
        let mut params = Vec::new();
        for (n, ty) in &st.params {
            self.bind_var(n, ty.clone());
            params.push(n.clone());
        }
        let mut out = format!(
            "function style_{}({}) {{\n  const __cls = [];\n",
            st.name,
            params.join(", ")
        );
        self.emit_style_entries_js(&st.base_entries, CssLayer::Base, "", &mut out, 2);
        for overlay in &st.overlays {
            let (layer, pseudo) = style_state_layer_pseudo(overlay.cond);
            self.emit_style_entries_js(&overlay.entries, layer, pseudo, &mut out, 2);
        }
        out.push_str("  return __cls.join(\" \");\n}\n");
        self.pop_vars();
        out
    }

    fn emit_style_entries_js(
        &mut self,
        entries: &[StyleEntry],
        layer: CssLayer,
        pseudo: &str,
        out: &mut String,
        indent: usize,
    ) {
        let pad = " ".repeat(indent);
        for entry in entries {
            match entry {
                StyleEntry::Prop(p) => {
                    self.emit_style_prop_js(&p.name.name, &p.value, layer, pseudo, out, indent);
                }
                StyleEntry::State { kind, props, .. } => {
                    let (sl, sp) = style_state_layer_pseudo(*kind);
                    for p in props {
                        self.emit_style_prop_js(&p.name.name, &p.value, sl, sp, out, indent);
                    }
                }
                StyleEntry::Case {
                    subject,
                    arms,
                    else_entries,
                    ..
                } => {
                    let subj = self.emit_expr(subject);
                    for (i, arm) in arms.iter().enumerate() {
                        let kw = if i == 0 { "if" } else { "else if" };
                        let conds: Vec<String> = arm
                            .patterns
                            .iter()
                            .map(|pat| self.emit_pattern_cond(&subj, pat))
                            .collect();
                        out.push_str(&format!("{pad}{kw} ({}) {{\n", conds.join(" || ")));
                        self.emit_style_entries_js(&arm.entries, layer, pseudo, out, indent + 2);
                        out.push_str(&format!("{pad}}}\n"));
                    }
                    if let Some(ee) = else_entries {
                        out.push_str(&format!("{pad}else {{\n"));
                        self.emit_style_entries_js(ee, layer, pseudo, out, indent + 2);
                        out.push_str(&format!("{pad}}}\n"));
                    }
                }
            }
        }
    }

    fn emit_style_prop_js(
        &mut self,
        prop_name: &str,
        value: &Expr,
        layer: CssLayer,
        pseudo: &str,
        out: &mut String,
        indent: usize,
    ) {
        let pad = " ".repeat(indent);
        match &value.kind {
            ExprKind::If {
                cond,
                negate,
                then_block,
                else_block,
            } => {
                let c = self.emit_expr(cond);
                let test = if *negate { format!("!({c})") } else { c };
                out.push_str(&format!("{pad}if ({test}) {{\n"));
                if let Some(Stmt {
                    kind: StmtKind::Expr(e),
                    ..
                }) = then_block.stmts.first()
                {
                    self.emit_style_prop_js(prop_name, e, layer, pseudo, out, indent + 2);
                }
                out.push_str(&format!("{pad}}} else {{\n"));
                if let Some(eb) = else_block
                    && let Some(Stmt {
                        kind: StmtKind::Expr(e),
                        ..
                    }) = eb.stmts.first()
                {
                    self.emit_style_prop_js(prop_name, e, layer, pseudo, out, indent + 2);
                }
                out.push_str(&format!("{pad}}}\n"));
            }
            ExprKind::Ternary {
                cond,
                then_expr,
                else_expr,
            } => {
                let c = self.emit_expr(cond);
                out.push_str(&format!("{pad}if ({c}) {{\n"));
                self.emit_style_prop_js(prop_name, then_expr, layer, pseudo, out, indent + 2);
                out.push_str(&format!("{pad}}} else {{\n"));
                self.emit_style_prop_js(prop_name, else_expr, layer, pseudo, out, indent + 2);
                out.push_str(&format!("{pad}}}\n"));
            }
            _ => {
                for decl in prop_to_css_decls(prop_name, value) {
                    if let Some(cls) = class_for(self.vir, layer, pseudo, &decl) {
                        out.push_str(&format!("{pad}__cls.push({cls:?});\n"));
                    }
                }
            }
        }
    }

    fn emit_client_derives(&mut self) -> String {
        let mut out = String::new();
        let prev_vc = self.in_view_or_compute;
        self.in_view_or_compute = true;

        for &d_idx in &self.tir.derive_order {
            let info = self.tir.derives[d_idx].clone();
            let decl = self
                .tir
                .ast
                .items
                .iter()
                .find_map(|item| match &item.kind {
                    ast::ItemKind::Derive(d) if d.name.name == info.name => Some(d.clone()),
                    _ => None,
                })
                .unwrap();

            self.push_vars();
            let mut param_names = vec!["__store".to_string()];
            let mut key_parts = vec![format!("{:?}", info.name)];
            for (pname, pty) in &info.params {
                self.bind_var(pname, pty.clone());
                param_names.push(pname.clone());
                key_parts.push(format!("idOf({pname})"));
            }

            let key_expr = format!("[{}].join(\":\")", key_parts.join(", "));
            if info.kind == DeriveKind::Relational {
                if let Some(Stmt {
                    kind: StmtKind::Expr(expr),
                    ..
                }) = decl.body.stmts.first()
                    && let Some(rq) = self.tir.relational_queries.get(&expr.span).cloned()
                {
                    let can_incremental_count = rq.is_count
                        && !rq.stages.iter().any(|s| matches!(s, RelStage::Join { .. }))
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
                        dep_keys.push(format!("[{dep_name:?}].join(\":\")"));
                    } else if dep_params.len() == info.params.len() {
                        let mut dk = vec![format!("{dep_name:?}")];
                        for (pn, _) in &info.params {
                            dk.push(format!("idOf({pn})"));
                        }
                        dep_keys.push(format!("[{}].join(\":\")", dk.join(", ")));
                    }
                }
                let body = self.emit_block_returning(&decl.body, true);
                let uses_viewer = info.uses_viewer;
                out.push_str(&format!(
                    "function derive_{}({}) {{\n  const __key = {key_expr};\n  return __store.evalComputeDerive({:?}, __key, {{\n    usesLocal: true,\n    usesViewer: {uses_viewer},\n    depKeys: [{}],\n    compute(__store) {{\n{body}\n    }},\n  }});\n}}\n\n",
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
            if let ast::ItemKind::Query(q) = &item.kind {
                let q_idx = self.tir.query_by_name[&q.name.name];
                let info = self.tir.queries[q_idx].clone();
                self.push_vars();
                let mut param_names = vec!["__store".to_string()];
                for (pname, pty) in &info.params {
                    self.bind_var(pname, pty.clone());
                    param_names.push(pname.clone());
                }
                let body = self.emit_block_returning(&q.body, true);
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
                    format!("[{}].join(\":\")", key_parts.join(", ")),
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

        let needs_full = matches!(inherited_compare, Some(None))
            || !self.upstream_emits_row_deltas(&rq.source.kind)
            || rq.stages.iter().any(|s| {
                matches!(
                    s,
                    RelStage::Join { .. }
                        | RelStage::Offset { .. }
                        | RelStage::Limit { .. }
                        | RelStage::Select { .. }
                        | RelStage::First { .. }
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
                        self.push_vars();
                        self.bind_var(p, row_ty.clone());
                        let c_js = self.emit_expr(cond);
                        self.pop_vars();
                        filter_conds.push(format!("(({p}) => ({c_js}))(__row)"));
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
        let compute_body =
            self.emit_relational_pipeline_body(rq, &fetch_rows_js, &source_filters, &row_ty, false);

        format!(
            "{{\n    sourceTable: {source_table_js},\n    sourceDeriveKey: {source_derive_key_js},\n    extraTables: [{}],\n    usesLocal: {uses_local},\n    usesViewer: {uses_viewer},\n    fullRecompute: true,\n    noIdRows: {no_id_rows},\n    matches() {{ return true; }},\n    compare: null,\n    computeFull(__store) {{\n{compute_body}\n    }},\n  }}",
            extra_tables.join(", ")
        )
    }

    fn upstream_emits_row_deltas(&self, kind: &RelSourceKind) -> bool {
        match kind {
            RelSourceKind::Entity(_) | RelSourceKind::Scope(_) => true,
            RelSourceKind::Derive { idx, .. } => {
                let Some(up_rq) = find_derive_rq(self.tir, *idx) else {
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
        let rq = find_derive_rq(self.tir, d_idx)?.clone();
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
        let names: Vec<&str> = params.iter().map(|(n, _)| n.as_str()).collect();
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
                    format!("[{}].join(\":\")", key_parts.join(", ")),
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
                self.push_vars();
                self.bind_var(p, row_ty.clone());
                let c_js = self.emit_expr(cond);
                self.pop_vars();
                filter_conds.push(format!("(({p}) => ({c_js}))(__row)"));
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
                "    {{ const __kf = ({p}) => ({key_js}); const __va = __kf(__a), __vb = __kf(__b); if (__va !== __vb) {{ if (__va == null && __vb == null) {{}} else if (__va == null) return {null_a}; else if (__vb == null) return {null_b}; else {{ const __c = typeof __va === \"string\" ? strCmp(__va, __vb) : (__va < __vb ? -1 : 1); if (__c !== 0) return __c * {dir}; }} }} }}"
            ));
        }
        cmp_lines.push(
            "    { const __c = strCmp(__a.id, __b.id); if (__c !== 0) return __c; }".to_string(),
        );
        cmp_lines
    }

    fn emit_tuple_order_lines(&mut self, keys: &[RelOrderKey], active_tys: &[Ty]) -> Vec<String> {
        let mut cmp_lines = Vec::new();
        for k in keys {
            self.push_vars();
            let mut pnames = Vec::new();
            for (i, p) in k.params.iter().enumerate() {
                if let Some(ty) = active_tys.get(i) {
                    self.bind_var(p, ty.clone());
                }
                pnames.push(p.clone());
            }
            let key_js = self.emit_expr(&k.expr);
            self.pop_vars();
            let dir = if k.desc { -1 } else { 1 };
            let (null_a, null_b) = match k.nulls {
                Some(NullsOrder::First) => (-1, 1),
                None | Some(NullsOrder::Last) => (1, -1),
            };
            let plist = pnames.join(", ");
            cmp_lines.push(format!(
                "        {{ const __kf = ({plist}) => ({key_js}); const __va = __kf(...__ta), __vb = __kf(...__tb); if (__va !== __vb) {{ if (__va == null && __vb == null) {{}} else if (__va == null) return {null_a}; else if (__vb == null) return {null_b}; else {{ const __c = typeof __va === \"string\" ? strCmp(__va, __vb) : (__va < __vb ? -1 : 1); if (__c !== 0) return __c * {dir}; }} }} }}"
            ));
        }
        cmp_lines.push(
            "        for (let __i = 0; __i < __ta.length; __i++) { const __c = strCmp(__ta[__i].id, __tb[__i].id); if (__c !== 0) return __c; }".to_string(),
        );
        cmp_lines
    }

    fn emit_relational_pipeline_body(
        &mut self,
        rq: &RelationalQuery,
        fetch_rows_js: &str,
        source_filters: &[String],
        row_ty: &Ty,
        is_server: bool,
    ) -> String {
        let mut out = String::new();
        let src_cond = if source_filters.is_empty() {
            "true".to_string()
        } else {
            source_filters.join(" && ")
        };
        out.push_str(&format!(
            "      let __rows = ({fetch_rows_js}).filter((__row) => {src_cond}).map((__row) => [__row]);\n"
        ));

        let mut active_tys = vec![row_ty.clone()];
        // Rows of an upstream relational derive arrive in that derive's total order.
        let mut sorted = matches!(rq.source.kind, RelSourceKind::Derive { .. });
        let mut projected = false;

        let tie_break_sort = "      __rows.sort((__ta, __tb) => { for (let __i = 0; __i < __ta.length; __i++) { const __c = strCmp(__ta[__i].id, __tb[__i].id); if (__c !== 0) return __c; } return 0; });\n";

        for st in &rq.stages {
            match st {
                RelStage::Where { params, cond, .. } => {
                    self.push_vars();
                    let mut pnames = Vec::new();
                    for (i, p) in params.iter().enumerate() {
                        if let Some(ty) = active_tys.get(i) {
                            self.bind_var(p, ty.clone());
                        }
                        pnames.push(p.clone());
                    }
                    let c_js = self.emit_expr(cond);
                    self.pop_vars();
                    out.push_str(&format!(
                        "      __rows = __rows.filter(([{}]) => ({c_js}));\n",
                        pnames.join(", ")
                    ));
                }
                RelStage::Join {
                    target, params, on, ..
                } => {
                    let target_name = self.tir.table_name(*target).to_string();
                    let target_ty = self.tir.table_ty(*target);
                    active_tys.push(target_ty);
                    self.push_vars();
                    let mut pnames = Vec::new();
                    for (i, p) in params.iter().enumerate() {
                        if let Some(ty) = active_tys.get(i) {
                            self.bind_var(p, ty.clone());
                        }
                        pnames.push(p.clone());
                    }
                    let on_js = self.emit_expr(on);
                    self.pop_vars();
                    let fetch_right = if is_server {
                        let rsql = sql_table_name(&target_name);
                        format!("__srvAllRows(__host, {rsql:?}, {target_name:?})")
                    } else {
                        format!("__store.getRows({target_name:?})")
                    };
                    // An ordered left input stays ordered when each left tuple meets the right
                    // rows in `id` order; an unordered one is sorted by tuple ids afterwards.
                    let right_sort = if sorted {
                        "\n        __right.sort((__a, __b) => strCmp(__a.id, __b.id));"
                    } else {
                        ""
                    };
                    out.push_str(&format!(
                        "      {{\n        const __right = {fetch_right};{right_sort}\n        const __next = [];\n        for (const __t of __rows) {{\n          for (const __r of __right) {{\n            const __cand = [...__t, __r];\n            const [{}] = __cand;\n            if ({on_js}) __next.push(__cand);\n          }}\n        }}\n        __rows = __next;\n      }}\n",
                        pnames.join(", ")
                    ));
                }
                RelStage::Order { keys, .. } => {
                    let cmp_lines = self.emit_tuple_order_lines(keys, &active_tys);
                    out.push_str(&format!(
                        "      __rows.sort((__ta, __tb) => {{\n{}\n        return 0;\n      }});\n",
                        cmp_lines.join("\n")
                    ));
                    sorted = true;
                }
                RelStage::Offset { count, .. } => {
                    if !sorted && !projected {
                        out.push_str(tie_break_sort);
                        sorted = true;
                    }
                    let n_js = self.emit_expr(count);
                    out.push_str(&format!(
                        "      __rows = __rows.slice(checkOffset({n_js}));\n"
                    ));
                }
                RelStage::Limit { count, .. } => {
                    if !sorted && !projected {
                        out.push_str(tie_break_sort);
                        sorted = true;
                    }
                    let n_js = self.emit_expr(count);
                    out.push_str(&format!(
                        "      __rows = __rows.slice(0, checkLimit({n_js}));\n"
                    ));
                }
                RelStage::Select { params, fields, .. } => {
                    if !sorted && !projected {
                        out.push_str(tie_break_sort);
                        sorted = true;
                    }
                    self.push_vars();
                    let mut pnames = Vec::new();
                    for (i, p) in params.iter().enumerate() {
                        if let Some(ty) = active_tys.get(i) {
                            self.bind_var(p, ty.clone());
                        }
                        pnames.push(p.clone());
                    }
                    let fs: Vec<String> = fields
                        .iter()
                        .map(|(k, e)| format!("{k}: {}", self.emit_expr(e)))
                        .collect();
                    self.pop_vars();
                    out.push_str(&format!(
                        "      __rows = __rows.map(([{}]) => ({{ {} }}));\n",
                        pnames.join(", "),
                        fs.join(", ")
                    ));
                    projected = true;
                }
                RelStage::First { .. } => {
                    if !sorted && !projected {
                        out.push_str(tie_break_sort);
                    }
                    if projected {
                        out.push_str("      return __rows.length > 0 ? __rows[0] : null;\n");
                    } else {
                        out.push_str("      return __rows.length > 0 ? __rows[0][0] : null;\n");
                    }
                    return out;
                }
                RelStage::Any { params, cond, .. } => {
                    if let Some(c) = cond {
                        self.push_vars();
                        let mut pnames = Vec::new();
                        for (i, p) in params.iter().enumerate() {
                            if let Some(ty) = active_tys.get(i) {
                                self.bind_var(p, ty.clone());
                            }
                            pnames.push(p.clone());
                        }
                        let c_js = self.emit_expr(c);
                        self.pop_vars();
                        out.push_str(&format!(
                            "      return __rows.some(([{}]) => ({c_js}));\n",
                            pnames.join(", ")
                        ));
                    } else {
                        out.push_str("      return __rows.length > 0;\n");
                    }
                    return out;
                }
                RelStage::Count { .. } => {
                    out.push_str("      return __rows.length;\n");
                    return out;
                }
            }
        }

        if !sorted && !projected {
            out.push_str(tie_break_sort);
        }
        if projected {
            out.push_str("      return __rows;");
        } else {
            out.push_str("      return __rows.map((__t) => __t[0]);");
        }
        out
    }

    fn emit_sql_val_raw_js(&self, sv: &SqlVal) -> String {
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
            SqlVal::QueryParam { name, col, .. } => match col {
                None => name.clone(),
                Some(c) => format!("{name}.{c}"),
            },
            SqlVal::Const { const_idx, .. } => self.tir.consts[*const_idx].name.clone(),
        }
    }

    fn emit_sql_val_bind_js(&self, sv: &SqlVal) -> String {
        let raw = self.emit_sql_val_raw_js(sv);
        let ty = match sv {
            SqlVal::Int(_) => return raw,
            SqlVal::Float(_) => return raw,
            SqlVal::Bool(b) => return if *b { "1".to_string() } else { "0".to_string() },
            SqlVal::Str(_) => return raw,
            SqlVal::RouteParam { ty, .. }
            | SqlVal::QueryParam { ty, .. }
            | SqlVal::Const { ty, .. } => ty,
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

    fn emit_server_relational_query(&mut self, rq: &RelationalQuery) -> String {
        let is_server = self.side == EmitSide::Server && !self.in_view_or_compute;

        // Server-side SQL pushdown for direct Scope/Entity relational queries.
        if is_server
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
                let esql = sql_table_name(&ename);
                if is_server {
                    (
                        format!("__srvAllRows(__host, {esql:?}, {ename:?})"),
                        Ty::Entity(*e_idx),
                    )
                } else {
                    (format!("__store.getRows({ename:?})"), Ty::Entity(*e_idx))
                }
            }
            RelSourceKind::Scope(s_idx) => {
                let sname = self.tir.scopes[*s_idx].name.clone();
                let ssql = sql_table_name(&sname);
                if is_server {
                    (
                        format!("__srvAllRows(__host, {ssql:?}, {sname:?})"),
                        Ty::Scope(*s_idx),
                    )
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
                    (
                        format!("derive_{dname}({})", call_args.join(", ")),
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
                        let tsql = sql_table_name(tname);
                        source_filters.push(format!("__srvHasTag(__host, {tsql:?}, __row.id)"));
                    } else {
                        source_filters.push(format!("Boolean(__row.has_{tname})"));
                    }
                }
                TableRef::Component(c_idx) => {
                    let cname = &self.tir.components[c_idx].name;
                    if is_server {
                        let csql = sql_table_name(cname);
                        source_filters.push(format!(
                            "(__srvGetComp(__host, {csql:?}, {cname:?}, __row.id) !== null)"
                        ));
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
                        let tsql = sql_table_name(tname);
                        source_filters.push(format!("!__srvHasTag(__host, {tsql:?}, __row.id)"));
                    } else {
                        source_filters.push(format!("!__row.has_{tname}"));
                    }
                }
                TableRef::Component(c_idx) => {
                    let cname = &self.tir.components[c_idx].name;
                    if is_server {
                        let csql = sql_table_name(cname);
                        source_filters.push(format!(
                            "(__srvGetComp(__host, {csql:?}, {cname:?}, __row.id) === null)"
                        ));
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
        );
        format!("(() => {{\n{body}\n    }})()")
    }

    fn emit_server_sql_lowered_query(&mut self, rq: &RelationalQuery) -> String {
        let (tref, table_name, sql_tbl, row_ty) = match rq.source.kind {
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

        let mut preds = Vec::new();
        let mut exact_all_filters = true;
        for &wf in &rq.source.with_filters {
            match wf {
                TableRef::Tag(t_idx) if self.tir.tags[t_idx].tier == TagTier::Synced => {
                    preds.push(SqlPred::HasTag(t_idx));
                }
                TableRef::Component(c_idx)
                    if self.tir.components[c_idx].tier == StorageTier::Synced =>
                {
                    preds.push(SqlPred::HasComp(c_idx));
                }
                _ => {
                    exact_all_filters = false;
                }
            }
        }
        for &wof in &rq.source.without_filters {
            match wof {
                TableRef::Tag(t_idx) if self.tir.tags[t_idx].tier == TagTier::Synced => {
                    preds.push(SqlPred::WithoutTag(t_idx));
                }
                TableRef::Component(c_idx)
                    if self.tir.components[c_idx].tier == StorageTier::Synced =>
                {
                    preds.push(SqlPred::WithoutComp(c_idx));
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
                    let (p, ex) = extract_sql_pred(self.tir, row_param, tref, &env, cond);
                    preds.push(p);
                    if !ex {
                        exact_all_filters = false;
                    }
                }
                _ => {}
            }
        }
        let pushed_pred = simplify_pred(SqlPred::And(preds));

        let mut pred_tags = BTreeSet::new();
        let mut pred_comps = BTreeSet::new();
        collect_pred_joins(&pushed_pred, &mut pred_tags, &mut pred_comps);

        let mut joins_sql = String::new();
        for t_idx in pred_tags {
            let t_sql = sql_table_name(&self.tir.tags[t_idx].name);
            joins_sql.push_str(&format!(
                " LEFT JOIN {t_sql} AS tag_{t_sql} ON tag_{t_sql}.entity_id = t.id"
            ));
        }
        for c_idx in pred_comps {
            let c_sql = sql_table_name(&self.tir.components[c_idx].name);
            joins_sql.push_str(&format!(
                " LEFT JOIN {c_sql} AS comp_{c_sql} ON comp_{c_sql}.entity_id = t.id"
            ));
        }

        let mut where_parts = Vec::new();
        let mut bind_exprs = Vec::new();
        if let Some(sc_expr) = &rq.source.scope {
            let sc_js = self.emit_expr(sc_expr);
            where_parts.push("t._scope = ?".to_string());
            bind_exprs.push(format!("idOf({sc_js})"));
        }
        if !pushed_pred.is_true() {
            let (pred_sql, pred_binds) = render_sql_pred(self.tir, &pushed_pred, "t");
            where_parts.push(pred_sql);
            for b in pred_binds {
                bind_exprs.push(self.emit_sql_val_bind_js(&b));
            }
        }
        let where_clause = if where_parts.is_empty() {
            String::new()
        } else {
            format!(" WHERE {}", where_parts.join(" AND "))
        };

        // Case 1: Pure SQL `SELECT COUNT(*)` when 100% of filters lowered and no `.join`.
        if rq.is_count && exact_all_filters && !has_join {
            let sql =
                format!("SELECT COUNT(*) AS count FROM {sql_tbl} AS t{joins_sql}{where_clause}");
            return format!(
                "(() => {{ const __c = __host.sql.get({sql:?}, [{}]); return __c ? Number(__c.count) : 0; }})()",
                bind_exprs.join(", ")
            );
        }

        // Check if all `.order` keys (if any) lower cleanly to SQL columns.
        let cols = self.tir.table_columns(tref);
        let mut all_order_sql = true;
        let mut sql_order_parts: Vec<String> = Vec::new();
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
                            let d = if k.desc { "DESC" } else { "ASC" };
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
                            let collate = if is_str { " COLLATE BINARY" } else { "" };
                            let nulls_sql = match k.nulls.or(if nullable {
                                Some(NullsOrder::Last)
                            } else {
                                None
                            }) {
                                Some(NullsOrder::First) => " NULLS FIRST",
                                Some(NullsOrder::Last) => " NULLS LAST",
                                None => "",
                            };
                            sql_order_parts
                                .push(format!("t.{}{collate} {d}{nulls_sql}", field.name));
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
                let mut extra_sql = String::new();
                let mut extra_binds = Vec::new();
                if let Some(ac) = any_cond {
                    let row_param = any_params.first().map(String::as_str).unwrap_or("__r");
                    let (ap, ex) = extract_sql_pred(self.tir, row_param, tref, &env, ac);
                    if ex && !ap.is_true() {
                        let mut a_tags = BTreeSet::new();
                        let mut a_comps = BTreeSet::new();
                        collect_pred_joins(&ap, &mut a_tags, &mut a_comps);
                        if a_tags.is_empty() && a_comps.is_empty() {
                            let (asql, abinds) = render_sql_pred(self.tir, &ap, "t");
                            extra_sql = asql;
                            for b in abinds {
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
                    let mut all_where = where_parts.clone();
                    if !extra_sql.is_empty() {
                        all_where.push(extra_sql);
                    }
                    let mut all_binds = bind_exprs.clone();
                    all_binds.extend(extra_binds);
                    let w = if all_where.is_empty() {
                        String::new()
                    } else {
                        format!(" WHERE {}", all_where.join(" AND "))
                    };
                    let sql = format!("SELECT 1 AS ok FROM {sql_tbl} AS t{joins_sql}{w} LIMIT 1");
                    return format!(
                        "(__host.sql.get({sql:?}, [{}]) !== null)",
                        all_binds.join(", ")
                    );
                }
            }

            // Build `ORDER BY ... , t.id COLLATE BINARY ASC`
            let mut order_parts = sql_order_parts;
            if !order_parts.last().is_some_and(|s| s.starts_with("t.id ")) {
                order_parts.push("t.id COLLATE BINARY ASC".to_string());
            }
            let order_clause = format!(" ORDER BY {}", order_parts.join(", "));

            // Build `LIMIT` / `OFFSET` clauses (always validating via `checkOffset`/`checkLimit`!).
            let mut limit_clause = String::new();
            let mut slice_binds = Vec::new();
            match (limit_expr, offset_expr) {
                (Some(lim), Some(off)) => {
                    let off_js = self.emit_expr(off);
                    let lim_js = self.emit_expr(lim);
                    limit_clause.push_str(" LIMIT ? OFFSET ?");
                    slice_binds.push(format!("checkLimit({lim_js})"));
                    slice_binds.push(format!("checkOffset({off_js})"));
                }
                (Some(lim), None) => {
                    let lim_js = self.emit_expr(lim);
                    limit_clause.push_str(" LIMIT ?");
                    slice_binds.push(format!("checkLimit({lim_js})"));
                }
                (None, Some(off)) => {
                    let off_js = self.emit_expr(off);
                    limit_clause.push_str(" LIMIT -1 OFFSET ?");
                    slice_binds.push(format!("checkOffset({off_js})"));
                }
                (None, None) => {
                    if rq.is_first {
                        limit_clause.push_str(" LIMIT 1");
                    }
                }
            }

            let mut all_binds = bind_exprs;
            all_binds.extend(slice_binds);
            let sql = format!(
                "SELECT t.* FROM {sql_tbl} AS t{joins_sql}{where_clause}{order_clause}{limit_clause}"
            );
            let query_call = format!(
                "__srvQueryRows(__host, {sql:?}, [{}], {table_name:?})",
                all_binds.join(", ")
            );

            if let Some((params, fields)) = select_stage {
                let p = params.first().map(String::as_str).unwrap_or("__r");
                self.push_vars();
                self.bind_var(p, row_ty);
                let fs: Vec<String> = fields
                    .iter()
                    .map(|(k, e)| format!("{k}: {}", self.emit_expr(e)))
                    .collect();
                self.pop_vars();
                let mapped = format!("({query_call}).map(({p}) => ({{ {} }}))", fs.join(", "));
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
                self.push_vars();
                self.bind_var(p, row_ty);
                let c_js = self.emit_expr(ac);
                self.pop_vars();
                return format!("({query_call}).some(({p}) => ({c_js}))");
            }
            return query_call;
        }

        // Case 3: Residual JS filter, non-SQL sort key, or `.join` remains.
        // Push only the sound `WHERE` prefix into SQLite and execute residual stages in JS.
        let fetch_sql = format!("SELECT t.* FROM {sql_tbl} AS t{joins_sql}{where_clause}");
        let fetch_rows_js = format!(
            "__srvQueryRows(__host, {fetch_sql:?}, [{}], {table_name:?})",
            bind_exprs.join(", ")
        );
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
        let body =
            self.emit_relational_pipeline_body(rq, &fetch_rows_js, &source_filters, &row_ty, true);
        format!("(() => {{\n{body}\n    }})()")
    }

    /// Emits server-side predicates, policies, route snapshot loaders, and mutations.
    pub fn emit_server_logic(&mut self) -> String {
        let mut out = String::new();

        // 0. Bool column metadata so SQLite 0/1 columns become JS booleans on server reads.
        out.push_str("const __BOOL_COLS = {\n");
        let mut bool_entries: Vec<(u8, String, Vec<String>)> = Vec::new();
        for sc in &self.tir.scopes {
            let bcols = bool_col_names(&sc.columns);
            if !bcols.is_empty() {
                bool_entries.push((0, sc.name.clone(), bcols));
            }
        }
        for ent in &self.tir.entities {
            let bcols = bool_col_names(&ent.columns);
            if !bcols.is_empty() {
                bool_entries.push((1, ent.name.clone(), bcols));
            }
        }
        for comp in &self.tir.components {
            let bcols = bool_col_names(&comp.columns);
            if !bcols.is_empty() {
                bool_entries.push((2, comp.name.clone(), bcols));
            }
        }
        bool_entries.sort_by(|a, b| (a.0, &a.1).cmp(&(b.0, &b.1)));
        for (_, name, bcols) in bool_entries {
            out.push_str(&format!("  {name}: [{}],\n", bcols.join(", ")));
        }
        out.push_str("};\n");
        out.push_str("function __normBools(tableName, row) {\n");
        out.push_str("  if (!row) return null;\n");
        out.push_str("  const cols = __BOOL_COLS[tableName];\n");
        out.push_str("  if (cols) { for (const c of cols) { if (row[c] !== null && row[c] !== undefined) row[c] = Boolean(row[c]); } }\n");
        out.push_str("  return row;\n");
        out.push_str("}\n\n");

        // 1. Predicates (sorted canonically by name)
        let mut preds: Vec<&ast::PredicateDecl> = self
            .tir
            .ast
            .items
            .iter()
            .filter_map(|item| match &item.kind {
                ast::ItemKind::Predicate(p) => Some(p),
                _ => None,
            })
            .collect();
        preds.sort_by(|a, b| a.name.name.cmp(&b.name.name));
        for p in preds {
            let idx = self.tir.predicate_by_name[&p.name.name];
            let params = self.tir.predicates[idx].params.clone();
            self.push_vars();
            let mut pnames = vec!["__host".to_string()];
            for (pn, pt) in &params {
                self.bind_var(pn, pt.clone());
                pnames.push(pn.clone());
            }
            let body = self.emit_block_returning(&p.body, true);
            self.pop_vars();
            out.push_str(&format!(
                "function pred_{}({}) {{\n{body}\n}}\n\n",
                js_ident(&p.name.name),
                pnames.join(", ")
            ));
        }

        // 2. Server-side tag, component & row lookup helpers
        out.push_str("function __srvHasTag(__host, tagTable, entityId) {\n");
        out.push_str("  return __host.sql.get(`SELECT 1 AS ok FROM ${tagTable} WHERE entity_id = ?`, [idOf(entityId)]) !== null;\n");
        out.push_str("}\n");
        out.push_str("function __srvGetComp(__host, compTable, compName, entityId) {\n");
        out.push_str("  const row = __host.sql.get(`SELECT * FROM ${compTable} WHERE entity_id = ?`, [idOf(entityId)]);\n");
        out.push_str("  return __normBools(compName, row);\n");
        out.push_str("}\n");
        out.push_str("function __srvGetRow(__host, sqlTable, tableName, id) {\n");
        out.push_str(
            "  const row = __host.sql.get(`SELECT * FROM ${sqlTable} WHERE id = ?`, [idOf(id)]);\n",
        );
        out.push_str("  if (!row) return null;\n");
        out.push_str("  row.__noon_table = tableName;\n");
        out.push_str("  return __normBools(tableName, row);\n");
        out.push_str("}\n");
        out.push_str("function __srvAllRows(__host, sqlTable, tableName) {\n");
        out.push_str("  return __host.sql.all(`SELECT * FROM ${sqlTable}`).map((row) => {\n");
        out.push_str("    row.__noon_table = tableName;\n");
        out.push_str("    return __normBools(tableName, row);\n");
        out.push_str("  });\n");
        out.push_str("}\n");
        out.push_str("function __srvQueryRows(__host, sql, params, tableName) {\n");
        out.push_str("  return __host.sql.all(sql, params).map((row) => {\n");
        out.push_str("    row.__noon_table = tableName;\n");
        out.push_str("    return __normBools(tableName, row);\n");
        out.push_str("  });\n");
        out.push_str("}\n\n");

        // 3. Policy evaluation functions for every scope, synced entity, synced component, synced tag.
        out.push_str(&self.emit_policies());

        // 4. Server-side pure-synced relational derives, queries, auth loader, wire projection/validation, server actions, and seeds.
        out.push_str(&self.emit_server_queries_and_derives());
        out.push_str(&self.emit_load_auth_user());
        out.push_str(&self.emit_wire_helpers());
        out.push_str(&self.emit_server_actions());
        out.push_str(&self.emit_seeds());

        // 5. Mutation functions + idempotent envelope executor.
        out.push_str(&self.emit_mutations());

        // 6. Route matching, auth gates, & snapshot loaders.
        out.push_str(&self.emit_route_auth_gates());
        out.push_str(&self.emit_route_loaders());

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
            out.push_str(&self.emit_policy_fn(
                &format!("policy_{sname}"),
                Ty::Scope(s_idx),
                pol.as_ref(),
                None,
            ));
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
            out.push_str(&self.emit_policy_fn(
                &format!("policy_{ename}"),
                Ty::Entity(e_idx),
                pol.as_ref(),
                parent,
            ));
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
            out.push_str(&self.emit_member_policy_fn(
                &format!("policy_{cname}"),
                &target_name,
                &target_sql,
                Ty::Component(c_idx),
                pol.as_ref(),
            ));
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
            out.push_str(&self.emit_member_policy_fn(
                &format!("policy_{tname}"),
                &target_name,
                &target_sql,
                target_ty,
                pol.as_ref(),
            ));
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
                        bindings.push(format!("const {} = __viewer;", p0.name));
                    }
                    if let Some(p1) = rule.params.get(1)
                        && p1.name != "_"
                    {
                        self.bind_var(&p1.name, target_ty.clone());
                        bindings.push(format!("const {} = __target;", p1.name));
                    }
                } else if let Some(p0) = rule.params.first()
                    && p0.name != "_"
                {
                    self.bind_var(&p0.name, target_ty.clone());
                    bindings.push(format!("const {} = __target;", p0.name));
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
        if let Some((sc_name, sc_sql)) = parent_scope {
            out.push_str(&format!(
                "  const __scopeRow = __srvGetRow(__host, {sc_sql:?}, {sc_name:?}, __target._scope);\n"
            ));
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
        out.push_str(&format!(
            "  const __targetRow = __srvGetRow(__host, {target_sql:?}, {target_name:?}, targetId);\n  if (!__targetRow) return false;\n  const __parentAction = action === \"read\" ? \"read\" : \"update\";\n  if (!policy_{target_name}(__host, __viewer, __parentAction, __targetRow)) return false;\n"
        ));
        if let Some(pol) = policy {
            self.emit_policy_rules_js(pol, &bind_ty, &mut out);
            out.push_str("  return __allowed && !__forbidden;\n}\n\n");
        } else {
            out.push_str("  return true;\n}\n\n");
        }
        out
    }

    fn emit_mutations(&mut self) -> String {
        let mut out = String::new();
        out.push_str(
            "class __NoonNotFound extends Error {}\nclass __NoonDenied extends Error {}\n\n",
        );

        let prev_mut = self.in_mutation;
        self.in_mutation = true;

        let mut mut_names = Vec::new();
        let mut mut_decls: Vec<&ast::MutationDecl> = self
            .tir
            .ast
            .items
            .iter()
            .filter_map(|item| match &item.kind {
                ast::ItemKind::Mutation(m) => Some(m),
                _ => None,
            })
            .collect();
        mut_decls.sort_by(|a, b| a.name.name.cmp(&b.name.name));
        for m in mut_decls {
            let idx = self.tir.mutation_by_name[&m.name.name];
            let info = self.tir.mutations[idx].clone();
            let param_specs: Vec<String> = info
                .params
                .iter()
                .map(|(pname, pty)| format!("[{pname:?}, {}]", self.emit_ty_spec(pty)))
                .collect();
            mut_names.push((m.name.name.clone(), param_specs.join(", ")));

            self.push_vars();
            out.push_str(&format!(
                "function mut_{}(__host, __viewer, __args) {{\n",
                m.name.name
            ));
            for (pname, pty) in &info.params {
                self.bind_var(pname, pty.clone());
                match pty {
                    Ty::Scope(s_idx) => {
                        let sname = &self.tir.scopes[*s_idx].name;
                        let ssql = sql_table_name(sname);
                        out.push_str(&format!(
                                "  const {pname} = __srvGetRow(__host, {ssql:?}, {sname:?}, __args[{pname:?}]);\n  if (!{pname} || !policy_{sname}(__host, __viewer, \"read\", {pname})) throw new __NoonNotFound();\n"
                            ));
                    }
                    Ty::Entity(e_idx) => {
                        let ename = &self.tir.entities[*e_idx].name;
                        let esql = sql_table_name(ename);
                        out.push_str(&format!(
                                "  const {pname} = __srvGetRow(__host, {esql:?}, {ename:?}, __args[{pname:?}]);\n  if (!{pname} || !policy_{ename}(__host, __viewer, \"read\", {pname})) throw new __NoonNotFound();\n"
                            ));
                    }
                    _ => {
                        if self.ty_contains_map(pty) {
                            let spec = self.emit_ty_spec(pty);
                            out.push_str(&format!(
                                "  const {pname} = hydrateWireVal(__args[{pname:?}], {spec});\n"
                            ));
                        } else {
                            out.push_str(&format!("  const {pname} = __args[{pname:?}];\n"));
                        }
                    }
                }
            }
            let body = self.emit_block_returning(&m.body, info.ret != Ty::Unit);
            out.push_str(&body);
            out.push_str("\n}\n\n");
            self.pop_vars();
        }
        self.in_mutation = prev_mut;

        // Envelope executor with schema_version, noon_clients idempotency, OutOfOrder, SAVEPOINT m_body.
        out.push_str("const __MUTATIONS = {\n");
        for (name, params) in &mut_names {
            out.push_str(&format!(
                "  {name}: {{ fn: mut_{name}, params: [{params}] }},\n"
            ));
        }
        out.push_str("};\n\n");

        out.push_str(
            r#"export function executeMutation(__host, __viewer, payload) {
  if (!__checkEnvelope(payload, ["client_id", "mutation_id", "schema_version", "mutation", "args"]) || typeof payload.client_id !== "string" || payload.client_id.length === 0 || !payload.client_id.isWellFormed() || !Number.isSafeInteger(payload.mutation_id) || payload.mutation_id < 1 || typeof payload.mutation !== "string" || payload.args === null || typeof payload.args !== "object" || Array.isArray(payload.args)) {
    return { httpStatus: 400, body: { status: "bad_request" } };
  }
  const { client_id, mutation_id, schema_version, mutation, args } = payload;
  if (schema_version !== SCHEMA_VERSION) {
    return { httpStatus: 409, body: { status: "schema_mismatch" } };
  }
  const desc = Object.prototype.hasOwnProperty.call(__MUTATIONS, mutation) ? __MUTATIONS[mutation] : null;
  if (!desc) {
    return { httpStatus: 400, body: { status: "bad_request" } };
  }

  __host.sql.exec("BEGIN IMMEDIATE");
  try {
    const clientRow = __host.sql.get(
      "SELECT last_mutation_id, last_response_json FROM noon_clients WHERE client_id = ?",
      [client_id]
    );
    const lastId = clientRow ? clientRow.last_mutation_id : 0;
    if (mutation_id === lastId) {
      const cached = JSON.parse(clientRow.last_response_json);
      __host.sql.exec("ROLLBACK");
      return { httpStatus: cached.httpStatus ?? 200, body: { ...cached.body, idempotent: true } };
    }
    if (mutation_id < lastId) {
      __host.sql.exec("ROLLBACK");
      return { httpStatus: 200, body: { status: "ok", already_applied: true } };
    }
    if (mutation_id > lastId + 1) {
      __host.sql.exec("ROLLBACK");
      return { httpStatus: 409, body: { status: "out_of_order" } };
    }

    const checkedArgs = __checkArgs(args, desc.params);
    let result;
    if (checkedArgs === __BAD) {
      result = { httpStatus: 400, body: { status: "bad_request" } };
    } else {
      __host.sql.exec("SAVEPOINT m_body");
      try {
        const val = desc.fn(__host, __viewer, checkedArgs);
        __host.sql.exec("RELEASE m_body");
        result = { httpStatus: 200, body: val === undefined ? { status: "ok" } : { status: "ok", result: val } };
      } catch (err) {
        __host.sql.exec("ROLLBACK TO m_body");
        __host.sql.exec("RELEASE m_body");
        if (err instanceof __NoonNotFound) {
          result = { httpStatus: 404, body: { status: "not_found" } };
        } else if (err instanceof __NoonDenied) {
          result = { httpStatus: 403, body: { status: "denied" } };
        } else if (err && (err.errcode === 2067 || err.errcode === 1555)) {
          result = { httpStatus: 409, body: { status: "conflict", reason: "unique_violation" } };
        } else if (err && err.errcode === 787) {
          result = { httpStatus: 409, body: { status: "conflict", reason: "foreign_key_violation" } };
        } else {
          throw err;
        }
      }
    }

    __host.sql.run(
      "INSERT INTO noon_clients(client_id, last_mutation_id, last_response_json) VALUES (?, ?, ?) ON CONFLICT(client_id) DO UPDATE SET last_mutation_id = excluded.last_mutation_id, last_response_json = excluded.last_response_json",
      [client_id, mutation_id, JSON.stringify(result)]
    );
    __host.sql.exec("COMMIT");
    return result;
  } catch (err) {
    try { __host.sql.exec("ROLLBACK"); } catch {}
    throw err;
  }
}
"#,
        );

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
            let decl = self
                .tir
                .ast
                .items
                .iter()
                .find_map(|item| match &item.kind {
                    ast::ItemKind::Derive(d) if d.name.name == info.name => Some(d.clone()),
                    _ => None,
                })
                .unwrap();
            self.push_vars();
            let mut pnames = vec!["__host".to_string(), "__viewer".to_string()];
            for (pn, pt) in &info.params {
                self.bind_var(pn, pt.clone());
                pnames.push(pn.clone());
            }
            let body = self.emit_block_returning(&decl.body, true);
            self.pop_vars();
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
            let q_idx = self.tir.query_by_name[&q.name.name];
            let info = self.tir.queries[q_idx].clone();
            self.push_vars();
            let mut pnames = vec!["__host".to_string(), "__viewer".to_string()];
            for (pn, pt) in &info.params {
                self.bind_var(pn, pt.clone());
                pnames.push(pn.clone());
            }
            let body = self.emit_block_returning(&q.body, true);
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

    fn emit_load_auth_user(&self) -> String {
        if let Some(u_idx) = self.tir.auth_user {
            let uname = &self.tir.entities[u_idx].name;
            let usql = sql_table_name(uname);
            format!(
                "export function loadAuthUser(__host, userId) {{\n  return __srvGetRow(__host, {usql:?}, {uname:?}, userId);\n}}\n\n"
            )
        } else {
            "export function loadAuthUser() { return null; }\n\n".to_string()
        }
    }

    fn emit_wire_helpers(&self) -> String {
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
        out.push_str("    case \"result\": return v.__tag === \"Ok\" ? { __tag: \"Ok\", value: __projectVal(v.value, spec.ok) } : { __tag: \"Err\", value: __projectVal(v.value, spec.err) };\n");
        out.push_str("    case \"list\": return v.map((x) => __projectVal(x, spec.inner));\n");
        out.push_str("    case \"map\": {\n");
        out.push_str("      if (v instanceof NoonMap) {\n");
        out.push_str(
            "        return v.keys().map((k) => [k, __projectVal(v._map.get(k), spec.val)]);\n",
        );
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
        out.push_str("        return v.keys().map((k) => [k, __serializeSeedResult(v._map.get(k), spec.val)]);\n");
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

        out.push_str("const __TABLE_SQL = {\n");
        let mut scope_sql_idxs: Vec<usize> = (0..self.tir.scopes.len()).collect();
        scope_sql_idxs.sort_by(|a, b| self.tir.scopes[*a].name.cmp(&self.tir.scopes[*b].name));
        for s_idx in scope_sql_idxs {
            let s = &self.tir.scopes[s_idx];
            out.push_str(&format!("  {}: {:?},\n", s.name, sql_table_name(&s.name)));
        }
        let mut ent_sql_idxs: Vec<usize> = (0..self.tir.entities.len()).collect();
        ent_sql_idxs.sort_by(|a, b| self.tir.entities[*a].name.cmp(&self.tir.entities[*b].name));
        for e_idx in ent_sql_idxs {
            let e = &self.tir.entities[e_idx];
            out.push_str(&format!("  {}: {:?},\n", e.name, sql_table_name(&e.name)));
        }
        out.push_str("};\n\n");

        out.push_str("function __resolveSeedVal(__host, v, spec, seedName, pname) {\n");
        out.push_str("  if (v === null || v === undefined || !spec) return v ?? null;\n");
        out.push_str("  switch (spec.k) {\n");
        out.push_str("    case \"table\": {\n");
        out.push_str("      if (typeof v === \"object\" && v !== null && typeof v.id === \"string\") return v;\n");
        out.push_str("      const sqlTbl = __TABLE_SQL[spec.name];\n");
        out.push_str("      const row = __srvGetRow(__host, sqlTbl, spec.name, v);\n");
        out.push_str("      if (!row) throw new Error(`seed \\`${seedName}\\` parameter \\`${pname}\\`: ${spec.name} \\`${v}\\` not found`);\n");
        out.push_str("      return row;\n");
        out.push_str("    }\n");
        out.push_str("    case \"option\": return v === null ? null : __resolveSeedVal(__host, v, spec.inner, seedName, pname);\n");
        out.push_str("    case \"list\": return v.map((x) => __resolveSeedVal(__host, x, spec.inner, seedName, pname));\n");
        out.push_str("    case \"map\": {\n");
        out.push_str("      if (v instanceof NoonMap) { v._shared = true; return v; }\n");
        out.push_str("      const entries = v.map(([k, val]) => [k, __resolveSeedVal(__host, val, spec.val, seedName, pname)]);\n");
        out.push_str("      return NoonMap.fromEntries(spec.key_kind, entries, true);\n");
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

    fn ty_contains_map(&self, ty: &Ty) -> bool {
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

    fn emit_map_receiver(&mut self, target: &Expr) -> String {
        if let ExprKind::Var(name) = &target.kind
            && !self.tir.zero_arg_def_calls.contains_key(&target.span)
            && !self.tir.zero_arg_predicate_calls.contains_key(&target.span)
        {
            return name.clone();
        }
        self.emit_expr(target)
    }

    fn emit_ty_spec(&self, ty: &Ty) -> String {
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
                            bindings.push(format!("const {pname} = __args[{pname:?}];"));
                        }
                        if rule.audience == PolicyAudience::User
                            && let Some(p0) = rule.params.first()
                            && p0.name != "_"
                        {
                            self.bind_var(&p0.name, Ty::Viewer);
                            bindings.push(format!("const {} = __viewer;", p0.name));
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
                "async function act_{}(__host, __viewer, __args, __rt) {{\n",
                info.name
            ));
            out.push_str("  const { ensureTx: __ensureTx, markAwait: __markAwait, sessionCreate: __sessionCreate, sessionRevoke: __sessionRevoke, sessionRevokeAll: __sessionRevokeAll } = __rt;\n");
            for (pname, pty) in &info.params {
                self.bind_var(pname, pty.clone());
                out.push_str(&format!("  const {pname} = __args[{pname:?}];\n"));
            }
            let body = self.emit_block_returning(&a.body, info.ret != Ty::Unit);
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
                        let sname = &self.tir.scopes[*s_idx].name;
                        let ssql = sql_table_name(sname);
                        table_resolvers.push(format!(
                                "{{ name: {pname:?}, table: {sname:?}, sql: {ssql:?}, policy: policy_{sname} }}"
                            ));
                    }
                    Ty::Entity(e_idx) => {
                        let ename = &self.tir.entities[*e_idx].name;
                        let esql = sql_table_name(ename);
                        table_resolvers.push(format!(
                                "{{ name: {pname:?}, table: {ename:?}, sql: {esql:?}, policy: policy_{ename} }}"
                            ));
                    }
                    _ => {}
                }
            }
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

        out.push_str(
            r#"export async function executeServerAction(__host, __viewer, payload, reqOpts = {}) {
  if (!__checkEnvelope(payload, ["schema_version", "action", "args"]) || typeof payload.action !== "string") {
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
    const row = __srvGetRow(__host, r.sql, r.table, rawArgs[r.name]);
    if (!row || !r.policy(__host, __viewer, "read", row)) {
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
  let sessionEffect = null;
  let sessionChanged = false;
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
    if (txOpen) return;
    __host.sql.exec("BEGIN IMMEDIATE");
    txOpen = true;
    const now = txInstant();
    if (didAwait && __viewer && __viewer.tokenHash) {
      const srow = __host.sql.get(
        "SELECT token_hash, created_at, expires_at FROM noon_sessions WHERE token_hash = ?",
        [__viewer.tokenHash]
      );
      if (!srow || srow.expires_at <= now || srow.created_at + SESSION_ABSOLUTE_TTL_MS <= now) {
        if (!desc.policy(__host, null, "call", resolvedArgs)) {
          throw new __NoonDenied();
        }
      }
    }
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
    if (__viewer && __viewer.id === uid) {
      activeTokenHash = null;
      sessionEffect = {
        setCookie: formatClearSessionCookie(secureCookies),
        clearSiteData: true,
      };
      sessionChanged = true;
    }
  }

  const rt = { ensureTx, markAwait, sessionCreate, sessionRevoke, sessionRevokeAll };
  try {
    const rawVal = await desc.fn(actHost, __viewer, resolvedArgs, rt);
    if (txOpen) {
      __host.sql.exec("COMMIT");
      txOpen = false;
    }
    const value = __projectVal(rawVal === undefined ? null : rawVal, desc.ret);
    return {
      httpStatus: 200,
      body: { status: "ok", value, session_changed: sessionChanged },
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
    if (err && (err.errcode === 2067 || err.errcode === 1555)) {
      return { httpStatus: 409, body: { status: "conflict", reason: "unique_violation" } };
    }
    if (err && err.errcode === 787) {
      return { httpStatus: 409, body: { status: "conflict", reason: "foreign_key_violation" } };
    }
    return {
      httpStatus: 500,
      body: { status: "error", message: (err && (err.noonTrap || err.message)) || "internal error" },
    };
  }
}

"#,
        );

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
            for (pname, pty, _) in &info.params {
                self.bind_var(pname, pty.clone());
                let pspec = self.emit_ty_spec(pty);
                out.push_str(&format!(
                        "  const {pname} = __resolveSeedVal(__host, __args[{pname:?}], {pspec}, {:?}, {pname:?});\n",
                        info.name
                    ));
            }
            let body = self.emit_block_returning(&s.body, info.ret != Ty::Unit);
            out.push_str(&body);
            out.push_str("\n}\n\n");
            self.pop_vars();

            let mut param_descs = Vec::new();
            for (p_ast, (pname, pty, has_def)) in s.params.iter().zip(info.params.iter()) {
                let pspec = self.emit_ty_spec(pty);
                let def_fn = if let Some(def_e) = &p_ast.default {
                    format!("() => ({})", self.emit_expr(def_e))
                } else {
                    "null".to_string()
                };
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

        out.push_str(
            r#"export async function executeSeed(__host, seedName, rawArgs = {}, opts = {}) {
  __host = Object.create(__host, { instant: { value: __host.clock.now() } });
  const desc = typeof seedName === "string" ? seeds[seedName] : null;
  if (!desc) {
    throw new Error(`unknown seed \`${seedName}\``);
  }
  let dbEnv = null;
  if (__host.sql.get("SELECT 1 AS ok FROM sqlite_schema WHERE type = 'table' AND name = 'noon_meta'")) {
    const row = __host.sql.get("SELECT value FROM noon_meta WHERE key = 'env'");
    if (row) dbEnv = row.value;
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
    if (txOpen) return;
    __host.sql.exec("BEGIN IMMEDIATE");
    txOpen = true;
  }
  function markAwait() {}
  const rt = { ensureTx, markAwait };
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
        out
    }

    fn find_seed_param_default(&self, seed_name: &str, param_name: &str) -> Option<Expr> {
        for item in &self.tir.ast.items {
            if let ast::ItemKind::Seed(s) = &item.kind
                && s.name.name == seed_name
            {
                for p in &s.params {
                    if p.name.name == param_name {
                        return p.default.clone();
                    }
                }
            }
        }
        None
    }

    fn emit_ensure_expr(
        &mut self,
        target: &ast::Ident,
        args: &[CallArg],
        span: crate::source::Span,
    ) -> String {
        let op = match self.tir.ensure_ops.get(&span) {
            Some(op) => op.clone(),
            None => return "null".to_string(),
        };
        let tname = &target.name;
        let sql_tbl = sql_table_name(tname);
        let (cols, is_scoped) = match op.target {
            TableRef::Scope(s_idx) => (self.tir.scopes[s_idx].columns.clone(), false),
            TableRef::Entity(e_idx) => (
                self.tir.entities[e_idx].columns.clone(),
                self.tir.entities[e_idx].scope.is_some(),
            ),
            _ => return "null".to_string(),
        };

        let field_args = if args.len() > 1 { &args[1..] } else { &[] };
        let needs_async = field_args
            .iter()
            .any(|a| self.expr_contains_await(&a.value));

        let mut stmts: Vec<String> = Vec::new();
        let mut arg_vars: BTreeMap<String, String> = BTreeMap::new();
        for arg in field_args {
            if let Some(k) = &arg.name {
                let v_js = self.emit_expr(&arg.value);
                let var = format!("__ea_{}", k.name);
                stmts.push(format!("const {var} = {v_js};"));
                arg_vars.insert(k.name.clone(), var);
            }
        }

        stmts.push("__ensureTx();".to_string());

        let (where_sql, where_params): (String, Vec<String>) = match &op.lookup {
            EnsureLookup::Id => {
                let id_var = arg_vars.get("id").cloned().unwrap_or_else(|| "null".into());
                ("id = ?".to_string(), vec![format!("idOf({id_var})")])
            }
            EnsureLookup::UniqueIndex { key_cols, .. } => {
                let mut clauses = Vec::new();
                let mut params = Vec::new();
                for (arg_name, sql_col, col_ty) in key_cols {
                    clauses.push(format!("{sql_col} = ?"));
                    let var = arg_vars
                        .get(arg_name)
                        .cloned()
                        .unwrap_or_else(|| "null".into());
                    params.push(Self::sql_bind_expr(col_ty, &var));
                }
                (clauses.join(" AND "), params)
            }
        };
        let select_sql = format!("SELECT * FROM {sql_tbl} WHERE {where_sql}");
        stmts.push(format!(
            "const __existing = __host.sql.get({select_sql:?}, [{}]);",
            where_params.join(", ")
        ));
        stmts.push(format!(
            "if (__existing) {{ __existing.__noon_table = {tname:?}; return __normBools({tname:?}, __existing); }}"
        ));

        let id_expr = if let Some(var) = arg_vars.get("id") {
            format!("idOf({var})")
        } else {
            "newUuidV7(__host, __host.instant)".to_string()
        };
        stmts.push(format!("const __ins_id = {id_expr};"));

        let mut col_names = vec!["id".to_string()];
        let mut col_vals = vec!["__ins_id".to_string()];
        if is_scoped {
            let sc_var = arg_vars
                .get("scope")
                .cloned()
                .unwrap_or_else(|| "null".into());
            col_names.push("_scope".to_string());
            col_vals.push(format!("idOf({sc_var})"));
        }
        for col in &cols {
            let sql_js = if col.modifier == ColumnModifier::Stamped {
                "__host.instant".to_string()
            } else if let Some(var) = arg_vars.get(&col.name) {
                Self::sql_bind_expr(&col.ty, var)
            } else if let Some(def_e) = self.find_column_default(tname, &col.name) {
                let dv = self.emit_expr(&def_e);
                Self::sql_bind_expr(&col.ty, &dv)
            } else {
                "null".to_string()
            };
            col_names.push(col.name.clone());
            col_vals.push(sql_js);
        }

        let placeholders = vec!["?"; col_names.len()].join(", ");
        let insert_sql = format!(
            "INSERT INTO {sql_tbl}({}) VALUES ({placeholders})",
            col_names.join(", ")
        );
        stmts.push(format!(
            "__host.sql.run({insert_sql:?}, [{}]);",
            col_vals.join(", ")
        ));
        stmts.push(format!(
            "return __srvGetRow(__host, {sql_tbl:?}, {tname:?}, __ins_id);"
        ));

        let body = stmts.join(" ");
        if needs_async {
            format!("(await (async () => {{ {body} }})())")
        } else {
            format!("((() => {{ {body} }})())")
        }
    }

    fn emit_apply_expr(&mut self, name: &ast::Ident, args: &[CallArg]) -> String {
        let s_idx = self.tir.seed_by_name[&name.name];
        let params = self.tir.seeds[s_idx].params.clone();
        let mut map: BTreeMap<String, String> = BTreeMap::new();
        for (i, arg) in args.iter().enumerate() {
            if let Some(k) = &arg.name {
                map.insert(k.name.clone(), self.emit_expr(&arg.value));
            } else if let Some((pname, _, _)) = params.get(i) {
                map.insert(pname.clone(), self.emit_expr(&arg.value));
            }
        }
        let mut pairs = Vec::new();
        for (pname, _, _) in &params {
            let v_js = if let Some(v) = map.get(pname) {
                v.clone()
            } else if let Some(def_e) = self.find_seed_param_default(&name.name, pname) {
                self.emit_expr(&def_e)
            } else {
                "null".to_string()
            };
            pairs.push(format!("{pname}: {v_js}"));
        }
        format!(
            "(await seed_{}(__host, __rt, {{ {} }}))",
            name.name,
            pairs.join(", ")
        )
    }

    pub fn emit_backfill_function(
        synth_tir: &TirProgram,
        block: &ast::Block,
        fn_name: &str,
    ) -> String {
        let rir = crate::rir::build(synth_tir);
        let vir = crate::vir::build(synth_tir);
        let mut js = JsEmitter::new(synth_tir, &rir, &vir, EmitSide::Server);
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
        out.push_str("    return __h.sql.get(`SELECT 1 AS ok FROM ${tagTable} WHERE entity_id = ?`, [idOf(entityId)]) !== null;\n");
        out.push_str("  }\n");
        out.push_str("  function __srvGetComp(__h, compTable, compName, entityId) {\n");
        out.push_str("    const row = __h.sql.get(`SELECT * FROM ${compTable} WHERE entity_id = ?`, [idOf(entityId)]);\n");
        out.push_str("    return __normBools(compName, row);\n");
        out.push_str("  }\n");
        out.push_str("  function __srvGetRow(__h, sqlTable, tableName, id) {\n");
        out.push_str(
            "    const row = __h.sql.get(`SELECT * FROM ${sqlTable} WHERE id = ?`, [idOf(id)]);\n",
        );
        out.push_str("    if (!row) return null;\n");
        out.push_str("    row.__noon_table = tableName;\n");
        out.push_str("    return __normBools(tableName, row);\n");
        out.push_str("  }\n");
        out.push_str("  function __srvAllRows(__h, sqlTable, tableName) {\n");
        out.push_str("    return __h.sql.all(`SELECT * FROM ${sqlTable}`).map((row) => {\n");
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

        js.push_vars();
        let body = js.emit_block_returning(block, false);
        js.pop_vars();
        out.push_str(js.emit_case_table());
        out.push_str(&body);
        out.push_str("\n}\n");
        out
    }

    fn emit_route_auth_gates(&self) -> String {
        let mut out = String::from("export function checkRouteAuthGate(matched, __viewer) {\n");
        for route in &self.tir.routes {
            if let Some(gate) = route.auth_gate {
                let vname = &self.tir.views[route.view_idx].name;
                let target_path = &self.tir.routes[gate.target_route_idx].path;
                let cond = match gate.kind {
                    ast::RouteAuthGateKind::Unauthenticated => "__viewer === null",
                    ast::RouteAuthGateKind::Authenticated => "__viewer !== null",
                };
                out.push_str(&format!(
                    "  if (matched.name === {vname:?} && ({cond})) return {target_path:?};\n"
                ));
            }
        }
        out.push_str("  return null;\n}\n\n");
        out
    }

    fn emit_route_loaders(&mut self) -> String {
        let mut out = String::new();

        // matchRoute(pathname): decodes parameters and returns `{ badRequest: true }`
        // for a malformed escape, invalid UTF-8, or a lone surrogate.
        out.push_str("const __BAD_ROUTE_PARAM = Symbol(\"bad_route_param\");\n");
        out.push_str("function __routeParam(seg) {\n  let d;\n  try { d = decodeURIComponent(seg); } catch { throw __BAD_ROUTE_PARAM; }\n  if (!d.isWellFormed()) throw __BAD_ROUTE_PARAM;\n  return d;\n}\n\n");
        out.push_str("export function matchRoute(pathname) {\n  try {\n    return __matchRoute(pathname);\n  } catch (err) {\n    if (err === __BAD_ROUTE_PARAM) return { badRequest: true };\n    throw err;\n  }\n}\n\n");
        out.push_str("function __matchRoute(pathname) {\n");
        for route in &self.tir.routes {
            let vname = &self.tir.views[route.view_idx].name;
            let segs: Vec<&str> = route.path.split('/').filter(|s| !s.is_empty()).collect();
            let mut checks = Vec::new();
            let mut param_extracts = Vec::new();
            for (i, seg) in segs.iter().enumerate() {
                if let Some(pname) = seg.strip_prefix(':') {
                    param_extracts.push(format!("{pname}: __routeParam(__segs[{i}])"));
                } else {
                    checks.push(format!("__segs[{i}] === {seg:?}"));
                }
            }
            let len_check = format!("__segs.length === {}", segs.len());
            let full_cond = if checks.is_empty() {
                len_check
            } else {
                format!("{len_check} && {}", checks.join(" && "))
            };
            out.push_str(&format!(
                "  {{ const __segs = pathname.split(\"/\").filter(Boolean); if ({full_cond}) return {{ name: {vname:?}, params: {{ {} }} }}; }}\n",
                param_extracts.join(", ")
            ));
        }
        out.push_str("  return null;\n}\n\n");

        // loadRouteSnapshot(__host, __viewer, matched)
        out.push_str("export function loadRouteSnapshot(__host, __viewer, matched) {\n");
        out.push_str("  __host.sql.exec(\"BEGIN DEFERRED\");\n  try {\n");
        for rp in &self.rir.routes {
            let route = &self.tir.routes[rp.route_idx];
            let vname = &rp.view_name;
            out.push_str(&format!("    if (matched.name === {vname:?}) {{\n"));

            // Hoisted route guards (execute 1x per snapshot transaction!).
            for (pname, pty) in &route.params {
                match pty {
                    Ty::Scope(s_idx) => {
                        let sname = &self.tir.scopes[*s_idx].name;
                        let ssql = sql_table_name(sname);
                        out.push_str(&format!(
                            "      const __param_{pname} = __srvGetRow(__host, {ssql:?}, {sname:?}, matched.params[{pname:?}]);\n      if (!__param_{pname} || !policy_{sname}(__host, __viewer, \"read\", __param_{pname})) {{ __host.sql.exec(\"COMMIT\"); return {{ status: \"not_found\" }}; }}\n"
                        ));
                    }
                    Ty::Entity(e_idx) => {
                        let ename = &self.tir.entities[*e_idx].name;
                        let esql = sql_table_name(ename);
                        out.push_str(&format!(
                            "      const __param_{pname} = __srvGetRow(__host, {esql:?}, {ename:?}, matched.params[{pname:?}]);\n      if (!__param_{pname} || !policy_{ename}(__host, __viewer, \"read\", __param_{pname})) {{ __host.sql.exec(\"COMMIT\"); return {{ status: \"not_found\" }}; }}\n"
                        ));
                    }
                    _ => {
                        out.push_str(&format!(
                            "      const __param_{pname} = matched.params[{pname:?}];\n"
                        ));
                    }
                }
            }

            out.push_str("      const slices = {};\n      const aggregates = {};\n");
            for slice in &rp.slices {
                let slice_sql_tbl = sql_table_name(&slice.table_name);
                out.push_str("      {\n");
                let mut bind_items: Vec<String> = Vec::new();
                let mut has_scope_val_guard = false;
                let mut scope_id_expr: Option<String> = None;

                if let Some(pk) = &slice.pk_param {
                    bind_items.push(format!("matched.params[{pk:?}]"));
                } else if let Some(binding) = &slice.scope_binding {
                    match binding {
                        SliceScopeBinding::RouteParam { param_name } => {
                            let s = format!("matched.params[{param_name:?}]");
                            scope_id_expr = Some(s.clone());
                            bind_items.push(s);
                        }
                        SliceScopeBinding::Val { val, scope_idx } => {
                            let sc_name = &self.tir.scopes[*scope_idx].name;
                            let sc_sql = sql_table_name(sc_name);
                            let val_js = self.emit_sql_val_raw_js(val);
                            out.push_str(&format!(
                                "        const __scRow = __srvGetRow(__host, {sc_sql:?}, {sc_name:?}, idOf({val_js}));\n"
                            ));
                            match &slice.kind {
                                RouteSliceKind::Rows => {
                                    out.push_str(&format!(
                                        "        if (!__scRow || !policy_{sc_name}(__host, __viewer, \"read\", __scRow)) {{\n          slices[{:?}] = [];\n        }} else {{\n",
                                        slice.table_name
                                    ));
                                }
                                RouteSliceKind::Count {
                                    derive_name,
                                    arg_vals,
                                    ..
                                } => {
                                    let mut kparts = vec![format!("{derive_name:?}")];
                                    for av in arg_vals {
                                        kparts.push(format!(
                                            "idOf({})",
                                            self.emit_sql_val_raw_js(av)
                                        ));
                                    }
                                    out.push_str(&format!(
                                        "        if (!__scRow || !policy_{sc_name}(__host, __viewer, \"read\", __scRow)) {{\n          aggregates[[{}].join(\":\")] = 0;\n        }} else {{\n",
                                        kparts.join(", ")
                                    ));
                                }
                            }
                            has_scope_val_guard = true;
                            scope_id_expr = Some("__scRow.id".to_string());
                            bind_items.push("__scRow.id".to_string());
                        }
                    }
                }
                for wb in &slice.where_binds {
                    bind_items.push(self.emit_sql_val_bind_js(wb));
                }
                let bind_args = format!("[{}]", bind_items.join(", "));
                let ind = if has_scope_val_guard {
                    "          "
                } else {
                    "        "
                };

                match &slice.kind {
                    RouteSliceKind::Rows => {
                        let needs_row_policy_filter = match slice.table {
                            TableRef::Scope(_) => slice.pk_param.is_none(),
                            TableRef::Entity(e_idx) => {
                                if slice.pk_param.is_some() {
                                    false
                                } else if slice.scope_binding.is_some() {
                                    self.tir.entities[e_idx].has_policy
                                } else {
                                    true
                                }
                            }
                            _ => false,
                        };
                        out.push_str(&format!(
                            "{ind}const __raw = __host.sql.all({:?}, {bind_args});\n",
                            slice.sql
                        ));
                        out.push_str(&format!("{ind}const __outRows = [];\n"));
                        out.push_str(&format!("{ind}for (const r of __raw) {{\n"));
                        if needs_row_policy_filter {
                            out.push_str(&format!(
                                "{ind}  const __fullRow = __srvGetRow(__host, {slice_sql_tbl:?}, {:?}, r.id);\n{ind}  if (!__fullRow || !policy_{}(__host, __viewer, \"read\", __fullRow)) continue;\n",
                                slice.table_name, slice.table_name
                            ));
                        }
                        out.push_str(&format!(
                            "{ind}  const __obj = {{ ...r, __noon_table: {:?} }};\n",
                            slice.table_name
                        ));
                        for tag_name in &slice.joined_tags {
                            let t_idx = self.tir.tag_by_name[tag_name];
                            if self.tir.tags[t_idx].has_policy {
                                out.push_str(&format!(
                                    "{ind}  __obj.has_{tag_name} = Boolean(r.has_{tag_name}) && policy_{tag_name}(__host, __viewer, \"read\", r.id, __srvGetRow(__host, {slice_sql_tbl:?}, {:?}, r.id));\n",
                                    slice.table_name
                                ));
                            } else {
                                out.push_str(&format!(
                                    "{ind}  __obj.has_{tag_name} = Boolean(r.has_{tag_name});\n"
                                ));
                            }
                        }
                        for (comp_name, comp_cols) in &slice.joined_components {
                            let c_idx = self.tir.component_by_name[comp_name];
                            let c_sql = sql_table_name(comp_name);
                            let comp_info = &self.tir.components[c_idx];
                            let fields: Vec<String> = comp_cols
                                .iter()
                                .map(|c| {
                                    let cty = comp_info
                                        .columns
                                        .iter()
                                        .find(|ci| &ci.name == c)
                                        .map(|ci| &ci.ty);
                                    match cty {
                                        Some(Ty::Bool) => format!("{c}: Boolean(r.{c_sql}_{c})"),
                                        Some(Ty::Option(inner))
                                            if matches!(inner.as_ref(), Ty::Bool) =>
                                        {
                                            format!(
                                                "{c}: r.{c_sql}_{c} === null ? null : Boolean(r.{c_sql}_{c})"
                                            )
                                        }
                                        _ => format!("{c}: r.{c_sql}_{c}"),
                                    }
                                })
                                .collect();
                            let present_cond = if comp_info.has_policy {
                                format!(
                                    "Boolean(r.__has_{comp_name}) && policy_{comp_name}(__host, __viewer, \"read\", r.id, __srvGetComp(__host, {c_sql:?}, {comp_name:?}, r.id))"
                                )
                            } else {
                                format!("Boolean(r.__has_{comp_name})")
                            };
                            out.push_str(&format!(
                                "{ind}  __obj.__comp_{comp_name} = ({present_cond}) ? {{ {} }} : null;\n",
                                fields.join(", ")
                            ));
                        }
                        for col in self.tir.table_columns(slice.table) {
                            if !slice.projected_columns.contains(&col.name) {
                                continue;
                            }
                            match &col.ty {
                                Ty::Bool => {
                                    out.push_str(&format!(
                                        "{ind}  __obj.{0} = Boolean(r.{0});\n",
                                        col.name
                                    ));
                                }
                                Ty::Option(inner) if matches!(inner.as_ref(), Ty::Bool) => {
                                    out.push_str(&format!(
                                        "{ind}  __obj.{0} = r.{0} === null ? null : Boolean(r.{0});\n",
                                        col.name
                                    ));
                                }
                                _ => {}
                            }
                        }
                        out.push_str(&format!("{ind}  __outRows.push(__obj);\n"));
                        out.push_str(&format!("{ind}}}\n"));
                        out.push_str(&format!(
                            "{ind}slices[{:?}] = __outRows;\n",
                            slice.table_name
                        ));
                    }
                    RouteSliceKind::Count {
                        derive_name,
                        arg_vals,
                        policy_filtered,
                        residual_filtered,
                        rq_span,
                        derive_params,
                        ..
                    } => {
                        let mut kparts = vec![format!("{derive_name:?}")];
                        for av in arg_vals {
                            kparts.push(format!("idOf({})", self.emit_sql_val_raw_js(av)));
                        }
                        out.push_str(&format!(
                            "{ind}const __aggKey = [{}].join(\":\");\n",
                            kparts.join(", ")
                        ));
                        if !*policy_filtered && !*residual_filtered {
                            // Unconditional/hoisted read policy: check table policy once if needed.
                            let needs_once_policy = match slice.table {
                                TableRef::Scope(_) => true,
                                TableRef::Entity(e_idx) => {
                                    self.tir.entities[e_idx].has_policy
                                        || self.tir.entities[e_idx].scope.is_none()
                                }
                                _ => false,
                            };
                            if needs_once_policy {
                                let target_arg = if let Some(sc_id) = &scope_id_expr {
                                    format!("{{ _scope: {sc_id} }}")
                                } else {
                                    "null".to_string()
                                };
                                out.push_str(&format!(
                                    "{ind}if (!policy_{}(__host, __viewer, \"read\", {target_arg})) {{\n{ind}  aggregates[__aggKey] = 0;\n{ind}}} else {{\n{ind}  const __cntRow = __host.sql.get({:?}, {bind_args});\n{ind}  aggregates[__aggKey] = __cntRow ? Number(__cntRow.count) : 0;\n{ind}}}\n",
                                    slice.table_name, slice.sql
                                ));
                            } else {
                                out.push_str(&format!(
                                    "{ind}const __cntRow = __host.sql.get({:?}, {bind_args});\n{ind}aggregates[__aggKey] = __cntRow ? Number(__cntRow.count) : 0;\n",
                                    slice.sql
                                ));
                            }
                        } else {
                            // Policy-filtered and/or residual-filtered count: evaluate per-row on server,
                            // emit ONLY the scalar integer on the wire.
                            out.push_str(&format!(
                                "{ind}const __raw = __host.sql.all({:?}, {bind_args});\n{ind}let __cnt = 0;\n",
                                slice.sql
                            ));
                            // Bind derive parameters for residual `.where` evaluation if needed.
                            if *residual_filtered {
                                self.push_vars();
                                for ((pname, pty), av) in derive_params.iter().zip(arg_vals.iter())
                                {
                                    let val_js = self.emit_sql_val_raw_js(av);
                                    out.push_str(&format!("{ind}const __dp_{pname} = {val_js};\n"));
                                    self.bind_var(pname, pty.clone());
                                }
                            }
                            out.push_str(&format!("{ind}for (const r of __raw) {{\n"));
                            out.push_str(&format!(
                                "{ind}  const __fullRow = __srvGetRow(__host, {slice_sql_tbl:?}, {:?}, r.id);\n",
                                slice.table_name
                            ));
                            if *policy_filtered {
                                out.push_str(&format!(
                                    "{ind}  if (!__fullRow || !policy_{}(__host, __viewer, \"read\", __fullRow)) continue;\n",
                                    slice.table_name
                                ));
                            } else {
                                out.push_str(&format!("{ind}  if (!__fullRow) continue;\n"));
                            }
                            if *residual_filtered
                                && let Some(span) = rq_span
                                && let Some(rq) = self.tir.relational_queries.get(span).cloned()
                            {
                                let row_ty = self.tir.table_ty(slice.table);
                                for (pname, _) in derive_params {
                                    out.push_str(&format!(
                                        "{ind}  const {pname} = __dp_{pname};\n"
                                    ));
                                }
                                for &wf in &rq.source.with_filters {
                                    match wf {
                                        TableRef::Tag(t_idx) => {
                                            let tname = &self.tir.tags[t_idx].name;
                                            let tsql = sql_table_name(tname);
                                            if self.tir.tags[t_idx].has_policy {
                                                out.push_str(&format!(
                                                    "{ind}  if (!(__srvHasTag(__host, {tsql:?}, r.id) && policy_{tname}(__host, __viewer, \"read\", r.id, __fullRow))) continue;\n"
                                                ));
                                            } else {
                                                out.push_str(&format!(
                                                    "{ind}  if (!__srvHasTag(__host, {tsql:?}, r.id)) continue;\n"
                                                ));
                                            }
                                        }
                                        TableRef::Component(c_idx) => {
                                            let cname = &self.tir.components[c_idx].name;
                                            let csql = sql_table_name(cname);
                                            if self.tir.components[c_idx].has_policy {
                                                out.push_str(&format!(
                                                    "{ind}  const __c_{cname} = __srvGetComp(__host, {csql:?}, {cname:?}, r.id);\n{ind}  if (!(__c_{cname} !== null && policy_{cname}(__host, __viewer, \"read\", r.id, __c_{cname}))) continue;\n"
                                                ));
                                            } else {
                                                out.push_str(&format!(
                                                    "{ind}  if (__srvGetComp(__host, {csql:?}, {cname:?}, r.id) === null) continue;\n"
                                                ));
                                            }
                                        }
                                        _ => {}
                                    }
                                }
                                for &wof in &rq.source.without_filters {
                                    match wof {
                                        TableRef::Tag(t_idx) => {
                                            let tname = &self.tir.tags[t_idx].name;
                                            let tsql = sql_table_name(tname);
                                            if self.tir.tags[t_idx].has_policy {
                                                out.push_str(&format!(
                                                    "{ind}  if (__srvHasTag(__host, {tsql:?}, r.id) && policy_{tname}(__host, __viewer, \"read\", r.id, __fullRow)) continue;\n"
                                                ));
                                            } else {
                                                out.push_str(&format!(
                                                    "{ind}  if (__srvHasTag(__host, {tsql:?}, r.id)) continue;\n"
                                                ));
                                            }
                                        }
                                        TableRef::Component(c_idx) => {
                                            let cname = &self.tir.components[c_idx].name;
                                            let csql = sql_table_name(cname);
                                            if self.tir.components[c_idx].has_policy {
                                                out.push_str(&format!(
                                                    "{ind}  const __c_{cname} = __srvGetComp(__host, {csql:?}, {cname:?}, r.id);\n{ind}  if (__c_{cname} !== null && policy_{cname}(__host, __viewer, \"read\", r.id, __c_{cname})) continue;\n"
                                                ));
                                            } else {
                                                out.push_str(&format!(
                                                    "{ind}  if (__srvGetComp(__host, {csql:?}, {cname:?}, r.id) !== null) continue;\n"
                                                ));
                                            }
                                        }
                                        _ => {}
                                    }
                                }
                                for st in &rq.stages {
                                    if let RelStage::Where { params, cond, .. } = st {
                                        let rp_name =
                                            params.first().map(String::as_str).unwrap_or("__r");
                                        self.push_vars();
                                        self.bind_var(rp_name, row_ty.clone());
                                        let c_js = self.emit_expr(cond);
                                        self.pop_vars();
                                        out.push_str(&format!(
                                            "{ind}  if (!(({rp_name}) => ({c_js}))(__fullRow)) continue;\n"
                                        ));
                                    }
                                }
                            }
                            if *residual_filtered {
                                self.pop_vars();
                            }
                            out.push_str(&format!("{ind}  __cnt += 1;\n"));
                            out.push_str(&format!("{ind}}}\n"));
                            out.push_str(&format!("{ind}aggregates[__aggKey] = __cnt;\n"));
                        }
                    }
                }
                if has_scope_val_guard {
                    out.push_str("        }\n");
                }
                out.push_str("      }\n");
            }

            let viewer_stmt = if let Some(u_idx) = self.tir.auth_user {
                let uname = &self.tir.entities[u_idx].name;
                format!(
                    "      const __snapViewer = __viewer && __viewer.user && policy_{uname}(__host, __viewer, \"read\", __viewer.user) ? __TABLE_PROJECTORS[{uname:?}](__viewer.user) : null;\n"
                )
            } else {
                "      const __snapViewer = null;\n".to_string()
            };
            out.push_str(&viewer_stmt);
            out.push_str("      __host.sql.exec(\"COMMIT\");\n");
            out.push_str("      return { status: \"ok\", route: matched.name, params: matched.params, schema_version: SCHEMA_VERSION, slices, aggregates, viewer: __snapViewer };\n");
            out.push_str("    }\n");
        }
        out.push_str("    __host.sql.exec(\"COMMIT\");\n    return { status: \"not_found\" };\n");
        out.push_str("  } catch (err) {\n    try { __host.sql.exec(\"ROLLBACK\"); } catch {}\n    throw err;\n  }\n}\n\n");

        out
    }

    pub fn emit_block_returning(&mut self, block: &ast::Block, returns_val: bool) -> String {
        self.emit_block_returning_indent(block, returns_val, 2)
    }

    fn emit_block_returning_indent(
        &mut self,
        block: &ast::Block,
        returns_val: bool,
        indent: usize,
    ) -> String {
        let pad = " ".repeat(indent);
        let mut lines = Vec::new();
        let len = block.stmts.len();
        for (i, stmt) in block.stmts.iter().enumerate() {
            let is_last = i + 1 == len;
            if is_last && returns_val {
                match &stmt.kind {
                    StmtKind::Expr(e) if !self.tir.entity_ops.contains_key(&e.span) => {
                        match &e.kind {
                            ExprKind::If {
                                cond,
                                negate,
                                then_block,
                                else_block,
                            } => {
                                let c = self.emit_expr(cond);
                                let test = if *negate { format!("!({c})") } else { c };
                                self.push_vars();
                                let t =
                                    self.emit_block_returning_indent(then_block, true, indent + 2);
                                self.pop_vars();
                                if let Some(eb) = else_block {
                                    self.push_vars();
                                    let e_str =
                                        self.emit_block_returning_indent(eb, true, indent + 2);
                                    self.pop_vars();
                                    lines.push(format!(
                                    "{pad}if ({test}) {{\n{t}\n{pad}}} else {{\n{e_str}\n{pad}}}"
                                ));
                                } else {
                                    lines.push(format!("{pad}if ({test}) {{\n{t}\n{pad}}}"));
                                }
                            }
                            ExprKind::Case {
                                subject,
                                arms,
                                else_block,
                            } => {
                                let subj_ty = self.infer_expr_ty(subject);
                                let subj = self.emit_expr(subject);
                                let mut out = format!("{pad}{{\n{pad}  const __subj = {subj};\n");
                                for (ai, arm) in arms.iter().enumerate() {
                                    let kw = if ai == 0 { "if" } else { "else if" };
                                    let conds: Vec<String> = arm
                                        .patterns
                                        .iter()
                                        .map(|pat| self.emit_pattern_cond("__subj", pat))
                                        .collect();
                                    out.push_str(&format!(
                                        "{pad}  {kw} ({}) {{\n",
                                        conds.join(" || ")
                                    ));
                                    self.push_vars();
                                    if arm.patterns.len() == 1 {
                                        out.push_str(&self.emit_pattern_bindings(
                                            "__subj",
                                            &arm.patterns[0],
                                            &subj_ty,
                                        ));
                                    }
                                    out.push_str(&self.emit_block_returning_indent(
                                        &arm.body,
                                        true,
                                        indent + 4,
                                    ));
                                    self.pop_vars();
                                    out.push_str(&format!("\n{pad}  }}\n"));
                                }
                                if let Some(eb) = else_block {
                                    out.push_str(&format!("{pad}  else {{\n"));
                                    self.push_vars();
                                    out.push_str(&self.emit_block_returning_indent(
                                        eb,
                                        true,
                                        indent + 4,
                                    ));
                                    self.pop_vars();
                                    out.push_str(&format!("\n{pad}  }}\n"));
                                }
                                out.push_str(&format!("{pad}}}"));
                                lines.push(out);
                            }
                            _ => lines.push(format!("{pad}return {};", self.emit_expr(e))),
                        }
                    }
                    _ => lines.push(self.emit_stmt(stmt, indent)),
                }
            } else {
                lines.push(self.emit_stmt(stmt, indent));
            }
        }
        lines.join("\n")
    }

    fn emit_block_assigning(
        &mut self,
        block: &ast::Block,
        target_var: &str,
        indent: usize,
    ) -> String {
        let pad = " ".repeat(indent);
        let mut lines = Vec::new();
        let len = block.stmts.len();
        for (i, stmt) in block.stmts.iter().enumerate() {
            let is_last = i + 1 == len;
            if is_last {
                match &stmt.kind {
                    StmtKind::Expr(e) if !self.tir.entity_ops.contains_key(&e.span) => {
                        match &e.kind {
                            ExprKind::If {
                                cond,
                                negate,
                                then_block,
                                else_block,
                            } => {
                                let c = self.emit_expr(cond);
                                let test = if *negate { format!("!({c})") } else { c };
                                self.push_vars();
                                let t =
                                    self.emit_block_assigning(then_block, target_var, indent + 2);
                                self.pop_vars();
                                if let Some(eb) = else_block {
                                    self.push_vars();
                                    let e_str =
                                        self.emit_block_assigning(eb, target_var, indent + 2);
                                    self.pop_vars();
                                    lines.push(format!(
                                        "{pad}if ({test}) {{\n{t}\n{pad}}} else {{\n{e_str}\n{pad}}}"
                                    ));
                                } else {
                                    lines.push(format!("{pad}if ({test}) {{\n{t}\n{pad}}}"));
                                }
                            }
                            ExprKind::Case {
                                subject,
                                arms,
                                else_block,
                            } => {
                                let subj_ty = self.infer_expr_ty(subject);
                                let subj = self.emit_expr(subject);
                                let mut out = format!("{pad}{{\n{pad}  const __subj = {subj};\n");
                                for (ai, arm) in arms.iter().enumerate() {
                                    let kw = if ai == 0 { "if" } else { "else if" };
                                    let conds: Vec<String> = arm
                                        .patterns
                                        .iter()
                                        .map(|pat| self.emit_pattern_cond("__subj", pat))
                                        .collect();
                                    out.push_str(&format!(
                                        "{pad}  {kw} ({}) {{\n",
                                        conds.join(" || ")
                                    ));
                                    self.push_vars();
                                    if arm.patterns.len() == 1 {
                                        let binds = self.emit_pattern_bindings(
                                            "__subj",
                                            &arm.patterns[0],
                                            &subj_ty,
                                        );
                                        if !binds.is_empty() {
                                            for line in binds.lines() {
                                                out.push_str(&format!("{pad}  {line}\n"));
                                            }
                                        }
                                    }
                                    let body_s = self.emit_block_assigning(
                                        &arm.body,
                                        target_var,
                                        indent + 4,
                                    );
                                    self.pop_vars();
                                    out.push_str(&body_s);
                                    out.push('\n');
                                    out.push_str(&format!("{pad}  }}\n"));
                                }
                                if let Some(eb) = else_block {
                                    out.push_str(&format!("{pad}  else {{\n"));
                                    self.push_vars();
                                    let body_s =
                                        self.emit_block_assigning(eb, target_var, indent + 4);
                                    self.pop_vars();
                                    out.push_str(&body_s);
                                    out.push('\n');
                                    out.push_str(&format!("{pad}  }}\n"));
                                }
                                out.push_str(&format!("{pad}}}"));
                                lines.push(out);
                            }
                            _ => lines.push(format!("{pad}{target_var} = {};", self.emit_expr(e))),
                        }
                    }
                    _ => lines.push(self.emit_stmt(stmt, indent)),
                }
            } else {
                lines.push(self.emit_stmt(stmt, indent));
            }
        }
        lines.join("\n")
    }

    pub fn emit_stmt(&mut self, stmt: &Stmt, indent: usize) -> String {
        let pad = " ".repeat(indent);
        match &stmt.kind {
            StmtKind::Assign {
                target,
                ty: ty_ann,
                op,
                value,
            } => match target {
                AssignTarget::Local(ident) if ident.name == "_" => {
                    let v_js = self.emit_expr(value);
                    format!("{pad}void ({v_js});")
                }
                AssignTarget::Local(ident) => {
                    let already_declared = self.lookup_var_ty(&ident.name).is_some();
                    let resolved_ann = ty_ann.as_ref().map(|t| {
                        let mut dummy = Vec::new();
                        crate::check::resolve_type(self.tir, t, &mut dummy)
                    });
                    if *op == AssignOp::Assign
                        && ident.name != "_"
                        && matches!(value.kind, ExprKind::If { .. } | ExprKind::Case { .. })
                    {
                        let ty = resolved_ann
                            .filter(|t| !t.is_error())
                            .unwrap_or_else(|| self.infer_expr_ty(value));
                        let synth_block = ast::Block {
                            stmts: vec![Stmt {
                                kind: StmtKind::Expr(value.clone()),
                                span: value.span,
                            }],
                            span: value.span,
                        };
                        let assign_js =
                            self.emit_block_assigning(&synth_block, &ident.name, indent);
                        if !already_declared {
                            self.bind_var(&ident.name, ty);
                            format!("{pad}let {};\n{assign_js}", ident.name)
                        } else {
                            assign_js
                        }
                    } else {
                        let v_js = self.emit_expr(value);
                        if !already_declared && *op == AssignOp::Assign {
                            let ty = resolved_ann
                                .filter(|t| !t.is_error())
                                .unwrap_or_else(|| self.infer_expr_ty(value));
                            self.bind_var(&ident.name, ty);
                            let kw = if *self.tir.local_mutated.get(&ident.span).unwrap_or(&false) {
                                "let"
                            } else {
                                "const"
                            };
                            format!("{pad}{kw} {} = {v_js};", ident.name)
                        } else {
                            let rhs = self.emit_compound_rhs(&ident.name, *op, &v_js);
                            format!("{pad}{} = {rhs};", ident.name)
                        }
                    }
                }
                AssignTarget::ResourceField { resource, field } => {
                    let v_js = self.emit_expr(value);
                    let cur = format!("__ctx.store.resources.{}.{}", resource.name, field.name);
                    let rhs = self.emit_compound_rhs(&cur, *op, &v_js);
                    format!(
                        "{pad}__ctx.store.setResourceField({:?}, {:?}, {rhs});",
                        resource.name, field.name
                    )
                }
            },
            StmtKind::Return(opt) => match opt {
                Some(e) => format!("{pad}return {};", self.emit_expr(e)),
                None => format!("{pad}return;"),
            },
            StmtKind::Break => format!("{pad}break;"),
            StmtKind::Next | StmtKind::Continue => format!("{pad}continue;"),
            StmtKind::PostfixIf {
                stmt: inner,
                cond,
                negate,
            } => {
                let c = self.emit_expr(cond);
                let test = if *negate { format!("!({c})") } else { c };
                let body = self.emit_stmt(inner, indent + 2);
                format!("{pad}if ({test}) {{\n{body}\n{pad}}}")
            }
            StmtKind::While { cond, body } => {
                let c = self.emit_expr(cond);
                self.push_vars();
                let b = body
                    .stmts
                    .iter()
                    .map(|s| self.emit_stmt(s, indent + 2))
                    .collect::<Vec<_>>()
                    .join("\n");
                self.pop_vars();
                format!("{pad}while ({c}) {{\n{b}\n{pad}}}")
            }
            StmtKind::Each {
                collection,
                binding,
                body,
                ..
            } => {
                let coll = self.emit_expr(collection);
                let elem_ty = match self.infer_expr_ty(collection) {
                    Ty::List(inner) => *inner,
                    _ => Ty::Error,
                };
                self.push_vars();
                self.bind_var(&binding.name, elem_ty);
                let b = body
                    .stmts
                    .iter()
                    .map(|s| self.emit_stmt(s, indent + 2))
                    .collect::<Vec<_>>()
                    .join("\n");
                self.pop_vars();
                format!(
                    "{pad}for (const {} of {coll}) {{\n{b}\n{pad}}}",
                    binding.name
                )
            }
            StmtKind::Spawn {
                target,
                args,
                scope,
            } => self.emit_spawn_stmt(target, args, scope.as_ref(), indent),
            StmtKind::Update { target, args } => self.emit_update_stmt(target, args, indent),
            StmtKind::Despawn { target } => self.emit_despawn_stmt(target, indent),
            StmtKind::SetComponent {
                component,
                target,
                args,
            } => {
                let c_idx = self.tir.component_by_name[&component.name];
                self.emit_set_component_stmt(c_idx, target, args, indent)
            }
            StmtKind::Remove { item, target } => {
                if let Some(&c_idx) = self.tir.component_by_name.get(&item.name) {
                    self.emit_remove_component_stmt(c_idx, target, indent)
                } else {
                    let t_idx = self.tir.tag_by_name[&item.name];
                    self.emit_remove_tag_stmt(t_idx, target, indent)
                }
            }
            StmtKind::AddTag { tag, target } => {
                let t_idx = self.tir.tag_by_name[&tag.name];
                self.emit_add_tag_stmt(t_idx, target, indent)
            }
            StmtKind::ClearTag { tag } => {
                format!("{pad}__ctx.store.clearLocalTag({:?});", tag.name)
            }
            StmtKind::RunMutation { name, args, .. } => {
                let m_idx = self.tir.mutation_by_name[&name.name];
                let params = self.tir.mutations[m_idx].params.clone();
                let obj = self.emit_named_arg_object(&params, args);
                format!(
                    "{pad}await __ctx.host.dispatchMutation({:?}, {obj});",
                    name.name
                )
            }
            StmtKind::Navigate { target } => {
                let t = self.emit_expr(target);
                format!(
                    "{pad}if (__ctx.inv) __ctx.inv.navigated = true;\n{pad}await __ctx.host.navigate({t});"
                )
            }
            StmtKind::Expr(e) => {
                if let Some(&op) = self.tir.entity_ops.get(&e.span) {
                    return self.emit_entity_op_stmt(op, e, indent);
                }
                if let Some(&map_op) = self.tir.map_mut_ops.get(&e.span)
                    && let ExprKind::MethodCall { target, args, .. } = &e.kind
                    && let ExprKind::Var(vname) = &target.kind
                {
                    return match map_op {
                        MapMutOp::Set => {
                            let k_js = self.emit_expr(&args[0].value);
                            let v_js = self.emit_expr(&args[1].value);
                            format!("{pad}{vname} = {vname}.set({k_js}, {v_js});")
                        }
                        MapMutOp::Remove => {
                            let k_js = self.emit_expr(&args[0].value);
                            format!("{pad}{vname} = {vname}.remove({k_js});")
                        }
                    };
                }
                match &e.kind {
                    ExprKind::If {
                        cond,
                        negate,
                        then_block,
                        else_block,
                    } => {
                        let c = self.emit_expr(cond);
                        let test = if *negate { format!("!({c})") } else { c };
                        self.push_vars();
                        let t = then_block
                            .stmts
                            .iter()
                            .map(|s| self.emit_stmt(s, indent + 2))
                            .collect::<Vec<_>>()
                            .join("\n");
                        self.pop_vars();
                        if let Some(eb) = else_block {
                            self.push_vars();
                            let e_str = eb
                                .stmts
                                .iter()
                                .map(|s| self.emit_stmt(s, indent + 2))
                                .collect::<Vec<_>>()
                                .join("\n");
                            self.pop_vars();
                            format!("{pad}if ({test}) {{\n{t}\n{pad}}} else {{\n{e_str}\n{pad}}}")
                        } else {
                            format!("{pad}if ({test}) {{\n{t}\n{pad}}}")
                        }
                    }
                    ExprKind::Case {
                        subject,
                        arms,
                        else_block,
                    } => {
                        let subj_ty = self.infer_expr_ty(subject);
                        let subj = self.emit_expr(subject);
                        let mut out = format!("{pad}{{\n{pad}  const __subj = {subj};\n");
                        for (i, arm) in arms.iter().enumerate() {
                            let kw = if i == 0 { "if" } else { "else if" };
                            let conds: Vec<String> = arm
                                .patterns
                                .iter()
                                .map(|pat| self.emit_pattern_cond("__subj", pat))
                                .collect();
                            out.push_str(&format!("{pad}  {kw} ({}) {{\n", conds.join(" || ")));
                            self.push_vars();
                            if arm.patterns.len() == 1 {
                                out.push_str(&self.emit_pattern_bindings(
                                    "__subj",
                                    &arm.patterns[0],
                                    &subj_ty,
                                ));
                            }
                            for s in &arm.body.stmts {
                                out.push_str(&self.emit_stmt(s, indent + 4));
                                out.push('\n');
                            }
                            self.pop_vars();
                            out.push_str(&format!("{pad}  }}\n"));
                        }
                        if let Some(eb) = else_block {
                            out.push_str(&format!("{pad}  else {{\n"));
                            self.push_vars();
                            for s in &eb.stmts {
                                out.push_str(&self.emit_stmt(s, indent + 4));
                                out.push('\n');
                            }
                            self.pop_vars();
                            out.push_str(&format!("{pad}  }}\n"));
                        }
                        out.push_str(&format!("{pad}}}"));
                        out
                    }
                    ExprKind::Each {
                        collection,
                        binding,
                        body,
                        ..
                    } => {
                        let coll = self.emit_expr(collection);
                        let elem_ty = match self.infer_expr_ty(collection) {
                            Ty::List(inner) => *inner,
                            _ => Ty::Error,
                        };
                        self.push_vars();
                        self.bind_var(&binding.name, elem_ty);
                        let b = body
                            .stmts
                            .iter()
                            .map(|s| self.emit_stmt(s, indent + 2))
                            .collect::<Vec<_>>()
                            .join("\n");
                        self.pop_vars();
                        format!(
                            "{pad}for (const {} of {coll}) {{\n{b}\n{pad}}}",
                            binding.name
                        )
                    }
                    _ => format!("{pad}{};", self.emit_expr(e)),
                }
            }
            StmtKind::Element { .. } | StmtKind::Every { .. } => String::new(),
        }
    }

    fn emit_entity_op_stmt(&mut self, op: EntityOp, expr: &Expr, indent: usize) -> String {
        let pad = " ".repeat(indent);
        match op {
            EntityOp::Update { .. } => {
                if let ExprKind::MethodCall { target, args, .. } = &expr.kind {
                    self.emit_update_stmt(target, args, indent)
                } else {
                    format!("{pad}/* update */")
                }
            }
            EntityOp::Despawn { .. } => match &expr.kind {
                ExprKind::Field { target, .. } | ExprKind::MethodCall { target, .. } => {
                    self.emit_despawn_stmt(target, indent)
                }
                _ => format!("{pad}/* despawn */"),
            },
            EntityOp::AddTag { tag_idx } => {
                if let ExprKind::MethodCall { target, .. } = &expr.kind {
                    self.emit_add_tag_stmt(tag_idx, target, indent)
                } else {
                    format!("{pad}/* add tag */")
                }
            }
            EntityOp::AddComponent { comp_idx } => {
                if let ExprKind::MethodCall { target, args, .. } = &expr.kind
                    && let Some(arg0) = args.first()
                {
                    let comp_args = match &arg0.value.kind {
                        ExprKind::Call { args: cargs, .. } => cargs.as_slice(),
                        _ => &[],
                    };
                    self.emit_set_component_stmt(comp_idx, target, comp_args, indent)
                } else {
                    format!("{pad}/* add component */")
                }
            }
            EntityOp::RemoveComponent { comp_idx } => {
                if let ExprKind::MethodCall { target, .. } = &expr.kind {
                    self.emit_remove_component_stmt(comp_idx, target, indent)
                } else {
                    format!("{pad}/* remove component */")
                }
            }
            EntityOp::RemoveTag { tag_idx } => {
                if let ExprKind::MethodCall { target, .. } = &expr.kind {
                    self.emit_remove_tag_stmt(tag_idx, target, indent)
                } else {
                    format!("{pad}/* remove tag */")
                }
            }
            EntityOp::ClearClientTag { tag_idx } => {
                let tname = &self.tir.tags[tag_idx].name;
                format!("{pad}__ctx.store.clearLocalTag({tname:?});")
            }
        }
    }

    fn emit_compound_rhs(&self, lhs: &str, op: AssignOp, rhs: &str) -> String {
        match op {
            AssignOp::Assign => rhs.to_string(),
            AssignOp::AddAssign => format!("intAdd({lhs}, {rhs})"),
            AssignOp::SubAssign => format!("intSub({lhs}, {rhs})"),
            AssignOp::MulAssign => format!("intMul({lhs}, {rhs})"),
            AssignOp::DivAssign => format!("intDiv({lhs}, {rhs})"),
            AssignOp::RemAssign => format!("intRem({lhs}, {rhs})"),
        }
    }

    fn emit_named_arg_object(&mut self, params: &[(String, Ty)], args: &[CallArg]) -> String {
        let mut pairs = Vec::new();
        for (i, arg) in args.iter().enumerate() {
            let key = arg
                .name
                .as_ref()
                .map(|k| k.name.clone())
                .unwrap_or_else(|| params[i].0.clone());
            let mut val = self.emit_expr(&arg.value);
            if let Some((_, pty)) = params.iter().find(|(n, _)| n == &key)
                && matches!(pty, Ty::Scope(_) | Ty::Entity(_) | Ty::Id(_))
            {
                val = format!("idOf({val})");
            }
            pairs.push(format!("{key}: {val}"));
        }
        format!("{{ {} }}", pairs.join(", "))
    }

    fn sql_bind_expr(ty: &Ty, v_js: &str) -> String {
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

    fn emit_spawn_stmt(
        &mut self,
        target: &ast::Ident,
        args: &[CallArg],
        scope_expr: Option<&Expr>,
        indent: usize,
    ) -> String {
        let pad = " ".repeat(indent);
        let tname = &target.name;
        let sql_tbl = sql_table_name(tname);
        let (cols, is_scoped) = if let Some(&s_idx) = self.tir.scope_by_name.get(tname) {
            (self.tir.scopes[s_idx].columns.clone(), false)
        } else {
            let e_idx = self.tir.entity_by_name[tname];
            (
                self.tir.entities[e_idx].columns.clone(),
                self.tir.entities[e_idx].scope.is_some(),
            )
        };

        let mut arg_map: BTreeMap<String, String> = BTreeMap::new();
        for arg in args {
            if let Some(k) = &arg.name {
                arg_map.insert(k.name.clone(), self.emit_expr(&arg.value));
            }
        }

        let mut col_names = vec!["id".to_string()];
        let mut col_vals = vec![format!("idOf({})", arg_map["id"])];
        let mut obj_fields = vec![format!("id: idOf({})", arg_map["id"])];

        if is_scoped {
            let sc_raw = if let Some(se) = scope_expr {
                self.emit_expr(se)
            } else {
                arg_map
                    .get("scope")
                    .cloned()
                    .unwrap_or_else(|| "null".into())
            };
            let sc_val = format!("idOf({sc_raw})");
            col_names.push("_scope".into());
            col_vals.push(sc_val.clone());
            obj_fields.push(format!("_scope: {sc_val}"));
        }

        for col in &cols {
            let (raw_js, sql_js) = if col.modifier == ColumnModifier::Stamped {
                ("__host.instant".to_string(), "__host.instant".to_string())
            } else if let Some(v) = arg_map.get(&col.name) {
                (v.clone(), Self::sql_bind_expr(&col.ty, v))
            } else if let Some(def_e) = self.find_column_default(tname, &col.name) {
                let dv = self.emit_expr(&def_e);
                let sv = Self::sql_bind_expr(&col.ty, &dv);
                (dv, sv)
            } else {
                ("null".to_string(), "null".to_string())
            };
            col_names.push(col.name.clone());
            col_vals.push(sql_js);
            // Keep policy row object bools as JS booleans.
            let obj_val = match &col.ty {
                Ty::Scope(_) | Ty::Entity(_) | Ty::Id(_) => format!("idOf({raw_js})"),
                _ => raw_js,
            };
            obj_fields.push(format!("{}: {obj_val}", col.name));
        }

        let placeholders = vec!["?"; col_names.len()].join(", ");
        let insert_sql = format!(
            "INSERT INTO {sql_tbl}({}) VALUES ({placeholders})",
            col_names.join(", ")
        );

        if self.in_server_action {
            format!(
                "{pad}{{\n{pad}  __ensureTx();\n{pad}  __host.sql.run({insert_sql:?}, [{}]);\n{pad}}}",
                col_vals.join(", ")
            )
        } else {
            format!(
                "{pad}{{\n{pad}  const __newRow = {{ __noon_table: {tname:?}, {} }};\n{pad}  if (!policy_{tname}(__host, __viewer, \"insert\", __newRow)) throw new __NoonDenied();\n{pad}  __host.sql.run({insert_sql:?}, [{}]);\n{pad}}}",
                obj_fields.join(", "),
                col_vals.join(", ")
            )
        }
    }

    fn emit_update_stmt(&mut self, target: &Expr, args: &[CallArg], indent: usize) -> String {
        let pad = " ".repeat(indent);
        let t_ty = self.infer_expr_ty(target);
        let tref = match t_ty {
            Ty::Scope(i) => TableRef::Scope(i),
            Ty::Entity(i) => TableRef::Entity(i),
            Ty::Id(t) => t,
            _ => return format!("{pad}/* update unresolved */"),
        };
        let tname = self.tir.table_name(tref).to_string();
        let sql_tbl = sql_table_name(&tname);
        let cols = self.tir.table_columns(tref).to_vec();
        let target_js = self.emit_expr(target);

        let mut set_clauses = Vec::new();
        let mut set_vals = Vec::new();
        let mut patch_fields = Vec::new();

        for arg in args {
            if let Some(k) = &arg.name {
                let raw_v = self.emit_expr(&arg.value);
                let sql_v = if let Some(col) = cols.iter().find(|c| c.name == k.name) {
                    Self::sql_bind_expr(&col.ty, &raw_v)
                } else {
                    raw_v.clone()
                };
                set_clauses.push(format!("{} = ?", k.name));
                set_vals.push(sql_v);
                patch_fields.push(format!("{}: {raw_v}", k.name));
            }
        }
        // Sets every `stamped` column on the table to the transaction instant.
        for col in &cols {
            if col.modifier == ColumnModifier::Stamped {
                set_clauses.push(format!("{} = ?", col.name));
                set_vals.push("__host.instant".into());
                patch_fields.push(format!("{}: __host.instant", col.name));
            }
        }

        let update_sql = format!(
            "UPDATE {sql_tbl} SET {} WHERE id = ?",
            set_clauses.join(", ")
        );

        if self.in_server_action {
            format!(
                "{pad}{{\n{pad}  __ensureTx();\n{pad}  const __cur = __srvGetRow(__host, {sql_tbl:?}, {tname:?}, idOf({target_js}));\n{pad}  if (!__cur) throw new __NoonNotFound();\n{pad}  __host.sql.run({update_sql:?}, [{}, __cur.id]);\n{pad}}}",
                set_vals.join(", ")
            )
        } else {
            format!(
                "{pad}{{\n{pad}  const __cur = __srvGetRow(__host, {sql_tbl:?}, {tname:?}, idOf({target_js}));\n{pad}  if (!__cur || !policy_{tname}(__host, __viewer, \"read\", __cur)) throw new __NoonNotFound();\n{pad}  if (!policy_{tname}(__host, __viewer, \"update\", __cur)) throw new __NoonDenied();\n{pad}  const __next = {{ ...__cur, {} }};\n{pad}  if (!policy_{tname}(__host, __viewer, \"update\", __next)) throw new __NoonDenied();\n{pad}  __host.sql.run({update_sql:?}, [{}, __cur.id]);\n{pad}}}",
                patch_fields.join(", "),
                set_vals.join(", ")
            )
        }
    }

    fn emit_despawn_stmt(&mut self, target: &Expr, indent: usize) -> String {
        let pad = " ".repeat(indent);
        let t_ty = self.infer_expr_ty(target);
        let tref = match t_ty {
            Ty::Scope(i) => TableRef::Scope(i),
            Ty::Entity(i) => TableRef::Entity(i),
            Ty::Id(t) => t,
            _ => return format!("{pad}/* despawn unresolved */"),
        };
        let tname = self.tir.table_name(tref).to_string();
        let sql_tbl = sql_table_name(&tname);
        let target_js = self.emit_expr(target);
        let del_sql = format!("DELETE FROM {sql_tbl} WHERE id = ?");

        if self.in_server_action {
            format!(
                "{pad}{{\n{pad}  __ensureTx();\n{pad}  const __cur = __srvGetRow(__host, {sql_tbl:?}, {tname:?}, idOf({target_js}));\n{pad}  if (!__cur) throw new __NoonNotFound();\n{pad}  __host.sql.run({del_sql:?}, [__cur.id]);\n{pad}}}"
            )
        } else {
            format!(
                "{pad}{{\n{pad}  const __cur = __srvGetRow(__host, {sql_tbl:?}, {tname:?}, idOf({target_js}));\n{pad}  if (!__cur || !policy_{tname}(__host, __viewer, \"read\", __cur)) throw new __NoonNotFound();\n{pad}  if (!policy_{tname}(__host, __viewer, \"delete\", __cur)) throw new __NoonDenied();\n{pad}  __host.sql.run({del_sql:?}, [__cur.id]);\n{pad}}}"
            )
        }
    }

    fn emit_set_component_stmt(
        &mut self,
        c_idx: usize,
        target: &Expr,
        args: &[CallArg],
        indent: usize,
    ) -> String {
        let pad = " ".repeat(indent);
        let comp_name = self.tir.components[c_idx].name.clone();
        let comp_sql = sql_table_name(&comp_name);
        let cols = self.tir.components[c_idx].columns.clone();
        let target_ref = self.tir.components[c_idx].target;
        let target_name = self.tir.table_name(target_ref).to_string();
        let target_sql = sql_table_name(&target_name);
        let target_js = self.emit_expr(target);

        let mut arg_map: BTreeMap<String, String> = BTreeMap::new();
        for arg in args {
            if let Some(k) = &arg.name {
                arg_map.insert(k.name.clone(), self.emit_expr(&arg.value));
            }
        }
        let mut col_names = vec!["entity_id".to_string()];
        let mut col_vals = vec!["__tRow.id".to_string()];
        let mut obj_fields = vec!["entity_id: __tRow.id".to_string()];
        let mut upserts = Vec::new();
        for col in &cols {
            let (raw_js, sql_js) = if col.modifier == ColumnModifier::Stamped {
                ("__host.instant".to_string(), "__host.instant".to_string())
            } else if let Some(v) = arg_map.get(&col.name) {
                (v.clone(), Self::sql_bind_expr(&col.ty, v))
            } else if let Some(def_e) = self.find_column_default(&comp_name, &col.name) {
                let dv = self.emit_expr(&def_e);
                let sv = Self::sql_bind_expr(&col.ty, &dv);
                (dv, sv)
            } else {
                ("null".to_string(), "null".to_string())
            };
            col_names.push(col.name.clone());
            col_vals.push(sql_js);
            obj_fields.push(format!("{}: {raw_js}", col.name));
            upserts.push(format!("{0} = excluded.{0}", col.name));
        }
        let placeholders = vec!["?"; col_names.len()].join(", ");
        let sql = if upserts.is_empty() {
            format!(
                "INSERT OR IGNORE INTO {comp_sql}({}) VALUES ({placeholders})",
                col_names.join(", ")
            )
        } else {
            format!(
                "INSERT INTO {comp_sql}({}) VALUES ({placeholders}) ON CONFLICT(entity_id) DO UPDATE SET {}",
                col_names.join(", "),
                upserts.join(", ")
            )
        };

        if self.in_server_action {
            format!(
                "{pad}{{\n{pad}  __ensureTx();\n{pad}  const __tRow = __srvGetRow(__host, {target_sql:?}, {target_name:?}, idOf({target_js}));\n{pad}  if (!__tRow) throw new __NoonNotFound();\n{pad}  __host.sql.run({sql:?}, [{}]);\n{pad}}}",
                col_vals.join(", ")
            )
        } else {
            format!(
                "{pad}{{\n{pad}  const __tRow = __srvGetRow(__host, {target_sql:?}, {target_name:?}, idOf({target_js}));\n{pad}  if (!__tRow || !policy_{target_name}(__host, __viewer, \"read\", __tRow)) throw new __NoonNotFound();\n{pad}  const __existing = __srvGetComp(__host, {comp_sql:?}, {comp_name:?}, __tRow.id);\n{pad}  const __cRow = {{ {} }};\n{pad}  const __act = __existing ? \"update\" : \"insert\";\n{pad}  if (!policy_{comp_name}(__host, __viewer, __act, __tRow.id, __cRow)) throw new __NoonDenied();\n{pad}  __host.sql.run({sql:?}, [{}]);\n{pad}}}",
                obj_fields.join(", "),
                col_vals.join(", ")
            )
        }
    }

    fn emit_remove_component_stmt(&mut self, c_idx: usize, target: &Expr, indent: usize) -> String {
        let pad = " ".repeat(indent);
        let comp_name = self.tir.components[c_idx].name.clone();
        let comp_sql = sql_table_name(&comp_name);
        let target_ref = self.tir.components[c_idx].target;
        let target_name = self.tir.table_name(target_ref).to_string();
        let target_sql = sql_table_name(&target_name);
        let target_js = self.emit_expr(target);
        let del_sql = format!("DELETE FROM {comp_sql} WHERE entity_id = ?");
        if self.in_server_action {
            format!(
                "{pad}{{\n{pad}  __ensureTx();\n{pad}  const __tRow = __srvGetRow(__host, {target_sql:?}, {target_name:?}, idOf({target_js}));\n{pad}  if (!__tRow) throw new __NoonNotFound();\n{pad}  __host.sql.run({del_sql:?}, [__tRow.id]);\n{pad}}}"
            )
        } else {
            format!(
                "{pad}{{\n{pad}  const __tRow = __srvGetRow(__host, {target_sql:?}, {target_name:?}, idOf({target_js}));\n{pad}  if (!__tRow || !policy_{target_name}(__host, __viewer, \"read\", __tRow)) throw new __NoonNotFound();\n{pad}  const __existing = __srvGetComp(__host, {comp_sql:?}, {comp_name:?}, __tRow.id);\n{pad}  if (!__existing) {{\n{pad}    if (!policy_{target_name}(__host, __viewer, \"update\", __tRow)) throw new __NoonDenied();\n{pad}  }} else {{\n{pad}    if (!policy_{comp_name}(__host, __viewer, \"delete\", __tRow.id, __existing)) throw new __NoonDenied();\n{pad}    __host.sql.run({del_sql:?}, [__tRow.id]);\n{pad}  }}\n{pad}}}"
            )
        }
    }

    fn emit_remove_tag_stmt(&mut self, t_idx: usize, target: &Expr, indent: usize) -> String {
        let pad = " ".repeat(indent);
        let tag_name = self.tir.tags[t_idx].name.clone();
        let target_js = self.emit_expr(target);
        if self.tir.tags[t_idx].tier == TagTier::Client {
            return format!("{pad}__ctx.store.removeLocalTag({tag_name:?}, idOf({target_js}));");
        }
        let tag_sql = sql_table_name(&tag_name);
        let target_ref = self.tir.tags[t_idx].target;
        let target_name = self.tir.table_name(target_ref).to_string();
        let target_sql = sql_table_name(&target_name);
        let del_sql = format!("DELETE FROM {tag_sql} WHERE entity_id = ?");
        if self.in_server_action {
            format!(
                "{pad}{{\n{pad}  __ensureTx();\n{pad}  const __tRow = __srvGetRow(__host, {target_sql:?}, {target_name:?}, idOf({target_js}));\n{pad}  if (!__tRow) throw new __NoonNotFound();\n{pad}  __host.sql.run({del_sql:?}, [__tRow.id]);\n{pad}}}"
            )
        } else {
            format!(
                "{pad}{{\n{pad}  const __tRow = __srvGetRow(__host, {target_sql:?}, {target_name:?}, idOf({target_js}));\n{pad}  if (!__tRow || !policy_{target_name}(__host, __viewer, \"read\", __tRow)) throw new __NoonNotFound();\n{pad}  if (!policy_{tag_name}(__host, __viewer, \"delete\", __tRow.id, __tRow)) throw new __NoonDenied();\n{pad}  __host.sql.run({del_sql:?}, [__tRow.id]);\n{pad}}}"
            )
        }
    }

    fn emit_add_tag_stmt(&mut self, t_idx: usize, target: &Expr, indent: usize) -> String {
        let pad = " ".repeat(indent);
        let tag_name = self.tir.tags[t_idx].name.clone();
        let target_js = self.emit_expr(target);
        if self.tir.tags[t_idx].tier == TagTier::Client {
            return format!("{pad}__ctx.store.addLocalTag({tag_name:?}, idOf({target_js}));");
        }
        let tag_sql = sql_table_name(&tag_name);
        let target_ref = self.tir.tags[t_idx].target;
        let target_name = self.tir.table_name(target_ref).to_string();
        let target_sql = sql_table_name(&target_name);
        let ins_sql = format!("INSERT OR IGNORE INTO {tag_sql}(entity_id) VALUES (?)");
        if self.in_server_action {
            format!(
                "{pad}{{\n{pad}  __ensureTx();\n{pad}  const __tRow = __srvGetRow(__host, {target_sql:?}, {target_name:?}, idOf({target_js}));\n{pad}  if (!__tRow) throw new __NoonNotFound();\n{pad}  __host.sql.run({ins_sql:?}, [__tRow.id]);\n{pad}}}"
            )
        } else {
            format!(
                "{pad}{{\n{pad}  const __tRow = __srvGetRow(__host, {target_sql:?}, {target_name:?}, idOf({target_js}));\n{pad}  if (!__tRow || !policy_{target_name}(__host, __viewer, \"read\", __tRow)) throw new __NoonNotFound();\n{pad}  if (!policy_{tag_name}(__host, __viewer, \"insert\", __tRow.id, __tRow)) throw new __NoonDenied();\n{pad}  __host.sql.run({ins_sql:?}, [__tRow.id]);\n{pad}}}"
            )
        }
    }

    fn find_column_default(&self, table_name: &str, col_name: &str) -> Option<Expr> {
        for item in &self.tir.ast.items {
            match &item.kind {
                ast::ItemKind::Scope(s) if s.name.name == table_name => {
                    return s
                        .columns
                        .iter()
                        .find(|c| c.name.name == col_name)
                        .and_then(|c| c.default.clone());
                }
                ast::ItemKind::Entity(e) if e.name.name == table_name => {
                    return e
                        .columns
                        .iter()
                        .find(|c| c.name.name == col_name)
                        .and_then(|c| c.default.clone());
                }
                ast::ItemKind::Component(c) if c.name.name == table_name => {
                    return c
                        .columns
                        .iter()
                        .find(|col| col.name.name == col_name)
                        .and_then(|col| col.default.clone());
                }
                _ => {}
            }
        }
        None
    }

    pub fn emit_expr(&mut self, expr: &Expr) -> String {
        if let Some(rq) = self.tir.relational_queries.get(&expr.span).cloned() {
            return self.emit_server_relational_query(&rq);
        }

        match &expr.kind {
            ExprKind::Int(n) => format!("{n}"),
            ExprKind::Float(f) => {
                if *f == 0.0 {
                    "0".to_string()
                } else {
                    format!("{f}")
                }
            }
            ExprKind::Bool(b) => if *b { "true" } else { "false" }.to_string(),
            ExprKind::Str(parts) => {
                if parts.is_empty() {
                    return "\"\"".to_string();
                }
                if parts.len() == 1
                    && let ast::StrPart::Lit(s) = &parts[0]
                {
                    return format!("{s:?}");
                }
                let pieces: Vec<String> = parts
                    .iter()
                    .map(|p| match p {
                        ast::StrPart::Lit(s) => format!("{s:?}"),
                        ast::StrPart::Expr(e, _) => self.emit_to_s_expr(e),
                    })
                    .collect();
                format!("({})", pieces.join(" + "))
            }
            ExprKind::List(items) => {
                let xs: Vec<String> = items.iter().map(|e| self.emit_expr(e)).collect();
                format!("[{}]", xs.join(", "))
            }
            ExprKind::NamedTuple(fields) => {
                let fs: Vec<String> = fields
                    .iter()
                    .map(|(n, e)| format!("{}: {}", n.name, self.emit_expr(e)))
                    .collect();
                format!("({{ {} }})", fs.join(", "))
            }
            ExprKind::Var(name) => {
                if let Some(&d_idx) = self.tir.zero_arg_def_calls.get(&expr.span) {
                    let jn = js_ident(name);
                    if self.tir.defs[d_idx].client {
                        format!("(await fn_{jn}(__ctx))")
                    } else if self.side == EmitSide::Server && !self.in_view_or_compute {
                        format!("srvfn_{jn}(__host)")
                    } else {
                        format!("fn_{jn}()")
                    }
                } else if self.tir.zero_arg_predicate_calls.contains_key(&expr.span) {
                    format!("pred_{}(__host)", js_ident(name))
                } else if matches!(self.lookup_var_ty(name), Some(Ty::Map(_, _))) {
                    format!("shareMap({name})")
                } else {
                    name.clone()
                }
            }
            ExprKind::Const(name) => {
                if let Some(&c_idx) = self.tir.const_by_name.get(name)
                    && matches!(self.tir.consts[c_idx].ty, Ty::Map(_, _))
                {
                    format!("shareMap({name})")
                } else {
                    name.clone()
                }
            }
            ExprKind::TypeRef(name) => {
                if self.tir.zero_arg_derive_calls.contains_key(&expr.span) {
                    if self.side == EmitSide::Server && !self.in_view_or_compute {
                        return format!("srv_derive_{name}(__host, __viewer)");
                    }
                    return format!("derive_{name}(__store)");
                }
                if self.tir.query_by_name.contains_key(name) {
                    if self.side == EmitSide::Server && !self.in_view_or_compute {
                        return format!("srv_query_{name}(__host, __viewer)");
                    }
                    return format!("query_{name}(__store)");
                }
                match name.as_str() {
                    "None" | "Unit" => "null".to_string(),
                    _ => name.clone(),
                }
            }
            ExprKind::EnumVariant {
                enum_name,
                variant,
                args,
                ..
            } => {
                if enum_name.name == "Stamped" {
                    return match variant.name.as_str() {
                        "Pending" => "({ __tag: \"Pending\" })".to_string(),
                        "Confirmed" => format!(
                            "({{ __tag: \"Confirmed\", value: {} }})",
                            self.emit_expr(&args[0].value)
                        ),
                        _ => "null".to_string(),
                    };
                }
                if self.unit_enums.contains(&enum_name.name) {
                    return format!("{:?}", variant.name);
                }
                let fs = self.emit_enum_variant_fields(&enum_name.name, &variant.name, args);
                if fs.is_empty() {
                    format!("({{ __tag: {:?} }})", variant.name)
                } else {
                    format!("({{ __tag: {:?}, {} }})", variant.name, fs.join(", "))
                }
            }
            ExprKind::Ternary {
                cond,
                then_expr,
                else_expr,
            } => {
                let c = self.emit_expr(cond);
                let t = self.emit_expr(then_expr);
                let e = self.emit_expr(else_expr);
                format!("(({c}) ? ({t}) : ({e}))")
            }
            ExprKind::Unary { op, expr: inner } => {
                let sub = self.emit_expr(inner);
                match op {
                    UnaryOp::Not => format!("!({sub})"),
                    UnaryOp::Neg => {
                        if self.infer_expr_ty(inner) == Ty::Float {
                            format!("floatCanon(-({sub}))")
                        } else {
                            format!("intNeg({sub})")
                        }
                    }
                }
            }
            ExprKind::Binary { op, left, right } => {
                let lt = self.infer_expr_ty(left);
                let l = self.emit_expr(left);
                let r = self.emit_expr(right);
                match op {
                    BinaryOp::Add => {
                        if lt == Ty::Float {
                            format!("floatCanon(({l}) + ({r}))")
                        } else {
                            format!("intAdd({l}, {r})")
                        }
                    }
                    BinaryOp::Sub => {
                        if lt == Ty::Float {
                            format!("floatCanon(({l}) - ({r}))")
                        } else {
                            format!("intSub({l}, {r})")
                        }
                    }
                    BinaryOp::Mul => {
                        if lt == Ty::Float {
                            format!("floatCanon(({l}) * ({r}))")
                        } else {
                            format!("intMul({l}, {r})")
                        }
                    }
                    BinaryOp::Div => {
                        if lt == Ty::Float {
                            format!("floatCanon(({l}) / ({r}))")
                        } else {
                            format!("intDiv({l}, {r})")
                        }
                    }
                    BinaryOp::Rem => {
                        if lt == Ty::Float {
                            format!("floatCanon(({l}) % ({r}))")
                        } else {
                            format!("intRem({l}, {r})")
                        }
                    }
                    BinaryOp::Lt => {
                        if matches!(lt, Ty::String | Ty::OrderKey) {
                            format!("(strCmp({l}, {r}) < 0)")
                        } else {
                            format!("(({l}) < ({r}))")
                        }
                    }
                    BinaryOp::Le => {
                        if matches!(lt, Ty::String | Ty::OrderKey) {
                            format!("(strCmp({l}, {r}) <= 0)")
                        } else {
                            format!("(({l}) <= ({r}))")
                        }
                    }
                    BinaryOp::Gt => {
                        if matches!(lt, Ty::String | Ty::OrderKey) {
                            format!("(strCmp({l}, {r}) > 0)")
                        } else {
                            format!("(({l}) > ({r}))")
                        }
                    }
                    BinaryOp::Ge => {
                        if matches!(lt, Ty::String | Ty::OrderKey) {
                            format!("(strCmp({l}, {r}) >= 0)")
                        } else {
                            format!("(({l}) >= ({r}))")
                        }
                    }
                    BinaryOp::Eq => format!("deepEq({l}, {r})"),
                    BinaryOp::Ne => format!("!deepEq({l}, {r})"),
                    BinaryOp::And => format!("(({l}) && ({r}))"),
                    BinaryOp::Or => format!("(({l}) || ({r}))"),
                }
            }
            ExprKind::Field { target, field } => {
                if let ExprKind::TypeRef(type_name) = &target.kind {
                    match (type_name.as_str(), field.name.as_str()) {
                        ("Id", "new") => {
                            return if self.in_server_action {
                                "newUuidV7(__host, __host.instant)".to_string()
                            } else {
                                "newUuidV7(__ctx.host, __ctx.instant)".to_string()
                            };
                        }
                        ("Instant", "now") => {
                            return if self.in_server_action {
                                "__host.instant".to_string()
                            } else {
                                "__ctx.instant".to_string()
                            };
                        }
                        ("OrderKey", "first") => return "OrderKey.first()".to_string(),
                        ("Map", "empty") => {
                            let kk = self
                                .tir
                                .map_key_kinds
                                .get(&expr.span)
                                .copied()
                                .unwrap_or("str");
                            return format!("NoonMap.empty({kk:?})");
                        }
                        ("Viewer", "current") => {
                            return if self.side == EmitSide::Server && !self.in_view_or_compute {
                                "(__viewer ? __viewer.user : null)".to_string()
                            } else {
                                "__store.getViewer()".to_string()
                            };
                        }
                        ("Session", "revoke") => return "__sessionRevoke()".to_string(),
                        ("Routes", view_name) => return format!("Routes.{view_name}()"),
                        _ => {}
                    }
                    if field.name == "pending?"
                        && self.tir.server_action_by_name.contains_key(type_name)
                    {
                        return format!("__store.isActionPending({type_name:?})");
                    }
                    if self.tir.client_resource_by_name.contains_key(type_name) {
                        return format!("__store.resources.{type_name}.{}", field.name);
                    }
                    if self.unit_enums.contains(type_name) {
                        return format!("{:?}", field.name);
                    }
                    if self.tir.enum_by_name.contains_key(type_name) {
                        return format!("({{ __tag: {:?} }})", field.name);
                    }
                }

                let t_ty = self.infer_expr_ty(target);
                if matches!(t_ty, Ty::Map(_, _)) {
                    let recv = self.emit_map_receiver(target);
                    match field.name.as_str() {
                        "length" => return format!("({recv}).length"),
                        "keys" => return format!("({recv}).keys()"),
                        "values" => return format!("({recv}).values()"),
                        "entries" => return format!("({recv}).entries()"),
                        _ => {}
                    }
                }
                let t_js = self.emit_expr(target);

                // FK `.id` fix: always emit `idOf(<target>)` for `Entity` or `Scope` targets
                // so both hydrated rows and raw UUID FK strings yield `Id<T>`.
                if field.name == "id" && matches!(t_ty, Ty::Entity(_) | Ty::Scope(_)) {
                    return format!("idOf({t_js})");
                }

                match field.name.as_str() {
                    "length" | "len" => {
                        return match t_ty {
                            Ty::String => format!("strLen({t_js})"),
                            _ => format!("({t_js}).length"),
                        };
                    }
                    "trim" => return format!("strTrim({t_js})"),
                    "to_lower" => {
                        self.uses_case_table = true;
                        return format!("__NOON_CASE.lower({t_js})");
                    }
                    "to_upper" => {
                        self.uses_case_table = true;
                        return format!("__NOON_CASE.upper({t_js})");
                    }
                    "parse_int" => return format!("parseIntStrict({t_js})"),
                    "parse_float" => return format!("parseFloatStrict({t_js})"),
                    "first" if matches!(t_ty, Ty::List(_)) => return format!("listFirst({t_js})"),
                    "last" if matches!(t_ty, Ty::List(_)) => return format!("listLast({t_js})"),
                    "abs" if t_ty == Ty::Int => return format!("intAbs({t_js})"),
                    "abs" if t_ty == Ty::Float => return format!("floatAbs({t_js})"),
                    "to_i" => return format!("floatToInt({t_js})"),
                    "to_f" => return format!("floatCanon({t_js})"),
                    "to_s" => return self.emit_to_s_expr(target),
                    "floor" => return format!("floatFloor({t_js})"),
                    "ceil" => return format!("floatCeil({t_js})"),
                    "round" => return format!("floatRound({t_js})"),
                    "to_ms" => return format!("({t_js})"),
                    "scope" => return format!("({t_js})._scope"),
                    _ => {}
                }

                if t_ty == Ty::Viewer && field.name != "id" {
                    return format!("({t_js}).user.{}", field.name);
                }

                // Check if this field is a `stamped` column in view/compute context -> Stamped<T>!
                if self.in_view_or_compute
                    && let Some(col) = self.find_col_for_ty(&t_ty, &field.name)
                    && col.modifier == ColumnModifier::Stamped
                {
                    return format!(
                        "(({t_js}).{0} != null ? {{ __tag: \"Confirmed\", value: ({t_js}).{0} }} : {{ __tag: \"Pending\" }})",
                        field.name
                    );
                }
                let field_access = format!("({t_js}).{}", field.name);
                if matches!(self.infer_expr_ty(expr), Ty::Map(_, _)) {
                    format!("shareMap({field_access})")
                } else {
                    field_access
                }
            }
            ExprKind::MethodCall {
                target,
                method,
                args,
                ..
            } => self.emit_method_call(target, method, args, expr.span),
            ExprKind::Call { callee, args, .. } => self.emit_call(callee, args),
            ExprKind::CallAction { name, args, .. } => {
                let a_idx = self.tir.server_action_by_name[&name.name];
                let params = self.tir.server_actions[a_idx].params.clone();
                let ret_ty = self.tir.server_actions[a_idx].ret.clone();
                let obj = self.emit_named_arg_object(&params, args);
                let call = format!(
                    "(await __ctx.host.dispatchAction({:?}, {obj}, __ctx.inv))",
                    name.name
                );
                if self.ty_contains_map(&ret_ty) {
                    let spec = self.emit_ty_spec(&ret_ty);
                    format!("hydrateWireVal({call}, {spec})")
                } else {
                    call
                }
            }
            ExprKind::Ensure { target, args } => self.emit_ensure_expr(target, args, expr.span),
            ExprKind::Apply { name, args, .. } => self.emit_apply_expr(name, args),
            ExprKind::Index { target, index } => {
                let idx_js = format!(
                    "listGet({}, {})",
                    self.emit_expr(target),
                    self.emit_expr(index)
                );
                if matches!(self.infer_expr_ty(expr), Ty::Map(_, _)) {
                    format!("shareMap({idx_js})")
                } else {
                    idx_js
                }
            }
            ExprKind::If {
                cond,
                negate,
                then_block,
                else_block,
            } => {
                let c = self.emit_expr(cond);
                let test = if *negate { format!("!({c})") } else { c };
                let needs_async = self.block_contains_await(then_block)
                    || else_block
                        .as_ref()
                        .is_some_and(|eb| self.block_contains_await(eb));
                self.push_vars();
                let t = self.emit_block_returning(then_block, true);
                self.pop_vars();
                let e = if let Some(eb) = else_block {
                    self.push_vars();
                    let s = self.emit_block_returning(eb, true);
                    self.pop_vars();
                    s
                } else {
                    "  return undefined;".to_string()
                };
                if needs_async {
                    format!(
                        "(await (async () => {{\n  if ({test}) {{\n{t}\n  }} else {{\n{e}\n  }}\n}})())"
                    )
                } else {
                    format!("(() => {{\n  if ({test}) {{\n{t}\n  }} else {{\n{e}\n  }}\n}})()")
                }
            }
            ExprKind::Case {
                subject,
                arms,
                else_block,
            } => {
                let subj_ty = self.infer_expr_ty(subject);
                let subj = self.emit_expr(subject);
                let needs_async = arms.iter().any(|a| self.block_contains_await(&a.body))
                    || else_block
                        .as_ref()
                        .is_some_and(|eb| self.block_contains_await(eb));
                let mut out = if needs_async {
                    format!("(await (async () => {{\n  const __subj = {subj};\n")
                } else {
                    format!("(() => {{\n  const __subj = {subj};\n")
                };
                for (i, arm) in arms.iter().enumerate() {
                    let kw = if i == 0 { "if" } else { "else if" };
                    let conds: Vec<String> = arm
                        .patterns
                        .iter()
                        .map(|pat| self.emit_pattern_cond("__subj", pat))
                        .collect();
                    out.push_str(&format!("  {kw} ({}) {{\n", conds.join(" || ")));
                    self.push_vars();
                    if arm.patterns.len() == 1 {
                        out.push_str(&self.emit_pattern_bindings(
                            "__subj",
                            &arm.patterns[0],
                            &subj_ty,
                        ));
                    }
                    out.push_str(&self.emit_block_returning(&arm.body, true));
                    self.pop_vars();
                    out.push_str("\n  }\n");
                }
                if let Some(eb) = else_block {
                    out.push_str("  else {\n");
                    self.push_vars();
                    out.push_str(&self.emit_block_returning(eb, true));
                    self.pop_vars();
                    out.push_str("\n  }\n");
                }
                if needs_async {
                    out.push_str("})())");
                } else {
                    out.push_str("})()");
                }
                out
            }
            ExprKind::MethodBlock {
                target,
                method,
                args,
                params,
                body,
                ..
            } => self.emit_list_method_block(target, method, args, params, body, expr.span),
            _ => "null".to_string(),
        }
    }

    fn emit_list_method_block(
        &mut self,
        target: &Expr,
        method: &ast::Ident,
        args: &[CallArg],
        params: &[ast::Ident],
        body: &Expr,
        span: crate::source::Span,
    ) -> String {
        let t_ty = self.infer_expr_ty(target);
        let elem_ty = match t_ty {
            Ty::List(inner) => *inner,
            _ => Ty::Error,
        };
        let t_js = self.emit_expr(target);
        let p = params.first().map(|id| id.name.as_str()).unwrap_or("__x");
        match method.name.as_str() {
            "any?" => {
                self.push_vars();
                self.bind_var(p, elem_ty);
                let body_js = self.emit_expr(body);
                self.pop_vars();
                format!("({t_js}).some(({p}) => ({body_js}))")
            }
            "all?" => {
                self.push_vars();
                self.bind_var(p, elem_ty);
                let body_js = self.emit_expr(body);
                self.pop_vars();
                format!("({t_js}).every(({p}) => ({body_js}))")
            }
            "filter" => {
                self.push_vars();
                self.bind_var(p, elem_ty);
                let body_js = self.emit_expr(body);
                self.pop_vars();
                format!("({t_js}).filter(({p}) => ({body_js}))")
            }
            "map" => {
                self.push_vars();
                self.bind_var(p, elem_ty);
                let body_js = self.emit_expr(body);
                self.pop_vars();
                format!("({t_js}).map(({p}) => ({body_js}))")
            }
            "group_by" => {
                let kk = self.tir.map_key_kinds.get(&span).copied().unwrap_or("str");
                self.push_vars();
                self.bind_var(p, elem_ty);
                let body_js = self.emit_expr(body);
                self.pop_vars();
                format!("groupBy({t_js}, {kk:?}, ({p}) => ({body_js}))")
            }
            "sort_by" => {
                let mut desc_js = "false".to_string();
                let mut nulls_first = false;
                for arg in args {
                    if let Some(k) = &arg.name {
                        match k.name.as_str() {
                            "desc" => desc_js = self.emit_expr(&arg.value),
                            "nulls" => {
                                if let ExprKind::EnumVariant { variant, .. } = &arg.value.kind
                                    && variant.name == "First"
                                {
                                    nulls_first = true;
                                }
                            }
                            _ => {}
                        }
                    }
                }
                self.push_vars();
                self.bind_var(p, elem_ty);
                let body_js = self.emit_expr(body);
                self.pop_vars();
                format!("sortBy({t_js}, ({p}) => ({body_js}), {desc_js}, {nulls_first})")
            }
            _ => "null".to_string(),
        }
    }

    fn emit_to_s_expr(&mut self, expr: &Expr) -> String {
        let js = self.emit_expr(expr);
        format!("toS({js})")
    }

    fn emit_method_call(
        &mut self,
        target: &Expr,
        method: &ast::Ident,
        args: &[CallArg],
        expr_span: crate::source::Span,
    ) -> String {
        if let ExprKind::TypeRef(type_name) = &target.kind {
            match (type_name.as_str(), method.name.as_str()) {
                ("Id", "new") => {
                    return if self.in_server_action {
                        "newUuidV7(__host, __host.instant)".to_string()
                    } else {
                        "newUuidV7(__ctx.host, __ctx.instant)".to_string()
                    };
                }
                ("Id", "named") => {
                    let sql_tbl = self
                        .tir
                        .named_id_targets
                        .get(&expr_span)
                        .map(|&tref| sql_table_name(self.tir.table_name(tref)))
                        .unwrap_or_default();
                    let label = self.emit_expr(&args[0].value);
                    return format!("__host.crypto.uuidV5({sql_tbl:?}, {label})");
                }
                ("Instant", "now") => {
                    return if self.in_server_action {
                        "__host.instant".to_string()
                    } else {
                        "__ctx.instant".to_string()
                    };
                }
                ("OrderKey", "first") => return "OrderKey.first()".to_string(),
                ("OrderKey", "after" | "before" | "between") => {
                    let a: Vec<String> = args.iter().map(|x| self.emit_expr(&x.value)).collect();
                    return format!("OrderKey.{}({})", method.name, a.join(", "));
                }
                ("Regex", "compile") => {
                    if let Some(key) = self.tir.regex_compile_keys.get(&expr_span)
                        && let Some(idx) = self.tir.compiled_regexes.keys().position(|k| k == key)
                    {
                        return format!("__NOON_REGEXES[{idx}]");
                    }
                    return "null".to_string();
                }
                ("Password", "hash") => {
                    let pw = self.emit_expr(&args[0].value);
                    return format!("(__markAwait(), await __host.crypto.hashPassword({pw}))");
                }
                ("Password", "verify") => {
                    let params = vec![
                        ("plaintext".to_string(), Ty::String),
                        ("hash".to_string(), Ty::Option(Box::new(Ty::String))),
                    ];
                    let ordered = self.order_call_args(&params, args);
                    return format!(
                        "(__markAwait(), await __host.crypto.verifyPassword({}, {}))",
                        ordered[0], ordered[1]
                    );
                }
                ("Session", "create") => {
                    let u = self.emit_expr(&args[0].value);
                    return format!("__sessionCreate({u})");
                }
                ("Session", "revoke") => return "__sessionRevoke()".to_string(),
                ("Session", "revoke_all") => {
                    let u = self.emit_expr(&args[0].value);
                    return format!("__sessionRevokeAll({u})");
                }
                ("Routes", view_name) => {
                    let v_idx = self.tir.view_by_name[view_name];
                    let r_idx = self.tir.route_by_view[&v_idx];
                    let params = self.tir.routes[r_idx].params.clone();
                    let ordered = self.order_call_args(&params, args);
                    return format!("Routes.{view_name}({})", ordered.join(", "));
                }
                (_, "get" | "get!")
                    if self.tir.scope_by_name.contains_key(type_name)
                        || self.tir.entity_by_name.contains_key(type_name) =>
                {
                    let id_js = self.emit_expr(&args[0].value);
                    let bang = method.name == "get!";
                    if self.side == EmitSide::Server && !self.in_view_or_compute {
                        let sql_tbl = sql_table_name(type_name);
                        if self.in_server_action {
                            if bang {
                                return format!(
                                    "(() => {{ const __r = __srvGetRow(__host, {sql_tbl:?}, {type_name:?}, {id_js}); if (!__r) throw new __NoonNotFound(); return __r; }})()"
                                );
                            } else {
                                return format!(
                                    "__srvGetRow(__host, {sql_tbl:?}, {type_name:?}, {id_js})"
                                );
                            }
                        } else if self.in_mutation {
                            if bang {
                                return format!(
                                    "(() => {{ const __r = __srvGetRow(__host, {sql_tbl:?}, {type_name:?}, {id_js}); if (!__r || !policy_{type_name}(__host, __viewer, \"read\", __r)) throw new __NoonNotFound(); return __r; }})()"
                                );
                            } else {
                                return format!(
                                    "(() => {{ const __r = __srvGetRow(__host, {sql_tbl:?}, {type_name:?}, {id_js}); if (!__r || !policy_{type_name}(__host, __viewer, \"read\", __r)) return null; return __r; }})()"
                                );
                            }
                        } else {
                            return format!(
                                "__srvGetRow(__host, {sql_tbl:?}, {type_name:?}, {id_js})"
                            );
                        }
                    } else {
                        return format!("__store.getRow({type_name:?}, idOf({id_js}))");
                    }
                }
                _ => {}
            }
        }

        let t_ty = self.infer_expr_ty(target);
        let t_js = self.emit_expr(target);
        match method.name.as_str() {
            "trim" => format!("strTrim({t_js})"),
            "to_lower" => {
                self.uses_case_table = true;
                format!("__NOON_CASE.lower({t_js})")
            }
            "to_upper" => {
                self.uses_case_table = true;
                format!("__NOON_CASE.upper({t_js})")
            }
            "parse_int" => format!("parseIntStrict({t_js})"),
            "parse_float" => format!("parseFloatStrict({t_js})"),
            "contains" => {
                let a = self.emit_expr(&args[0].value);
                if t_ty == Ty::String {
                    format!("({t_js}).includes({a})")
                } else {
                    format!("listContains({t_js}, {a})")
                }
            }
            "starts_with" => {
                let a = self.emit_expr(&args[0].value);
                format!("({t_js}).startsWith({a})")
            }
            "ends_with" => {
                let a = self.emit_expr(&args[0].value);
                format!("({t_js}).endsWith({a})")
            }
            "index_of" => {
                let a = self.emit_expr(&args[0].value);
                format!("strIndexOf({t_js}, {a})")
            }
            "split" => {
                let a = self.emit_expr(&args[0].value);
                format!("strSplit({t_js}, {a})")
            }
            "replace" => {
                if t_ty == Ty::Regex {
                    let params = vec![
                        ("text".to_string(), Ty::String),
                        ("with".to_string(), Ty::String),
                    ];
                    let ordered = self.order_call_args(&params, args);
                    format!("({t_js}).replace({}, {})", ordered[0], ordered[1])
                } else {
                    let params = vec![
                        ("from".to_string(), Ty::String),
                        ("to".to_string(), Ty::String),
                    ];
                    let ordered = self.order_call_args(&params, args);
                    format!("strReplace({t_js}, {}, {})", ordered[0], ordered[1])
                }
            }
            "first" => format!("listFirst({t_js})"),
            "last" => format!("listLast({t_js})"),
            "join" => {
                let a = self.emit_expr(&args[0].value);
                format!("({t_js}).join({a})")
            }
            "abs" => {
                if t_ty == Ty::Float {
                    format!("floatAbs({t_js})")
                } else {
                    format!("intAbs({t_js})")
                }
            }
            "min" => {
                let a = self.emit_expr(&args[0].value);
                if t_ty == Ty::Float {
                    format!("floatMin({t_js}, {a})")
                } else {
                    format!("intMin({t_js}, {a})")
                }
            }
            "max" => {
                let a = self.emit_expr(&args[0].value);
                if t_ty == Ty::Float {
                    format!("floatMax({t_js}, {a})")
                } else {
                    format!("intMax({t_js}, {a})")
                }
            }
            "unwrap_or" => {
                let def_js = self.emit_expr(&args[0].value);
                format!("(({t_js}) ?? ({def_js}))")
            }
            "match?" => {
                let a = self.emit_expr(&args[0].value);
                format!("({t_js}).test({a})")
            }
            "find" => {
                let a = self.emit_expr(&args[0].value);
                format!("({t_js}).find({a})")
            }
            "find_all" => {
                let a = self.emit_expr(&args[0].value);
                format!("({t_js}).findAll({a})")
            }
            "group" => {
                let a = self.emit_expr(&args[0].value);
                format!("({t_js}).group({a})")
            }
            "to_f" | "to_float" => format!("floatCanon({t_js})"),
            "to_i" | "to_int" => format!("floatToInt({t_js})"),
            "floor" => format!("floatFloor({t_js})"),
            "ceil" => format!("floatCeil({t_js})"),
            "round" => format!("floatRound({t_js})"),
            "to_ms" => format!("({t_js})"),
            "to_s" => self.emit_to_s_expr(target),
            "length" => match t_ty {
                Ty::String => format!("strLen({t_js})"),
                _ => format!("({t_js}).length"),
            },
            "slice" => {
                let a = self.emit_expr(&args[0].value);
                let b = self.emit_expr(&args[1].value);
                if t_ty == Ty::String {
                    format!("strSlice({t_js}, {a}, {b})")
                } else {
                    format!("listSlice({t_js}, {a}, {b})")
                }
            }
            "push" => {
                let v = self.emit_expr(&args[0].value);
                format!("({t_js}).push({v})")
            }
            "has?" => {
                if matches!(t_ty, Ty::Map(_, _)) {
                    let recv = self.emit_map_receiver(target);
                    let k_js = self.emit_expr(&args[0].value);
                    return format!("({recv}).has({k_js})");
                }
                if let ExprKind::TypeRef(tag_name) = &args[0].value.kind {
                    let t_idx = self.tir.tag_by_name[tag_name];
                    if self.tir.tags[t_idx].tier == TagTier::Client {
                        return format!("__store.hasLocalTag({tag_name:?}, idOf({t_js}))");
                    }
                    if self.side == EmitSide::Server && !self.in_view_or_compute {
                        let tsql = sql_table_name(tag_name);
                        return format!("__srvHasTag(__host, {tsql:?}, idOf({t_js}))");
                    }
                    return format!("Boolean(({t_js}).has_{tag_name})");
                }
                "false".to_string()
            }
            "get" => {
                if matches!(t_ty, Ty::Map(_, _)) {
                    let recv = self.emit_map_receiver(target);
                    let k_js = self.emit_expr(&args[0].value);
                    return format!("({recv}).get({k_js})");
                }
                if let ExprKind::TypeRef(comp_name) = &args[0].value.kind {
                    if self.side == EmitSide::Server && !self.in_view_or_compute {
                        let csql = sql_table_name(comp_name);
                        return format!(
                            "__srvGetComp(__host, {csql:?}, {comp_name:?}, idOf({t_js}))"
                        );
                    }
                    return format!("(({t_js}).__comp_{comp_name} ?? null)");
                }
                "null".to_string()
            }
            _ => "null".to_string(),
        }
    }

    fn emit_call(&mut self, callee: &Expr, args: &[CallArg]) -> String {
        match &callee.kind {
            ExprKind::TypeRef(name) => match name.as_str() {
                "Some" => self.emit_expr(&args[0].value),
                "Ok" => format!(
                    "({{ __tag: \"Ok\", value: {} }})",
                    self.emit_expr(&args[0].value)
                ),
                "Err" => format!(
                    "({{ __tag: \"Err\", value: {} }})",
                    self.emit_expr(&args[0].value)
                ),
                _ => {
                    if let Some(&d_idx) = self.tir.derive_by_name.get(name) {
                        let params = self.tir.derives[d_idx].params.clone();
                        if self.side == EmitSide::Server && !self.in_view_or_compute {
                            let mut ordered = vec!["__host".to_string(), "__viewer".to_string()];
                            ordered.extend(self.order_call_args(&params, args));
                            return format!("srv_derive_{name}({})", ordered.join(", "));
                        }
                        let mut ordered = vec!["__store".to_string()];
                        ordered.extend(self.order_call_args(&params, args));
                        return format!("derive_{name}({})", ordered.join(", "));
                    }
                    if let Some(&q_idx) = self.tir.query_by_name.get(name) {
                        let params = self.tir.queries[q_idx].params.clone();
                        if self.side == EmitSide::Server && !self.in_view_or_compute {
                            let mut ordered = vec!["__host".to_string(), "__viewer".to_string()];
                            ordered.extend(self.order_call_args(&params, args));
                            return format!("srv_query_{name}({})", ordered.join(", "));
                        }
                        let mut ordered = vec!["__store".to_string()];
                        ordered.extend(self.order_call_args(&params, args));
                        return format!("query_{name}({})", ordered.join(", "));
                    }
                    if self.tir.struct_by_name.contains_key(name) {
                        let fs = self.emit_struct_fields(name, args);
                        return format!("({{ {} }})", fs.join(", "));
                    }
                    "null".to_string()
                }
            },
            ExprKind::Var(name) => {
                if let Some(&p_idx) = self.tir.predicate_by_name.get(name) {
                    let params = self.tir.predicates[p_idx].params.clone();
                    let mut ordered = vec!["__host".to_string()];
                    ordered.extend(self.order_call_args(&params, args));
                    return format!("pred_{}({})", js_ident(name), ordered.join(", "));
                }
                if let Some(&d_idx) = self.tir.def_by_name.get(name) {
                    let info = self.tir.defs[d_idx].clone();
                    let mut ordered = Vec::new();
                    let host =
                        !info.client && self.side == EmitSide::Server && !self.in_view_or_compute;
                    if info.client {
                        ordered.push("__ctx".to_string());
                    }
                    if host {
                        ordered.push("__host".to_string());
                    }
                    ordered.extend(self.order_call_args(&info.params, args));
                    let prefix = if host { "srvfn_" } else { "fn_" };
                    let call = format!("{prefix}{}({})", js_ident(name), ordered.join(", "));
                    return if info.client {
                        format!("(await {call})")
                    } else {
                        call
                    };
                }
                "null".to_string()
            }
            _ => "null".to_string(),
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

    fn emit_struct_fields(&mut self, struct_name: &str, args: &[CallArg]) -> Vec<String> {
        let mut provided: BTreeMap<String, String> = BTreeMap::new();
        for arg in args {
            if let Some(k) = &arg.name {
                provided.insert(k.name.clone(), self.emit_expr(&arg.value));
            }
        }
        let decl_fields: Vec<ast::FieldDecl> = self
            .tir
            .ast
            .items
            .iter()
            .find_map(|item| match &item.kind {
                ast::ItemKind::Struct(s) if s.name.name == struct_name => Some(s.fields.clone()),
                _ => None,
            })
            .unwrap_or_default();
        let mut out = Vec::new();
        for f in &decl_fields {
            if let Some(v) = provided.get(&f.name.name) {
                out.push(format!("{}: {v}", f.name.name));
            } else if let Some(def_e) = &f.default {
                let dv = self.emit_expr(def_e);
                out.push(format!("{}: {dv}", f.name.name));
            }
        }
        out
    }

    fn emit_enum_variant_fields(
        &mut self,
        enum_name: &str,
        variant_name: &str,
        args: &[CallArg],
    ) -> Vec<String> {
        let mut provided: BTreeMap<String, String> = BTreeMap::new();
        for arg in args {
            if let Some(k) = &arg.name {
                provided.insert(k.name.clone(), self.emit_expr(&arg.value));
            }
        }
        let decl_fields: Vec<ast::FieldDecl> = self
            .tir
            .ast
            .items
            .iter()
            .find_map(|item| match &item.kind {
                ast::ItemKind::Enum(e) if e.name.name == enum_name => e
                    .variants
                    .iter()
                    .find(|v| v.name.name == variant_name)
                    .map(|v| v.fields.clone()),
                _ => None,
            })
            .unwrap_or_default();
        let mut out = Vec::new();
        for f in &decl_fields {
            if let Some(v) = provided.get(&f.name.name) {
                out.push(format!("{}: {v}", f.name.name));
            } else if let Some(def_e) = &f.default {
                let dv = self.emit_expr(def_e);
                out.push(format!("{}: {dv}", f.name.name));
            }
        }
        out
    }

    pub fn emit_pattern_cond(&mut self, subj: &str, pat: &Pattern) -> String {
        match &pat.kind {
            PatternKind::Wildcard => "true".into(),
            PatternKind::Bool(b) => format!("{subj} === {b}"),
            PatternKind::Int(n) => format!("{subj} === {n}"),
            PatternKind::Str(s) => format!("{subj} === {s:?}"),
            PatternKind::PreludeUnit { name, .. } => match name.as_str() {
                "None" => format!("{subj} === null"),
                _ => "false".into(),
            },
            PatternKind::PreludePayload { variant, .. } => match variant.as_str() {
                "Some" => format!("{subj} !== null"),
                "Ok" => format!("{subj} && {subj}.__tag === \"Ok\""),
                "Err" => format!("{subj} && {subj}.__tag === \"Err\""),
                _ => "false".into(),
            },
            PatternKind::EnumVariant {
                enum_name, variant, ..
            } => {
                if self.unit_enums.contains(&enum_name.name) {
                    return format!("{subj} === {:?}", variant.name);
                }
                format!("{subj} && {subj}.__tag === {:?}", variant.name)
            }
        }
    }

    pub fn emit_pattern_bindings(&mut self, subj: &str, pat: &Pattern, subj_ty: &Ty) -> String {
        let mut out = String::new();
        match &pat.kind {
            PatternKind::PreludePayload {
                variant,
                binding: PatternBinding::Ident(id),
            } => {
                let (val_expr, inner_ty) = match (variant.as_str(), subj_ty) {
                    ("Some", Ty::Option(inner)) => (subj.to_string(), (**inner).clone()),
                    ("Ok", Ty::Result(ok, _)) => (format!("{subj}.value"), (**ok).clone()),
                    ("Err", Ty::Result(_, err)) => (format!("{subj}.value"), (**err).clone()),
                    _ => (format!("{subj}.value"), Ty::Error),
                };
                self.bind_var(&id.name, inner_ty);
                out.push_str(&format!("    const {} = {val_expr};\n", id.name));
            }
            PatternKind::EnumVariant {
                enum_name,
                variant,
                fields,
                positional,
                ..
            } => {
                if enum_name.name == "Stamped" && variant.name == "Confirmed" {
                    if let Some(PatternBinding::Ident(id)) = positional {
                        let inner_ty = match subj_ty {
                            Ty::Stamped(inner) => (**inner).clone(),
                            _ => Ty::Error,
                        };
                        self.bind_var(&id.name, inner_ty);
                        out.push_str(&format!("    const {} = {subj}.value;\n", id.name));
                    }
                    return out;
                }
                let vfields = self
                    .tir
                    .enum_by_name
                    .get(&enum_name.name)
                    .and_then(|&idx| {
                        self.tir.enums[idx]
                            .variants
                            .iter()
                            .find(|v| v.name == variant.name)
                            .map(|v| v.fields.clone())
                    })
                    .unwrap_or_default();
                for (fname, bind) in fields {
                    if let PatternBinding::Ident(id) = bind {
                        let fty = vfields
                            .iter()
                            .find(|(n, _, _)| n == &fname.name)
                            .map(|(_, t, _)| t.clone())
                            .unwrap_or(Ty::Error);
                        self.bind_var(&id.name, fty);
                        out.push_str(&format!("    const {} = {subj}.{};\n", id.name, fname.name));
                    }
                }
            }
            _ => {}
        }
        out
    }

    pub fn infer_expr_ty(&self, expr: &Expr) -> Ty {
        self.infer_expr_ty_with_env(expr, &[])
    }

    fn push_pattern_tys(&self, pat: &Pattern, subj_ty: &Ty, env: &mut Vec<(String, Ty)>) {
        match &pat.kind {
            PatternKind::PreludePayload {
                variant,
                binding: PatternBinding::Ident(id),
            } => {
                let inner_ty = match (variant.as_str(), subj_ty) {
                    ("Some", Ty::Option(inner)) => (**inner).clone(),
                    ("Ok", Ty::Result(ok, _)) => (**ok).clone(),
                    ("Err", Ty::Result(_, err)) => (**err).clone(),
                    _ => Ty::Error,
                };
                env.push((id.name.clone(), inner_ty));
            }
            PatternKind::EnumVariant {
                enum_name,
                variant,
                fields,
                positional,
                ..
            } => {
                if enum_name.name == "Stamped" && variant.name == "Confirmed" {
                    if let Some(PatternBinding::Ident(id)) = positional {
                        let inner_ty = match subj_ty {
                            Ty::Stamped(inner) => (**inner).clone(),
                            _ => Ty::Error,
                        };
                        env.push((id.name.clone(), inner_ty));
                    }
                    return;
                }
                if let Some(&idx) = self.tir.enum_by_name.get(&enum_name.name)
                    && let Some(v) = self.tir.enums[idx]
                        .variants
                        .iter()
                        .find(|v| v.name == variant.name)
                {
                    for (fname, bind) in fields {
                        if let PatternBinding::Ident(id) = bind
                            && let Some((_, fty, _)) =
                                v.fields.iter().find(|(n, _, _)| n == &fname.name)
                        {
                            env.push((id.name.clone(), fty.clone()));
                        }
                    }
                }
            }
            _ => {}
        }
    }

    fn infer_block_ty(&self, block: &ast::Block, extra: &[(String, Ty)]) -> Ty {
        let mut env = extra.to_vec();
        let len = block.stmts.len();
        for (i, stmt) in block.stmts.iter().enumerate() {
            let is_last = i + 1 == len;
            match &stmt.kind {
                StmtKind::Assign {
                    target: AssignTarget::Local(id),
                    op: AssignOp::Assign,
                    value,
                    ..
                } if !is_last && id.name != "_" => {
                    let ty = self.infer_expr_ty_with_env(value, &env);
                    env.push((id.name.clone(), ty));
                }
                StmtKind::Return(_) if is_last => return Ty::Never,
                StmtKind::Expr(e) if is_last => return self.infer_expr_ty_with_env(e, &env),
                _ if is_last => return Ty::Unit,
                _ => {}
            }
        }
        Ty::Unit
    }

    fn infer_expr_ty_with_env(&self, expr: &Expr, extra: &[(String, Ty)]) -> Ty {
        if let Some(rq) = self.tir.relational_queries.get(&expr.span) {
            if rq.is_any {
                return Ty::Bool;
            }
            if rq.is_first {
                return Ty::Option(Box::new(rq.row_ty.clone()));
            }
            return Ty::List(Box::new(rq.row_ty.clone()));
        }

        match &expr.kind {
            ExprKind::Int(_) => Ty::Int,
            ExprKind::Float(_) => Ty::Float,
            ExprKind::Bool(_) => Ty::Bool,
            ExprKind::Str(_) => Ty::String,
            ExprKind::List(items) => {
                let elem = items
                    .first()
                    .map(|e| self.infer_expr_ty_with_env(e, extra))
                    .unwrap_or(Ty::Error);
                Ty::List(Box::new(elem))
            }
            ExprKind::NamedTuple(fields) => Ty::NamedTuple(
                fields
                    .iter()
                    .map(|(k, e)| (k.name.clone(), self.infer_expr_ty_with_env(e, extra)))
                    .collect(),
            ),
            ExprKind::Unary { op, expr } => match op {
                UnaryOp::Not => Ty::Bool,
                UnaryOp::Neg => self.infer_expr_ty_with_env(expr, extra),
            },
            ExprKind::Binary { op, left, .. } => match op {
                BinaryOp::Add | BinaryOp::Sub | BinaryOp::Mul | BinaryOp::Div | BinaryOp::Rem => {
                    self.infer_expr_ty_with_env(left, extra)
                }
                _ => Ty::Bool,
            },
            ExprKind::Index { target, .. } => match self.infer_expr_ty_with_env(target, extra) {
                Ty::List(inner) => *inner,
                _ => Ty::Error,
            },
            ExprKind::Var(name) => {
                if let Some((_, ty)) = extra.iter().rev().find(|(n, _)| n == name) {
                    return ty.clone();
                }
                if let Some(&d_idx) = self.tir.zero_arg_def_calls.get(&expr.span) {
                    return self.tir.defs[d_idx].ret.clone();
                }
                if self.tir.zero_arg_predicate_calls.contains_key(&expr.span) {
                    return Ty::Bool;
                }
                self.lookup_var_ty(name).cloned().unwrap_or(Ty::Error)
            }
            ExprKind::Const(name) => self
                .tir
                .const_by_name
                .get(name)
                .map(|&i| self.tir.consts[i].ty.clone())
                .unwrap_or(Ty::Error),
            ExprKind::TypeRef(name) => {
                if name == "Unit" {
                    return Ty::Unit;
                }
                if let Some(&d_idx) = self.tir.zero_arg_derive_calls.get(&expr.span) {
                    return self.tir.derives[d_idx].ret.clone();
                }
                if let Some(&q_idx) = self.tir.query_by_name.get(name) {
                    return self.tir.queries[q_idx].ret.clone();
                }
                Ty::Error
            }
            ExprKind::EnumVariant {
                enum_name,
                variant,
                args,
                ..
            } => {
                if enum_name.name == "Stamped" {
                    if variant.name == "Confirmed" && !args.is_empty() {
                        return Ty::Stamped(Box::new(
                            self.infer_expr_ty_with_env(&args[0].value, extra),
                        ));
                    }
                    return Ty::Stamped(Box::new(Ty::Error));
                }
                self.tir
                    .enum_by_name
                    .get(&enum_name.name)
                    .map(|&i| Ty::Enum(i))
                    .unwrap_or(Ty::Error)
            }
            ExprKind::Ternary { then_expr, .. } => self.infer_expr_ty_with_env(then_expr, extra),
            ExprKind::Field { target, field } => {
                if let ExprKind::TypeRef(tname) = &target.kind {
                    match (tname.as_str(), field.name.as_str()) {
                        ("OrderKey", "first") => return Ty::OrderKey,
                        ("Map", "empty") => {
                            return self
                                .tir
                                .map_empty_tys
                                .get(&expr.span)
                                .cloned()
                                .unwrap_or(Ty::Error);
                        }
                        ("Instant", "now") => return Ty::Instant,
                        ("Viewer", "current") => {
                            return self
                                .tir
                                .auth_user
                                .map(|i| Ty::Option(Box::new(Ty::Entity(i))))
                                .unwrap_or(Ty::Error);
                        }
                        ("Session", "revoke") => return Ty::Unit,
                        ("Routes", _) => return Ty::RouteTarget,
                        _ => {}
                    }
                    if field.name == "pending?"
                        && self.tir.server_action_by_name.contains_key(tname)
                    {
                        return Ty::Bool;
                    }
                    if let Some(&i) = self.tir.enum_by_name.get(tname) {
                        return Ty::Enum(i);
                    }
                    if let Some(&i) = self.tir.client_resource_by_name.get(tname) {
                        return self.tir.client_resources[i]
                            .fields
                            .iter()
                            .find(|(n, _)| n == &field.name)
                            .map(|(_, t)| t.clone())
                            .unwrap_or(Ty::Error);
                    }
                }
                let t_ty = self.infer_expr_ty_with_env(target, extra);
                if let Ty::Map(k, v) = &t_ty {
                    match field.name.as_str() {
                        "keys" => return Ty::List(k.clone()),
                        "values" => return Ty::List(v.clone()),
                        "entries" => {
                            return Ty::List(Box::new(Ty::NamedTuple(vec![
                                ("key".to_string(), (**k).clone()),
                                ("value".to_string(), (**v).clone()),
                            ])));
                        }
                        "length" => return Ty::Int,
                        _ => {}
                    }
                }
                if let Ty::List(inner) = &t_ty {
                    match field.name.as_str() {
                        "first" | "last" => return Ty::Option(inner.clone()),
                        "length" => return Ty::Int,
                        _ => {}
                    }
                }
                if t_ty == Ty::RegexMatch {
                    match field.name.as_str() {
                        "text" => return Ty::String,
                        "start" | "end" => return Ty::Int,
                        _ => {}
                    }
                }
                match field.name.as_str() {
                    "length" | "len" | "to_i" | "floor" | "ceil" | "round" | "to_ms" => {
                        return Ty::Int;
                    }
                    "abs" if matches!(t_ty, Ty::Int | Ty::Float) => return t_ty,
                    "to_f" => return Ty::Float,
                    "to_s" | "trim" | "to_lower" | "to_upper" => return Ty::String,
                    "parse_int" if t_ty == Ty::String => return Ty::Option(Box::new(Ty::Int)),
                    "parse_float" if t_ty == Ty::String => return Ty::Option(Box::new(Ty::Float)),
                    "id" => {
                        return match t_ty {
                            Ty::Scope(i) => Ty::Id(TableRef::Scope(i)),
                            Ty::Entity(i) => Ty::Id(TableRef::Entity(i)),
                            Ty::Viewer => self
                                .tir
                                .auth_user
                                .map(|i| Ty::Id(TableRef::Entity(i)))
                                .unwrap_or(Ty::Error),
                            _ => Ty::Error,
                        };
                    }
                    "scope" => {
                        if let Ty::Entity(i) = t_ty
                            && let Some(sc) = self.tir.entities[i].scope
                        {
                            return Ty::Scope(sc);
                        }
                    }
                    _ => {}
                }
                if t_ty == Ty::Viewer
                    && let Some(u_idx) = self.tir.auth_user
                    && let Some(col) = self.tir.entities[u_idx]
                        .columns
                        .iter()
                        .find(|c| c.name == field.name)
                {
                    return col.ty.clone();
                }
                if let Some(col) = self.find_col_for_ty(&t_ty, &field.name) {
                    if self.in_view_or_compute && col.modifier == ColumnModifier::Stamped {
                        return Ty::Stamped(Box::new(col.ty.clone()));
                    }
                    return col.ty.clone();
                }
                if let Ty::NamedTuple(fs) = t_ty {
                    return fs
                        .into_iter()
                        .find(|(n, _)| n == &field.name)
                        .map(|(_, t)| t)
                        .unwrap_or(Ty::Error);
                }
                if let Ty::Struct(s_idx) = t_ty {
                    return self.tir.structs[s_idx]
                        .fields
                        .iter()
                        .find(|(n, _, _)| n == &field.name)
                        .map(|(_, t, _)| t.clone())
                        .unwrap_or(Ty::Error);
                }
                Ty::Error
            }
            ExprKind::CallAction { name, .. } => self
                .tir
                .server_action_by_name
                .get(&name.name)
                .map(|&i| self.tir.server_actions[i].ret.clone())
                .unwrap_or(Ty::Error),
            ExprKind::Ensure { target, .. } => self
                .tir
                .scope_by_name
                .get(&target.name)
                .map(|&i| Ty::Scope(i))
                .or_else(|| {
                    self.tir
                        .entity_by_name
                        .get(&target.name)
                        .map(|&i| Ty::Entity(i))
                })
                .unwrap_or(Ty::Error),
            ExprKind::Apply { name, .. } => self
                .tir
                .seed_by_name
                .get(&name.name)
                .map(|&i| self.tir.seeds[i].ret.clone())
                .unwrap_or(Ty::Error),
            ExprKind::Call { callee, args, .. } => match &callee.kind {
                ExprKind::TypeRef(name) if name == "Some" => {
                    let inner = args
                        .first()
                        .map(|a| self.infer_expr_ty_with_env(&a.value, extra))
                        .unwrap_or(Ty::Error);
                    Ty::Option(Box::new(inner))
                }
                ExprKind::TypeRef(name) => self
                    .tir
                    .derive_by_name
                    .get(name)
                    .map(|&i| self.tir.derives[i].ret.clone())
                    .or_else(|| {
                        self.tir
                            .query_by_name
                            .get(name)
                            .map(|&i| self.tir.queries[i].ret.clone())
                    })
                    .or_else(|| self.tir.struct_by_name.get(name).map(|&i| Ty::Struct(i)))
                    .unwrap_or(Ty::Error),
                ExprKind::Var(name) => self
                    .tir
                    .def_by_name
                    .get(name)
                    .map(|&i| self.tir.defs[i].ret.clone())
                    .unwrap_or(Ty::Error),
                _ => Ty::Error,
            },
            ExprKind::MethodCall {
                target,
                method,
                args,
                ..
            } => {
                if let ExprKind::TypeRef(tname) = &target.kind {
                    match (tname.as_str(), method.name.as_str()) {
                        ("Password", "hash") => return Ty::String,
                        ("Password", "verify") => return Ty::Bool,
                        ("Session", "create" | "revoke" | "revoke_all") => return Ty::Unit,
                        ("Regex", "compile") => return Ty::Regex,
                        _ => {}
                    }
                    if matches!(method.name.as_str(), "get" | "get!") {
                        let tref = self
                            .tir
                            .scope_by_name
                            .get(tname)
                            .map(|&i| TableRef::Scope(i))
                            .or_else(|| {
                                self.tir
                                    .entity_by_name
                                    .get(tname)
                                    .map(|&i| TableRef::Entity(i))
                            });
                        if let Some(t) = tref {
                            let r = self.tir.table_ty(t);
                            return if method.name == "get!" {
                                r
                            } else {
                                Ty::Option(Box::new(r))
                            };
                        }
                    }
                }
                match method.name.as_str() {
                    "to_f" | "to_float" => Ty::Float,
                    "to_i" | "to_int" | "floor" | "ceil" | "round" | "to_ms" | "length"
                    | "start" | "end" => Ty::Int,
                    "to_s" | "trim" | "to_lower" | "to_upper" | "replace" | "join" | "text" => {
                        Ty::String
                    }
                    "has?" | "contains" | "starts_with" | "ends_with" | "match?" => Ty::Bool,
                    "parse_int" | "index_of" => Ty::Option(Box::new(Ty::Int)),
                    "parse_float" => Ty::Option(Box::new(Ty::Float)),
                    "split" => Ty::List(Box::new(Ty::String)),
                    "find" => Ty::Option(Box::new(Ty::RegexMatch)),
                    "find_all" => Ty::List(Box::new(Ty::RegexMatch)),
                    "group" => Ty::Option(Box::new(Ty::String)),
                    "slice" | "abs" | "min" | "max" => self.infer_expr_ty_with_env(target, extra),
                    "first" | "last" => match self.infer_expr_ty_with_env(target, extra) {
                        Ty::List(inner) => Ty::Option(inner),
                        _ => Ty::Error,
                    },
                    "unwrap_or" => match self.infer_expr_ty_with_env(target, extra) {
                        Ty::Option(inner) => *inner,
                        _ => Ty::Error,
                    },
                    "get" => {
                        let recv_ty = self.infer_expr_ty_with_env(target, extra);
                        if let Ty::Map(_, v) = recv_ty {
                            return Ty::Option(v);
                        }
                        if let Some(a0) = args.first()
                            && let ExprKind::TypeRef(cname) = &a0.value.kind
                            && let Some(&c_idx) = self.tir.component_by_name.get(cname)
                        {
                            Ty::Option(Box::new(Ty::Component(c_idx)))
                        } else {
                            Ty::Error
                        }
                    }
                    _ => Ty::Error,
                }
            }
            ExprKind::MethodBlock {
                target,
                method,
                params,
                body,
                ..
            } => {
                let recv_ty = self.infer_expr_ty_with_env(target, extra);
                match method.name.as_str() {
                    "any?" | "all?" => Ty::Bool,
                    "filter" | "sort_by" => recv_ty,
                    "map" => {
                        if let Ty::List(elem_ty) = recv_ty {
                            let mut sub_env = extra.to_vec();
                            if let Some(p) = params.first() {
                                sub_env.push((p.name.clone(), (*elem_ty).clone()));
                            }
                            let out_ty = self.infer_expr_ty_with_env(body, &sub_env);
                            Ty::List(Box::new(out_ty))
                        } else {
                            Ty::Error
                        }
                    }
                    "group_by" => {
                        if let Ty::List(elem_ty) = recv_ty {
                            let mut sub_env = extra.to_vec();
                            if let Some(p) = params.first() {
                                sub_env.push((p.name.clone(), (*elem_ty).clone()));
                            }
                            let k_ty = self.infer_expr_ty_with_env(body, &sub_env);
                            Ty::Map(Box::new(k_ty), Box::new(Ty::List(elem_ty)))
                        } else {
                            Ty::Error
                        }
                    }
                    _ => Ty::Error,
                }
            }
            ExprKind::If {
                then_block,
                else_block,
                ..
            } => {
                let t = self.infer_block_ty(then_block, extra);
                if !matches!(t, Ty::Never | Ty::Error) {
                    return t;
                }
                if let Some(eb) = else_block {
                    return self.infer_block_ty(eb, extra);
                }
                t
            }
            ExprKind::Case {
                subject,
                arms,
                else_block,
            } => {
                let subj_ty = self.infer_expr_ty_with_env(subject, extra);
                for arm in arms {
                    let mut arm_env = extra.to_vec();
                    if arm.patterns.len() == 1 {
                        self.push_pattern_tys(&arm.patterns[0], &subj_ty, &mut arm_env);
                    }
                    let arm_ty = self.infer_block_ty(&arm.body, &arm_env);
                    if !matches!(arm_ty, Ty::Never | Ty::Error) {
                        return arm_ty;
                    }
                }
                if let Some(eb) = else_block {
                    return self.infer_block_ty(eb, extra);
                }
                Ty::Error
            }
            _ => Ty::Error,
        }
    }

    fn block_contains_await(&self, block: &ast::Block) -> bool {
        block.stmts.iter().any(|s| self.stmt_contains_await(s))
    }

    fn stmt_contains_await(&self, stmt: &Stmt) -> bool {
        match &stmt.kind {
            StmtKind::Assign { value, .. } => self.expr_contains_await(value),
            StmtKind::Return(Some(e)) => self.expr_contains_await(e),
            StmtKind::While { cond, body } => {
                self.expr_contains_await(cond) || self.block_contains_await(body)
            }
            StmtKind::Each {
                collection, body, ..
            } => self.expr_contains_await(collection) || self.block_contains_await(body),
            StmtKind::PostfixIf { stmt, cond, .. } => {
                self.expr_contains_await(cond) || self.stmt_contains_await(stmt)
            }
            StmtKind::RunMutation { .. } | StmtKind::Navigate { .. } => true,
            StmtKind::Expr(e) => self.expr_contains_await(e),
            _ => false,
        }
    }

    fn expr_contains_await(&self, expr: &Expr) -> bool {
        match &expr.kind {
            ExprKind::CallAction { .. } | ExprKind::Apply { .. } => true,
            ExprKind::Ensure { args, .. } => args
                .iter()
                .skip(1)
                .any(|a| self.expr_contains_await(&a.value)),
            ExprKind::MethodCall {
                target,
                method,
                args,
                ..
            } => {
                if let ExprKind::TypeRef(tn) = &target.kind
                    && tn == "Password"
                    && matches!(method.name.as_str(), "hash" | "verify")
                {
                    return true;
                }
                self.expr_contains_await(target)
                    || args.iter().any(|a| self.expr_contains_await(&a.value))
            }
            ExprKind::Call { callee, args, .. } => {
                if let ExprKind::Var(name) = &callee.kind
                    && let Some(&d_idx) = self.tir.def_by_name.get(name)
                    && self.tir.defs[d_idx].client
                {
                    return true;
                }
                self.expr_contains_await(callee)
                    || args.iter().any(|a| self.expr_contains_await(&a.value))
            }
            ExprKind::Var(_) => self
                .tir
                .zero_arg_def_calls
                .get(&expr.span)
                .is_some_and(|&d_idx| self.tir.defs[d_idx].client),
            ExprKind::Unary { expr: e, .. } | ExprKind::Field { target: e, .. } => {
                self.expr_contains_await(e)
            }
            ExprKind::Binary { left, right, .. } => {
                self.expr_contains_await(left) || self.expr_contains_await(right)
            }
            ExprKind::Ternary {
                cond,
                then_expr,
                else_expr,
            } => {
                self.expr_contains_await(cond)
                    || self.expr_contains_await(then_expr)
                    || self.expr_contains_await(else_expr)
            }
            ExprKind::If {
                cond,
                then_block,
                else_block,
                ..
            } => {
                self.expr_contains_await(cond)
                    || self.block_contains_await(then_block)
                    || else_block
                        .as_ref()
                        .is_some_and(|eb| self.block_contains_await(eb))
            }
            ExprKind::Case {
                subject,
                arms,
                else_block,
            } => {
                self.expr_contains_await(subject)
                    || arms.iter().any(|a| self.block_contains_await(&a.body))
                    || else_block
                        .as_ref()
                        .is_some_and(|eb| self.block_contains_await(eb))
            }
            ExprKind::List(xs) | ExprKind::Tuple(xs) => {
                xs.iter().any(|x| self.expr_contains_await(x))
            }
            ExprKind::NamedTuple(fs) => fs.iter().any(|(_, x)| self.expr_contains_await(x)),
            ExprKind::EnumVariant { args, .. } => {
                args.iter().any(|a| self.expr_contains_await(&a.value))
            }
            ExprKind::Index { target, index } => {
                self.expr_contains_await(target) || self.expr_contains_await(index)
            }
            ExprKind::Str(parts) => parts.iter().any(|p| match p {
                ast::StrPart::Expr(e, _) => self.expr_contains_await(e),
                ast::StrPart::Lit(_) => false,
            }),
            _ => false,
        }
    }

    fn find_col_for_ty(&self, ty: &Ty, col_name: &str) -> Option<&ColumnInfo> {
        let cols = match ty {
            Ty::Scope(i) => &self.tir.scopes[*i].columns,
            Ty::Entity(i) => &self.tir.entities[*i].columns,
            Ty::Component(i) => &self.tir.components[*i].columns,
            _ => return None,
        };
        cols.iter().find(|c| c.name == col_name)
    }
}

fn js_ident(name: &str) -> String {
    name.replace('?', "$q")
}

fn bool_col_names(cols: &[ColumnInfo]) -> Vec<String> {
    cols.iter()
        .filter(|c| {
            matches!(c.ty, Ty::Bool)
                || matches!(&c.ty, Ty::Option(inner) if matches!(inner.as_ref(), Ty::Bool))
        })
        .map(|c| format!("{:?}", c.name))
        .collect()
}
