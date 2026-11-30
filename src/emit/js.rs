//! Shared `.12pm` → ESM JavaScript emitter for expressions, statements, policies,
//! mutations, server queries, and incremental client derives.

use std::collections::{BTreeMap, HashMap};

use crate::ast::{
    self, AssignOp, AssignTarget, BinaryOp, CallArg, ColumnModifier, Expr, ExprKind, NullsOrder,
    Pattern, PatternBinding, PatternKind, PolicyAction, PolicyAudience, PolicyDecl, PolicyEffect,
    Stmt, StmtKind, StorageTier, StyleEntry, TagTier, UnaryOp,
};
use crate::rir::{RirProgram, SliceScopeBinding, sql_table_name};
use crate::tir::{
    CheckedStyle, ColumnInfo, DeriveKind, EntityOp, PolicyTarget, RelOrderKey, RelSourceKind,
    RelStage, RelationalQuery, TableRef, TirProgram, Ty,
};
use crate::vir::{CssLayer, VirProgram, class_for, prop_to_css_decls, style_state_layer_pseudo};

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
    pub in_view_or_compute: bool,
    /// Maps enum name -> variant name -> u8 discriminant (for unit enums).
    pub unit_enum_disc: HashMap<String, HashMap<String, usize>>,
    /// Tracks local variable types in current scope for exact operator/method lowering.
    pub var_types: Vec<HashMap<String, Ty>>,
}

impl<'a> JsEmitter<'a> {
    pub fn new(
        tir: &'a TirProgram,
        rir: &'a RirProgram,
        vir: &'a VirProgram,
        side: EmitSide,
    ) -> JsEmitter<'a> {
        let mut unit_enum_disc = HashMap::new();
        for e in &tir.enums {
            if e.is_unit {
                let mut m = HashMap::new();
                for (idx, v) in e.variants.iter().enumerate() {
                    m.insert(v.name.clone(), idx);
                }
                unit_enum_disc.insert(e.name.clone(), m);
            }
        }
        JsEmitter {
            tir,
            rir,
            vir,
            side,
            in_mutation: false,
            in_view_or_compute: false,
            unit_enum_disc,
            var_types: vec![HashMap::new()],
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

    pub fn emit_shared_header(&mut self) -> String {
        let mut out = String::new();

        // Enum variant name tables for `.to_s`.
        out.push_str("const __ENUM_NAMES = {\n");
        for e in &self.tir.enums {
            if e.is_unit {
                let names: Vec<String> =
                    e.variants.iter().map(|v| format!("{:?}", v.name)).collect();
                out.push_str(&format!("  {}: [{}],\n", e.name, names.join(", ")));
            }
        }
        out.push_str("};\n\n");

        // Top-level constants.
        for item in &self.tir.ast.items {
            if let ast::ItemKind::Const(c) = &item.kind {
                let val = self.emit_expr(&c.value);
                out.push_str(&format!("export const {} = {val};\n", c.name.name));
            }
        }
        out.push('\n');

        // Pure `def` functions (shared on server and client).
        for item in &self.tir.ast.items {
            if let ast::ItemKind::Def(d) = &item.kind
                && !d.client
            {
                out.push_str(&self.emit_def(d));
                out.push('\n');
            }
        }

        // Route URL builders (`Routes.<ViewName>(args)`).
        out.push_str("export const Routes = {\n");
        for route in &self.tir.routes {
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

        // Style class resolvers (shared between SSR and client DOM).
        let styles = self.tir.styles.styles.clone();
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
        for item in &self.tir.ast.items {
            if let ast::ItemKind::Def(d) = &item.kind
                && d.client
            {
                out.push_str(&self.emit_def(d));
                out.push('\n');
            }
        }
        out
    }

    pub fn emit_initial_resources(&mut self) -> String {
        let mut out = String::from("export const INITIAL_RESOURCES = {\n");
        for item in &self.tir.ast.items {
            if let ast::ItemKind::ClientResource(r) = &item.kind {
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
        }
        out.push_str("};\n");
        out
    }

    fn emit_def(&mut self, d: &ast::DefDecl) -> String {
        let idx = self.tir.def_by_name[&d.name.name];
        let info = self.tir.defs[idx].clone();
        self.push_vars();
        let mut params = Vec::new();
        if d.client {
            params.push("__ctx".to_string());
        }
        for (pname, pty) in &info.params {
            self.bind_var(pname, pty.clone());
            params.push(pname.clone());
        }
        let body = self.emit_block_returning(&d.body, info.ret != Ty::Unit);
        self.pop_vars();
        let async_kw = if d.client { "async " } else { "" };
        format!(
            "{async_kw}function fn_{}({}) {{\n{body}\n}}\n",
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
                    let spec_js = self.emit_client_relational_derive_spec(&rq);
                    out.push_str(&format!(
                        "function derive_{}({}) {{\n  const __key = {key_expr};\n  return __store.evalRelationalDerive({:?}, __key, {spec_js});\n}}\n\n",
                        info.name,
                        param_names.join(", "),
                        info.name
                    ));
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
                out.push_str(&format!(
                    "function derive_{}({}) {{\n  const __key = {key_expr};\n  return __store.evalComputeDerive({:?}, __key, {{\n    usesLocal: true,\n    depKeys: [{}],\n    compute(__store) {{\n{body}\n    }},\n  }});\n}}\n\n",
                    info.name,
                    param_names.join(", "),
                    info.name,
                    dep_keys.join(", ")
                ));
            }
            self.pop_vars();
        }

        self.in_view_or_compute = prev_vc;
        out
    }

    fn emit_client_relational_derive_spec(&mut self, rq: &RelationalQuery) -> String {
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

        let needs_full = rq.stages.iter().any(|s| {
            matches!(
                s,
                RelStage::Join { .. }
                    | RelStage::Limit { .. }
                    | RelStage::Select { .. }
                    | RelStage::First { .. }
                    | RelStage::Any { .. }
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

            let compare_js = if cmp_lines.is_empty() {
                "(__a, __b) => strCmp(__a.id, __b.id)".to_string()
            } else {
                format!(
                    "(__a, __b) => {{\n{}\n    return 0;\n  }}",
                    cmp_lines.join("\n")
                )
            };

            return format!(
                "{{\n    sourceTable: {source_table_js},\n    sourceDeriveKey: {source_derive_key_js},\n    usesLocal: {uses_local},\n    fullRecompute: false,\n    noIdRows: false,\n    matches(__row, __store) {{ return {match_expr}; }},\n    compare: {compare_js},\n    computeFull(__store) {{\n      const __src = {fetch_rows_js};\n      const __res = __src.filter((__row) => {match_expr});\n      __res.sort({compare_js});\n      return __res;\n    }},\n  }}"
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
        let no_id_rows = rq.is_first || rq.is_any || has_select || has_join;
        let compute_body =
            self.emit_relational_pipeline_body(rq, &fetch_rows_js, &source_filters, &row_ty, false);

        format!(
            "{{\n    sourceTable: {source_table_js},\n    sourceDeriveKey: {source_derive_key_js},\n    extraTables: [{}],\n    usesLocal: {uses_local},\n    fullRecompute: true,\n    noIdRows: {no_id_rows},\n    matches() {{ return true; }},\n    compare: null,\n    computeFull(__store) {{\n{compute_body}\n    }},\n  }}",
            extra_tables.join(", ")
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
        let mut sorted = false;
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
                    out.push_str(&format!(
                        "      {{\n        const __right = {fetch_right};\n        const __next = [];\n        for (const __t of __rows) {{\n          for (const __r of __right) {{\n            const __cand = [...__t, __r];\n            const [{}] = __cand;\n            if ({on_js}) __next.push(__cand);\n          }}\n        }}\n        __rows = __next;\n      }}\n",
                        pnames.join(", ")
                    ));
                    sorted = false;
                }
                RelStage::Order { keys, .. } => {
                    let cmp_lines = self.emit_tuple_order_lines(keys, &active_tys);
                    out.push_str(&format!(
                        "      __rows.sort((__ta, __tb) => {{\n{}\n        return 0;\n      }});\n",
                        cmp_lines.join("\n")
                    ));
                    sorted = true;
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

    fn emit_server_relational_query(&mut self, rq: &RelationalQuery) -> String {
        let (fetch_rows_js, row_ty) = match &rq.source.kind {
            RelSourceKind::Entity(e_idx) => {
                let ename = self.tir.entities[*e_idx].name.clone();
                let esql = sql_table_name(&ename);
                if self.side == EmitSide::Server && !self.in_view_or_compute {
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
                if self.side == EmitSide::Server && !self.in_view_or_compute {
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
                let mut call_args = vec!["__store".to_string()];
                call_args.extend(self.order_call_args(&params, args));
                let inner_ty = match &self.tir.derives[*idx].ret {
                    Ty::List(inner) => (**inner).clone(),
                    other => other.clone(),
                };
                (
                    format!("derive_{dname}({})", call_args.join(", ")),
                    inner_ty,
                )
            }
        };

        let is_server = self.side == EmitSide::Server && !self.in_view_or_compute;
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

    /// Emits server-side predicates, policies, route snapshot loaders, and mutations.
    pub fn emit_server_logic(&mut self) -> String {
        let mut out = String::new();

        // 0. Bool column metadata so SQLite 0/1 columns become JS booleans on server reads.
        out.push_str("const __BOOL_COLS = {\n");
        for sc in &self.tir.scopes {
            let bcols = bool_col_names(&sc.columns);
            if !bcols.is_empty() {
                out.push_str(&format!("  {}: [{}],\n", sc.name, bcols.join(", ")));
            }
        }
        for ent in &self.tir.entities {
            let bcols = bool_col_names(&ent.columns);
            if !bcols.is_empty() {
                out.push_str(&format!("  {}: [{}],\n", ent.name, bcols.join(", ")));
            }
        }
        for comp in &self.tir.components {
            let bcols = bool_col_names(&comp.columns);
            if !bcols.is_empty() {
                out.push_str(&format!("  {}: [{}],\n", comp.name, bcols.join(", ")));
            }
        }
        out.push_str("};\n");
        out.push_str("function __normBools(tableName, row) {\n");
        out.push_str("  if (!row) return null;\n");
        out.push_str("  const cols = __BOOL_COLS[tableName];\n");
        out.push_str("  if (cols) { for (const c of cols) { if (row[c] !== null && row[c] !== undefined) row[c] = Boolean(row[c]); } }\n");
        out.push_str("  return row;\n");
        out.push_str("}\n\n");

        // 1. Predicates
        for item in &self.tir.ast.items {
            if let ast::ItemKind::Predicate(p) = &item.kind {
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
        out.push_str("}\n\n");

        // 3. Policy evaluation functions for every scope, synced entity, synced component, synced tag.
        out.push_str(&self.emit_policies());

        // 4. Mutation functions + idempotent envelope executor.
        out.push_str(&self.emit_mutations());

        // 5. Route matching & snapshot loaders.
        out.push_str(&self.emit_route_loaders());

        out
    }

    fn emit_policies(&mut self) -> String {
        let mut out = String::new();

        // Scope policies
        for s_idx in 0..self.tir.scopes.len() {
            let sname = self.tir.scopes[s_idx].name.clone();
            let pol = self.tir.policy_for(PolicyTarget::Scope(s_idx)).cloned();
            out.push_str(&self.emit_policy_fn(
                &format!("policy_{sname}"),
                Ty::Scope(s_idx),
                pol.as_ref(),
                None,
            ));
        }

        // Synced entity policies (with scope inheritance!)
        for e_idx in 0..self.tir.entities.len() {
            if self.tir.entities[e_idx].tier != StorageTier::Synced {
                continue;
            }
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

        // Synced component policies (inheriting target.read / target.update)
        for c_idx in 0..self.tir.components.len() {
            if self.tir.components[c_idx].tier != StorageTier::Synced {
                continue;
            }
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

        // Synced tag policies (inheriting target.read / target.update)
        for t_idx in 0..self.tir.tags.len() {
            if self.tir.tags[t_idx].tier != TagTier::Synced {
                continue;
            }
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
        for item in &self.tir.ast.items {
            if let ast::ItemKind::Mutation(m) = &item.kind {
                let idx = self.tir.mutation_by_name[&m.name.name];
                let info = self.tir.mutations[idx].clone();
                mut_names.push(m.name.name.clone());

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
                            out.push_str(&format!("  const {pname} = __args[{pname:?}];\n"));
                        }
                    }
                }
                let body = self.emit_block_returning(&m.body, info.ret != Ty::Unit);
                out.push_str(&body);
                out.push_str("\n}\n\n");
                self.pop_vars();
            }
        }
        self.in_mutation = prev_mut;

        // Envelope executor with schema_version, noon_clients idempotency, OutOfOrder, SAVEPOINT m_body.
        out.push_str("const __MUTATIONS = {\n");
        for name in &mut_names {
            out.push_str(&format!("  {name}: mut_{name},\n"));
        }
        out.push_str("};\n\n");

        out.push_str(
            r#"export function executeMutation(__host, __viewer, payload) {
  const { client_id, mutation_id, schema_version, mutation, args } = payload || {};
  if (!client_id || !Number.isInteger(mutation_id) || mutation_id < 1) {
    return { httpStatus: 400, body: { status: "error", message: "invalid envelope" } };
  }
  const fn = __MUTATIONS[mutation];
  if (!fn) {
    return { httpStatus: 404, body: { status: "not_found" } };
  }

  __host.sql.exec("BEGIN IMMEDIATE");
  try {
    if (schema_version !== SCHEMA_VERSION) {
      __host.sql.exec("ROLLBACK");
      return { httpStatus: 409, body: { status: "schema_mismatch" } };
    }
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

    __host.sql.exec("SAVEPOINT m_body");
    let result;
    try {
      const val = fn(__host, __viewer, args || {});
      __host.sql.exec("RELEASE m_body");
      result = { httpStatus: 200, body: val === undefined ? { status: "ok" } : { status: "ok", result: val } };
    } catch (err) {
      __host.sql.exec("ROLLBACK TO m_body");
      __host.sql.exec("RELEASE m_body");
      if (err instanceof __NoonNotFound) {
        result = { httpStatus: 404, body: { status: "not_found" } };
      } else if (err instanceof __NoonDenied) {
        result = { httpStatus: 403, body: { status: "denied" } };
      } else {
        throw err;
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

    fn emit_route_loaders(&mut self) -> String {
        let mut out = String::new();

        // matchRoute(pathname)
        out.push_str("export function matchRoute(pathname) {\n");
        for route in &self.tir.routes {
            let vname = &self.tir.views[route.view_idx].name;
            let segs: Vec<&str> = route.path.split('/').filter(|s| !s.is_empty()).collect();
            let mut checks = Vec::new();
            let mut param_extracts = Vec::new();
            for (i, seg) in segs.iter().enumerate() {
                if let Some(pname) = seg.strip_prefix(':') {
                    param_extracts.push(format!("{pname}: decodeURIComponent(__segs[{i}])"));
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

            out.push_str("      const slices = {};\n");
            for slice in &rp.slices {
                let slice_sql_tbl = sql_table_name(&slice.table_name);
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

                out.push_str("      {\n");
                let bind_args = if let Some(pk) = &slice.pk_param {
                    format!("[matched.params[{pk:?}]]")
                } else if let Some(binding) = &slice.scope_binding {
                    match binding {
                        SliceScopeBinding::RouteParam { param_name } => {
                            format!("[matched.params[{param_name:?}]]")
                        }
                        SliceScopeBinding::Expr { expr, scope_idx } => {
                            let sc_name = &self.tir.scopes[*scope_idx].name;
                            let sc_sql = sql_table_name(sc_name);
                            let expr_js = self.emit_route_scope_expr(expr, &route.params);
                            out.push_str(&format!(
                                "        const __scRow = __srvGetRow(__host, {sc_sql:?}, {sc_name:?}, idOf({expr_js}));\n"
                            ));
                            out.push_str(&format!(
                                "        if (!__scRow || !policy_{sc_name}(__host, __viewer, \"read\", __scRow)) {{\n          slices[{:?}] = [];\n        }} else {{\n",
                                slice.table_name
                            ));
                            "[__scRow.id]".to_string()
                        }
                    }
                } else {
                    "[]".to_string()
                };

                let has_scope_expr_guard =
                    matches!(slice.scope_binding, Some(SliceScopeBinding::Expr { .. }));
                let ind = if has_scope_expr_guard {
                    "          "
                } else {
                    "        "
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
                                Some(Ty::Option(inner)) if matches!(inner.as_ref(), Ty::Bool) => {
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
                // Convert SQLite 0/1 Bool columns to true/false on client snapshot objects.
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
                if has_scope_expr_guard {
                    out.push_str("        }\n");
                }
                out.push_str("      }\n");
            }

            out.push_str("      __host.sql.exec(\"COMMIT\");\n");
            out.push_str("      return { status: \"ok\", route: matched.name, params: matched.params, schema_version: SCHEMA_VERSION, slices };\n");
            out.push_str("    }\n");
        }
        out.push_str("    __host.sql.exec(\"COMMIT\");\n    return { status: \"not_found\" };\n");
        out.push_str("  } catch (err) {\n    try { __host.sql.exec(\"ROLLBACK\"); } catch {}\n    throw err;\n  }\n}\n\n");

        out
    }

    fn emit_route_scope_expr(&mut self, expr: &Expr, route_params: &[(String, Ty)]) -> String {
        match &expr.kind {
            ExprKind::Var(v) if route_params.iter().any(|(pn, _)| pn == v) => {
                format!("__param_{v}")
            }
            ExprKind::Const(c) => c.clone(),
            ExprKind::Field { target, field } => {
                let t = self.emit_route_scope_expr(target, route_params);
                if field.name == "scope" {
                    format!("({t})._scope")
                } else {
                    format!("({t}).{}", field.name)
                }
            }
            _ => self.emit_expr(expr),
        }
    }

    pub fn emit_block_returning(&mut self, block: &ast::Block, returns_val: bool) -> String {
        let mut lines = Vec::new();
        let len = block.stmts.len();
        for (i, stmt) in block.stmts.iter().enumerate() {
            let is_last = i + 1 == len;
            if is_last && returns_val {
                match &stmt.kind {
                    StmtKind::Expr(e) if !self.tir.entity_ops.contains_key(&e.span) => {
                        lines.push(format!("  return {};", self.emit_expr(e)));
                    }
                    _ => lines.push(self.emit_stmt(stmt, 2)),
                }
            } else {
                lines.push(self.emit_stmt(stmt, 2));
            }
        }
        lines.join("\n")
    }

    pub fn emit_stmt(&mut self, stmt: &Stmt, indent: usize) -> String {
        let pad = " ".repeat(indent);
        match &stmt.kind {
            StmtKind::Assign {
                target, op, value, ..
            } => match target {
                AssignTarget::Local(ident) => {
                    let v_js = self.emit_expr(value);
                    let already_declared = self.lookup_var_ty(&ident.name).is_some();
                    if !already_declared && *op == AssignOp::Assign {
                        let ty = self.infer_expr_ty(value);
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
                format!("{pad}await __ctx.host.navigate({t});")
            }
            StmtKind::Expr(e) => {
                if let Some(&op) = self.tir.entity_ops.get(&e.span) {
                    return self.emit_entity_op_stmt(op, e, indent);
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
                (
                    "__host.clock.now()".to_string(),
                    "__host.clock.now()".to_string(),
                )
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

        format!(
            "{pad}{{\n{pad}  const __newRow = {{ __noon_table: {tname:?}, {} }};\n{pad}  if (!policy_{tname}(__host, __viewer, \"insert\", __newRow)) throw new __NoonDenied();\n{pad}  __host.sql.run({insert_sql:?}, [{}]);\n{pad}}}",
            obj_fields.join(", "),
            col_vals.join(", ")
        )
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
        // Automatically update any `stamped` columns on the table from `host.clock.now()`.
        for col in &cols {
            if col.modifier == ColumnModifier::Stamped {
                set_clauses.push(format!("{} = ?", col.name));
                set_vals.push("__host.clock.now()".into());
                patch_fields.push(format!("{}: __host.clock.now()", col.name));
            }
        }

        let update_sql = format!(
            "UPDATE {sql_tbl} SET {} WHERE id = ?",
            set_clauses.join(", ")
        );

        format!(
            "{pad}{{\n{pad}  const __cur = __srvGetRow(__host, {sql_tbl:?}, {tname:?}, idOf({target_js}));\n{pad}  if (!__cur || !policy_{tname}(__host, __viewer, \"read\", __cur)) throw new __NoonNotFound();\n{pad}  if (!policy_{tname}(__host, __viewer, \"update\", __cur)) throw new __NoonDenied();\n{pad}  const __next = {{ ...__cur, {} }};\n{pad}  if (!policy_{tname}(__host, __viewer, \"update\", __next)) throw new __NoonDenied();\n{pad}  __host.sql.run({update_sql:?}, [{}, __cur.id]);\n{pad}}}",
            patch_fields.join(", "),
            set_vals.join(", ")
        )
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

        format!(
            "{pad}{{\n{pad}  const __cur = __srvGetRow(__host, {sql_tbl:?}, {tname:?}, idOf({target_js}));\n{pad}  if (!__cur || !policy_{tname}(__host, __viewer, \"read\", __cur)) throw new __NoonNotFound();\n{pad}  if (!policy_{tname}(__host, __viewer, \"delete\", __cur)) throw new __NoonDenied();\n{pad}  __host.sql.run({del_sql:?}, [__cur.id]);\n{pad}}}"
        )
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
                (
                    "__host.clock.now()".to_string(),
                    "__host.clock.now()".to_string(),
                )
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

        format!(
            "{pad}{{\n{pad}  const __tRow = __srvGetRow(__host, {target_sql:?}, {target_name:?}, idOf({target_js}));\n{pad}  if (!__tRow || !policy_{target_name}(__host, __viewer, \"read\", __tRow)) throw new __NoonNotFound();\n{pad}  const __existing = __srvGetComp(__host, {comp_sql:?}, {comp_name:?}, __tRow.id);\n{pad}  const __cRow = {{ {} }};\n{pad}  const __act = __existing ? \"update\" : \"insert\";\n{pad}  if (!policy_{comp_name}(__host, __viewer, __act, __tRow.id, __cRow)) throw new __NoonDenied();\n{pad}  __host.sql.run({sql:?}, [{}]);\n{pad}}}",
            obj_fields.join(", "),
            col_vals.join(", ")
        )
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
        format!(
            "{pad}{{\n{pad}  const __tRow = __srvGetRow(__host, {target_sql:?}, {target_name:?}, idOf({target_js}));\n{pad}  if (!__tRow || !policy_{target_name}(__host, __viewer, \"read\", __tRow)) throw new __NoonNotFound();\n{pad}  const __existing = __srvGetComp(__host, {comp_sql:?}, {comp_name:?}, __tRow.id);\n{pad}  if (!__existing) {{\n{pad}    if (!policy_{target_name}(__host, __viewer, \"update\", __tRow)) throw new __NoonDenied();\n{pad}  }} else {{\n{pad}    if (!policy_{comp_name}(__host, __viewer, \"delete\", __tRow.id, __existing)) throw new __NoonDenied();\n{pad}    __host.sql.run({del_sql:?}, [__tRow.id]);\n{pad}  }}\n{pad}}}"
        )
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
        format!(
            "{pad}{{\n{pad}  const __tRow = __srvGetRow(__host, {target_sql:?}, {target_name:?}, idOf({target_js}));\n{pad}  if (!__tRow || !policy_{target_name}(__host, __viewer, \"read\", __tRow)) throw new __NoonNotFound();\n{pad}  if (!policy_{tag_name}(__host, __viewer, \"delete\", __tRow.id, __tRow)) throw new __NoonDenied();\n{pad}  __host.sql.run({del_sql:?}, [__tRow.id]);\n{pad}}}"
        )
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
        format!(
            "{pad}{{\n{pad}  const __tRow = __srvGetRow(__host, {target_sql:?}, {target_name:?}, idOf({target_js}));\n{pad}  if (!__tRow || !policy_{target_name}(__host, __viewer, \"read\", __tRow)) throw new __NoonNotFound();\n{pad}  if (!policy_{tag_name}(__host, __viewer, \"insert\", __tRow.id, __tRow)) throw new __NoonDenied();\n{pad}  __host.sql.run({ins_sql:?}, [__tRow.id]);\n{pad}}}"
        )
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
                        ast::StrPart::Expr(e) => self.emit_to_s_expr(e),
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
                    } else {
                        format!("fn_{jn}()")
                    }
                } else if self.tir.zero_arg_predicate_calls.contains_key(&expr.span) {
                    format!("pred_{}(__host)", js_ident(name))
                } else {
                    name.clone()
                }
            }
            ExprKind::Const(name) => name.clone(),
            ExprKind::TypeRef(name) => {
                if self.tir.zero_arg_derive_calls.contains_key(&expr.span) {
                    return format!("derive_{name}(__store)");
                }
                match name.as_str() {
                    "None" => "null".to_string(),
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
                if let Some(m) = self.unit_enum_disc.get(&enum_name.name)
                    && let Some(&disc) = m.get(&variant.name)
                {
                    return format!("{disc}");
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
                        ("Id", "new") => return "newUuidV7(__ctx.host)".to_string(),
                        ("Instant", "now") => return "__ctx.host.clock.now()".to_string(),
                        ("OrderKey", "first") => return "OrderKey.first()".to_string(),
                        ("Routes", view_name) => return format!("Routes.{view_name}()"),
                        _ => {}
                    }
                    if self.tir.client_resource_by_name.contains_key(type_name) {
                        return format!("__store.resources.{type_name}.{}", field.name);
                    }
                    if let Some(m) = self.unit_enum_disc.get(type_name)
                        && let Some(&disc) = m.get(&field.name)
                    {
                        return format!("{disc}");
                    }
                    if self.tir.enum_by_name.contains_key(type_name) {
                        return format!("({{ __tag: {:?} }})", field.name);
                    }
                }

                let t_ty = self.infer_expr_ty(target);
                let t_js = self.emit_expr(target);

                match field.name.as_str() {
                    "length" | "len" => {
                        return match t_ty {
                            Ty::String => format!("strLen({t_js})"),
                            _ => format!("({t_js}).length"),
                        };
                    }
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
                format!("({t_js}).{}", field.name)
            }
            ExprKind::MethodCall {
                target,
                method,
                args,
                ..
            } => self.emit_method_call(target, method, args),
            ExprKind::Call { callee, args, .. } => self.emit_call(callee, args),
            ExprKind::Index { target, index } => {
                format!(
                    "listGet({}, {})",
                    self.emit_expr(target),
                    self.emit_expr(index)
                )
            }
            ExprKind::If {
                cond,
                negate,
                then_block,
                else_block,
            } => {
                let c = self.emit_expr(cond);
                let test = if *negate { format!("!({c})") } else { c };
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
                format!("(() => {{\n  if ({test}) {{\n{t}\n  }} else {{\n{e}\n  }}\n}})()")
            }
            ExprKind::Case {
                subject,
                arms,
                else_block,
            } => {
                let subj_ty = self.infer_expr_ty(subject);
                let subj = self.emit_expr(subject);
                let mut out = format!("(() => {{\n  const __subj = {subj};\n");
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
                out.push_str("})()");
                out
            }
            _ => "null".to_string(),
        }
    }

    fn emit_to_s_expr(&mut self, expr: &Expr) -> String {
        let ty = self.infer_expr_ty(expr);
        let js = self.emit_expr(expr);
        if let Ty::Enum(idx) = ty
            && self.tir.enums[idx].is_unit
        {
            return format!("toS({js}, __ENUM_NAMES.{})", self.tir.enums[idx].name);
        }
        format!("toS({js})")
    }

    fn emit_method_call(&mut self, target: &Expr, method: &ast::Ident, args: &[CallArg]) -> String {
        if let ExprKind::TypeRef(type_name) = &target.kind {
            match (type_name.as_str(), method.name.as_str()) {
                ("Id", "new") => return "newUuidV7(__ctx.host)".to_string(),
                ("Instant", "now") => return "__ctx.host.clock.now()".to_string(),
                ("OrderKey", "first") => return "OrderKey.first()".to_string(),
                ("OrderKey", "after" | "before" | "between") => {
                    let a: Vec<String> = args.iter().map(|x| self.emit_expr(&x.value)).collect();
                    return format!("OrderKey.{}({})", method.name, a.join(", "));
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
                        if self.in_mutation {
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
                        let mut ordered = vec!["__store".to_string()];
                        ordered.extend(self.order_call_args(&params, args));
                        return format!("derive_{name}({})", ordered.join(", "));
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
                    if info.client {
                        ordered.push("__ctx".to_string());
                    }
                    ordered.extend(self.order_call_args(&info.params, args));
                    let call = format!("fn_{}({})", js_ident(name), ordered.join(", "));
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
                if let Some(m) = self.unit_enum_disc.get(&enum_name.name)
                    && let Some(&disc) = m.get(&variant.name)
                {
                    return format!("{subj} === {disc}");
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
            ExprKind::Var(name) => {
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
            ExprKind::TypeRef(_) => {
                if let Some(&d_idx) = self.tir.zero_arg_derive_calls.get(&expr.span) {
                    return self.tir.derives[d_idx].ret.clone();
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
                        return Ty::Stamped(Box::new(self.infer_expr_ty(&args[0].value)));
                    }
                    return Ty::Stamped(Box::new(Ty::Error));
                }
                self.tir
                    .enum_by_name
                    .get(&enum_name.name)
                    .map(|&i| Ty::Enum(i))
                    .unwrap_or(Ty::Error)
            }
            ExprKind::Ternary { then_expr, .. } => self.infer_expr_ty(then_expr),
            ExprKind::Field { target, field } => {
                if let ExprKind::TypeRef(tname) = &target.kind {
                    match (tname.as_str(), field.name.as_str()) {
                        ("OrderKey", "first") => return Ty::OrderKey,
                        ("Instant", "now") => return Ty::Instant,
                        ("Routes", _) => return Ty::RouteTarget,
                        _ => {}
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
                let t_ty = self.infer_expr_ty(target);
                match field.name.as_str() {
                    "length" | "len" | "to_i" | "floor" | "ceil" | "round" | "to_ms" => {
                        return Ty::Int;
                    }
                    "to_f" => return Ty::Float,
                    "to_s" => return Ty::String,
                    "id" => {
                        return match t_ty {
                            Ty::Scope(i) => Ty::Id(TableRef::Scope(i)),
                            Ty::Entity(i) => Ty::Id(TableRef::Entity(i)),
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
            ExprKind::Call { callee, .. } => match &callee.kind {
                ExprKind::TypeRef(name) => self
                    .tir
                    .derive_by_name
                    .get(name)
                    .map(|&i| self.tir.derives[i].ret.clone())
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
                if let ExprKind::TypeRef(tname) = &target.kind
                    && matches!(method.name.as_str(), "get" | "get!")
                {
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
                match method.name.as_str() {
                    "to_f" | "to_float" => Ty::Float,
                    "to_i" | "to_int" | "floor" | "ceil" | "round" | "to_ms" | "length" => Ty::Int,
                    "to_s" => Ty::String,
                    "has?" => Ty::Bool,
                    "slice" => self.infer_expr_ty(target),
                    "get" => {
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
            _ => Ty::Error,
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
