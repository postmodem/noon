//! Mutation and server action replies: the routing functions of every route
//! and synced table, and per route the builder of the frames a writer on that
//! route receives, run inside the writing transaction.

use std::collections::BTreeSet;

use super::js::JsEmitter;
use super::nir_js::FxCtx;
use crate::nir::OwnerKind;
use crate::rir::{Maintenance, RoutePlan, RouteSlice, RouteSliceKind, sql_table_name};
use crate::routing::{self, InstanceKey, RouteArg};
use crate::tir::{TableRef, Ty};

const REPLY_JS: &str = include_str!("reply.js");

impl<'a> JsEmitter<'a> {
    /// The reply runtime, the routing functions, one frame builder per route
    /// with guards or slices, and `__replyFrames`, which picks the builder for
    /// the request's `path`.
    pub fn emit_reply_builders(&mut self) -> String {
        let mut out = String::from(REPLY_JS);
        out.push('\n');
        let routes = self.rir.routes.clone();
        let mut builders = Vec::new();
        for rp in &routes {
            let route = self.tir.routes[rp.route_idx].clone();
            let guarded = route
                .params
                .iter()
                .any(|(_, t)| matches!(t, Ty::Scope(_) | Ty::Entity(_)));
            if !guarded && rp.slices.is_empty() {
                continue;
            }
            out.push_str(&self.emit_route_reply(rp));
            builders.push((rp.view_name.clone(), self.route_unlisted_deps(rp)));
        }
        let all_deps: BTreeSet<String> = builders.iter().flat_map(|(_, d)| d.clone()).collect();
        let quoted = |ds: &BTreeSet<String>| {
            ds.iter()
                .map(|d| format!("{d:?}"))
                .collect::<Vec<_>>()
                .join(", ")
        };
        let early = if all_deps.is_empty() {
            "  if (__tx.changes.length === 0) return null;\n".to_string()
        } else {
            format!(
                "  if (__tx.changes.length === 0 && !__txWrote(__tx, [{}])) return null;\n",
                quoted(&all_deps)
            )
        };
        let mut viewer = String::new();
        if let Some(u) = self.tir.auth_user {
            let uname = &self.tir.entities[u].name;
            viewer = format!(
                "  for (const [t, o, n] of changes) {{\n    if (t === {uname:?} && __viewer && (n !== null ? n : o).id === __viewer.id) out.viewer = n === null ? null : __viewerWire(n);\n  }}\n"
            );
        }
        out.push_str(&format!(
            "// The frames, viewer tuple, and route outcome a reply carries for a\n// writer on `path`, built inside the writing transaction.\nfunction __replyFrames(__host, __viewer, __tx, path) {{\n{early}  const changes = __foldChanges(__tx.changes);\n  const out = {{}};\n{viewer}  if (path === null) return out;\n  const matched = matchRoute(path);\n  if (matched === null || matched.badRequest || checkRouteAuthGate(matched, __viewer) !== null) return out;\n  let r = null;\n"
        ));
        for (v, deps) in &builders {
            // With writes only outside the change list, a route's frames are
            // built only when it reads one of those tables.
            let cond = if all_deps.is_empty() {
                format!("matched.name === {v:?}")
            } else if deps.is_empty() {
                format!("matched.name === {v:?} && __tx.changes.length > 0")
            } else {
                format!(
                    "matched.name === {v:?} && (__tx.changes.length > 0 || __txWrote(__tx, [{}]))",
                    quoted(deps)
                )
            };
            out.push_str(&format!(
                "  if ({cond}) r = __reply_{v}(__host, __viewer, __tx, matched, changes);\n"
            ));
        }
        out.push_str(
            "  if (r !== null) {\n    if (r.notFound) out.notFound = true;\n    else out.frames = r.frames;\n  }\n  return out;\n}\n\n",
        );
        out
    }

    /// The SQL names of the tables a route's read-revocation deps or any
    /// slice's `requery` set name whose writes the change list does not
    /// carry: `server` tables, tags, and components.
    fn route_unlisted_deps(&self, rp: &RoutePlan) -> BTreeSet<String> {
        let tir = self.tir;
        let listed: BTreeSet<&str> = routing::routed_tables(tir)
            .into_iter()
            .map(|t| tir.table_name(t))
            .collect();
        rp.read_revocation_deps
            .iter()
            .chain(
                rp.slices
                    .iter()
                    .flat_map(|s| s.maintenance.requery_on().iter()),
            )
            .filter(|t| !listed.contains(t.as_str()))
            .map(|t| sql_table_name(t))
            .collect()
    }

    /// The routing functions and the frame builder of one route.
    fn emit_route_reply(&mut self, rp: &RoutePlan) -> String {
        let tir = self.tir;
        let route = tir.routes[rp.route_idx].clone();
        let view = rp.view_name.clone();
        let mut out = String::new();

        // Routing functions, printed from NIR.
        let mut fns = Vec::new();
        for t in routing::routed_tables(tir) {
            let Some(r) = routing::table_routing(tir, rp, t) else {
                continue;
            };
            let params: Vec<String> = r
                .func
                .params
                .iter()
                .map(|l| r.func.locals[*l].name.clone())
                .collect();
            let body = self.nir_fn_stmts(&r.func, FxCtx::Host, 2);
            out.push_str(&format!(
                "function {}({}) {{\n{body}}}\n\n",
                r.func.name,
                params.join(", ")
            ));
            fns.push((tir.table_name(t).to_string(), r.func.name.clone(), r.args));
        }

        self.begin_owner(OwnerKind::Reply, &route.path);
        let mut body = String::new();
        let ind = "  ";

        // Route parameters the slices or routing functions read by column.
        let mut need_row: BTreeSet<String> = BTreeSet::new();
        for (p, _) in &route.params {
            if rp
                .slices
                .iter()
                .any(|s| super::server::slice_uses_param_col(s, p))
                || fns.iter().any(|(_, _, args)| {
                    args.iter()
                        .any(|a| matches!(a, RouteArg::ParamCol(q, _) if q == p))
                })
            {
                need_row.insert(p.clone());
            }
        }

        // The hoisted guards: answered from transaction memory, else one
        // point check each.
        for (p, pt) in &route.params {
            let t = match pt {
                Ty::Scope(i) => TableRef::Scope(*i),
                Ty::Entity(i) => TableRef::Entity(*i),
                _ => {
                    body.push_str(&format!(
                        "{ind}const __param_{p} = matched.params[{p:?}];\n"
                    ));
                    continue;
                }
            };
            let fail = "return { notFound: true };";
            if need_row.contains(p) {
                body.push_str(&self.route_guard_js(t, p, true, ind, fail));
                continue;
            }
            let keys = self.read_memo_keys(t, &format!("matched.params[{p:?}]"), None);
            let check = self.route_guard_js(t, p, false, "    ", fail);
            match keys {
                Some(keys) => body.push_str(&format!(
                    "{ind}{{\n{ind}  const __m = __txAll(__tx, [{}], false);\n{ind}  if (__m === false) return {{ notFound: true }};\n{ind}  if (__m === undefined) {{\n{check}{ind}  }}\n{ind}}}\n",
                    keys.join(", ")
                )),
                None => body.push_str(&format!("{ind}{{\n{check}{ind}}}\n")),
            }
        }

        let n = rp.slices.len();
        let keys: Vec<String> = rp
            .slices
            .iter()
            .map(|s| match routing::instance_key_val(s) {
                Some(InstanceKey::Param(p)) => format!("matched.params[{p:?}]"),
                Some(InstanceKey::Val(v)) => format!("idOf({})", self.emit_sql_val_raw_js(&v)),
                None => "null".into(),
            })
            .collect();
        body.push_str(&format!(
            "{ind}const __k = [{}];\n{ind}const __a = [{}];\n{ind}const slices = new Array({n});\n",
            keys.join(", "),
            vec!["__acc()"; n].join(", ")
        ));

        // Writes the change list does not carry (tags, components, and
        // `server` tables) re-run the slices whose read policy reads them; a
        // `Query` slice, or a count with a correlated `EXISTS`, re-runs on a
        // write to any of its tables. A slice whose branch condition is false
        // is skipped.
        let gates: Vec<String> = rp
            .slices
            .iter()
            .map(|s| match &s.branch {
                Some(c) => format!("{} && ", super::js::branch_cond_js(tir, c)),
                None => String::new(),
            })
            .collect();
        for (k, s) in rp.slices.iter().enumerate() {
            let other: Vec<String> = s
                .maintenance
                .requery_on()
                .iter()
                .filter(|x| s.requeries_on_own_table() || **x != s.table_name)
                .map(|x| format!("{:?}", sql_table_name(x)))
                .collect();
            if !other.is_empty() {
                body.push_str(&format!(
                    "{ind}if ({}__txWrote(__tx, [{}])) __a[{k}].req = true;\n",
                    gates[k],
                    other.join(", ")
                ));
            }
        }

        // Route every change; re-queries first, then each other effect on
        // its slice instance unless that instance re-runs.
        body.push_str(&format!(
            "{ind}const __e = [];\n{ind}for (const [t, o, n] of changes) {{\n{ind}  let effs;\n"
        ));
        for (i, (tname, fname, args)) in fns.iter().enumerate() {
            let mut call = vec!["o".to_string(), "n".to_string()];
            for a in args {
                call.push(match a {
                    RouteArg::Param(p) => format!("matched.params[{p:?}]"),
                    RouteArg::ParamCol(p, c) => format!("__param_{p}.{c}"),
                });
            }
            let kw = if i == 0 { "if" } else { "else if" };
            body.push_str(&format!(
                "{ind}  {kw} (t === {tname:?}) effs = {fname}({});\n",
                call.join(", ")
            ));
        }
        if fns.is_empty() {
            body.push_str(&format!("{ind}  continue;\n"));
        } else {
            body.push_str(&format!("{ind}  else continue;\n"));
        }
        body.push_str(&format!(
            "{ind}  for (const e of effs) {{\n{ind}    if (e.k !== null && e.k !== __k[e.s - 1]) continue;\n{ind}    if (e.e === \"requery\") __a[e.s - 1].req = true;\n{ind}    else __e.push([e, o, n]);\n{ind}  }}\n{ind}}}\n"
        ));
        let mut cases = String::new();
        for (k, s) in rp.slices.iter().enumerate() {
            if let RouteSliceKind::Rows = s.kind {
                cases.push_str(&self.effect_case(s, k, "    "));
            }
        }
        if !cases.is_empty() {
            body.push_str(&format!(
                "{ind}for (const [e, o, n] of __e) {{\n{ind}  const a = __a[e.s - 1];\n{ind}  if (a.req) continue;\n{ind}  switch (e.s) {{\n{cases}{ind}  }}\n{ind}}}\n"
            ));
        }

        // One frame per slice instance with changes, in slice order.
        body.push_str(&format!("{ind}const frames = [];\n"));
        for (k, s) in rp.slices.iter().enumerate() {
            let no = k + 1;
            let load = self.emit_slice_load(s, k, false);
            let reload = match s.kind {
                RouteSliceKind::Rows => {
                    format!("frames.push({{ s: {no}, k: __k[{k}], all: slices[{k}] }});")
                }
                RouteSliceKind::Count { .. } => {
                    format!("frames.push({{ s: {no}, k: __k[{k}], n: slices[{k}] }});")
                }
                // The client rebuilds a `Query` slice's key.
                RouteSliceKind::Query { .. } => {
                    format!("frames.push({{ s: {no}, k: null, all: slices[{k}] }});")
                }
            };
            body.push_str(&format!(
                "{ind}if ({}__a[{k}].req) {{\n{load}{ind}  {reload}\n{ind}}}",
                gates[k]
            ));
            if let RouteSliceKind::Rows = s.kind {
                let wire = self.wire_fn(s, k);
                body.push_str(&format!(
                    " else {{\n{wire}{ind}  const f = __deltaFrame({no}, __k[{k}], __a[{k}], {}, __wire);\n{ind}  if (f !== null) frames.push(f);\n{ind}}}\n",
                    s.wire_tuple.len()
                ));
            } else {
                body.push('\n');
            }
        }
        body.push_str(&format!("{ind}return {{ frames }};\n"));
        self.end_owner();
        out.push_str(&format!(
            "function __reply_{view}(__host, __viewer, __tx, matched, changes) {{\n{body}}}\n\n"
        ));
        out
    }

    /// How one effect on row slice `s` (index `k`) changes its pending frame.
    fn effect_case(&mut self, s: &RouteSlice, k: usize, ind: &str) -> String {
        let no = k + 1;
        let wire_cols: Vec<String> = s.wire_tuple.iter().map(|c| format!("{c:?}")).collect();
        let mut out = format!("{ind}case {no}: {{\n");
        match &s.maintenance {
            Maintenance::PolicyKeyed { .. } => {
                let mut cmp: BTreeSet<String> = s.wire_tuple.iter().cloned().collect();
                let all = match routing::policy_cols(self.tir, s.table) {
                    Some(cs) => {
                        cmp.extend(cs);
                        false
                    }
                    None => true,
                };
                let cmp: Vec<String> = cmp.iter().map(|c| format!("{c:?}")).collect();
                if !all {
                    out.push_str(&format!(
                        "{ind}  if (e.e === \"update\" && __sameCols(o, n, [{}])) break;\n",
                        cmp.join(", ")
                    ));
                }
                let t = s.table;
                let scoped =
                    matches!(t, TableRef::Entity(e) if self.tir.entities[e].scope.is_some());
                let scope_of = |img: &str| scoped.then(|| format!("{img}._scope"));
                let new_keys = self.read_memo_keys(t, "n.id", scope_of("n").as_deref());
                let old_keys = self.read_memo_keys(t, "o.id", scope_of("o").as_deref());
                let (rn, _) = self.read_image_check(t, "n");
                let (ro, deps) = self.read_image_check(t, "o");
                let now = match new_keys {
                    Some(ks) => format!("__txAll(__tx, [{}], false) ?? {rn}", ks.join(", ")),
                    None => rn,
                };
                // The old image's readability before the write: from memory,
                // or evaluated now when the transaction wrote nothing it reads.
                let unchanged = match deps {
                    Some(d) => {
                        let d: Vec<String> = d.iter().map(|x| format!("{x:?}")).collect();
                        format!("!__txWrote(__tx, [{}])", d.join(", "))
                    }
                    None => "__tx.w.length === 0".into(),
                };
                let before = format!("({unchanged} ? {ro} : undefined)");
                let before = match old_keys {
                    Some(ks) => format!("__txAll(__tx, [{}], true) ?? {before}", ks.join(", ")),
                    None => before,
                };
                out.push_str(&format!(
                    "{ind}  if (e.e !== \"leave\") {{\n{ind}    if ({now}) {{\n{ind}      __accUp(a, n);\n{ind}      break;\n{ind}    }}\n{ind}    if (e.e === \"enter\") break;\n{ind}  }}\n{ind}  const ro = {before};\n{ind}  if (ro === undefined) a.req = true;\n{ind}  else if (ro) __accRm(a, o.id);\n{ind}  break;\n"
                ));
            }
            _ => {
                out.push_str(&format!(
                    "{ind}  if (e.e === \"leave\") __accRm(a, o.id);\n{ind}  else if (e.e === \"enter\" || !__sameCols(o, n, [{}])) __accUp(a, n);\n{ind}  break;\n",
                    wire_cols.join(", ")
                ));
            }
        }
        out.push_str(&format!("{ind}}}\n"));
        out
    }

    /// `__wire(img)`: an upserted image's row in the slice's `wire:` order,
    /// built from the image when it carries every column and the presence
    /// flags need no read decision, else read with the slice's statement
    /// restricted to the row (`null` when the slice does not hold it).
    fn wire_fn(&mut self, s: &RouteSlice, k: usize) -> String {
        let tir = self.tir;
        let ind = "    ";
        let member_policy = !s.member_fallback.is_empty()
            || s.joined_tags
                .iter()
                .any(|t| tir.tags[tir.tag_by_name[t]].has_policy)
            || s.joined_components
                .iter()
                .any(|(c, _)| tir.components[tir.component_by_name[c]].has_policy);
        let tname = &s.table_name;
        let projected: BTreeSet<&String> = s.projected_columns.iter().collect();
        if !member_policy && s.wire_tuple.iter().all(|c| projected.contains(c)) {
            let vals: Vec<String> = s.wire_tuple.iter().map(|c| format!("p.{c}")).collect();
            return format!(
                "{ind}const __wire = (img) => {{ const p = __TABLE_PROJECTORS[{tname:?}](img); return [{}]; }};\n",
                vals.join(", ")
            );
        }
        // The restricted read.
        let point = s.point.clone().unwrap_or_else(|| s.term.clone());
        let st = self.stmt(point);
        let scope_js = match routing::instance_key_val(s) {
            Some(InstanceKey::Param(p)) => format!("matched.params[{p:?}]"),
            Some(InstanceKey::Val(v)) => format!("idOf({})", self.emit_sql_val_raw_js(&v)),
            None => "null".into(),
        };
        let mut binds: Vec<String> = s
            .binds
            .iter()
            .map(|b| self.slice_bind_js(b, &scope_js))
            .collect();
        if s.pk_param.is_none() {
            binds.push("__id".into());
        }
        let read = self.emit_rows_slice(s, k, &st, &binds, "      ");
        let mut out = format!(
            "{ind}const __point = (__id) => {{\n{ind}  const slices = new Array({});\n{read}{ind}  const c = slices[{k}];\n{ind}  return c[0].length === 0 ? null : c.map((x) => x[0]);\n{ind}}};\n",
            k + 1
        );
        if member_policy {
            out.push_str(&format!("{ind}const __wire = (img) => __point(img.id);\n"));
            return out;
        }
        let mut vals = Vec::new();
        let mut extras = Vec::new();
        for c in &s.wire_tuple {
            if projected.contains(c) {
                vals.push(format!("p.{c}"));
            } else {
                vals.push(format!("img[{c:?}]"));
                extras.push(format!("img[{c:?}] === undefined"));
            }
        }
        let guard = if extras.is_empty() {
            String::new()
        } else {
            format!("if ({}) return __point(img.id); ", extras.join(" || "))
        };
        out.push_str(&format!(
            "{ind}const __wire = (img) => {{ {guard}const p = __TABLE_PROJECTORS[{tname:?}](img); return [{}]; }};\n",
            vals.join(", ")
        ));
        out
    }
}
