//! SSR HTML and client DOM emitters for `route` and `view` declarations.

use crate::ast::{self, Block, CallArg, EachKey, Expr, ExprKind, Ident, Stmt, StmtKind, TagTier};
use crate::tir::Ty;
use crate::vir::{CssLayer, class_for, element_args_to_css_decls};

use super::js::JsEmitter;

pub fn emit_ssr_views(js: &mut JsEmitter<'_>) -> String {
    let prev_vc = js.in_view_or_compute;
    js.in_view_or_compute = true;

    let mut out = String::new();
    let mut views: Vec<ast::ViewDecl> = js
        .tir
        .ast
        .items
        .iter()
        .filter_map(|item| match &item.kind {
            ast::ItemKind::View(v) => Some(v.clone()),
            _ => None,
        })
        .collect();
    views.sort_by(|a, b| a.name.name.cmp(&b.name.name));

    for v in &views {
        let v_idx = js.tir.view_by_name[&v.name.name];
        let params = js.tir.views[v_idx].params.clone();
        js.push_vars();
        let mut pnames = vec!["__store".to_string()];
        for (pn, pt) in &params {
            js.bind_var(pn, pt.clone());
            pnames.push(pn.clone());
        }
        out.push_str(&format!(
            "function ssr_{}({}) {{\n  let __out = \"\";\n",
            v.name.name,
            pnames.join(", ")
        ));
        emit_ssr_block(js, &v.body, false, &mut out, 2);
        out.push_str("  return __out;\n}\n\n");
        js.pop_vars();
    }

    // Route SSR dispatcher: `renderRouteSSR(matched, snap)`
    out.push_str("export function renderRouteSSR(matched, snap) {\n");
    out.push_str("  const __store = new ClientStore(INITIAL_RESOURCES);\n");
    out.push_str(
        "  if (snap.status === \"ok\") __store.applySnapshot(snap.slices, snap.viewer ?? null, snap.aggregates ?? {});\n",
    );
    let mut routes: Vec<ast::RouteDecl> = js
        .tir
        .ast
        .items
        .iter()
        .filter_map(|item| match &item.kind {
            ast::ItemKind::Route(r) => Some(r.clone()),
            _ => None,
        })
        .collect();
    routes.sort_by_key(|r| crate::check::route_specificity_key(&r.path));
    for r in &routes {
        let vname = &r.view.name;
        let v_idx = js.tir.view_by_name[vname];
        let r_idx = js.tir.route_by_view[&v_idx];
        let params = js.tir.routes[r_idx].params.clone();

        out.push_str(&format!("  if (matched.name === {vname:?}) {{\n"));
        out.push_str("    if (snap.status !== \"ok\") {\n      let __out = \"\";\n");
        js.push_vars();
        emit_ssr_block(js, &r.not_found, false, &mut out, 6);
        js.pop_vars();
        out.push_str("      return __out;\n    }\n");

        let mut call_args = vec!["__store".to_string()];
        for (pn, pt) in &params {
            match pt {
                Ty::Scope(s_idx) => {
                    let sname = &js.tir.scopes[*s_idx].name;
                    call_args.push(format!("__store.getRow({sname:?}, matched.params[{pn:?}])"));
                }
                Ty::Entity(e_idx) => {
                    let ename = &js.tir.entities[*e_idx].name;
                    call_args.push(format!("__store.getRow({ename:?}, matched.params[{pn:?}])"));
                }
                _ => call_args.push(format!("matched.params[{pn:?}]")),
            }
        }
        out.push_str(&format!(
            "    return ssr_{vname}({});\n  }}\n",
            call_args.join(", ")
        ));
    }
    out.push_str("  return \"\";\n}\n\n");

    js.in_view_or_compute = prev_vc;
    out
}

pub fn emit_client_views(js: &mut JsEmitter<'_>) -> String {
    let prev_vc = js.in_view_or_compute;
    js.in_view_or_compute = true;

    let mut out = String::new();
    let mut views: Vec<ast::ViewDecl> = js
        .tir
        .ast
        .items
        .iter()
        .filter_map(|item| match &item.kind {
            ast::ItemKind::View(v) => Some(v.clone()),
            _ => None,
        })
        .collect();
    views.sort_by(|a, b| a.name.name.cmp(&b.name.name));
    let mut el_seq = 0usize;

    for v in &views {
        let v_idx = js.tir.view_by_name[&v.name.name];
        let params = js.tir.views[v_idx].params.clone();
        js.push_vars();
        let mut pnames = vec!["__parent".to_string(), "__ctx".to_string()];
        for (pn, pt) in &params {
            js.bind_var(pn, pt.clone());
            pnames.push(pn.clone());
        }
        out.push_str(&format!(
            "function mount_{}({}) {{\n  const __store = __ctx.store;\n  __ctx.host.countRender?.();\n",
            v.name.name,
            pnames.join(", ")
        ));
        emit_dom_block(js, &v.body, "__parent", false, &mut el_seq, &mut out, 2);
        out.push_str("}\n\n");
        js.pop_vars();
    }

    // Route client mounter & browser bootstrap
    out.push_str("export const __NOON_CANCEL = Symbol(\"noon_cancel\");\n\n");
    out.push_str(
        r#"async function __runHandler(__ctx, fn) {
  const inv = {
    calledAction: false,
    sessionChanged: false,
    navigated: false,
    routeGen: __ctx.host.routeGeneration ?? 0,
  };
  const hCtx = { ...__ctx, inv, instant: __ctx.host.clock.now() };
  try {
    await fn(hCtx);
  } catch (err) {
    if (err !== __NOON_CANCEL) throw err;
  } finally {
    if (
      (inv.calledAction || inv.sessionChanged) &&
      !inv.navigated &&
      inv.routeGen === (__ctx.host.routeGeneration ?? 0) &&
      typeof __ctx.host.refreshRoute === "function"
    ) {
      await __ctx.host.refreshRoute();
    }
  }
}

"#,
    );
    out.push_str(
        "export function createStore() {\n  return new ClientStore(INITIAL_RESOURCES);\n}\n\n",
    );
    out.push_str("export function mountRoute(__root, __store, __host, __init) {\n");
    out.push_str("  const __ctx = { store: __store, host: __host, doc: __host.doc };\n");
    out.push_str("  function __render() {\n");
    out.push_str("    if (__store.awaitingSessionSync) return;\n");
    out.push_str("    let __focusInfo = null;\n");
    out.push_str("    const __ae = __ctx.doc && __ctx.doc.activeElement;\n");
    out.push_str("    if (__ae && (__ae.tagName === \"INPUT\" || __ae.tagName === \"TEXTAREA\") && typeof __root.contains === \"function\" && __root.contains(__ae)) {\n");
    out.push_str("      const __lbl = __ae.getAttribute(\"aria-label\") || \"\";\n");
    out.push_str("      const __cands = Array.from(__root.querySelectorAll(asciiLower(__ae.tagName))).filter((n) => (n.getAttribute(\"aria-label\") || \"\") === __lbl);\n");
    out.push_str("      let __selStart = null, __selEnd = null, __selDir = null;\n");
    out.push_str("      try { __selStart = __ae.selectionStart; __selEnd = __ae.selectionEnd; __selDir = __ae.selectionDirection; } catch {}\n");
    out.push_str("      __focusInfo = { tag: asciiLower(__ae.tagName), label: __lbl, index: __cands.indexOf(__ae), selStart: __selStart, selEnd: __selEnd, selDir: __selDir };\n");
    out.push_str("    }\n");
    out.push_str("    const __frag = __ctx.doc.createDocumentFragment();\n");
    let mut routes: Vec<ast::RouteDecl> = js
        .tir
        .ast
        .items
        .iter()
        .filter_map(|item| match &item.kind {
            ast::ItemKind::Route(r) => Some(r.clone()),
            _ => None,
        })
        .collect();
    routes.sort_by_key(|r| crate::check::route_specificity_key(&r.path));
    for r in &routes {
        let vname = &r.view.name;
        let v_idx = js.tir.view_by_name[vname];
        let r_idx = js.tir.route_by_view[&v_idx];
        let params = js.tir.routes[r_idx].params.clone();

        out.push_str(&format!("    if (__init.route === {vname:?}) {{\n"));
        out.push_str("      if (__init.status !== \"ok\") {\n");
        js.push_vars();
        emit_dom_block(js, &r.not_found, "__frag", false, &mut el_seq, &mut out, 8);
        js.pop_vars();
        out.push_str("      } else {\n");
        let mut call_args = vec!["__frag".to_string(), "__ctx".to_string()];
        let mut guards = Vec::new();
        for (pn, pt) in &params {
            match pt {
                Ty::Scope(s_idx) => {
                    let sname = &js.tir.scopes[*s_idx].name;
                    let var = format!("__rp_{pn}");
                    out.push_str(&format!(
                        "        const {var} = __store.getRow({sname:?}, __init.params[{pn:?}]);\n"
                    ));
                    guards.push(format!("!{var}"));
                    call_args.push(var);
                }
                Ty::Entity(e_idx) => {
                    let ename = &js.tir.entities[*e_idx].name;
                    let var = format!("__rp_{pn}");
                    out.push_str(&format!(
                        "        const {var} = __store.getRow({ename:?}, __init.params[{pn:?}]);\n"
                    ));
                    guards.push(format!("!{var}"));
                    call_args.push(var);
                }
                _ => call_args.push(format!("__init.params[{pn:?}]")),
            }
        }
        if !guards.is_empty() {
            out.push_str(&format!("        if ({}) return;\n", guards.join(" || ")));
        }
        out.push_str(&format!(
            "        mount_{vname}({});\n      }}\n    }}\n",
            call_args.join(", ")
        ));
    }
    out.push_str("    while (__root.firstChild) __root.removeChild(__root.firstChild);\n");
    out.push_str("    __root.appendChild(__frag);\n");
    out.push_str("    if (__focusInfo && __focusInfo.index >= 0) {\n");
    out.push_str("      const __nextCands = Array.from(__root.querySelectorAll(__focusInfo.tag)).filter((n) => (n.getAttribute(\"aria-label\") || \"\") === __focusInfo.label);\n");
    out.push_str("      const __target = __nextCands[__focusInfo.index];\n");
    out.push_str("      if (__target && typeof __target.focus === \"function\") {\n");
    out.push_str("        __target.focus({ preventScroll: true });\n");
    out.push_str("        if (__focusInfo.selStart !== null && __focusInfo.selEnd !== null) {\n");
    out.push_str("          try { __target.setSelectionRange(__focusInfo.selStart, __focusInfo.selEnd, __focusInfo.selDir || undefined); } catch {}\n");
    out.push_str("        }\n");
    out.push_str("      }\n");
    out.push_str("    }\n");
    out.push_str("  }\n");
    out.push_str("  __render();\n");
    out.push_str("  const __unsub = __store.subscribe(__render);\n");
    out.push_str("  return { unmount: __unsub, rerender: __render };\n}\n\n");

    // Browser auto-hydration when loaded directly in a real browser window.
    out.push_str(
        r#"if (typeof window !== "undefined" && typeof document !== "undefined") {
  const initEl = document.getElementById("__noon_init");
  if (initEl) {
    const init = JSON.parse(initEl.textContent || "{}");
    const store = createStore();
    if (init.status === "ok" && init.slices) store.applySnapshot(init.slices, init.viewer ?? null, init.aggregates ?? {});
    let clientId = "browser_" + Math.random().toString(36).slice(2, 10);
    let nextMutId = 1;
    const host = {
      routeGeneration: 0,
      clock: { now: () => Date.now() },
      rng: { nextU32: () => (Math.random() * 0xffffffff) >>> 0 },
      doc: document,
      async refreshRoute() {
        const snapRes = await fetch(window.location.pathname, {
          headers: { accept: "application/vnd.noon+json" },
        });
        const snap = await snapRes.json();
        if (snap.status === "redirect" && snap.location) {
          await host.navigate(snap.location);
          return;
        }
        if (snap.status === "ok") {
          store.applySnapshot(snap.slices, snap.viewer ?? null, snap.aggregates ?? {});
        } else {
          store.awaitingSessionSync = false;
          window.location.reload();
        }
      },
      async dispatchMutation(mutation, args) {
        const res = await fetch("/_noon/mutate", {
          method: "POST",
          headers: { "content-type": "application/json", "x-noon-request": "1" },
          body: JSON.stringify({
            client_id: clientId,
            mutation_id: nextMutId++,
            schema_version: init.schema_version,
            mutation,
            args,
          }),
        });
        const data = await res.json();
        if (res.status === 409 && data.status === "schema_mismatch") {
          window.location.reload();
          return data;
        }
        if (data.status === "ok") {
          await host.refreshRoute();
        }
        return data;
      },
      async dispatchAction(action, args, inv) {
        const startGen = host.routeGeneration;
        store.beginAction(action);
        try {
          const res = await fetch("/_noon/action", {
            method: "POST",
            headers: { "content-type": "application/json", "x-noon-request": "1" },
            body: JSON.stringify({
              schema_version: init.schema_version,
              action,
              args,
            }),
          });
          const data = await res.json();
          if (res.status === 409 && data.status === "schema_mismatch") {
            window.location.reload();
            throw __NOON_CANCEL;
          }
          if (data.status !== "ok") {
            throw __NOON_CANCEL;
          }
          if (inv) inv.calledAction = true;
          if (data.session_changed) {
            if (inv) inv.sessionChanged = true;
            store.resetAll();
            clientId = "browser_" + Math.random().toString(36).slice(2, 10);
            nextMutId = 1;
            if (host.routeGeneration !== startGen) {
              await host.refreshRoute();
              throw __NOON_CANCEL;
            }
          } else if (host.routeGeneration !== startGen) {
            throw __NOON_CANCEL;
          }
          return data.value;
        } catch (err) {
          if (err === __NOON_CANCEL) throw err;
          throw __NOON_CANCEL;
        } finally {
          store.endAction(action);
        }
      },
      async navigate(path) {
        host.routeGeneration += 1;
        window.location.assign(path);
      },
    };
    mountRoute(document.body, store, host, init);
  }
}
"#,
    );

    js.in_view_or_compute = prev_vc;
    out
}

fn emit_ssr_block(
    js: &mut JsEmitter<'_>,
    block: &Block,
    in_chrome: bool,
    out: &mut String,
    indent: usize,
) {
    for stmt in &block.stmts {
        emit_ssr_stmt(js, stmt, in_chrome, out, indent);
    }
}

fn emit_ssr_stmt(
    js: &mut JsEmitter<'_>,
    stmt: &Stmt,
    in_chrome: bool,
    out: &mut String,
    indent: usize,
) {
    let pad = " ".repeat(indent);
    match &stmt.kind {
        StmtKind::Assign { .. } => {
            out.push_str(&js.emit_stmt(stmt, indent));
            out.push('\n');
        }
        StmtKind::Element {
            name, args, body, ..
        } => {
            emit_ssr_element(js, &name.name, args, body.as_ref(), in_chrome, out, indent);
        }
        StmtKind::Each {
            collection,
            binding,
            body,
            ..
        } => {
            let coll = js.emit_expr(collection);
            let elem_ty = match js.infer_expr_ty(collection) {
                Ty::List(inner) => *inner,
                _ => Ty::Error,
            };
            let loop_var = if binding.name == "_" {
                "__item"
            } else {
                &binding.name
            };
            out.push_str(&format!("{pad}for (const {loop_var} of {coll}) {{\n"));
            js.push_vars();
            if binding.name != "_" {
                js.bind_var(&binding.name, elem_ty);
            }
            emit_ssr_block(js, body, in_chrome, out, indent + 2);
            js.pop_vars();
            out.push_str(&format!("{pad}}}\n"));
        }
        StmtKind::Every {
            entity,
            components,
            scope,
            with_filters,
            without_filters,
            order,
            bindings,
            body,
        } => {
            emit_every_header(
                js,
                entity,
                components,
                scope.as_ref(),
                with_filters,
                without_filters,
                order.as_ref(),
                bindings,
                out,
                indent,
            );
            emit_ssr_block(js, body, in_chrome, out, indent + 4);
            js.pop_vars();
            out.push_str(&format!("{pad}  }}\n{pad}}}\n"));
        }
        StmtKind::PostfixIf {
            stmt: inner,
            cond,
            negate,
        } => {
            let c = js.emit_expr(cond);
            let test = if *negate { format!("!({c})") } else { c };
            out.push_str(&format!("{pad}if ({test}) {{\n"));
            emit_ssr_stmt(js, inner, in_chrome, out, indent + 2);
            out.push_str(&format!("{pad}}}\n"));
        }
        StmtKind::Expr(expr) => match &expr.kind {
            ExprKind::If {
                cond,
                negate,
                then_block,
                else_block,
            } => {
                let c = js.emit_expr(cond);
                let test = if *negate { format!("!({c})") } else { c };
                out.push_str(&format!("{pad}if ({test}) {{\n"));
                js.push_vars();
                emit_ssr_block(js, then_block, in_chrome, out, indent + 2);
                js.pop_vars();
                out.push_str(&format!("{pad}}}\n"));
                if let Some(eb) = else_block {
                    out.push_str(&format!("{pad}else {{\n"));
                    js.push_vars();
                    emit_ssr_block(js, eb, in_chrome, out, indent + 2);
                    js.pop_vars();
                    out.push_str(&format!("{pad}}}\n"));
                }
            }
            ExprKind::Case {
                subject,
                arms,
                else_block,
            } => {
                let subj_ty = js.infer_expr_ty(subject);
                let subj = js.emit_expr(subject);
                out.push_str(&format!("{pad}{{\n{pad}  const __subj = {subj};\n"));
                for (i, arm) in arms.iter().enumerate() {
                    let kw = if i == 0 { "if" } else { "else if" };
                    let conds: Vec<String> = arm
                        .patterns
                        .iter()
                        .map(|pat| js.emit_pattern_cond("__subj", pat))
                        .collect();
                    out.push_str(&format!("{pad}  {kw} ({}) {{\n", conds.join(" || ")));
                    js.push_vars();
                    if arm.patterns.len() == 1 {
                        out.push_str(&js.emit_pattern_bindings(
                            "__subj",
                            &arm.patterns[0],
                            &subj_ty,
                        ));
                    }
                    emit_ssr_block(js, &arm.body, in_chrome, out, indent + 4);
                    js.pop_vars();
                    out.push_str(&format!("{pad}  }}\n"));
                }
                if let Some(eb) = else_block {
                    out.push_str(&format!("{pad}  else {{\n"));
                    js.push_vars();
                    emit_ssr_block(js, eb, in_chrome, out, indent + 4);
                    js.pop_vars();
                    out.push_str(&format!("{pad}  }}\n"));
                }
                out.push_str(&format!("{pad}}}\n"));
            }
            ExprKind::TypeRef(vname) if js.tir.zero_arg_view_calls.contains_key(&expr.span) => {
                out.push_str(&format!("{pad}__out += ssr_{vname}(__store);\n"));
            }
            ExprKind::Call { callee, args, .. } => {
                if let ExprKind::TypeRef(vname) = &callee.kind
                    && let Some(&v_idx) = js.tir.view_by_name.get(vname)
                {
                    let when_expr = find_named_arg(args, "when").map(|e| js.emit_expr(e));
                    let regular: Vec<CallArg> = args
                        .iter()
                        .filter(|a| a.name.as_ref().map(|k| k.name.as_str()) != Some("when"))
                        .cloned()
                        .collect();
                    let params = js.tir.views[v_idx].params.clone();
                    let mut call_args = vec!["__store".to_string()];
                    call_args.extend(js.order_call_args(&params, &regular));
                    let line = format!("__out += ssr_{vname}({});", call_args.join(", "));
                    if let Some(w) = when_expr {
                        out.push_str(&format!("{pad}if ({w}) {{ {line} }}\n"));
                    } else {
                        out.push_str(&format!("{pad}{line}\n"));
                    }
                    return;
                }
                let val = js.emit_expr(expr);
                out.push_str(&format!("{pad}__out += escapeHtml({val});\n"));
            }
            _ => {
                let val = js.emit_expr(expr);
                out.push_str(&format!("{pad}__out += escapeHtml({val});\n"));
            }
        },
        _ => {}
    }
}

fn emit_ssr_element(
    js: &mut JsEmitter<'_>,
    el: &str,
    args: &[CallArg],
    body: Option<&Block>,
    in_chrome: bool,
    out: &mut String,
    indent: usize,
) {
    let pad = " ".repeat(indent);
    let when_js = find_named_arg(args, "when").map(|e| js.emit_expr(e));
    if let Some(w) = &when_js {
        out.push_str(&format!("{pad}if ({w}) {{\n"));
    }
    let ip = if when_js.is_some() {
        indent + 2
    } else {
        indent
    };
    let p = " ".repeat(ip);

    let html_tag = html_tag_for(el);
    let child_in_chrome = in_chrome || matches!(el, "Aside" | "Nav" | "Header" | "Footer");
    let class_expr = build_class_expr(js, el, args, body, child_in_chrome);

    out.push_str(&format!("{p}{{\n"));
    out.push_str(&format!("{p}  let __attrs = \"\";\n"));
    out.push_str(&format!(
        "{p}  const __c = {class_expr};\n{p}  if (__c) __attrs += ` class=\"${{escapeHtml(__c)}}\"`;\n"
    ));

    if el == "Button" {
        let is_submit = matches!(
            find_named_arg(args, "submit"),
            Some(Expr {
                kind: ExprKind::Bool(true),
                ..
            })
        );
        let btn_type = if is_submit { "submit" } else { "button" };
        out.push_str(&format!("{p}  __attrs += ' type=\"{btn_type}\"';\n"));
    }
    if el == "Input" {
        let input_type = input_kind_type(args);
        out.push_str(&format!("{p}  __attrs += ' type=\"{input_type}\"';\n"));
    }
    if el == "Link"
        && let Some(to_e) = find_named_arg(args, "to")
    {
        let href = js.emit_expr(to_e);
        out.push_str(&format!(
            "{p}  __attrs += ` href=\"${{escapeHtml({href})}}\"`;\n"
        ));
    }
    if let Some(lbl) = find_named_arg(args, "label") {
        let l = js.emit_expr(lbl);
        out.push_str(&format!(
            "{p}  __attrs += ` aria-label=\"${{escapeHtml({l})}}\"`;\n"
        ));
    }
    if let Some(ph) = find_named_arg(args, "placeholder") {
        let v = js.emit_expr(ph);
        out.push_str(&format!(
            "{p}  __attrs += ` placeholder=\"${{escapeHtml({v})}}\"`;\n"
        ));
    }
    if let Some(dis) = find_named_arg(args, "disabled") {
        let d = js.emit_expr(dis);
        out.push_str(&format!("{p}  if ({d}) __attrs += \" disabled\";\n"));
    }
    if el == "Input"
        && input_kind_type(args) != "password"
        && let Some(val) = find_named_arg(args, "value")
    {
        let v = js.emit_expr(val);
        out.push_str(&format!(
            "{p}  __attrs += ` value=\"${{escapeHtml({v})}}\"`;\n"
        ));
    }

    if html_tag == "input" {
        out.push_str(&format!("{p}  __out += `<input${{__attrs}}>`;\n"));
    } else if html_tag == "textarea" {
        let val = find_named_arg(args, "value")
            .map(|e| js.emit_expr(e))
            .unwrap_or_else(|| "\"\"".into());
        out.push_str(&format!(
            "{p}  __out += `<textarea${{__attrs}}>${{escapeHtml({val})}}</textarea>`;\n"
        ));
    } else {
        out.push_str(&format!("{p}  __out += `<{html_tag}${{__attrs}}>`;\n"));
        if let Some(txt) = find_positional_text_arg(el, args) {
            let t = js.emit_expr(txt);
            out.push_str(&format!("{p}  __out += escapeHtml({t});\n"));
        } else if let Some(b) = body {
            js.push_vars();
            emit_ssr_block(js, b, child_in_chrome, out, ip + 2);
            js.pop_vars();
        }
        out.push_str(&format!("{p}  __out += \"</{html_tag}>\";\n"));
    }
    out.push_str(&format!("{p}}}\n"));

    if when_js.is_some() {
        out.push_str(&format!("{pad}}}\n"));
    }
}

fn emit_dom_block(
    js: &mut JsEmitter<'_>,
    block: &Block,
    parent_var: &str,
    in_chrome: bool,
    el_seq: &mut usize,
    out: &mut String,
    indent: usize,
) {
    for stmt in &block.stmts {
        emit_dom_stmt(js, stmt, parent_var, in_chrome, el_seq, out, indent);
    }
}

fn emit_dom_stmt(
    js: &mut JsEmitter<'_>,
    stmt: &Stmt,
    parent_var: &str,
    in_chrome: bool,
    el_seq: &mut usize,
    out: &mut String,
    indent: usize,
) {
    let pad = " ".repeat(indent);
    match &stmt.kind {
        StmtKind::Assign { .. } => {
            out.push_str(&js.emit_stmt(stmt, indent));
            out.push('\n');
        }
        StmtKind::Element {
            name, args, body, ..
        } => {
            emit_dom_element(
                js,
                &name.name,
                args,
                body.as_ref(),
                parent_var,
                in_chrome,
                el_seq,
                out,
                indent,
            );
        }
        StmtKind::Each {
            collection,
            binding,
            body,
            ..
        } => {
            let coll = js.emit_expr(collection);
            let elem_ty = match js.infer_expr_ty(collection) {
                Ty::List(inner) => *inner,
                _ => Ty::Error,
            };
            let loop_var = if binding.name == "_" {
                "__item"
            } else {
                &binding.name
            };
            out.push_str(&format!("{pad}for (const {loop_var} of {coll}) {{\n"));
            js.push_vars();
            if binding.name != "_" {
                js.bind_var(&binding.name, elem_ty);
            }
            emit_dom_block(js, body, parent_var, in_chrome, el_seq, out, indent + 2);
            js.pop_vars();
            out.push_str(&format!("{pad}}}\n"));
        }
        StmtKind::Every {
            entity,
            components,
            scope,
            with_filters,
            without_filters,
            order,
            bindings,
            body,
        } => {
            emit_every_header(
                js,
                entity,
                components,
                scope.as_ref(),
                with_filters,
                without_filters,
                order.as_ref(),
                bindings,
                out,
                indent,
            );
            emit_dom_block(js, body, parent_var, in_chrome, el_seq, out, indent + 4);
            js.pop_vars();
            out.push_str(&format!("{pad}  }}\n{pad}}}\n"));
        }
        StmtKind::PostfixIf {
            stmt: inner,
            cond,
            negate,
        } => {
            let c = js.emit_expr(cond);
            let test = if *negate { format!("!({c})") } else { c };
            out.push_str(&format!("{pad}if ({test}) {{\n"));
            emit_dom_stmt(js, inner, parent_var, in_chrome, el_seq, out, indent + 2);
            out.push_str(&format!("{pad}}}\n"));
        }
        StmtKind::Expr(expr) => match &expr.kind {
            ExprKind::If {
                cond,
                negate,
                then_block,
                else_block,
            } => {
                let c = js.emit_expr(cond);
                let test = if *negate { format!("!({c})") } else { c };
                out.push_str(&format!("{pad}if ({test}) {{\n"));
                js.push_vars();
                emit_dom_block(
                    js,
                    then_block,
                    parent_var,
                    in_chrome,
                    el_seq,
                    out,
                    indent + 2,
                );
                js.pop_vars();
                out.push_str(&format!("{pad}}}\n"));
                if let Some(eb) = else_block {
                    out.push_str(&format!("{pad}else {{\n"));
                    js.push_vars();
                    emit_dom_block(js, eb, parent_var, in_chrome, el_seq, out, indent + 2);
                    js.pop_vars();
                    out.push_str(&format!("{pad}}}\n"));
                }
            }
            ExprKind::Case {
                subject,
                arms,
                else_block,
            } => {
                let subj_ty = js.infer_expr_ty(subject);
                let subj = js.emit_expr(subject);
                out.push_str(&format!("{pad}{{\n{pad}  const __subj = {subj};\n"));
                for (i, arm) in arms.iter().enumerate() {
                    let kw = if i == 0 { "if" } else { "else if" };
                    let conds: Vec<String> = arm
                        .patterns
                        .iter()
                        .map(|pat| js.emit_pattern_cond("__subj", pat))
                        .collect();
                    out.push_str(&format!("{pad}  {kw} ({}) {{\n", conds.join(" || ")));
                    js.push_vars();
                    if arm.patterns.len() == 1 {
                        out.push_str(&js.emit_pattern_bindings(
                            "__subj",
                            &arm.patterns[0],
                            &subj_ty,
                        ));
                    }
                    emit_dom_block(
                        js,
                        &arm.body,
                        parent_var,
                        in_chrome,
                        el_seq,
                        out,
                        indent + 4,
                    );
                    js.pop_vars();
                    out.push_str(&format!("{pad}  }}\n"));
                }
                if let Some(eb) = else_block {
                    out.push_str(&format!("{pad}  else {{\n"));
                    js.push_vars();
                    emit_dom_block(js, eb, parent_var, in_chrome, el_seq, out, indent + 4);
                    js.pop_vars();
                    out.push_str(&format!("{pad}  }}\n"));
                }
                out.push_str(&format!("{pad}}}\n"));
            }
            ExprKind::TypeRef(vname) if js.tir.zero_arg_view_calls.contains_key(&expr.span) => {
                out.push_str(&format!("{pad}mount_{vname}({parent_var}, __ctx);\n"));
            }
            ExprKind::Call { callee, args, .. } => {
                if let ExprKind::TypeRef(vname) = &callee.kind
                    && let Some(&v_idx) = js.tir.view_by_name.get(vname)
                {
                    let when_expr = find_named_arg(args, "when").map(|e| js.emit_expr(e));
                    let regular: Vec<CallArg> = args
                        .iter()
                        .filter(|a| a.name.as_ref().map(|k| k.name.as_str()) != Some("when"))
                        .cloned()
                        .collect();
                    let params = js.tir.views[v_idx].params.clone();
                    let mut call_args = vec![parent_var.to_string(), "__ctx".to_string()];
                    call_args.extend(js.order_call_args(&params, &regular));
                    let line = format!("mount_{vname}({});", call_args.join(", "));
                    if let Some(w) = when_expr {
                        out.push_str(&format!("{pad}if ({w}) {{ {line} }}\n"));
                    } else {
                        out.push_str(&format!("{pad}{line}\n"));
                    }
                    return;
                }
                let val = js.emit_expr(expr);
                out.push_str(&format!(
                    "{pad}{parent_var}.appendChild(__ctx.doc.createTextNode(String({val})));\n"
                ));
            }
            _ => {
                let val = js.emit_expr(expr);
                out.push_str(&format!(
                    "{pad}{parent_var}.appendChild(__ctx.doc.createTextNode(String({val})));\n"
                ));
            }
        },
        _ => {}
    }
}

#[allow(clippy::too_many_arguments)]
fn emit_every_header(
    js: &mut JsEmitter<'_>,
    entity: &Ident,
    components: &[Ident],
    scope: Option<&Expr>,
    with_filters: &[Ident],
    without_filters: &[Ident],
    order: Option<&EachKey>,
    bindings: &[Ident],
    out: &mut String,
    indent: usize,
) {
    let pad = " ".repeat(indent);
    let ename = &entity.name;
    let e_idx = js.tir.entity_by_name[ename];
    let ent_ty = Ty::Entity(e_idx);

    let mut conds = Vec::new();
    if let Some(sc_expr) = scope {
        let sc_js = js.emit_expr(sc_expr);
        conds.push(format!(
            "(__row._scope === undefined || __row._scope === idOf({sc_js}))"
        ));
    }
    for comp in components {
        conds.push(format!("__row.__comp_{} != null", comp.name));
    }
    for wf in with_filters {
        if let Some(&t_idx) = js.tir.tag_by_name.get(&wf.name) {
            if js.tir.tags[t_idx].tier == TagTier::Client {
                conds.push(format!("__store.hasLocalTag({:?}, __row.id)", wf.name));
            } else {
                conds.push(format!("Boolean(__row.has_{})", wf.name));
            }
        } else if js.tir.component_by_name.contains_key(&wf.name) {
            conds.push(format!("__row.__comp_{} != null", wf.name));
        }
    }
    for wof in without_filters {
        if let Some(&t_idx) = js.tir.tag_by_name.get(&wof.name) {
            if js.tir.tags[t_idx].tier == TagTier::Client {
                conds.push(format!("!__store.hasLocalTag({:?}, __row.id)", wof.name));
            } else {
                conds.push(format!("!__row.has_{}", wof.name));
            }
        } else if js.tir.component_by_name.contains_key(&wof.name) {
            conds.push(format!("__row.__comp_{} == null", wof.name));
        }
    }

    let filter_expr = if conds.is_empty() {
        "true".to_string()
    } else {
        conds.join(" && ")
    };

    out.push_str(&format!("{pad}{{\n"));
    out.push_str(&format!(
        "{pad}  const __everyRows = __store.getRows({ename:?}).filter((__row) => {filter_expr});\n"
    ));

    if let Some(ord) = order {
        js.push_vars();
        js.bind_var(&ord.param.name, ent_ty.clone());
        let key_js = js.emit_expr(&ord.expr);
        js.pop_vars();
        out.push_str(&format!(
            "{pad}  __everyRows.sort((__a, __b) => {{\n{pad}    const __kf = ({}) => ({key_js});\n{pad}    const __va = __kf(__a), __vb = __kf(__b);\n{pad}    if (__va !== __vb) {{\n{pad}      if (__va == null && __vb == null) {{}}\n{pad}      else if (__va == null) return 1;\n{pad}      else if (__vb == null) return -1;\n{pad}      else {{\n{pad}        const __c = typeof __va === \"string\" ? strCmp(__va, __vb) : (__va < __vb ? -1 : 1);\n{pad}        if (__c !== 0) return __c;\n{pad}      }}\n{pad}    }}\n{pad}    return strCmp(__a.id, __b.id);\n{pad}  }});\n",
            ord.param.name
        ));
    } else {
        out.push_str(&format!(
            "{pad}  __everyRows.sort((__a, __b) => strCmp(__a.id, __b.id));\n"
        ));
    }

    out.push_str(&format!("{pad}  for (const __row of __everyRows) {{\n"));
    js.push_vars();
    if let Some(b0) = bindings.first()
        && b0.name != "_"
    {
        js.bind_var(&b0.name, ent_ty);
        out.push_str(&format!("{pad}    const {} = __row;\n", b0.name));
    }
    for (i, comp) in components.iter().enumerate() {
        if let Some(bi) = bindings.get(i + 1)
            && bi.name != "_"
        {
            let c_idx = js.tir.component_by_name[&comp.name];
            js.bind_var(&bi.name, Ty::Component(c_idx));
            out.push_str(&format!(
                "{pad}    const {} = __row.__comp_{};\n",
                bi.name, comp.name
            ));
        }
    }
}

#[allow(clippy::too_many_arguments)]
fn emit_dom_element(
    js: &mut JsEmitter<'_>,
    el: &str,
    args: &[CallArg],
    body: Option<&Block>,
    parent_var: &str,
    in_chrome: bool,
    el_seq: &mut usize,
    out: &mut String,
    indent: usize,
) {
    let pad = " ".repeat(indent);
    let when_js = find_named_arg(args, "when").map(|e| js.emit_expr(e));
    if let Some(w) = &when_js {
        out.push_str(&format!("{pad}if ({w}) {{\n"));
    }
    let ip = if when_js.is_some() {
        indent + 2
    } else {
        indent
    };
    let p = " ".repeat(ip);

    let html_tag = html_tag_for(el);
    let child_in_chrome = in_chrome || matches!(el, "Aside" | "Nav" | "Header" | "Footer");
    let class_expr = build_class_expr(js, el, args, body, child_in_chrome);
    let el_var = format!("__el{}", *el_seq);
    *el_seq += 1;

    out.push_str(&format!("{p}{{\n"));
    out.push_str(&format!(
        "{p}  const {el_var} = __ctx.doc.createElement({html_tag:?});\n"
    ));
    out.push_str(&format!(
        "{p}  const __c = {class_expr};\n{p}  if (__c) {el_var}.setAttribute(\"class\", __c);\n"
    ));

    if el == "Button" {
        let is_submit = matches!(
            find_named_arg(args, "submit"),
            Some(Expr {
                kind: ExprKind::Bool(true),
                ..
            })
        );
        let btn_type = if is_submit { "submit" } else { "button" };
        out.push_str(&format!(
            "{p}  {el_var}.setAttribute(\"type\", {btn_type:?});\n"
        ));
    }
    if el == "Input" {
        let input_type = input_kind_type(args);
        out.push_str(&format!(
            "{p}  {el_var}.setAttribute(\"type\", {input_type:?});\n"
        ));
    }
    if el == "Link"
        && let Some(to_e) = find_named_arg(args, "to")
    {
        let href = js.emit_expr(to_e);
        out.push_str(&format!(
            "{p}  const __href = {href};\n{p}  {el_var}.setAttribute(\"href\", __href);\n{p}  {el_var}.addEventListener(\"click\", async (ev) => {{ ev.preventDefault(); await __ctx.host.navigate(__href); }});\n"
        ));
    }
    if let Some(lbl) = find_named_arg(args, "label") {
        let l = js.emit_expr(lbl);
        out.push_str(&format!(
            "{p}  {el_var}.setAttribute(\"aria-label\", {l});\n"
        ));
    }
    if let Some(ph) = find_named_arg(args, "placeholder") {
        let v = js.emit_expr(ph);
        out.push_str(&format!(
            "{p}  {el_var}.setAttribute(\"placeholder\", {v});\n"
        ));
    }
    if let Some(dis) = find_named_arg(args, "disabled") {
        let d = js.emit_expr(dis);
        out.push_str(&format!("{p}  if ({d}) {el_var}.disabled = true;\n"));
    }
    if matches!(el, "Input" | "TextArea")
        && let Some(val) = find_named_arg(args, "value")
    {
        let v = js.emit_expr(val);
        out.push_str(&format!("{p}  {el_var}.value = {v};\n"));
    }

    // Event listeners
    for (prop_name, dom_ev) in [
        ("on_click", "click"),
        ("on_focus", "focus"),
        ("on_submit", "submit"),
        ("on_input", "input"),
    ] {
        if let Some(handler_e) = find_named_arg(args, prop_name) {
            emit_event_listener(js, &el_var, dom_ev, handler_e, out, ip + 2);
        }
    }

    if !matches!(html_tag, "input" | "textarea") {
        if let Some(txt) = find_positional_text_arg(el, args) {
            let t = js.emit_expr(txt);
            out.push_str(&format!(
                "{p}  {el_var}.appendChild(__ctx.doc.createTextNode(String({t})));\n"
            ));
        } else if let Some(b) = body {
            js.push_vars();
            emit_dom_block(js, b, &el_var, child_in_chrome, el_seq, out, ip + 2);
            js.pop_vars();
        }
    }

    out.push_str(&format!("{p}  {parent_var}.appendChild({el_var});\n"));
    out.push_str(&format!("{p}}}\n"));

    if when_js.is_some() {
        out.push_str(&format!("{pad}}}\n"));
    }
}

fn emit_event_listener(
    js: &mut JsEmitter<'_>,
    el_var: &str,
    dom_ev: &str,
    handler: &Expr,
    out: &mut String,
    indent: usize,
) {
    let pad = " ".repeat(indent);
    out.push_str(&format!(
        "{pad}{el_var}.addEventListener({dom_ev:?}, async (__ev) => {{\n"
    ));
    if dom_ev == "submit" {
        out.push_str(&format!("{pad}  __ev.preventDefault();\n"));
    }
    out.push_str(&format!(
        "{pad}  await __runHandler(__ctx, async (__ctx) => {{\n"
    ));
    match &handler.kind {
        ExprKind::HandlerBlock { param, body } => {
            js.push_vars();
            if let Some(p) = param {
                js.bind_var(&p.name, Ty::String);
                out.push_str(&format!("{pad}    const {} = __ev.target.value;\n", p.name));
            }
            for stmt in &body.stmts {
                out.push_str(&js.emit_stmt(stmt, indent + 4));
                out.push('\n');
            }
            js.pop_vars();
        }
        ExprKind::HandlerStmt(stmt) => {
            out.push_str(&js.emit_stmt(stmt, indent + 4));
            out.push('\n');
        }
        _ => {
            if js.tir.entity_ops.contains_key(&handler.span) {
                let s = Stmt {
                    kind: StmtKind::Expr(handler.clone()),
                    span: handler.span,
                };
                out.push_str(&js.emit_stmt(&s, indent + 4));
                out.push('\n');
            } else {
                let e = js.emit_expr(handler);
                out.push_str(&format!("{pad}    {e};\n"));
            }
        }
    }
    out.push_str(&format!("{pad}  }});\n"));
    out.push_str(&format!("{pad}}});\n"));
}

fn input_kind_type(args: &[CallArg]) -> &'static str {
    match find_named_arg(args, "kind") {
        Some(Expr {
            kind: ExprKind::EnumVariant {
                enum_name, variant, ..
            },
            ..
        }) if enum_name.name == "InputKind" => match variant.name.as_str() {
            "Email" => "email",
            "Password" => "password",
            _ => "text",
        },
        _ => "text",
    }
}

fn build_class_expr(
    js: &mut JsEmitter<'_>,
    el: &str,
    args: &[CallArg],
    body: Option<&Block>,
    child_in_chrome: bool,
) -> String {
    let mut parts = Vec::new();
    let mut static_classes = Vec::new();

    for decl in element_args_to_css_decls(el, args) {
        if let Some(cls) = class_for(js.vir, CssLayer::Base, "", &decl) {
            static_classes.push(cls.to_string());
        }
    }
    if let Some(b) = body
        && !child_in_chrome
        && b.stmts.len() == 1
        && matches!(
            b.stmts[0].kind,
            StmtKind::Each { .. } | StmtKind::Every { .. }
        )
        && let Some(cls) = class_for(
            js.vir,
            CssLayer::Base,
            "",
            "content-visibility:auto;contain-intrinsic-size:auto 48px",
        )
    {
        static_classes.push(cls.to_string());
    }

    if !static_classes.is_empty() {
        parts.push(format!("{:?}", static_classes.join(" ")));
    }
    if let Some(style_expr) = find_named_arg(args, "style") {
        let style_js = match &style_expr.kind {
            ExprKind::TypeRef(name) => format!("style_{name}()"),
            ExprKind::Call {
                callee,
                args: sargs,
                ..
            } => {
                if let ExprKind::TypeRef(name) = &callee.kind {
                    let idx = js.tir.styles.style_by_name[name];
                    let params = js.tir.styles.styles[idx].params.clone();
                    let ordered = js.order_call_args(&params, sargs);
                    format!("style_{name}({})", ordered.join(", "))
                } else {
                    "\"\"".into()
                }
            }
            _ => "\"\"".into(),
        };
        parts.push(style_js);
    }

    if parts.is_empty() {
        "\"\"".to_string()
    } else if parts.len() == 1 {
        parts.pop().unwrap()
    } else {
        format!("[{}].filter(Boolean).join(\" \")", parts.join(", "))
    }
}

fn html_tag_for(el: &str) -> &'static str {
    match el {
        "Column" | "Row" | "Wrap" | "Grid" | "Box" | "Spacer" => "div",
        "Link" => "a",
        "Main" => "main",
        "Header" => "header",
        "Nav" => "nav",
        "Aside" => "aside",
        "Section" => "section",
        "Article" => "article",
        "Footer" => "footer",
        "H1" => "h1",
        "H2" => "h2",
        "H3" => "h3",
        "H4" => "h4",
        "H5" => "h5",
        "H6" => "h6",
        "P" => "p",
        "Span" => "span",
        "Ul" => "ul",
        "Ol" => "ol",
        "Li" => "li",
        "Button" => "button",
        "Input" => "input",
        "TextArea" => "textarea",
        "Form" => "form",
        "Label" => "label",
        _ => "div",
    }
}

fn find_named_arg<'a>(args: &'a [CallArg], name: &str) -> Option<&'a Expr> {
    args.iter()
        .find(|a| a.name.as_ref().is_some_and(|k| k.name == name))
        .map(|a| &a.value)
}

fn find_positional_text_arg<'a>(el: &str, args: &'a [CallArg]) -> Option<&'a Expr> {
    if !matches!(
        el,
        "H1" | "H2" | "H3" | "H4" | "H5" | "H6" | "P" | "Span" | "Button" | "Link"
    ) {
        return None;
    }
    args.iter()
        .find(|a| {
            a.name.is_none()
                && !matches!(
                    &a.value.kind,
                    ExprKind::EnumVariant { enum_name, .. } if enum_name.name == "Layout"
                )
        })
        .map(|a| &a.value)
}
