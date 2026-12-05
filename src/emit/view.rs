//! Client view emitter: prints each NIR view template as a template table
//! that the client runtime (`runtime/client_view.mjs`) adopts from the
//! server-rendered DOM, creates, and updates slot by slot.
//!
//! Static subtrees print as markup only. Every dynamic part prints an
//! evaluation function over the instance scope and the list of what it
//! reads; every range (a view, a region branch, a list row) prints a summary
//! of what its subtree reads, so an update visits only the ranges a change
//! can reach.

use std::collections::{BTreeMap, BTreeSet, HashMap};

use crate::ast::{self, ExprKind as AK, Stmt as AStmt, StmtKind};
use crate::nir::*;
use crate::nir_interp::json_string;
use crate::nir_view::{MARKER, escape_html, escape_textarea, fragment_deps};
use crate::tir::Ty;

use super::js::JsEmitter;
use super::nir_js::FxCtx;

/// What a range's subtree reads: global change keys, scope names, and for
/// each client tag the scope names its reads are keyed by (`None` when a
/// read is not keyed by a scope name's id).
#[derive(Clone, Default, PartialEq, Eq)]
struct Summary {
    g: BTreeSet<String>,
    n: BTreeSet<String>,
    tags: BTreeMap<String, BTreeSet<Option<String>>>,
}

impl Summary {
    fn add(&mut self, o: &Summary) {
        self.g.extend(o.g.iter().cloned());
        self.n.extend(o.n.iter().cloned());
        for (t, ks) in &o.tags {
            self.tags
                .entry(t.clone())
                .or_default()
                .extend(ks.iter().cloned());
        }
    }

    fn entries(&mut self, es: &[Entry]) {
        for e in es {
            match e {
                Entry::Key(k) => {
                    self.g.insert(k.clone());
                    if let Some(t) = k.strip_prefix("G:") {
                        self.tags.entry(t.to_string()).or_default().insert(None);
                    }
                }
                Entry::Name(n, _) => {
                    self.n.insert(n.clone());
                }
                Entry::KTag(t, n) => {
                    self.g.insert(format!("G:{t}"));
                    self.tags
                        .entry(t.clone())
                        .or_default()
                        .insert(Some(n.clone()));
                }
            }
        }
    }
}

/// One dependency of a slot.
#[derive(Clone)]
enum Entry {
    /// A global change key (`T:Table`, `D:Derive`, `G:Tag`, `R:Res`, ...).
    Key(String),
    /// A scope name and the columns read from it (`None`: read whole).
    Name(String, Option<Vec<String>>),
    /// A client tag read on the id of a scope name's value.
    KTag(String, String),
}

/// What a view's instances need: which parameters slots read (the others
/// are evaluated from the parent at dispatch) and its subtree summary.
#[derive(Clone, Default, PartialEq, Eq)]
struct ViewInfo {
    stored: Vec<bool>,
    sum: Summary,
}

struct ClientViews<'e, 'a> {
    js: &'e mut JsEmitter<'a>,
    infos: HashMap<String, ViewInfo>,
}

pub fn emit_client_views(js: &mut JsEmitter<'_>) -> String {
    let prev_vc = js.in_view_or_compute;
    js.in_view_or_compute = true;

    let views = js.nir.views.clone();
    let mut cv = ClientViews {
        js,
        infos: HashMap::new(),
    };
    for v in &views {
        cv.infos.insert(
            v.name.clone(),
            ViewInfo {
                stored: vec![false; v.params.len()],
                sum: Summary::default(),
            },
        );
    }
    loop {
        let mut changed = false;
        for v in &views {
            let sum = cv.summary(v, &v.nodes);
            let stored = v.params.iter().map(|(p, _)| sum.n.contains(p)).collect();
            let info = ViewInfo { stored, sum };
            if cv.infos.get(&v.name) != Some(&info) {
                cv.infos.insert(v.name.clone(), info);
                changed = true;
            }
        }
        if !changed {
            break;
        }
    }

    let mut out = String::new();
    out.push_str("const __V = {};\n\n");
    for v in &views {
        let info = cv.infos[&v.name].clone();
        let range = cv.range_js(v, &v.nodes, 0);
        let params: Vec<String> = v.params.iter().map(|(n, _)| json_string(n)).collect();
        let stored: Vec<&str> = info
            .stored
            .iter()
            .map(|s| if *s { "true" } else { "false" })
            .collect();
        out.push_str(&format!(
            "__V.{} = {{ name: {}, params: [{}], st: [{}], ...{range} }};\n\n",
            v.name,
            json_string(&v.name),
            params.join(", "),
            stored.join(", ")
        ));
    }

    let mut routes: Vec<ast::RouteDecl> = cv
        .js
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
    out.push_str("const __ROUTES = {\n");
    for r in &routes {
        let vname = &r.view.name;
        let tir = cv.js.tir;
        let v_idx = tir.view_by_name[vname];
        let r_idx = tir.route_by_view[&v_idx];
        let params: Vec<String> = tir.routes[r_idx]
            .params
            .iter()
            .map(|(pn, pt)| {
                let table = match pt {
                    Ty::Scope(i) => json_string(&tir.scopes[*i].name),
                    Ty::Entity(i) => json_string(&tir.entities[*i].name),
                    _ => "null".into(),
                };
                format!("[{}, {table}]", json_string(pn))
            })
            .collect();
        let nf = match cv.js.nir.not_found.get(&r_idx).cloned() {
            Some(t) => cv.range_js(&t, &t.nodes, 2),
            None => {
                "{ nodes: [{ k: 0, h: \"<p>Not Found</p>\", m: [\"p\"] }], g: [], n: [] }".into()
            }
        };
        out.push_str(&format!(
            "  {}: {{ params: [{}], nf: {nf} }},\n",
            json_string(vname),
            params.join(", ")
        ));
    }
    out.push_str("};\n\n");

    let uses_dialog = views.iter().any(|v| has_dialog(&v.nodes))
        || cv.js.nir.not_found.values().any(|t| has_dialog(&t.nodes));
    let uses_keybind = views.iter().any(|v| has_keybind(&v.nodes))
        || cv.js.nir.not_found.values().any(|t| has_keybind(&t.nodes));
    let mut hook_entries = Vec::new();
    if uses_dialog {
        hook_entries.push("dialog: createDialogHooks()");
    }
    if uses_keybind {
        hook_entries.push("key: createKeyHooks()");
    }
    let mount_call = if hook_entries.is_empty() {
        "return mountView(__V, __ROUTES, root, store, host, init, adopt);".to_string()
    } else {
        format!(
            "return mountView(__V, __ROUTES, root, store, host, init, adopt, {{ {} }});",
            hook_entries.join(", ")
        )
    };

    out.push_str("export const __NOON_CANCEL = Symbol(\"noon_cancel\");\n\n");
    out.push_str(
        r#"async function __runHandler(__ctx, fn) {
  const hCtx = { ...__ctx, instant: __ctx.host.clock.now() };
  try {
    await fn(hCtx);
  } catch (err) {
    if (err !== __NOON_CANCEL) throw err;
  }
}

export function createStore() {
  return new ClientStore(INITIAL_RESOURCES, __WIRE, __wireViewer);
}

export function createSession(store, transport, opts) {
  return new ClientSession(store, transport, { ...opts, cancel: __NOON_CANCEL });
}

// Mounts the route of `init` on `root`, adopting its server-rendered DOM
// unless `adopt` is false.
export function mountRoute(root, store, host, init, adopt = true) {
"#,
    );
    out.push_str(&format!("  {mount_call}\n}}\n"));
    out.push_str(
        r#"
if (typeof window !== "undefined" && typeof document !== "undefined") {
  const initEl = document.getElementById("__noon_init");
  if (initEl) {
    const init = JSON.parse(initEl.textContent || "{}");
    const store = createStore();
    if (init.status === "ok") store.applyWireSnapshot(init);
    const post = async (url, body) => {
      const res = await fetch(url, {
        method: "POST",
        headers: { "content-type": "application/json", "x-noon-request": "1" },
        body: JSON.stringify(body),
      });
      return res.json();
    };
    let mounted = null;
    const session = createSession(
      store,
      {
        mutate: (envelope) => post("/_noon/mutate", envelope),
        action: (envelope) => post("/_noon/action", envelope),
        async snapshot(path) {
          const res = await fetch(path, { headers: { accept: "application/vnd.noon+json" } });
          return res.json();
        },
        async navigate(path) {
          window.location.assign(path);
          return { status: "ok", redirects: [] };
        },
        notFound() {
          mounted.unmount();
          mounted = mountRoute(document.body, store, host, { ...init, status: "not_found" }, false);
        },
        reload() {
          window.location.reload();
        },
      },
      {
        schemaVersion: init.schema_version,
        path: init.path ?? null,
        newClientId: () =>
          "browser_" +
          (typeof crypto !== "undefined" && typeof crypto.randomUUID === "function"
            ? crypto.randomUUID()
            : Math.random().toString(36).slice(2, 10)),
        autoServe: true,
      }
    );
    const host = {
      clock: { now: () => Date.now() },
      rng: { nextU32: () => (Math.random() * 0xffffffff) >>> 0 },
      doc: document,
      dispatchMutation: (mutation, args) => session.run(mutation, args),
      dispatchAction: (action, args) => session.call(action, args),
      navigate: (path) => session.navigate(path),
      followLink: () => session.queue.length === 0 && session.inFlight === null,
    };
    mounted = mountRoute(document.body, store, host, init);
  }
}
"#,
    );

    cv.js.in_view_or_compute = prev_vc;
    out
}

impl JsEmitter<'_> {
    /// The `sources:` line of a compute derive's spec: the derives, tables,
    /// client tags, and resources its body reads, and whether it reads the
    /// viewer. Empty when it reads a query or pending state, whose changes
    /// the store does not name.
    pub fn compute_derive_sources(&self, f: FnId) -> String {
        let func = &self.nir.functions[f];
        let deps = fragment_deps(self.tir, &[func]);
        let (mut derives, mut tables, mut tags, mut res) =
            (Vec::new(), Vec::new(), Vec::new(), Vec::new());
        let mut viewer = false;
        for d in deps {
            match d.source {
                DepSource::Derive(i) => derives.push(json_string(&self.tir.derives[i].name)),
                DepSource::Table(t) => tables.push(json_string(self.tir.table_name(t))),
                DepSource::ClientTag(i) => tags.push(json_string(&self.tir.tags[i].name)),
                DepSource::Resource(i) => res.push(json_string(&self.tir.client_resources[i].name)),
                DepSource::Viewer => viewer = true,
                DepSource::Query(_) | DepSource::ActionPending(_) => return String::new(),
                DepSource::Param(_) | DepSource::Local(_) => {}
            }
        }
        format!(
            "    sources: {{ derives: [{}], tables: [{}], tags: [{}], resources: [{}], viewer: {viewer} }},\n",
            derives.join(", "),
            tables.join(", "),
            tags.join(", "),
            res.join(", ")
        )
    }
}

/// Calls `visit` on every expression of `stmts`, outermost first.
fn walk_stmts(stmts: &[Stmt], visit: &mut dyn FnMut(&Expr)) {
    for s in stmts {
        match s {
            Stmt::Decl(_) | Stmt::Break | Stmt::Next | Stmt::Trap(_) | Stmt::Return(None) => {}
            Stmt::Let(_, e)
            | Stmt::Assign(_, e)
            | Stmt::Expr(e)
            | Stmt::Return(Some(e))
            | Stmt::ReturnCommit(e) => walk_expr(e, visit),
            Stmt::If(c, t, e) => {
                walk_expr(c, visit);
                walk_stmts(t, visit);
                walk_stmts(e, visit);
            }
            Stmt::Switch { arms, default, .. } => {
                for a in arms {
                    walk_stmts(&a.body, visit);
                }
                if let Some(d) = default {
                    walk_stmts(d, visit);
                }
            }
            Stmt::For { list, body, .. } => {
                walk_expr(list, visit);
                walk_stmts(body, visit);
            }
            Stmt::While(c, b, _) => {
                walk_expr(c, visit);
                walk_stmts(b, visit);
            }
            Stmt::ListPush { value, .. } => walk_expr(value, visit),
            Stmt::MapSet { key, value, .. } => {
                walk_expr(key, visit);
                walk_expr(value, visit);
            }
            Stmt::MapRemove { key, .. } => walk_expr(key, visit),
        }
    }
}

fn walk_expr(e: &Expr, visit: &mut dyn FnMut(&Expr)) {
    visit(e);
    match &e.kind {
        ExprKind::Lit(_) | ExprKind::Local(_) | ExprKind::ConstRef(_) => {}
        ExprKind::And(a, b) | ExprKind::Or(a, b) => {
            walk_expr(a, visit);
            walk_expr(b, visit);
        }
        ExprKind::Cond(c, a, b) => {
            walk_expr(c, visit);
            walk_expr(a, visit);
            walk_expr(b, visit);
        }
        ExprKind::Op(_, args) | ExprKind::Call(_, args) | ExprKind::Effect(_, args) => {
            for a in args {
                walk_expr(a, visit);
            }
        }
    }
}

/// The local a fragment returns directly, when its body is `return local`.
fn returned_param(f: &Function) -> Option<&str> {
    match f.body.as_slice() {
        [Stmt::Return(Some(e))] => match &e.kind {
            ExprKind::Local(l) if f.params.contains(l) => Some(&f.locals[*l].name),
            _ => None,
        },
        _ => None,
    }
}

impl ClientViews<'_, '_> {
    /// The dependency entries of `deps`, with client tag reads in `fns`
    /// keyed by the scope name whose id they test when every read is.
    fn entries(&self, deps: &[Dep], fns: &[&Function]) -> Vec<Entry> {
        let tir = self.js.tir;
        let mut keyed: BTreeMap<usize, BTreeSet<Option<String>>> = BTreeMap::new();
        for f in fns {
            walk_stmts(&f.body, &mut |e| {
                if let ExprKind::Effect(Effect::TagHas(t), args) = &e.kind
                    && tir.tags[*t].tier == ast::TagTier::Client
                {
                    let key = match args.first().map(|a| &a.kind) {
                        Some(ExprKind::Local(l)) if f.params.contains(l) => {
                            Some(f.locals[*l].name.clone())
                        }
                        _ => None,
                    };
                    keyed.entry(*t).or_default().insert(key);
                }
            });
        }
        let mut out = Vec::new();
        for d in deps {
            match &d.source {
                DepSource::Table(t) => out.push(Entry::Key(format!("T:{}", tir.table_name(*t)))),
                DepSource::Derive(i) => out.push(Entry::Key(format!("D:{}", tir.derives[*i].name))),
                DepSource::Query(_) => out.push(Entry::Key("Q".into())),
                DepSource::ClientTag(t) => {
                    let name = &tir.tags[*t].name;
                    match keyed.get(t) {
                        Some(ks) if !ks.is_empty() && ks.iter().all(|k| k.is_some()) => {
                            for k in ks.iter().flatten() {
                                out.push(Entry::KTag(name.clone(), k.clone()));
                            }
                        }
                        _ => out.push(Entry::Key(format!("G:{name}"))),
                    }
                }
                DepSource::Resource(r) => {
                    let name = &tir.client_resources[*r].name;
                    if d.whole {
                        out.push(Entry::Key(format!("R:{name}")));
                    } else {
                        for c in &d.cols {
                            out.push(Entry::Key(format!("R:{name}.{c}")));
                        }
                    }
                }
                DepSource::Viewer => out.push(Entry::Key("V".into())),
                DepSource::ActionPending(a) => {
                    out.push(Entry::Key(format!("P:{}", tir.server_actions[*a].name)))
                }
                DepSource::Param(n) | DepSource::Local(n) => out.push(Entry::Name(
                    n.clone(),
                    if d.whole { None } else { Some(d.cols.clone()) },
                )),
            }
        }
        out
    }

    fn slot_entries(&self, t: &ViewTemplate, slot: SlotId, fns: &[&Function]) -> Vec<Entry> {
        self.entries(&t.slots[slot].deps, fns)
    }

    /// The argument functions of a child call that the child stores.
    fn stored_args<'f>(&self, view: &str, args: &'f [Option<Function>]) -> Vec<&'f Function> {
        let stored = &self.infos[view].stored;
        args.iter()
            .enumerate()
            .filter(|(i, _)| stored.get(*i).copied().unwrap_or(true))
            .filter_map(|(_, a)| a.as_ref())
            .collect()
    }

    fn child_entries(&self, view: &str, args: &[Option<Function>]) -> Vec<Entry> {
        let fns = self.stored_args(view, args);
        let deps = fragment_deps(self.js.tir, &fns);
        self.entries(&deps, &fns)
    }

    // ---- summaries ----

    fn summary(&self, t: &ViewTemplate, nodes: &[TNode]) -> Summary {
        let mut s = Summary::default();
        for n in nodes {
            self.node_summary(t, n, &mut s);
        }
        s
    }

    fn node_summary(&self, t: &ViewTemplate, n: &TNode, s: &mut Summary) {
        match n {
            TNode::Static(_) | TNode::KeyBind(_) => {}
            TNode::Text { slot, value } | TNode::Local { slot, value, .. } => {
                s.entries(&self.slot_entries(t, *slot, &[value]))
            }
            TNode::Element(el) => {
                if let TClass::Style { slot, args, .. } = &el.class {
                    let fns: Vec<&Function> = args.iter().collect();
                    s.entries(&self.slot_entries(t, *slot, &fns));
                }
                for a in &el.attrs {
                    match a {
                        TAttr::Static(..) => {}
                        TAttr::Dynamic { slot, value, .. }
                        | TAttr::SafeImgSrc { slot, value }
                        | TAttr::SafeLinkHref { slot, value, .. } => {
                            s.entries(&self.slot_entries(t, *slot, &[value]))
                        }
                        TAttr::Disabled { slot, cond } => {
                            s.entries(&self.slot_entries(t, *slot, &[cond]))
                        }
                    }
                }
                if let Some((slot, value)) = &el.select_value {
                    s.entries(&self.slot_entries(t, *slot, &[value]));
                }
                match &el.content {
                    TContent::Void => {}
                    TContent::TextArea { slot, value } => {
                        let fns: Vec<&Function> = value.iter().collect();
                        s.entries(&self.slot_entries(t, *slot, &fns));
                    }
                    TContent::Children(c) => {
                        for k in c {
                            self.node_summary(t, k, s);
                        }
                    }
                }
            }
            TNode::Region { slot, region, .. } => {
                let fns: Vec<&Function> = match region {
                    Region::If { cond, .. } => vec![cond],
                    Region::Case { subject, .. } => vec![subject],
                };
                s.entries(&self.slot_entries(t, *slot, &fns));
                for b in region_branches(region) {
                    s.add(&self.summary(t, b));
                }
            }
            TNode::List { slot, list } => {
                s.entries(&self.slot_entries(t, *slot, &list_fns(list)));
                s.add(&self.summary(t, list_body(list)));
            }
            TNode::Child { view, args, .. } => {
                s.entries(&self.child_entries(view, args));
                let child = &self.infos[view].sum;
                s.g.extend(child.g.iter().cloned());
                let params: Vec<String> = self
                    .js
                    .nir
                    .views
                    .iter()
                    .find(|v| &v.name == view)
                    .map(|v| v.params.iter().map(|(n, _)| n.clone()).collect())
                    .unwrap_or_default();
                for (tag, keys) in &child.tags {
                    let e = s.tags.entry(tag.clone()).or_default();
                    for k in keys {
                        let mapped = k.as_ref().and_then(|p| {
                            let i = params.iter().position(|q| q == p)?;
                            args.get(i)?
                                .as_ref()
                                .and_then(returned_param)
                                .map(str::to_string)
                        });
                        e.insert(mapped);
                    }
                }
            }
        }
    }

    // ---- printing ----

    /// A range: its nodes and the summary of its subtree.
    fn range_js(&mut self, t: &ViewTemplate, nodes: &[TNode], ind: usize) -> String {
        let sum = self.summary(t, nodes);
        let nodes = self.nodes_js(t, nodes, ind + 2);
        format!(
            "{{ nodes: {nodes}, g: [{}], n: [{}] }}",
            strs(&sum.g),
            strs(&sum.n)
        )
    }

    fn nodes_js(&mut self, t: &ViewTemplate, nodes: &[TNode], ind: usize) -> String {
        let mut items: Vec<String> = Vec::new();
        let mut html = String::new();
        let mut shapes: Vec<String> = Vec::new();
        for n in nodes {
            if let Some((h, sh)) = static_markup(n) {
                html.push_str(&h);
                shapes.extend(sh);
                continue;
            }
            if !html.is_empty() {
                items.push(static_js(
                    &std::mem::take(&mut html),
                    &std::mem::take(&mut shapes),
                ));
            }
            items.push(self.node_js(t, n, ind));
        }
        if !html.is_empty() {
            items.push(static_js(&html, &shapes));
        }
        if items.is_empty() {
            return "[]".into();
        }
        let pad = " ".repeat(ind);
        let close = " ".repeat(ind.saturating_sub(2));
        format!("[\n{pad}{},\n{close}]", items.join(&format!(",\n{pad}")))
    }

    fn deps_js(&self, es: &[Entry]) -> String {
        let parts: Vec<String> = es
            .iter()
            .map(|e| match e {
                Entry::Key(k) => json_string(k),
                Entry::Name(n, None) => format!("[\"n\", {}, null]", json_string(n)),
                Entry::Name(n, Some(cols)) => {
                    let cs: Vec<String> = cols.iter().map(|c| json_string(c)).collect();
                    format!("[\"n\", {}, [{}]]", json_string(n), cs.join(", "))
                }
                Entry::KTag(t, n) => format!("[\"k\", {}, {}]", json_string(t), json_string(n)),
            })
            .collect();
        format!("[{}]", parts.join(", "))
    }

    /// A fragment's value as one JS expression.
    fn expr_of(&mut self, f: &Function) -> String {
        if let [Stmt::Return(Some(v))] = f.body.as_slice() {
            return self.js.nir_expr(f, v, FxCtx::Store);
        }
        let body = self.js.nir_fn_stmts(f, FxCtx::Store, 4);
        format!("(() => {{\n{body}  }})()")
    }

    /// An evaluation function `(__s, __store[, __item])` returning `expr`,
    /// reading from the scope the names of `fns` that `expr` uses; `item`
    /// names the one bound to `__item`, and `skip` names bound inside `expr`.
    fn closure(&self, fns: &[&Function], item: Option<&str>, skip: &[&str], expr: &str) -> String {
        let mut names: BTreeSet<&str> = BTreeSet::new();
        for f in fns {
            for &p in &f.params {
                names.insert(&f.locals[p].name);
            }
        }
        let used = super::link::names(expr);
        let mut lines = String::new();
        for n in names {
            let jn = super::js::js_var(n);
            if !used.contains(jn.as_str()) || skip.contains(&n) {
                continue;
            }
            if Some(n) == item {
                lines.push_str(&format!("const {jn} = __item; "));
            } else {
                lines.push_str(&format!("const {jn} = __s.{n}; "));
            }
        }
        let params = if item.is_some() {
            "__s, __store, __item"
        } else {
            "__s, __store"
        };
        format!("({params}) => {{ {lines}return {expr}; }}")
    }

    fn value_fn(&mut self, f: &Function) -> String {
        let e = self.expr_of(f);
        self.closure(&[f], None, &[], &e)
    }

    fn slot_js(&mut self, t: &ViewTemplate, slot: SlotId, f: &Function) -> String {
        let v = self.value_fn(f);
        let d = self.deps_js(&self.slot_entries(t, slot, &[f]));
        format!("v: {v}, d: {d}")
    }

    fn node_js(&mut self, t: &ViewTemplate, n: &TNode, ind: usize) -> String {
        match n {
            TNode::Static(_) => unreachable!("static nodes print as markup"),
            TNode::Text { slot, value } => {
                format!("{{ k: 1, {} }}", self.slot_js(t, *slot, value))
            }
            TNode::Local {
                slot, name, value, ..
            } => format!(
                "{{ k: 6, n: {}, {} }}",
                json_string(name),
                self.slot_js(t, *slot, value)
            ),
            TNode::Element(el) => self.element_js(t, el, ind),
            TNode::Region {
                slot,
                region,
                marker,
            } => self.region_js(t, *slot, region, *marker, ind),
            TNode::List { slot, list } => self.list_js(t, *slot, list, ind),
            TNode::Child { view, args, .. } => {
                let mut xs = Vec::new();
                for a in args {
                    match a {
                        Some(f) => {
                            let v = self.value_fn(f);
                            xs.push(format!("{{ v: {v} }}"));
                        }
                        None => xs.push("null".into()),
                    }
                }
                let d = self.deps_js(&self.child_entries(view, args));
                format!(
                    "{{ k: 5, w: {}, a: [{}], d: {d} }}",
                    json_string(view),
                    xs.join(", ")
                )
            }
            TNode::KeyBind(kb) => {
                let h = self.handler_js(&kb.handler, ind);
                format!(
                    "{{ k: 7, key: {}, ch: {}, ctrl: {}, alt: {}, shift: {}, meta: {}, h: {h} }}",
                    json_string(&kb.key),
                    kb.is_char,
                    kb.ctrl,
                    kb.alt,
                    kb.shift,
                    kb.meta,
                )
            }
        }
    }

    fn element_js(&mut self, t: &ViewTemplate, el: &TElement, ind: usize) -> String {
        let mut parts = vec!["k: 2".to_string(), format!("t: {}", json_string(el.tag))];
        match &el.class {
            TClass::None => parts.push("c: \"\", cv: null".into()),
            TClass::Static(c) => parts.push(format!("c: {}, cv: null", json_string(c))),
            TClass::Style {
                slot,
                prefix,
                style,
                args,
            } => {
                let name = self.js.nir.styles[*style].name.clone();
                let mut xs = Vec::new();
                for a in args {
                    xs.push(self.expr_of(a));
                }
                let call = format!("style_{name}({})", xs.join(", "));
                let expr = if prefix.is_empty() {
                    call
                } else {
                    let p = json_string(prefix);
                    format!("((__c) => __c ? {p} + \" \" + __c : {p})({call})")
                };
                let fns: Vec<&Function> = args.iter().collect();
                let v = self.closure(&fns, None, &[], &expr);
                let d = self.deps_js(&self.slot_entries(t, *slot, &fns));
                parts.push(format!("c: \"\", cv: {{ v: {v}, d: {d} }}"));
            }
        }
        let mut attrs = Vec::new();
        for a in &el.attrs {
            match a {
                TAttr::Static(n, v) => attrs.push(format!(
                    "{{ n: {}, s: {} }}",
                    json_string(n),
                    json_string(v)
                )),
                TAttr::Dynamic { slot, name, value } => {
                    let x = if t.slots[*slot].kind == SlotKind::Value {
                        2
                    } else {
                        0
                    };
                    attrs.push(format!(
                        "{{ n: {}, x: {x}, {} }}",
                        json_string(name),
                        self.slot_js(t, *slot, value)
                    ));
                }
                TAttr::Disabled { slot, cond } => match lit_bool(cond) {
                    Some(true) => attrs.push("{ n: \"disabled\", s: \"\" }".into()),
                    Some(false) => {}
                    None => attrs.push(format!(
                        "{{ n: \"disabled\", x: 1, {} }}",
                        self.slot_js(t, *slot, cond)
                    )),
                },
                TAttr::SafeImgSrc { slot, value } => attrs.push(format!(
                    "{{ n: \"src\", x: 3, {} }}",
                    self.slot_js(t, *slot, value)
                )),
                TAttr::SafeLinkHref {
                    slot,
                    value,
                    new_tab,
                } => attrs.push(format!(
                    "{{ n: \"href\", x: 4, nt: {new_tab}, {} }}",
                    self.slot_js(t, *slot, value)
                )),
            }
        }
        parts.push(format!("a: [{}]", attrs.join(", ")));
        match &el.content {
            TContent::TextArea {
                slot,
                value: Some(f),
            } => parts.push(format!("ta: {{ {} }}", self.slot_js(t, *slot, f))),
            _ => parts.push("ta: null".into()),
        }
        if el.handlers.is_empty() {
            parts.push("h: null".into());
        } else {
            let mut hs = Vec::new();
            for h in &el.handlers {
                let f = self.handler_js(h, ind + 2);
                hs.push(format!("{}: {f}", h.event));
            }
            parts.push(format!("h: {{ {} }}", hs.join(", ")));
        }
        let link = el.link_kind == Some(LinkKind::Internal);
        parts.push(format!("ln: {link}"));
        if let Some(lk) = el.link_kind {
            parts.push(format!("lk: {}", json_string(lk.as_str())));
        }
        if let Some((slot, value)) = &el.select_value {
            parts.push(format!("sv: {{ {} }}", self.slot_js(t, *slot, value)));
        }
        if el.tag == "dialog" {
            let dc = match &el.dialog_close {
                Some(h) => self.handler_js(h, ind + 2),
                None => "null".into(),
            };
            parts.push(format!("dlg: {dc}"));
        }
        match &el.content {
            TContent::Children(c) => {
                let kids = self.nodes_js(t, c, ind + 2);
                parts.push(format!("kids: {kids}"));
            }
            _ => parts.push("kids: null".into()),
        }
        format!("{{ {} }}", parts.join(", "))
    }

    fn handler_js(&mut self, h: &THandler, ind: usize) -> String {
        let pad = " ".repeat(ind + 2);
        self.js.push_vars();
        for (n, ty) in &h.env {
            self.js.bind_var(n, ty.clone());
        }
        let mut param = None;
        let body = match &h.expr.kind {
            AK::HandlerBlock { param: p, body } => {
                if let Some(p) = p
                    && p.name != "_"
                {
                    self.js.bind_var(&p.name, Ty::String);
                    param = Some(p.name.clone());
                }
                self.js.emit_stmts_in(&body.stmts, FxCtx::Client, ind + 4)
            }
            _ => {
                let s = AStmt {
                    kind: StmtKind::Expr(h.expr.clone()),
                    span: h.expr.span,
                };
                self.js.emit_stmts_in(&[s], FxCtx::Client, ind + 4)
            }
        };
        self.js.pop_vars();
        let used = super::link::names(&body);
        let mut head = String::new();
        for (n, _) in &h.env {
            let jn = super::js::js_var(n);
            if used.contains(jn.as_str()) && param.as_deref() != Some(n) {
                head.push_str(&format!("{pad}  const {jn} = __s.{n};\n"));
            }
        }
        if let Some(p) = &param {
            head.push_str(&format!(
                "{pad}  const {} = __ev.target.value;\n",
                super::js::js_var(p)
            ));
        }
        let prevent = if h.event == "submit" {
            format!("{pad}__ev.preventDefault();\n")
        } else {
            String::new()
        };
        let body = if body.is_empty() {
            String::new()
        } else {
            format!("{body}\n")
        };
        format!(
            "(__cx, __ev, __s) => {{\n{prevent}{pad}return __runHandler(__cx.ctx, async (__ctx) => {{\n{pad}  const __store = __ctx.store;\n{head}{body}{pad}}});\n{}}}",
            " ".repeat(ind)
        )
    }

    fn region_js(
        &mut self,
        t: &ViewTemplate,
        slot: SlotId,
        region: &Region,
        marker: bool,
        ind: usize,
    ) -> String {
        match region {
            Region::If {
                cond,
                negate,
                then_nodes,
                else_nodes,
            } => {
                let c = self.value_fn(cond);
                let d = self.deps_js(&self.slot_entries(t, slot, &[cond]));
                let a = self.range_js(t, then_nodes, ind + 2);
                let b = self.range_js(t, else_nodes, ind + 2);
                format!(
                    "{{ k: 3, c: {c}, ng: {negate}, sj: null, arms: [], df: -1, b: [{a}, {b}], mk: {marker}, d: {d} }}"
                )
            }
            Region::Case {
                subject,
                arms,
                default,
                ..
            } => {
                let sj = self.value_fn(subject);
                let d = self.deps_js(&self.slot_entries(t, slot, &[subject]));
                let sty = subject.ret.clone();
                let mut arms_js = Vec::new();
                let mut branches = Vec::new();
                for arm in arms {
                    let conds: Vec<String> = arm
                        .pats
                        .iter()
                        .map(|p| self.js.pat_cond("__v", &sty, p))
                        .collect();
                    let test = format!("(__v) => {}", conds.join(" || "));
                    let bind = if arm.bindings.is_empty() {
                        "null".to_string()
                    } else {
                        let fields: Vec<String> = arm
                            .bindings
                            .iter()
                            .map(|(name, ty, op)| {
                                let proj = self.projection(&sty, ty, op);
                                format!("{}: {proj}", json_string(name))
                            })
                            .collect();
                        format!("(__v) => ({{ {} }})", fields.join(", "))
                    };
                    arms_js.push(format!("{{ t: {test}, b: {bind} }}"));
                    branches.push(self.range_js(t, &arm.nodes, ind + 2));
                }
                let df = match default {
                    Some(nodes) => {
                        branches.push(self.range_js(t, nodes, ind + 2));
                        arms.len() as i64
                    }
                    None => -1,
                };
                format!(
                    "{{ k: 3, c: null, ng: false, sj: {sj}, arms: [{}], df: {df}, b: [{}], mk: {marker}, d: {d} }}",
                    arms_js.join(", "),
                    branches.join(", ")
                )
            }
        }
    }

    /// `op` applied to the case subject `__v`.
    fn projection(&mut self, sty: &Type, ty: &Type, op: &Op) -> String {
        let f = Function {
            name: "__case".into(),
            origin: FnOrigin::Fragment,
            params: vec![0],
            locals: vec![Local {
                name: "__v".into(),
                ty: sty.clone(),
                mutable: false,
            }],
            ret: ty.clone(),
            body: Vec::new(),
        };
        let e = Expr::op(ty.clone(), op.clone(), vec![Expr::local(sty.clone(), 0)]);
        self.js.nir_expr(&f, &e, FxCtx::Store)
    }

    fn list_js(&mut self, t: &ViewTemplate, slot: SlotId, list: &TList, ind: usize) -> String {
        let d = self.deps_js(&self.slot_entries(t, slot, &list_fns(list)));
        let body = list_body(list);
        let sum = self.summary(t, body);
        let r = self.range_js(t, body, ind + 2);
        let (it, kk, vars, var) = match list {
            TList::Each {
                list: lf, var, key, ..
            } => {
                let it = self.value_fn(lf);
                let kk = match key {
                    Some((p, kf)) => {
                        let e = self.expr_of(kf);
                        self.closure(&[kf], Some(p), &[], &e)
                    }
                    None => match lf.ret.list_elem() {
                        Type::Row { .. } | Type::Id(_) => "1".into(),
                        _ => "0".into(),
                    },
                };
                let id_keyed = kk == "1";
                let vars = match var {
                    Some(v) => format!("[[{}, null]]", json_string(v)),
                    None => "[]".into(),
                };
                (it, kk, vars, var.clone().filter(|_| id_keyed))
            }
            TList::Every {
                entity,
                components,
                scope,
                with,
                without,
                order,
                bindings,
                ..
            } => {
                let it = self.every_items(
                    *entity,
                    components,
                    scope.as_ref(),
                    with,
                    without,
                    order.as_ref(),
                );
                let mut vs = Vec::new();
                for (i, b) in bindings.iter().enumerate() {
                    let Some(b) = b else { continue };
                    if i == 0 {
                        vs.push(format!("[{}, null]", json_string(b)));
                    } else if let Some(c) = components.get(i - 1) {
                        let cname = &self.js.tir.components[*c].name;
                        vs.push(format!(
                            "[{}, {}]",
                            json_string(b),
                            json_string(&format!("__comp_{cname}"))
                        ));
                    }
                }
                let first = bindings.first().cloned().flatten();
                (it, "1".to_string(), format!("[{}]", vs.join(", ")), first)
            }
        };
        let kt: Vec<String> = match &var {
            Some(v) => sum
                .tags
                .iter()
                .filter(|(_, ks)| ks.len() == 1 && ks.contains(&Some(v.clone())))
                .map(|(tag, _)| json_string(tag))
                .collect(),
            None => Vec::new(),
        };
        format!(
            "{{ k: 4, it: {it}, kk: {kk}, vars: {vars}, r: {r}, kt: [{}], d: {d} }}",
            kt.join(", ")
        )
    }

    /// The rows of an `every` list, filtered and ordered as server rendering
    /// orders them, reading client tags from the store.
    fn every_items(
        &mut self,
        entity: usize,
        components: &[usize],
        scope: Option<&Function>,
        with: &[crate::tir::TableRef],
        without: &[crate::tir::TableRef],
        order: Option<&(String, Function)>,
    ) -> String {
        let tir = self.js.tir;
        let ename = tir.entities[entity].name.clone();
        let mut fns: Vec<&Function> = Vec::new();
        let mut conds = Vec::new();
        if let Some(sc) = scope {
            let s = self.expr_of(sc);
            fns.push(sc);
            conds.push(format!(
                "(__row._scope === undefined || __row._scope === idOf({s}))"
            ));
        }
        for comp in components {
            conds.push(format!(
                "__row.__comp_{} != null",
                tir.components[*comp].name
            ));
        }
        for (t, negate) in with
            .iter()
            .map(|t| (t, false))
            .chain(without.iter().map(|t| (t, true)))
        {
            let c = match t {
                crate::tir::TableRef::Tag(i) => {
                    let tag = &tir.tags[*i];
                    if tag.tier == ast::TagTier::Client {
                        format!("__store.hasLocalTag({}, __row.id)", json_string(&tag.name))
                    } else {
                        format!("Boolean(__row.has_{})", tag.name)
                    }
                }
                crate::tir::TableRef::Component(i) => {
                    format!("__row.__comp_{} != null", tir.components[*i].name)
                }
                _ => continue,
            };
            conds.push(if negate { format!("!({c})") } else { c });
        }
        let filter = if conds.is_empty() {
            "true".to_string()
        } else {
            conds.join(" && ")
        };
        let mut skip: Vec<&str> = Vec::new();
        let sort = match order {
            Some((param, key)) => {
                let k = self.expr_of(key);
                let jp = super::js::js_var(param);
                fns.push(key);
                skip.push(param);
                format!(
                    "__rows.sort((__a, __b) => {{ const __kf = ({jp}) => ({k}); const __va = __kf(__a), __vb = __kf(__b); if (__va !== __vb) {{ if (__va == null && __vb == null) {{}} else if (__va == null) return 1; else if (__vb == null) return -1; else {{ const __c = typeof __va === \"string\" ? strCmp(__va, __vb) : (__va < __vb ? -1 : 1); if (__c !== 0) return __c; }} }} return strCmp(__a.id, __b.id); }})"
                )
            }
            None => "__rows.sort((__a, __b) => strCmp(__a.id, __b.id))".into(),
        };
        let expr = format!(
            "(() => {{ const __rows = __store.getRows({}).filter((__row) => {filter}); {sort}; return __rows; }})()",
            json_string(&ename)
        );
        self.closure(&fns, None, &skip, &expr)
    }
}

/// Markup and top-level node shapes of a node with no slots or handlers.
fn static_markup(n: &TNode) -> Option<(String, Vec<String>)> {
    match n {
        TNode::Static(s) => {
            let shape = if s == MARKER { "#c" } else { "#t" };
            Some((s.clone(), vec![shape.to_string()]))
        }
        TNode::Element(el) => {
            let mut h = String::new();
            static_element(el, &mut h).then(|| (h, vec![el.tag.to_string()]))
        }
        _ => None,
    }
}

/// Appends a static element's markup to `out`; false when it has slots or
/// handlers.
fn static_element(el: &TElement, out: &mut String) -> bool {
    if matches!(el.tag, "a" | "select" | "option" | "dialog")
        || !el.events.is_empty()
        || !el.handlers.is_empty()
        || el.select_value.is_some()
        || el.dialog_close.is_some()
    {
        return false;
    }
    out.push_str(&format!("<{}", el.tag));
    match &el.class {
        TClass::None => {}
        TClass::Static(c) => out.push_str(&format!(" class=\"{}\"", escape_html(c))),
        TClass::Style { .. } => return false,
    }
    for a in &el.attrs {
        match a {
            TAttr::Static(n, v) => out.push_str(&format!(" {n}=\"{}\"", escape_html(v))),
            TAttr::Disabled { cond, .. } => match lit_bool(cond) {
                Some(true) => out.push_str(" disabled"),
                Some(false) => {}
                None => return false,
            },
            TAttr::Dynamic { .. } | TAttr::SafeImgSrc { .. } | TAttr::SafeLinkHref { .. } => {
                return false;
            }
        }
    }
    out.push('>');
    match &el.content {
        TContent::Void => {}
        TContent::TextArea { value: None, .. } => out.push_str("</textarea>"),
        TContent::TextArea { value: Some(f), .. } => {
            match crate::nir_view::folded_str(f) {
                Some(s) => out.push_str(&escape_textarea(s)),
                None => return false,
            }
            out.push_str("</textarea>");
        }
        TContent::Children(c) => {
            if el.tag == "pre" {
                out.push('\n');
            }
            for k in c {
                match static_markup(k) {
                    Some((h, _)) => out.push_str(&h),
                    None => return false,
                }
            }
            out.push_str(&format!("</{}>", el.tag));
        }
    }
    true
}

fn lit_bool(f: &Function) -> Option<bool> {
    match f.body.as_slice() {
        [Stmt::Return(Some(e))] => match e.as_lit() {
            Some(Value::Bool(b)) => Some(*b),
            _ => None,
        },
        _ => None,
    }
}

fn static_js(html: &str, shapes: &[String]) -> String {
    let m: Vec<String> = shapes.iter().map(|s| json_string(s)).collect();
    format!(
        "{{ k: 0, h: {}, m: [{}] }}",
        json_string(html),
        m.join(", ")
    )
}

fn strs(set: &BTreeSet<String>) -> String {
    set.iter()
        .map(|s| json_string(s))
        .collect::<Vec<_>>()
        .join(", ")
}

fn has_dialog(nodes: &[TNode]) -> bool {
    nodes.iter().any(|n| match n {
        TNode::Element(el) => {
            el.tag == "dialog" || matches!(&el.content, TContent::Children(c) if has_dialog(c))
        }
        TNode::Region { region, .. } => region_branches(region).into_iter().any(|b| has_dialog(b)),
        TNode::List { list, .. } => has_dialog(list_body(list)),
        _ => false,
    })
}

fn has_keybind(nodes: &[TNode]) -> bool {
    nodes.iter().any(|n| match n {
        TNode::KeyBind(_) => true,
        TNode::Element(el) => matches!(&el.content, TContent::Children(c) if has_keybind(c)),
        TNode::Region { region, .. } => region_branches(region).into_iter().any(|b| has_keybind(b)),
        TNode::List { list, .. } => has_keybind(list_body(list)),
        _ => false,
    })
}

fn region_branches(r: &Region) -> Vec<&Vec<TNode>> {
    match r {
        Region::If {
            then_nodes,
            else_nodes,
            ..
        } => vec![then_nodes, else_nodes],
        Region::Case { arms, default, .. } => {
            let mut v: Vec<&Vec<TNode>> = arms.iter().map(|a| &a.nodes).collect();
            if let Some(d) = default {
                v.push(d);
            }
            v
        }
    }
}

fn list_body(l: &TList) -> &Vec<TNode> {
    match l {
        TList::Each { body, .. } | TList::Every { body, .. } => body,
    }
}

fn list_fns(l: &TList) -> Vec<&Function> {
    match l {
        TList::Each { list, key, .. } => {
            let mut v = vec![list];
            if let Some((_, k)) = key {
                v.push(k);
            }
            v
        }
        TList::Every { scope, order, .. } => {
            let mut v: Vec<&Function> = Vec::new();
            if let Some(s) = scope {
                v.push(s);
            }
            if let Some((_, o)) = order {
                v.push(o);
            }
            v
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn dummy_fn() -> Function {
        Function {
            name: "f".into(),
            origin: FnOrigin::Fragment,
            params: Vec::new(),
            locals: Vec::new(),
            ret: Type::String,
            body: Vec::new(),
        }
    }

    #[test]
    fn static_element_handles_void_img_and_pre_leading_lf() {
        let img = TElement {
            tag: "img",
            class: TClass::Static("c0".into()),
            attrs: vec![
                TAttr::Static("src", "/a.png".into()),
                TAttr::Static("alt", String::new()),
                TAttr::Static("loading", "lazy".into()),
            ],
            events: Vec::new(),
            handlers: Vec::new(),
            link_kind: None,
            select_value: None,
            dialog_close: None,
            content: TContent::Void,
        };
        let mut out = String::new();
        assert!(static_element(&img, &mut out));
        assert_eq!(
            out,
            r#"<img class="c0" src="/a.png" alt="" loading="lazy">"#
        );

        let dyn_img = TElement {
            tag: "img",
            class: TClass::None,
            attrs: vec![
                TAttr::SafeImgSrc {
                    slot: 0,
                    value: dummy_fn(),
                },
                TAttr::Static("alt", "Pic".into()),
            ],
            events: Vec::new(),
            handlers: Vec::new(),
            link_kind: None,
            select_value: None,
            dialog_close: None,
            content: TContent::Void,
        };
        let mut dyn_out = String::new();
        assert!(!static_element(&dyn_img, &mut dyn_out));

        let pre_leading = TElement {
            tag: "pre",
            class: TClass::None,
            attrs: Vec::new(),
            events: Vec::new(),
            handlers: Vec::new(),
            link_kind: None,
            select_value: None,
            dialog_close: None,
            content: TContent::Children(vec![TNode::Static("\nhello".into())]),
        };
        let mut pre_out = String::new();
        assert!(static_element(&pre_leading, &mut pre_out));
        assert_eq!(pre_out, "<pre>\n\nhello</pre>");

        let pre_empty = TElement {
            tag: "pre",
            class: TClass::None,
            attrs: Vec::new(),
            events: Vec::new(),
            handlers: Vec::new(),
            link_kind: None,
            select_value: None,
            dialog_close: None,
            content: TContent::Children(Vec::new()),
        };
        let mut empty_out = String::new();
        assert!(static_element(&pre_empty, &mut empty_out));
        assert_eq!(empty_out, "<pre>\n</pre>");

        for tag in ["select", "option", "dialog"] {
            let el = TElement {
                tag,
                class: TClass::None,
                attrs: Vec::new(),
                events: Vec::new(),
                handlers: Vec::new(),
                link_kind: None,
                select_value: None,
                dialog_close: None,
                content: TContent::Children(Vec::new()),
            };
            let mut buf = String::new();
            assert!(!static_element(&el, &mut buf), "{tag} must not be static");
        }

        let kb = TNode::KeyBind(TKeyBind {
            key: "j".into(),
            is_char: true,
            ctrl: false,
            alt: false,
            shift: false,
            meta: false,
            handler: THandler {
                event: "keydown",
                expr: ast::Expr {
                    kind: AK::HandlerBlock {
                        param: None,
                        body: ast::Block {
                            stmts: Vec::new(),
                            span: crate::source::Span {
                                file: crate::source::FileId(0),
                                start: 0,
                                end: 0,
                            },
                        },
                    },
                    span: crate::source::Span {
                        file: crate::source::FileId(0),
                        start: 0,
                        end: 0,
                    },
                },
                env: Vec::new(),
            },
        });
        let el_with_kb = TElement {
            tag: "div",
            class: TClass::None,
            attrs: Vec::new(),
            events: Vec::new(),
            handlers: Vec::new(),
            link_kind: None,
            select_value: None,
            dialog_close: None,
            content: TContent::Children(vec![kb]),
        };
        let mut kb_buf = String::new();
        assert!(
            !static_element(&el_with_kb, &mut kb_buf),
            "element containing KeyBind must not be static"
        );
    }
}
