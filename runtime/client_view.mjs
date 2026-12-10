// Surgical client views: adopts the server-rendered DOM, creates and updates
// view instances from compiled view templates, and dispatches events through
// one delegated listener per event type on the route root.
//
// A template is a range: `{ nodes, g, n }`, where `g` lists the global change
// keys its subtree reads and `n` the scope names it reads. Template nodes:
//   { k: 0, h, m }                 static markup and its top-level node shapes
//   { k: 1, v, d }                 text slot
//   { k: 2, t, c, cv, a, ta, h, ln, lk, sv, dlg, kids } element
//   { k: 3, c, ng, sj, arms, df, b, mk, d }  region (if or case) and branches
//   { k: 4, it, kk, vars, r, kt, d }         list and its row template
//   { k: 5, w, a, d }              child view instance
//   { k: 6, n, v, d }              view-body binding
//   { k: 7, key, ch, ctrl, alt, shift, meta, h } keyboard shortcut
// `v` functions evaluate a slot as `(scope, store)`; `d` lists what a slot
// reads: global keys (`T:Table`, `D:Derive`, `G:Tag`, `R:Res`, `R:Res.field`,
// `V`, `P:Action`, `Q`), scope names (`["n", name, cols]`), and client tags
// read on a scope name's id (`["k", tag, name]`).

import { asciiLower, idOf, safeUrl } from "./core.mjs";

const NO_NAMES = new Map();

const LINK_KIND = (globalThis[Symbol.for("noon.linkKind")] ??= new WeakMap());

// Thrown when the server-rendered DOM does not have the template's shape.
class AdoptMismatch extends Error {
  constructor(view, node) {
    super(`adopt mismatch in \`${view}\` at ${domPath(node)}`);
    this.adoptMismatch = true;
  }
}

// The selector path from `body` to `node` (its parent element when `node` is
// not an element).
function domPath(node) {
  let el = node;
  while (el && el.nodeType !== 1) el = el.parentNode;
  const parts = [];
  while (el && el.parentNode && asciiLower(el.tagName) !== "body") {
    const tag = asciiLower(el.tagName);
    let same = 0;
    let pos = 0;
    for (let c = el.parentNode.firstChild; c; c = c.nextSibling) {
      if (c.nodeType === 1 && asciiLower(c.tagName) === tag) {
        same += 1;
        if (c === el) pos = same;
      }
    }
    parts.push(same > 1 ? `${tag}:nth-of-type(${pos})` : tag);
    el = el.parentNode;
  }
  parts.push("body");
  return parts.reverse().join(" > ");
}

// Mounts the route of `init` on `root`: adopts the server-rendered DOM when
// `adopt`, otherwise clears `root` and creates the route's nodes. Returns
// `{ unmount }`.
function mountView(views, routes, root, store, host, init, adopt, hooks = null) {
  const cx = {
    views,
    store,
    host,
    doc: host.doc,
    root,
    ctx: { store, host, doc: host.doc },
    handlers: new WeakMap(),
    hooks,
    top: null,
    params: null,
  };
  if (!root.__noonListening) {
    root.__noonListening = true;
    for (const type of ["click", "input", "submit", "focusin", "change"]) {
      root.addEventListener(type, (ev) => {
        const active = root.__noonView;
        return active ? viewDispatch(active, ev) : undefined;
      });
    }
  }
  root.__noonView = cx;
  const route = routes[init.route];
  let tpl = null;
  const scope = {};
  let name = "";
  let missing = false;
  if (route) {
    if (init.status !== "ok") {
      tpl = route.nf;
    } else {
      cx.params = [];
      tpl = views[init.route];
      name = init.route;
      for (const [pname, table] of route.params) {
        const raw = init.params[pname];
        const value = table ? store.getRow(table, raw) : raw;
        cx.params.push({ name: pname, table, raw, value });
        scope[pname] = value;
        if (table && value === null) missing = true;
      }
    }
  }
  cx.tpl = tpl;
  cx.name = name;
  if (tpl && !missing) {
    if (adopt) {
      try {
        cx.top = { desc: tpl, scope, parts: [], view: name };
        if (name) host.countRender?.();
        adoptList(cx, cx.top, cx.top.parts, tpl.nodes, root, root.firstChild);
        cx.hooks?.dialog?.flushMounts(cx);
      } catch (err) {
        if (!err || !err.adoptMismatch || host.strictAdopt) throw err;
        if (cx.top && cx.hooks?.dialog) cx.hooks.dialog.unmountAll(cx, cx.top);
        cx.handlers = new WeakMap();
        clearRoot(root);
        cx.top = createTop(cx, tpl, scope, name);
      }
    } else {
      clearRoot(root);
      cx.top = createTop(cx, tpl, scope, name);
    }
  } else if (!adopt) {
    clearRoot(root);
  }
  cx.hooks?.key?.onMount?.(cx);
  store.onFlush = (ch) => viewFlush(cx, ch);
  return {
    unmount() {
      cx.hooks?.key?.onUnmount?.(cx);
      if (cx.top && cx.hooks?.dialog) cx.hooks.dialog.unmountAll(cx, cx.top);
      if (store.onFlush && root.__noonView === cx) store.onFlush = null;
      if (root.__noonView === cx) root.__noonView = null;
    },
  };
}

function clearRoot(root) {
  while (root.firstChild) root.removeChild(root.firstChild);
}

function createTop(cx, tpl, scope, name) {
  const top = { desc: tpl, scope, parts: [], view: name };
  if (name) cx.host.countRender?.();
  createList(cx, top, top.parts, tpl.nodes, cx.root, null);
  cx.hooks?.dialog?.flushMounts(cx);
  return top;
}

// Applies one flushed change set: route parameters re-read from the store,
// then every slot whose dependencies it intersects.
function viewFlush(cx, ch) {
  if (!cx.tpl) return;
  let names = NO_NAMES;
  let missing = false;
  for (const p of cx.params ?? []) {
    if (p.table && (ch.all || ch.keys.has("T:" + p.table))) {
      const row = cx.store.getRow(p.table, p.raw);
      const cols = changedCols(p.value, row, ch);
      if (cols !== null) {
        p.value = row;
        names = addName(names, p.name, cols);
      }
    }
    if (p.table && p.value === null) missing = true;
  }
  if (missing) {
    if (cx.top) {
      removeRange(cx, cx.top);
      cx.top = null;
    }
    return;
  }
  if (!cx.top) {
    const scope = {};
    for (const p of cx.params ?? []) scope[p.name] = p.value;
    cx.top = createTop(cx, cx.tpl, scope, cx.name);
    return;
  }
  for (const p of cx.params ?? []) cx.top.scope[p.name] = p.value;
  if (enters(cx.top.desc, ch, names)) {
    updateRange(cx, cx.top, ch, names);
    cx.hooks?.dialog?.flushMounts(cx);
  }
}

// Runs the handlers recorded on the path from the event target to the root,
// innermost first; `focusin` runs an element's `on_focus:` only when it is the
// focused element itself.
function viewDispatch(cx, ev) {
  const type = ev.type === "focusin" ? "focus" : ev.type;
  const runs = [];
  for (let n = ev.target; n; n = n.parentNode) {
    const hs = cx.handlers.get(n);
    if (hs) {
      const h = hs[type];
      if (h && (type !== "focus" || n === ev.target)) runs.push(h(cx, ev, n));
    }
    if (n === cx.root) break;
  }
  return Promise.all(runs);
}

// Records an element's handlers; each runs against the range's scope at
// dispatch time.
function bindHandlers(cx, el, nd, range, p) {
  if (!nd.h && !nd.ln) return;
  const hs = {};
  if (nd.h) {
    for (const type of Object.keys(nd.h)) {
      const fn = nd.h[type];
      if (type === "click" && nd.lk) continue;
      if (type === "change" && nd.sv) {
        hs[type] = async (cx, ev, el) => {
          try {
            await fn(cx, ev, range.scope);
          } finally {
            if (el.isConnected && cx.root.__noonView === cx) syncSelect(el, p.sv);
          }
        };
      } else {
        hs[type] = (cx, ev) => fn(cx, ev, range.scope);
      }
    }
  }
  if (nd.ln) {
    const userClick = nd.h?.click ?? null;
    hs.click = (cx, ev, el) => linkClick(cx, ev, el, userClick, range.scope);
  } else if (nd.lk && nd.h?.click) {
    const userClick = nd.h.click;
    const external = nd.lk === "external";
    hs.click = (cx, ev, el) => {
      if (isModifiedClick(ev)) return undefined;
      if (external && !el.hasAttribute("href")) return undefined;
      return userClick(cx, ev, range.scope);
    };
  }
  cx.handlers.set(el, hs);
}

function isModifiedClick(ev) {
  return (ev.button ?? 0) !== 0 || Boolean(ev.ctrlKey || ev.metaKey || ev.shiftKey || ev.altKey);
}

// An internal link: ignores modified/non-primary clicks, delegates to the
// browser when no `on_click` is attached and `followLink` permits, otherwise
// prevents default synchronously, runs any `on_click`, and navigates unless
// `on_click` already navigated via `goto` or threw.
function linkClick(cx, ev, el, userClick, scope) {
  if (isModifiedClick(ev)) return undefined;
  const href = el.getAttribute("href");
  if (!userClick) {
    if (cx.host.followLink && cx.host.followLink(href)) return undefined;
    ev.preventDefault();
    return cx.host.navigate(href);
  }
  ev.preventDefault();
  return runLinkClick(cx, ev, href, userClick, scope);
}

async function runLinkClick(cx, ev, href, userClick, scope) {
  let navigated = false;
  const spyHost = {
    ...cx.host,
    navigate(path) {
      navigated = true;
      return cx.host.navigate(path);
    },
  };
  const spyCx = { ...cx, host: spyHost, ctx: { ...cx.ctx, host: spyHost } };
  await userClick(spyCx, ev, scope);
  if (!navigated && cx.root.__noonView === cx) return cx.host.navigate(href);
  return undefined;
}

// ---- adoption ----

function expect(cx, range, node, shape, parent) {
  const ok =
    node !== null &&
    (shape === "#t"
      ? node.nodeType === 3
      : shape === "#c"
        ? node.nodeType === 8
        : node.nodeType === 1 && asciiLower(node.tagName) === shape);
  if (!ok) throw new AdoptMismatch(range.view, node ?? parent);
}

function adoptList(cx, range, parts, nodes, parent, cur) {
  for (const nd of nodes) cur = adoptNode(cx, range, parts, nd, parent, cur);
  return cur;
}

function adoptNode(cx, range, parts, nd, parent, cur) {
  const s = range.scope;
  const store = cx.store;
  switch (nd.k) {
    case 0: {
      const p = { k: 0, nodes: [] };
      for (const shape of nd.m) {
        expect(cx, range, cur, shape, parent);
        p.nodes.push(cur);
        cur = cur.nextSibling;
      }
      parts.push(p);
      return cur;
    }
    case 1: {
      const v = String(nd.v(s, store));
      let node;
      if (v === "") {
        node = cx.doc.createTextNode("");
        parent.insertBefore(node, cur);
      } else {
        expect(cx, range, cur, "#t", parent);
        node = cur;
        cur = cur.nextSibling;
      }
      parts.push({ k: 1, d: nd, node, last: v });
      return cur;
    }
    case 2: {
      expect(cx, range, cur, nd.t, parent);
      const el = cur;
      const p = { k: 2, d: nd, el, cls: null, attrs: [], ta: null, sv: null, kids: [] };
      if (nd.cv) p.cls = String(nd.cv.v(s, store));
      for (const a of nd.a) {
        const v = a.v ? attrValue(a, a.v(s, store)) : null;
        p.attrs.push(v);
        if (a.v && (a.x === 3 || a.x === 4)) applySafeAttr(el, a, v);
      }
      if (nd.ta) p.ta = nd.ta.v(s, store);
      if (nd.sv) p.sv = String(nd.sv.v(s, store));
      if (nd.lk) LINK_KIND.set(el, nd.lk);
      bindHandlers(cx, el, nd, range, p);
      if (nd.kids) {
        const end = adoptList(cx, range, p.kids, nd.kids, el, el.firstChild);
        if (end !== null) throw new AdoptMismatch(range.view, end);
      }
      if (nd.sv) syncSelect(el, p.sv);
      if (nd.dlg !== undefined) cx.hooks?.dialog?.onAdopt(cx, p, el, nd.dlg, range);
      parts.push(p);
      return cur.nextSibling;
    }
    case 3: {
      const [idx, binds] = regionBranch(nd, s, store);
      const p = { k: 3, d: nd, idx, branch: null, mk: null };
      if (idx >= 0) {
        const b = newRange(nd.b[idx], Object.create(s), range.view);
        if (binds) Object.assign(b.scope, binds);
        cur = adoptList(cx, b, b.parts, nd.b[idx].nodes, parent, cur);
        p.branch = b;
      }
      if (nd.mk) {
        expect(cx, range, cur, "#c", parent);
        p.mk = cur;
        cur = cur.nextSibling;
      }
      parts.push(p);
      return cur;
    }
    case 4: {
      const items = nd.it(s, store);
      const p = { k: 4, d: nd, rows: [], byKey: new Map(), mk: null };
      const seen = new Map();
      for (let i = 0; i < items.length; i++) {
        const key = uniqueKey(listKey(nd, s, store, items[i], i), seen);
        const row = newRow(nd, s, items[i], key, range.view);
        cur = adoptList(cx, row, row.parts, nd.r.nodes, parent, cur);
        p.rows.push(row);
        p.byKey.set(row.key, row);
      }
      expect(cx, range, cur, "#c", parent);
      p.mk = cur;
      parts.push(p);
      return cur.nextSibling;
    }
    case 5: {
      const p = { k: 5, d: nd, args: [], child: null };
      p.child = newChild(cx, nd, s, p.args);
      cx.host.countRender?.();
      cur = adoptList(cx, p.child, p.child.parts, p.child.desc.nodes, parent, cur);
      parts.push(p);
      return cur;
    }
    case 6: {
      s[nd.n] = nd.v(s, store);
      parts.push({ k: 6, d: nd });
      return cur;
    }
    case 7: {
      parts.push({ k: 7, d: nd, run: (ev) => nd.h(cx, ev, s) });
      return cur;
    }
  }
  return cur;
}

// ---- creation ----

function createList(cx, range, parts, nodes, parent, before) {
  for (const nd of nodes) createNode(cx, range, parts, nd, parent, before);
}

const STATIC_TEMPLATES = new WeakMap();

// New nodes for static markup: parsed by a simulated document, cloned from a
// cached `<template>` in a browser.
function staticNodes(doc, html) {
  if (typeof doc.createTemplate === "function") return [...doc.createTemplate(html).childNodes];
  let cache = STATIC_TEMPLATES.get(doc);
  if (!cache) STATIC_TEMPLATES.set(doc, (cache = new Map()));
  let t = cache.get(html);
  if (!t) {
    t = doc.createElement("template");
    t.innerHTML = html;
    cache.set(html, t);
  }
  return [...t.content.cloneNode(true).childNodes];
}

function createNode(cx, range, parts, nd, parent, before) {
  const s = range.scope;
  const store = cx.store;
  const doc = cx.doc;
  switch (nd.k) {
    case 0: {
      const p = { k: 0, nodes: staticNodes(doc, nd.h) };
      for (const n of p.nodes) parent.insertBefore(n, before);
      parts.push(p);
      return;
    }
    case 1: {
      const v = String(nd.v(s, store));
      const node = doc.createTextNode(v);
      parent.insertBefore(node, before);
      parts.push({ k: 1, d: nd, node, last: v });
      return;
    }
    case 2: {
      const el = doc.createElement(nd.t);
      const p = { k: 2, d: nd, el, cls: null, attrs: [], ta: null, sv: null, kids: [] };
      const cls = nd.cv ? String(nd.cv.v(s, store)) : nd.c;
      if (nd.cv) p.cls = cls;
      if (cls) el.setAttribute("class", cls);
      for (const a of nd.a) {
        if (!a.v) {
          el.setAttribute(a.n, a.s);
          p.attrs.push(null);
          continue;
        }
        const v = attrValue(a, a.v(s, store));
        p.attrs.push(v);
        if (a.x === 1) {
          if (v) el.disabled = true;
        } else if (a.x === 2) {
          el.value = v;
        } else if (a.x === 3 || a.x === 4) {
          applySafeAttr(el, a, v);
        } else {
          el.setAttribute(a.n, v);
        }
      }
      if (nd.ta) {
        p.ta = nd.ta.v(s, store);
        el.value = p.ta;
      }
      if (nd.sv) p.sv = String(nd.sv.v(s, store));
      if (nd.lk) LINK_KIND.set(el, nd.lk);
      bindHandlers(cx, el, nd, range, p);
      if (nd.kids) createList(cx, range, p.kids, nd.kids, el, null);
      if (nd.sv) syncSelect(el, p.sv);
      if (nd.dlg !== undefined) cx.hooks?.dialog?.onCreate(cx, p, el, nd.dlg, range);
      parent.insertBefore(el, before);
      parts.push(p);
      return;
    }
    case 3: {
      const [idx, binds] = regionBranch(nd, s, store);
      const p = { k: 3, d: nd, idx, branch: null, mk: null };
      if (idx >= 0) p.branch = createBranch(cx, range, nd, idx, binds, parent, before);
      if (nd.mk) {
        p.mk = doc.createComment("");
        parent.insertBefore(p.mk, before);
      }
      parts.push(p);
      return;
    }
    case 4: {
      const items = nd.it(s, store);
      const p = { k: 4, d: nd, rows: [], byKey: new Map(), mk: null };
      const seen = new Map();
      for (let i = 0; i < items.length; i++) {
        const key = uniqueKey(listKey(nd, s, store, items[i], i), seen);
        const row = newRow(nd, s, items[i], key, range.view);
        createList(cx, row, row.parts, nd.r.nodes, parent, before);
        p.rows.push(row);
        p.byKey.set(row.key, row);
      }
      p.mk = doc.createComment("");
      parent.insertBefore(p.mk, before);
      parts.push(p);
      return;
    }
    case 5: {
      const p = { k: 5, d: nd, args: [], child: null };
      p.child = newChild(cx, nd, s, p.args);
      cx.host.countRender?.();
      createList(cx, p.child, p.child.parts, p.child.desc.nodes, parent, before);
      parts.push(p);
      return;
    }
    case 6: {
      s[nd.n] = nd.v(s, store);
      parts.push({ k: 6, d: nd });
      return;
    }
    case 7: {
      parts.push({ k: 7, d: nd, run: (ev) => nd.h(cx, ev, s) });
      return;
    }
  }
}

function createBranch(cx, range, nd, idx, binds, parent, before) {
  const b = newRange(nd.b[idx], Object.create(range.scope), range.view);
  if (binds) Object.assign(b.scope, binds);
  createList(cx, b, b.parts, nd.b[idx].nodes, parent, before);
  return b;
}

// ---- instances ----

function newRange(desc, scope, view) {
  return { desc, scope, parts: [], view };
}

function newRow(nd, scope, item, key, view) {
  const row = newRange(nd.r, Object.create(scope), view);
  row.key = key;
  row.item = item;
  bindRow(nd, row.scope, item);
  return row;
}

function bindRow(nd, scope, item) {
  for (const [name, prop] of nd.vars) scope[name] = prop === null ? item : item[prop];
}

function listKey(nd, s, store, item, i) {
  if (nd.kk === 0) return i;
  if (nd.kk === 1) return idOf(item);
  return nd.kk(s, store, item);
}

// A child view instance: stored parameters are evaluated now; a parameter
// only handlers read is evaluated from the parent's scope at dispatch.
function newChild(cx, nd, s, args) {
  const w = cx.views[nd.w];
  const cs = {};
  for (let i = 0; i < w.params.length; i++) {
    const a = nd.a[i];
    const pname = w.params[i];
    if (!a) {
      cs[pname] = null;
      args.push(null);
    } else if (w.st[i]) {
      const v = a.v(s, cx.store);
      cs[pname] = v;
      args.push(v);
    } else {
      Object.defineProperty(cs, pname, {
        get: () => a.v(s, cx.store),
        enumerable: true,
      });
      args.push(null);
    }
  }
  return newRange(w, cs, w.name);
}

// The branch a region shows and the names its `case` arm binds.
function regionBranch(nd, s, store) {
  if (nd.c) return [Boolean(nd.c(s, store)) !== nd.ng ? 0 : 1, null];
  const v = nd.sj(s, store);
  for (let i = 0; i < nd.arms.length; i++) {
    const arm = nd.arms[i];
    if (arm.t(v)) return [i, arm.b ? arm.b(v) : null];
  }
  return [nd.df, null];
}

function attrValue(a, v) {
  if (a.x === 1) return Boolean(v);
  const s = String(v);
  if (a.x === 3) return safeUrl(s, "image") ? s : null;
  if (a.x === 4) return safeUrl(s, "link") ? s : null;
  return s;
}

function applySafeAttr(el, a, v) {
  if (a.x === 3) {
    if (v !== null) {
      if (el.getAttribute("src") !== v) el.setAttribute("src", v);
    } else if (el.hasAttribute("src")) {
      el.removeAttribute("src");
    }
    return;
  }
  if (v !== null) {
    if (el.getAttribute("href") !== v) el.setAttribute("href", v);
    if (a.nt && el.getAttribute("target") !== "_blank") el.setAttribute("target", "_blank");
    if (el.getAttribute("rel") !== "noopener noreferrer") {
      el.setAttribute("rel", "noopener noreferrer");
    }
  } else {
    if (el.hasAttribute("href")) el.removeAttribute("href");
    if (a.nt && el.hasAttribute("target")) el.removeAttribute("target");
    if (el.hasAttribute("rel")) el.removeAttribute("rel");
  }
}

function collectOptions(node, out) {
  for (const c of node.childNodes) {
    if (c.nodeType !== 1) continue;
    if (asciiLower(c.tagName) === "option") out.push(c);
    else collectOptions(c, out);
  }
}

function syncSelect(el, val) {
  const opts = [];
  collectOptions(el, opts);
  let matchOpt = null;
  for (const opt of opts) {
    if (opt.getAttribute("value") === val) {
      matchOpt = opt;
      break;
    }
  }
  for (const opt of opts) {
    const want = opt === matchOpt;
    if (opt.hasAttribute("selected") !== want) {
      if (want) opt.setAttribute("selected", "");
      else opt.removeAttribute("selected");
    }
  }
  if (matchOpt !== null && el.value !== val) el.value = val;
}

// ---- nodes of ranges ----

function rangeNodes(r, out) {
  for (const p of r.parts) partNodes(p, out);
  return out;
}

function partNodes(p, out) {
  switch (p.k) {
    case 0:
      for (const n of p.nodes) out.push(n);
      break;
    case 1:
      out.push(p.node);
      break;
    case 2:
      out.push(p.el);
      break;
    case 3:
      if (p.branch) rangeNodes(p.branch, out);
      if (p.mk) out.push(p.mk);
      break;
    case 4:
      for (const r of p.rows) rangeNodes(r, out);
      out.push(p.mk);
      break;
    case 5:
      rangeNodes(p.child, out);
      break;
  }
}

function firstNode(r) {
  for (const p of r.parts) {
    const n = partFirst(p);
    if (n) return n;
  }
  return null;
}

function partFirst(p) {
  switch (p.k) {
    case 0:
      return p.nodes[0] ?? null;
    case 1:
      return p.node;
    case 2:
      return p.el;
    case 3:
      return (p.branch && firstNode(p.branch)) || p.mk;
    case 4:
      for (const r of p.rows) {
        const n = firstNode(r);
        if (n) return n;
      }
      return p.mk;
    case 5:
      return firstNode(p.child);
  }
  return null;
}

function unmountRange(cx, r, dh, state, closeOpen) {
  if (!r) return;
  for (let i = r.parts.length - 1; i >= 0; i--) {
    unmountPart(cx, r.parts[i], dh, state, closeOpen);
  }
}

function unmountPart(cx, p, dh, state, closeOpen) {
  switch (p.k) {
    case 2:
      for (let i = p.kids.length - 1; i >= 0; i--) {
        unmountPart(cx, p.kids[i], dh, state, closeOpen);
      }
      if (p._dlg) dh.onUnmount(cx, p, state, closeOpen);
      break;
    case 3:
      if (p.branch) unmountRange(cx, p.branch, dh, state, closeOpen);
      break;
    case 4:
      for (let i = p.rows.length - 1; i >= 0; i--) {
        unmountRange(cx, p.rows[i], dh, state, closeOpen);
      }
      break;
    case 5:
      if (p.child) unmountRange(cx, p.child, dh, state, closeOpen);
      break;
  }
}

function removeRange(cx, r) {
  const dh = cx.hooks?.dialog;
  const state = dh ? dh.beginUnmount() : null;
  if (dh) unmountRange(cx, r, dh, state, false);
  for (const n of rangeNodes(r, [])) n.parentNode.removeChild(n);
  if (dh) dh.endUnmount(cx, state);
}

// ---- updates ----

// Whether a range's subtree reads anything in the change set or the changed
// names.
function enters(desc, ch, names) {
  if (ch.all) return true;
  for (const k of desc.g) if (ch.keys.has(k)) return true;
  if (names.size > 0) for (const n of desc.n) if (names.has(n)) return true;
  return false;
}

// Whether a slot's dependencies intersect the change set or the changed names.
function hits(d, ch, names, s) {
  if (ch.all) return true;
  for (const x of d) {
    if (typeof x === "string") {
      if (ch.keys.has(x)) return true;
    } else if (x[0] === "n") {
      const c = names.get(x[1]);
      if (c === undefined) continue;
      if (c === true || x[2] === null) return true;
      for (const col of x[2]) if (c.has(col)) return true;
    } else {
      const ids = ch.tags.get(x[1]);
      if (ids && ids.has(idOf(s[x[2]]))) return true;
    }
  }
  return false;
}

// The columns that changed between two values of a name: null when
// unchanged, a set of columns for two images of the same row, or true.
function changedCols(old, v, ch) {
  if (old === v) return ch.values.has(v) ? true : null;
  if (
    old === null ||
    v === null ||
    typeof old !== "object" ||
    typeof v !== "object" ||
    Array.isArray(v) ||
    old.id === undefined ||
    old.id !== v.id
  ) {
    return sameValue(old, v) ? null : true;
  }
  const cols = new Set();
  for (const k of Object.keys(v)) if (!sameValue(old[k], v[k])) cols.add(k);
  for (const k of Object.keys(old)) if (!(k in v)) cols.add(k);
  return cols.size > 0 ? cols : null;
}

// Equality of plain values and one level of plain objects.
function sameValue(a, b) {
  if (a === b) return true;
  if (a === null || b === null || typeof a !== "object" || typeof b !== "object") return false;
  if (Array.isArray(a) || Array.isArray(b)) return false;
  const ka = Object.keys(a);
  if (ka.length !== Object.keys(b).length) return false;
  for (const k of ka) if (a[k] !== b[k]) return false;
  return true;
}

function addName(names, name, cols) {
  const next = new Map(names);
  next.set(name, cols);
  return next;
}

function updateRange(cx, r, ch, names) {
  updateList(cx, r, r.parts, ch, names);
}

function updateList(cx, r, parts, ch, names) {
  for (const p of parts) names = updatePart(cx, r, p, ch, names);
  return names;
}

function updatePart(cx, r, p, ch, names) {
  const s = r.scope;
  const store = cx.store;
  const nd = p.d;
  switch (p.k) {
    case 1: {
      if (hits(nd.d, ch, names, s)) {
        const v = String(nd.v(s, store));
        if (v !== p.last) {
          p.node.data = v;
          p.last = v;
        }
      }
      return names;
    }
    case 2: {
      const el = p.el;
      if (nd.cv && hits(nd.cv.d, ch, names, s)) {
        const v = String(nd.cv.v(s, store));
        if (v !== p.cls) {
          if (v) el.className = v;
          else el.removeAttribute("class");
          p.cls = v;
        }
      }
      for (let i = 0; i < nd.a.length; i++) {
        const a = nd.a[i];
        if (!a.v || !hits(a.d, ch, names, s)) continue;
        const v = attrValue(a, a.v(s, store));
        if (a.x === 2) {
          p.attrs[i] = v;
          if (el.value !== v) el.value = v;
        } else if (v !== p.attrs[i]) {
          p.attrs[i] = v;
          if (a.x === 1) el.disabled = v;
          else if (a.x === 3 || a.x === 4) applySafeAttr(el, a, v);
          else el.setAttribute(a.n, v);
        }
      }
      if (nd.ta && hits(nd.ta.d, ch, names, s)) {
        const v = nd.ta.v(s, store);
        p.ta = v;
        if (el.value !== v) el.value = v;
      }
      if (nd.sv && hits(nd.sv.d, ch, names, s)) p.sv = String(nd.sv.v(s, store));
      if (p.kids.length > 0) updateList(cx, r, p.kids, ch, names);
      if (nd.sv) syncSelect(el, p.sv);
      return names;
    }
    case 3: {
      let bnames = names;
      if (hits(nd.d, ch, names, s)) {
        const [idx, binds] = regionBranch(nd, s, store);
        if (idx !== p.idx) {
          const old = p.branch ? rangeNodes(p.branch, []) : [];
          const anchor = p.mk ?? old[0];
          const parent = anchor.parentNode;
          const before = p.mk ?? (old.length > 0 ? old[old.length - 1].nextSibling : null);
          if (p.branch) {
            const dh = cx.hooks?.dialog;
            const state = dh ? dh.beginUnmount() : null;
            if (dh) unmountRange(cx, p.branch, dh, state, false);
            for (const n of old) parent.removeChild(n);
            if (dh) dh.endUnmount(cx, state);
          }
          p.branch = idx >= 0 ? createBranch(cx, r, nd, idx, binds, parent, before) : null;
          p.idx = idx;
          return names;
        }
        if (binds && p.branch) {
          for (const key of Object.keys(binds)) {
            const cols = changedCols(p.branch.scope[key], binds[key], ch);
            if (cols !== null) {
              p.branch.scope[key] = binds[key];
              bnames = addName(bnames, key, cols);
            }
          }
        }
      }
      if (p.branch && enters(p.branch.desc, ch, bnames)) updateRange(cx, p.branch, ch, bnames);
      return names;
    }
    case 4: {
      let changed = null;
      if (hits(nd.d, ch, names, s)) changed = reconcile(cx, r, p, nd.it(s, store), ch);
      const rd = nd.r;
      let all = ch.all;
      if (!all && names.size > 0) for (const n of rd.n) if (names.has(n)) all = true;
      let byTag = null;
      if (!all) {
        for (const k of rd.g) {
          if (!ch.keys.has(k)) continue;
          const tag = k.startsWith("G:") ? k.slice(2) : null;
          if (tag !== null && nd.kt.includes(tag)) {
            (byTag ??= new Set());
            for (const id of ch.tags.get(tag) ?? []) byTag.add(id);
          } else {
            all = true;
            break;
          }
        }
      }
      if (all) {
        for (const row of p.rows) {
          const cols = changed?.get(row);
          updateRange(cx, row, ch, cols === undefined ? names : rowNames(nd, names, cols));
        }
        return names;
      }
      if (changed) {
        for (const [row, cols] of changed) updateRange(cx, row, ch, rowNames(nd, names, cols));
      }
      if (byTag) {
        for (const id of byTag) {
          const row = p.byKey.get(id);
          if (row && !changed?.has(row)) updateRange(cx, row, ch, names);
        }
      }
      return names;
    }
    case 5: {
      let cnames = NO_NAMES;
      const w = p.child.desc;
      if (hits(nd.d, ch, names, s)) {
        for (let i = 0; i < w.params.length; i++) {
          const a = nd.a[i];
          if (!a || !w.st[i]) continue;
          const v = a.v(s, store);
          const cols = changedCols(p.args[i], v, ch);
          if (cols !== null) {
            p.args[i] = v;
            p.child.scope[w.params[i]] = v;
            cnames = addName(cnames, w.params[i], cols);
          }
        }
      }
      if (enters(w, ch, cnames)) updateRange(cx, p.child, ch, cnames);
      return names;
    }
    case 6: {
      if (hits(nd.d, ch, names, s)) {
        const v = nd.v(s, store);
        const cols = changedCols(s[nd.n], v, ch);
        if (cols !== null) {
          s[nd.n] = v;
          return addName(names, nd.n, cols);
        }
      }
      return names;
    }
  }
  return names;
}

function rowNames(nd, names, cols) {
  let out = names;
  for (const [name, prop] of nd.vars) out = addName(out, name, prop === null ? cols : true);
  return out;
}

function uniqueKey(raw, seen) {
  const n = seen.get(raw) ?? 0;
  seen.set(raw, n + 1);
  return n === 0 ? raw : `\0dup\0${typeof raw}:${String(raw)}\0${n}`;
}

// Brings a list's rows to `items`: removed keys lose their nodes, new keys
// are created before their successor, and kept rows outside the longest
// increasing run of old positions move with one `insertBefore` per top-level
// node. Returns the kept rows whose item changed, with the changed columns.
function reconcile(cx, r, p, items, ch) {
  const nd = p.d;
  const s = r.scope;
  const store = cx.store;
  const keys = new Array(items.length);
  const next = new Map();
  const seen = new Map();
  for (let i = 0; i < items.length; i++) {
    keys[i] = uniqueKey(listKey(nd, s, store, items[i], i), seen);
    next.set(keys[i], i);
  }
  const kept = [];
  for (const row of p.rows) {
    if (next.has(row.key)) {
      kept.push(row);
    } else {
      removeRange(cx, row);
      p.byKey.delete(row.key);
    }
  }
  const stay = longestRun(kept, (row) => next.get(row.key));
  const changed = new Map();
  const parent = p.mk.parentNode;
  const rows = new Array(items.length);
  let before = p.mk;
  for (let i = items.length - 1; i >= 0; i--) {
    let row = p.byKey.get(keys[i]);
    if (row === undefined) {
      row = newRow(nd, s, items[i], keys[i], r.view);
      createList(cx, row, row.parts, nd.r.nodes, parent, before);
      p.byKey.set(row.key, row);
    } else {
      if (row.item !== items[i]) {
        const cols = changedCols(row.item, items[i], ch);
        row.item = items[i];
        if (cols !== null) {
          bindRow(nd, row.scope, items[i]);
          changed.set(row, cols);
        }
      }
      if (!stay.has(row)) {
        for (const n of rangeNodes(row, [])) parent.insertBefore(n, before);
      }
    }
    rows[i] = row;
    const f = firstNode(row);
    if (f) before = f;
  }
  p.rows = rows;
  return changed;
}

// The rows of `rows` forming a longest run whose positions `pos` increase.
function longestRun(rows, pos) {
  const tails = [];
  const prev = new Array(rows.length);
  for (let i = 0; i < rows.length; i++) {
    const v = pos(rows[i]);
    let lo = 0;
    let hi = tails.length;
    while (lo < hi) {
      const mid = (lo + hi) >> 1;
      if (pos(rows[tails[mid]]) < v) lo = mid + 1;
      else hi = mid;
    }
    prev[i] = lo > 0 ? tails[lo - 1] : -1;
    tails[lo] = i;
  }
  const out = new Set();
  for (let i = tails.length > 0 ? tails[tails.length - 1] : -1; i >= 0; i = prev[i]) out.add(rows[i]);
  return out;
}

// Modal `<dialog>` lifecycle hooks, injected by `mountRoute` only when the
// compiled program contains at least one `Dialog` (tree-shaken otherwise).
export function createDialogHooks() {
  const stack = [];
  const pendingMounts = [];

  function pushToStack(el) {
    const idx = stack.indexOf(el);
    if (idx >= 0) stack.splice(idx, 1);
    stack.push(el);
  }

  function removeFromStack(el) {
    const idx = stack.indexOf(el);
    if (idx >= 0) stack.splice(idx, 1);
  }

  function isFocusableEl(doc, el) {
    if (!el || el.nodeType !== 1 || !el.isConnected || el === doc.body) return false;
    if (typeof el.isFocusable === "function") return el.isFocusable();
    if (el.disabled) return false;
    if (typeof el.closest === "function" && el.closest("[inert]")) return false;
    const tag = asciiLower(el.tagName);
    if (tag === "button" || tag === "input" || tag === "textarea" || tag === "select") return true;
    if (tag === "a") return el.hasAttribute("href");
    return typeof el.tabIndex === "number" && el.tabIndex >= 0;
  }

  function getFocusableActive(doc) {
    const active = doc?.activeElement ?? null;
    return isFocusableEl(doc, active) ? active : null;
  }

  function restoreFocus(doc, candidates) {
    for (const target of candidates) {
      if (isFocusableEl(doc, target)) {
        target.focus();
        return;
      }
    }
    if (doc && "_focusedElement" in doc) {
      doc._focusedElement = null;
    } else if (doc?.body && typeof doc.body.focus === "function") {
      doc.body.focus();
    }
  }

  function attach(cx, p, el, closeHandler, range) {
    const onCancel = (ev) => {
      ev.preventDefault();
      if (!ev.defaultPrevented) return undefined;
      if (stack[stack.length - 1] !== el) return undefined;
      return closeHandler ? closeHandler(cx, ev, range.scope) : undefined;
    };
    const onClose = async (ev) => {
      const wasTop = stack.length > 0 && stack[stack.length - 1] === el;
      removeFromStack(el);
      if (p._dlg) p._dlg.closedAsTop = wasTop;
      try {
        if (closeHandler) await closeHandler(cx, ev, range.scope);
      } finally {
        if (el.isConnected && !el.open && cx.root.__noonView === cx) {
          if (p._dlg) p._dlg.closedAsTop = false;
          el.showModal();
          pushToStack(el);
        }
      }
    };
    el.addEventListener("cancel", onCancel);
    el.addEventListener("close", onClose);
    p._dlg = { el, onCancel, onClose, savedFocus: null, closedAsTop: false };
    pendingMounts.push({ el, p });
  }

  const hooks = {
    getStack() {
      return stack;
    },
    onCreate(cx, p, el, closeHandler, range) {
      attach(cx, p, el, closeHandler, range);
    },
    onAdopt(cx, p, el, closeHandler, range) {
      attach(cx, p, el, closeHandler, range);
      if (el.hasAttribute("open")) el.removeAttribute("open");
    },
    flushMounts(cx) {
      if (pendingMounts.length === 0) return;
      const queued = pendingMounts.splice(0, pendingMounts.length);
      for (const entry of queued) {
        const { el, p } = entry;
        if (!p._dlg || !el.isConnected) continue;
        if (!el.open) {
          p._dlg.savedFocus = getFocusableActive(cx.doc);
          el.showModal();
        }
        pushToStack(el);
      }
    },
    beginUnmount() {
      return { needRestore: false, candidates: [] };
    },
    onUnmount(cx, p, state, closeOpen) {
      const info = p._dlg;
      if (!info) return;
      const { el, onCancel, onClose, savedFocus, closedAsTop } = info;
      el.removeEventListener("cancel", onCancel);
      el.removeEventListener("close", onClose);
      for (let i = pendingMounts.length - 1; i >= 0; i--) {
        if (pendingMounts[i].p === p) pendingMounts.splice(i, 1);
      }
      const idx = stack.indexOf(el);
      const wasTop = (idx >= 0 && idx === stack.length - 1) || Boolean(closedAsTop);
      if (idx >= 0) stack.splice(idx, 1);
      p._dlg = null;
      if (closeOpen) {
        if (el.open && typeof el.close === "function") el.close();
        return;
      }
      if (state) {
        if (wasTop) state.needRestore = true;
        if (savedFocus) state.candidates.push(savedFocus);
      }
    },
    endUnmount(cx, state) {
      if (!state || !state.needRestore) return;
      restoreFocus(cx.doc, state.candidates);
    },
    unmountAll(cx, top) {
      pendingMounts.length = 0;
      unmountRange(cx, top, hooks, null, true);
      stack.length = 0;
    },
  };
  return hooks;
}

// Pure keyboard shortcut dispatch decision, matching `Noon.KeyBind.dispatchKey`.
export function matchKeyBind(openDialogs, active, ev, bindings) {
  if (ev.defaultPrevented || ev.isComposing || ev.keyCode === 229) return null;
  if (openDialogs.length > 0 && ev.key === "Escape") return null;
  const targetScope = openDialogs.length > 0 ? openDialogs[openDialogs.length - 1] : null;
  for (const b of bindings) {
    if (b.scope !== targetScope) continue;
    if (active === "text" && !(b.ctrl || b.alt || b.meta)) continue;
    if (
      active === "interactive" &&
      !b.isChar &&
      (b.key === "Enter" || b.key === " ") &&
      !(b.ctrl || b.alt || b.meta || b.shift)
    ) {
      continue;
    }
    if (b.key !== ev.key) continue;
    if (
      b.ctrl !== Boolean(ev.ctrlKey) ||
      b.alt !== Boolean(ev.altKey) ||
      b.meta !== Boolean(ev.metaKey)
    ) {
      continue;
    }
    if (!b.isChar && b.shift !== Boolean(ev.shiftKey)) continue;
    return b;
  }
  return null;
}

// Document-level keyboard shortcut hooks, injected by `mountRoute` only when
// the compiled program contains at least one `on_key` (tree-shaken otherwise).
export function createKeyHooks() {
  let doc = null;
  let listener = null;

  function classifyActive(el) {
    if (!el || el.nodeType !== 1) return "other";
    const tag = asciiLower(el.tagName);
    if (tag === "input" || tag === "textarea" || tag === "select") return "text";
    if (el.isContentEditable) return "text";
    const ce = el.getAttribute?.("contenteditable");
    if (ce !== null && ce !== undefined) {
      const low = asciiLower(ce);
      if (low === "" || low === "true" || low === "plaintext-only") return "text";
    }
    if (tag === "button" || (tag === "a" && el.hasAttribute?.("href"))) return "interactive";
    return "other";
  }

  function collectRange(r, scope, out) {
    if (!r) return;
    for (const p of r.parts) collectPart(p, scope, out);
  }

  function collectPart(p, scope, out) {
    switch (p.k) {
      case 2: {
        const nextScope = p.d.t === "dialog" ? p.el : scope;
        for (const k of p.kids) collectPart(k, nextScope, out);
        break;
      }
      case 3:
        if (p.branch) collectRange(p.branch, scope, out);
        break;
      case 4:
        for (const row of p.rows) collectRange(row, scope, out);
        break;
      case 5:
        if (p.child) collectRange(p.child, scope, out);
        break;
      case 7: {
        const nd = p.d;
        out.push({
          scope,
          key: nd.key,
          isChar: nd.ch,
          ctrl: nd.ctrl,
          alt: nd.alt,
          shift: nd.shift,
          meta: nd.meta,
          run: p.run,
        });
        break;
      }
    }
  }

  return {
    onMount(cx) {
      doc = cx.doc ?? globalThis.document ?? null;
      if (!doc || typeof doc.addEventListener !== "function") return;
      listener = (ev) => {
        if (!cx.top || cx.root.__noonView !== cx) return undefined;
        const bindings = [];
        collectRange(cx.top, null, bindings);
        const openDialogs = cx.hooks?.dialog?.getStack?.() ?? doc._modalDialogs ?? [];
        const active = classifyActive(doc.activeElement);
        const matched = matchKeyBind(openDialogs, active, ev, bindings);
        if (!matched) return undefined;
        ev.preventDefault();
        return matched.run(ev);
      };
      doc.addEventListener("keydown", listener);
    },
    onUnmount() {
      if (doc && listener && typeof doc.removeEventListener === "function") {
        doc.removeEventListener("keydown", listener);
      }
      listener = null;
      doc = null;
    },
  };
}
