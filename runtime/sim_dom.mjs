// Deterministic SimDOM implementation for headless simulation and SSR parity verification.

import { asciiLower, strTrim } from "./core.mjs";

// Counts one mutation against the node's owning document (nodes parsed for SSR parity have none).
function countOp(node) {
  const doc = node.ownerDocument;
  if (doc) doc.domOps += 1;
}

// Assigns the owning document to a newly created node and counts its creation.
function adopt(node, doc) {
  if (doc) {
    node.ownerDocument = doc;
    doc.domOps += 1;
  }
  return node;
}

// Event types that bubble from the target through its ancestors.
const BUBBLING_TYPES = new Set(["click", "input", "submit", "focusin"]);

// Event phases, numbered as in the DOM `Event` interface.
export const NONE = 0;
export const AT_TARGET = 2;
export const BUBBLING_PHASE = 3;

// An event in dispatch: `target` is the node it was dispatched at and
// `currentTarget` the node whose listeners are running (null outside
// dispatch). Fields of `init` other than `type`, `target`, and
// `currentTarget` are copied onto the event.
export class SimEvent {
  constructor(type, target, init = {}) {
    for (const [k, v] of Object.entries(init)) {
      if (k !== "type" && k !== "target" && k !== "currentTarget") this[k] = v;
    }
    this.type = type;
    this.bubbles = BUBBLING_TYPES.has(type);
    this.target = target;
    this.currentTarget = null;
    this.eventPhase = NONE;
    this.defaultPrevented = false;
  }

  preventDefault() {
    this.defaultPrevented = true;
  }
}

// The nodes an event dispatched at `target` visits, innermost first: the
// target alone, or, when `bubbles`, the target and its ancestors up to and
// including `body` (or the root of a detached tree).
export function eventPath(target, bubbles) {
  const path = [target];
  if (!bubbles) return path;
  let cur = target;
  while (cur.parentNode && !(cur.nodeType === 1 && cur.tagName === "body")) {
    cur = cur.parentNode;
    path.push(cur);
  }
  return path;
}

// Starts `node`'s listeners for `ev.type` in registration order, collecting
// their promises in `running`; a listener added during dispatch does not run,
// and one that throws does not stop the others.
function invokeListeners(node, ev, running) {
  const list = node.listeners?.get(ev.type);
  if (!list) return;
  for (const fn of [...list]) {
    try {
      running.push(fn.call(node, ev));
    } catch (err) {
      running.push(Promise.reject(err));
    }
  }
}

export class SimNode {
  constructor(nodeType) {
    this.nodeType = nodeType;
    this.parentNode = null;
    this.childNodes = [];
    this.ownerDocument = null;
  }

  get firstChild() {
    return this.childNodes[0] ?? null;
  }

  get nextSibling() {
    if (!this.parentNode) return null;
    const idx = this.parentNode.childNodes.indexOf(this);
    return idx >= 0 && idx + 1 < this.parentNode.childNodes.length
      ? this.parentNode.childNodes[idx + 1]
      : null;
  }

  appendChild(child) {
    return this.insertBefore(child, null);
  }

  insertBefore(child, ref) {
    if (child.nodeType === 11) {
      const items = [...child.childNodes];
      for (const item of items) {
        this.insertBefore(item, ref);
      }
      return child;
    }
    if (ref === undefined) ref = null;
    if (ref !== null && ref.parentNode !== this) {
      throw new Error("insertBefore: the reference node is not a child of this node");
    }
    // Inserting a node before itself places it before its next sibling.
    if (ref === child) ref = child.nextSibling;
    // A connected node moves: it leaves its old parent without a counted
    // removal, so a move counts as one operation.
    if (child.parentNode) {
      child.parentNode.detachChild(child);
    }
    countOp(this);
    child.parentNode = this;
    if (ref === null) {
      this.childNodes.push(child);
    } else {
      this.childNodes.splice(this.childNodes.indexOf(ref), 0, child);
    }
    return child;
  }

  removeChild(child) {
    countOp(this);
    return this.detachChild(child);
  }

  detachChild(child) {
    const idx = this.childNodes.indexOf(child);
    if (idx >= 0) {
      this.childNodes.splice(idx, 1);
      child.parentNode = null;
    }
    return child;
  }

  replaceChild(newChild, oldChild) {
    this.insertBefore(newChild, oldChild);
    this.removeChild(oldChild);
    return oldChild;
  }

  remove() {
    if (this.parentNode) {
      this.parentNode.removeChild(this);
    }
  }
}

export class SimElement extends SimNode {
  constructor(tagName) {
    super(1);
    this.tagName = asciiLower(tagName);
    this.attributes = new Map();
    this.listeners = new Map();
    this._value = "";
    this._disabled = false;
  }

  setAttribute(name, value) {
    countOp(this);
    const val = String(value);
    if (name === "value") {
      this._value = val;
      this.attributes.set("value", val);
    } else if (name === "disabled") {
      this._disabled = true;
      this.attributes.set("disabled", "");
    } else {
      this.attributes.set(name, val);
    }
  }

  removeAttribute(name) {
    countOp(this);
    if (name === "disabled") this._disabled = false;
    this.attributes.delete(name);
  }

  getAttribute(name) {
    return this.attributes.has(name) ? this.attributes.get(name) : null;
  }

  hasAttribute(name) {
    return this.attributes.has(name);
  }

  get value() {
    return this._value;
  }

  set value(v) {
    countOp(this);
    this.setValueAsUser(v);
  }

  // Sets `.value` the way typing does, without counting a mutation or mutating the HTML attribute.
  setValueAsUser(v) {
    this._value = String(v);
  }

  get disabled() {
    return this._disabled;
  }

  set disabled(v) {
    countOp(this);
    this._disabled = Boolean(v);
    if (this._disabled) this.attributes.set("disabled", "");
    else this.attributes.delete("disabled");
  }

  get className() {
    return this.attributes.get("class") ?? "";
  }

  set className(v) {
    countOp(this);
    if (v) this.attributes.set("class", String(v));
    else this.attributes.delete("class");
  }

  get textContent() {
    let out = "";
    for (const c of this.childNodes) {
      if (c.nodeType === 3) out += c.data;
      else if (c.nodeType === 1) out += c.textContent;
    }
    return out;
  }

  set textContent(v) {
    countOp(this);
    const s = String(v);
    for (const c of this.childNodes) c.parentNode = null;
    this.childNodes = [];
    if (this.tagName === "textarea") {
      this._value = s;
      this.attributes.set("value", s);
      return;
    }
    if (s.length > 0) {
      const t = new SimText(s);
      t.ownerDocument = this.ownerDocument;
      t.parentNode = this;
      this.childNodes.push(t);
    }
  }

  addEventListener(type, fn) {
    if (!this.listeners.has(type)) this.listeners.set(type, []);
    this.listeners.get(type).push(fn);
  }

  // Dispatches a `type` event at this element: its listeners run with
  // `eventPhase` AT_TARGET, then, for a bubbling type, each ancestor's up to
  // `body` with BUBBLING_PHASE, innermost first, with `currentTarget` set to
  // the node whose listeners are running. Listeners start in order without
  // waiting for each other, as in a browser. A `click` on a `submit` button
  // whose default was not prevented then dispatches `submit` at its form.
  // The returned promise settles when every handler has finished, with
  // `false` when a listener called `preventDefault()`.
  async dispatchEvent(type, payload = {}) {
    if (
      this._disabled &&
      ((type === "click" && (this.tagName === "button" || this.tagName === "input" || this.tagName === "textarea")) ||
        (type === "input" && (this.tagName === "input" || this.tagName === "textarea")))
    ) {
      return true;
    }
    const ev = new SimEvent(type, this, payload);
    const running = [];
    for (const node of eventPath(this, ev.bubbles)) {
      ev.currentTarget = node;
      ev.eventPhase = node === this ? AT_TARGET : BUBBLING_PHASE;
      invokeListeners(node, ev, running);
    }
    ev.currentTarget = null;
    ev.eventPhase = NONE;
    if (
      type === "click" &&
      !ev.defaultPrevented &&
      this.tagName === "button" &&
      this.attributes.get("type") === "submit"
    ) {
      let cur = this.parentNode;
      while (cur) {
        if (cur.tagName === "form") {
          running.push(cur.dispatchEvent("submit"));
          break;
        }
        cur = cur.parentNode;
      }
    }
    await Promise.all(running);
    return !ev.defaultPrevented;
  }

  // Simulates the user focusing this element: dispatches `focus` at the
  // element, then `focusin`, which bubbles. The returned promise settles when
  // the handlers of both have finished.
  focusAsUser() {
    return Promise.all([this.dispatchEvent("focus"), this.dispatchEvent("focusin")]);
  }

  cloneNode(deep = false) {
    const copy = adopt(new SimElement(this.tagName), this.ownerDocument);
    for (const [k, v] of this.attributes) copy.attributes.set(k, v);
    copy._value = this._value;
    copy._disabled = this._disabled;
    if (deep) {
      for (const c of this.childNodes) {
        const cc = c.cloneNode(true);
        cc.parentNode = copy;
        copy.childNodes.push(cc);
      }
    }
    return copy;
  }
}

export class SimText extends SimNode {
  constructor(data = "") {
    super(3);
    this._data = String(data);
  }

  get data() {
    return this._data;
  }

  set data(v) {
    countOp(this);
    this._data = String(v);
  }

  get textContent() {
    return this._data;
  }

  set textContent(v) {
    this.data = v;
  }

  cloneNode() {
    return adopt(new SimText(this._data), this.ownerDocument);
  }
}

export class SimComment extends SimNode {
  constructor(data = "") {
    super(8);
    this._data = String(data);
  }

  get data() {
    return this._data;
  }

  set data(v) {
    countOp(this);
    this._data = String(v);
  }

  cloneNode() {
    return adopt(new SimComment(this._data), this.ownerDocument);
  }
}

export class SimFragment extends SimNode {
  constructor() {
    super(11);
  }

  cloneNode(deep = false) {
    const f = new SimFragment();
    f.ownerDocument = this.ownerDocument;
    if (deep) {
      for (const c of this.childNodes) {
        const cc = c.cloneNode(true);
        cc.parentNode = f;
        f.childNodes.push(cc);
      }
    }
    return f;
  }
}

// Creates a client document; `domOps` counts every mutation made to the nodes it owns.
export function createSimDocument() {
  const body = new SimElement("body");
  const doc = {
    body,
    domOps: 0,
    createElement(tag) {
      return adopt(new SimElement(tag), doc);
    },
    createTextNode(text) {
      return adopt(new SimText(text), doc);
    },
    createComment(text) {
      return adopt(new SimComment(text), doc);
    },
    createDocumentFragment() {
      const f = new SimFragment();
      f.ownerDocument = doc;
      return f;
    },
    // New nodes parsed from markup, as cloning a `<template>` makes them:
    // one creation counted per node.
    createTemplate(html) {
      const frag = parseHtmlFragment(html);
      own(frag, doc, true);
      return frag;
    },
  };
  body.ownerDocument = doc;
  return doc;
}

// Gives every node under `node` the owning document, counting one creation
// per node when `count`.
function own(node, doc, count) {
  for (const c of node.childNodes) {
    c.ownerDocument = doc;
    if (count) doc.domOps += 1;
    own(c, doc, count);
  }
}

// Replaces the body's children with the body of a server-rendered page, as
// the browser's parser builds it before any script runs (no counted mutation).
export function loadSsrBody(doc, html) {
  const frag = parseFullSsrBody(html);
  own(frag, doc, false);
  for (const c of doc.body.childNodes) c.parentNode = null;
  doc.body.childNodes = frag.childNodes;
  for (const c of doc.body.childNodes) c.parentNode = doc.body;
  frag.childNodes = [];
}

const NAMED_ENTITIES = { quot: '"', apos: "'", lt: "<", gt: ">", amp: "&" };
const ENTITY_RE = /&(?:#(\d+)|#[xX]([0-9a-fA-F]+)|(quot|apos|lt|gt|amp));/g;

// Decodes the named references `escapeHtml` writes and numeric character
// references, in one pass.
function decodeHtmlEntities(s) {
  if (!s.includes("&")) return s;
  return s.replace(ENTITY_RE, (_, dec, hex, name) => {
    if (name) return NAMED_ENTITIES[name];
    const cp = dec !== undefined ? Number(dec) : parseInt(hex, 16);
    const valid = cp > 0 && cp <= 0x10ffff && !(cp >= 0xd800 && cp <= 0xdfff);
    return valid ? String.fromCodePoint(cp) : "�";
  });
}

const VOID_TAGS = new Set(["input", "br", "hr", "img", "meta", "link"]);

// Parses markup the way the HTML parser does where it changes text: CR and
// CRLF become LF, and one line feed right after `<textarea>` or `<pre>` is
// dropped.
export function parseHtmlFragment(html, doc = null) {
  html = html.replace(/\r\n?/g, "\n");
  const root = new SimFragment();
  root.ownerDocument = doc;
  const stack = [root];
  let i = 0;
  const n = html.length;

  while (i < n) {
    const lt = html.indexOf("<", i);
    if (lt < 0) {
      const txt = decodeHtmlEntities(html.slice(i));
      if (txt.length > 0) stack[stack.length - 1].appendChild(adopt(new SimText(txt), doc));
      break;
    }
    if (lt > i) {
      const txt = decodeHtmlEntities(html.slice(i, lt));
      if (txt.length > 0) stack[stack.length - 1].appendChild(adopt(new SimText(txt), doc));
    }
    if (html.startsWith("<!--", lt)) {
      const end = html.indexOf("-->", lt + 4);
      const commentEnd = end < 0 ? n : end;
      stack[stack.length - 1].appendChild(
        adopt(new SimComment(html.slice(lt + 4, commentEnd)), doc)
      );
      i = end < 0 ? n : end + 3;
      continue;
    }
    if (html.startsWith("</", lt)) {
      const gt = html.indexOf(">", lt + 2);
      const closeTag = asciiLower(strTrim(html.slice(lt + 2, gt < 0 ? n : gt)));
      while (stack.length > 1) {
        const top = stack.pop();
        if (top.tagName === closeTag) break;
      }
      i = gt < 0 ? n : gt + 1;
      continue;
    }
    // Opening tag
    let j = lt + 1;
    let inQuote = null;
    while (j < n) {
      const ch = html[j];
      if (inQuote) {
        if (ch === inQuote) inQuote = null;
      } else if (ch === '"' || ch === "'") {
        inQuote = ch;
      } else if (ch === ">") {
        break;
      }
      j++;
    }
    const rawTag = strTrim(html.slice(lt + 1, j));
    const selfClosing = rawTag.endsWith("/");
    const cleanTag = selfClosing ? strTrim(rawTag.slice(0, -1)) : rawTag;
    const spaceIdx = cleanTag.search(/\s/);
    const tagName = asciiLower(spaceIdx < 0 ? cleanTag : cleanTag.slice(0, spaceIdx));
    const attrStr = spaceIdx < 0 ? "" : cleanTag.slice(spaceIdx + 1);

    const el = adopt(new SimElement(tagName), doc);
    const attrRe = /([a-zA-Z0-9_-]+)(?:="([^"]*)")?/g;
    let m;
    while ((m = attrRe.exec(attrStr)) !== null) {
      const k = m[1];
      const v = m[2] !== undefined ? decodeHtmlEntities(m[2]) : "";
      el.setAttribute(k, v);
    }

    if (tagName === "textarea") {
      // Read raw text content until </textarea> and normalize into value attribute.
      const closeIdx = html.indexOf("</textarea>", j + 1);
      let raw = closeIdx < 0 ? "" : html.slice(j + 1, closeIdx);
      if (raw.startsWith("\n")) raw = raw.slice(1);
      const inner = decodeHtmlEntities(raw);
      el.value = inner;
      stack[stack.length - 1].appendChild(el);
      i = closeIdx < 0 ? n : closeIdx + "</textarea>".length;
      continue;
    }

    if (tagName === "script") {
      const closeIdx = html.indexOf("</script>", j + 1);
      i = closeIdx < 0 ? n : closeIdx + "</script>".length;
      continue;
    }

    stack[stack.length - 1].appendChild(el);
    if (!selfClosing && !VOID_TAGS.has(tagName)) {
      stack.push(el);
    }
    i = j + 1;
    if (tagName === "pre" && html[i] === "\n") i += 1;
  }

  return root;
}

export function parseFullSsrBody(html) {
  const startMatch = /<body[^>]*>/i.exec(html);
  const endIdx = html.lastIndexOf("</body>");
  if (!startMatch || endIdx < 0) {
    return parseHtmlFragment(html);
  }
  const inner = html.slice(startMatch.index + startMatch[0].length, endIdx);
  return parseHtmlFragment(inner);
}

export function serializeSimDOM(root, indent = 0) {
  const lines = [];
  const walk = (node, depth) => {
    const pad = "  ".repeat(depth);
    if (node.nodeType === 11) {
      for (const c of node.childNodes) walk(c, depth);
      return;
    }
    if (node.nodeType === 8) {
      return; // Skip comment anchors in canonical DOM snapshot.
    }
    if (node.nodeType === 3) {
      const t = node.data;
      if (t.length > 0) lines.push(`${pad}${JSON.stringify(t)}`);
      return;
    }
    if (node.nodeType === 1) {
      const attrMap = new Map(node.attributes);
      if (
        node.tagName === "textarea" ||
        (node.tagName === "input" &&
          node.attributes.get("type") !== "password" &&
          (node.attributes.has("value") || node._value !== ""))
      ) {
        attrMap.set("value", node._value);
      }
      const attrs = Array.from(attrMap.entries())
        .sort(([a], [b]) => (a < b ? -1 : a > b ? 1 : 0))
        .map(([k, v]) => (k === "disabled" ? "disabled" : `${k}=${JSON.stringify(v)}`));
      const attrPart = attrs.length > 0 ? " " + attrs.join(" ") : "";
      if (node.tagName === "textarea" || node.tagName === "input") {
        lines.push(`${pad}<${node.tagName}${attrPart} />`);
        return;
      }
      const meaningfulChildren = node.childNodes.filter((c) => c.nodeType !== 8);
      if (meaningfulChildren.length === 0) {
        lines.push(`${pad}<${node.tagName}${attrPart} />`);
      } else if (meaningfulChildren.length === 1 && meaningfulChildren[0].nodeType === 3) {
        lines.push(
          `${pad}<${node.tagName}${attrPart}>${meaningfulChildren[0].data}</${node.tagName}>`
        );
      } else {
        lines.push(`${pad}<${node.tagName}${attrPart}>`);
        for (const c of meaningfulChildren) walk(c, depth + 1);
        lines.push(`${pad}</${node.tagName}>`);
      }
    }
  };
  if (root.nodeType === 1 && root.tagName === "body") {
    for (const c of root.childNodes) walk(c, indent);
  } else {
    walk(root, indent);
  }
  return lines.join("\n");
}

// Selector subset: tag, [attr], [attr="val"], descendant (`a b`), direct child (`a > b`), :nth-of-type(N).
function parseSimpleSelector(part) {
  let rest = strTrim(part);
  let tag = null;
  let nth = null;
  const attrs = [];

  const nthMatch = /:nth-of-type\((\d+)\)$/.exec(rest);
  if (nthMatch) {
    nth = Number(nthMatch[1]);
    rest = rest.slice(0, nthMatch.index);
  }
  const attrRe = /\[([a-zA-Z0-9_-]+)(?:="([^"]*)")?\]/g;
  let firstBracket = rest.indexOf("[");
  if (firstBracket >= 0) {
    tag = asciiLower(strTrim(rest.slice(0, firstBracket))) || null;
    const bracketPart = rest.slice(firstBracket);
    let m;
    while ((m = attrRe.exec(bracketPart)) !== null) {
      attrs.push({ name: m[1], value: m[2] ?? null });
    }
  } else {
    tag = asciiLower(rest) || null;
  }
  return { tag, attrs, nth };
}

function matchesSimple(el, sel) {
  if (!el || el.nodeType !== 1) return false;
  if (sel.tag && el.tagName !== sel.tag) return false;
  for (const a of sel.attrs) {
    if (!el.hasAttribute(a.name)) return false;
    if (a.value !== null && el.getAttribute(a.name) !== a.value) return false;
  }
  if (sel.nth !== null) {
    if (!el.parentNode) return false;
    let count = 0;
    for (const sib of el.parentNode.childNodes) {
      if (sib.nodeType === 1 && sib.tagName === el.tagName) {
        count += 1;
        if (sib === el) break;
      }
    }
    if (count !== sel.nth) return false;
  }
  return true;
}

function parseSelectorChain(selector) {
  const tokens = [];
  let cur = "";
  let inQuotes = false;
  for (let i = 0; i < selector.length; i++) {
    const ch = selector[i];
    if (ch === '"') inQuotes = !inQuotes;
    if (!inQuotes && ch === ">") {
      if (strTrim(cur)) tokens.push({ type: "sel", value: parseSimpleSelector(cur) });
      tokens.push({ type: "comb", value: ">" });
      cur = "";
    } else if (!inQuotes && /\s/.test(ch)) {
      if (strTrim(cur)) {
        tokens.push({ type: "sel", value: parseSimpleSelector(cur) });
        cur = "";
      }
    } else {
      cur += ch;
    }
  }
  if (strTrim(cur)) tokens.push({ type: "sel", value: parseSimpleSelector(cur) });

  const steps = [];
  let pendingComb = null;
  for (const tok of tokens) {
    if (tok.type === "comb") {
      pendingComb = tok.value;
    } else {
      steps.push({ comb: steps.length === 0 ? null : pendingComb ?? " ", sel: tok.value });
      pendingComb = null;
    }
  }
  return steps;
}

function matchesChain(el, steps, idx) {
  if (!matchesSimple(el, steps[idx].sel)) return false;
  if (idx === 0) return true;
  const comb = steps[idx].comb;
  if (comb === ">") {
    return el.parentNode && el.parentNode.nodeType === 1
      ? matchesChain(el.parentNode, steps, idx - 1)
      : false;
  }
  let p = el.parentNode;
  while (p && p.nodeType === 1) {
    if (matchesChain(p, steps, idx - 1)) return true;
    p = p.parentNode;
  }
  return false;
}

export function querySelector(root, selector) {
  const steps = parseSelectorChain(selector);
  if (steps.length === 0) return null;
  let found = null;
  const walk = (node) => {
    if (found) return;
    if (node.nodeType === 1 && node !== root && matchesChain(node, steps, steps.length - 1)) {
      found = node;
      return;
    }
    for (const c of node.childNodes) {
      walk(c);
      if (found) return;
    }
  };
  walk(root);
  return found;
}
