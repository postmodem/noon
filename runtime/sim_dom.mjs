// Deterministic SimDOM implementation for headless simulation and SSR parity verification.

import { asciiLower, asciiUpper, strTrim } from "./core.mjs";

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

// Default bubbling and cancelable flags for standard event types.
const EVENT_DEFAULTS = {
  click: { bubbles: true, cancelable: true },
  keydown: { bubbles: true, cancelable: true },
  submit: { bubbles: true, cancelable: true },
  input: { bubbles: true, cancelable: false },
  change: { bubbles: true, cancelable: false },
  focusin: { bubbles: true, cancelable: false },
  focus: { bubbles: false, cancelable: false },
  close: { bubbles: false, cancelable: false },
};

const FORM_CONTROL_TAGS = new Set(["button", "input", "textarea", "select"]);

const BOOL_ATTRS = new Set(["disabled", "selected", "open"]);

// Collects all descendant `<option>` elements under `root` in document order.
function collectOptions(root, out = []) {
  for (const c of root.childNodes) {
    if (c.nodeType === 1) {
      if (c._tag === "option") out.push(c);
      else collectOptions(c, out);
    }
  }
  return out;
}

// Returns the nearest ancestor `<select>` of `node`, or null.
function findEnclosingSelect(node) {
  let cur = node.parentNode;
  while (cur) {
    if (cur.nodeType === 1 && cur._tag === "select") return cur;
    cur = cur.parentNode;
  }
  return null;
}

// Initializes `<select>`'s selected option from the first descendant `<option selected>`
// while no selection has been established yet.
function _syncInitialSelect(selectEl) {
  if (!selectEl || selectEl.nodeType !== 1 || selectEl._tag !== "select") return;
  if (selectEl._selectedOption && selectEl.contains(selectEl._selectedOption)) return;
  selectEl._selectedOption = null;
  for (const opt of collectOptions(selectEl)) {
    if (opt.hasAttribute("selected")) {
      selectEl._selectedOption = opt;
      return;
    }
  }
}

// Returns the first focusable descendant of `root` in document order, or null.
function findFirstFocusableDescendant(root, doc) {
  for (const c of root.childNodes) {
    if (c.nodeType !== 1) continue;
    if (doc._isFocusable(c)) return c;
    const nested = findFirstFocusableDescendant(c, doc);
    if (nested) return nested;
  }
  return null;
}

// Removes any modal `<dialog>` elements contained in `subtree` from `doc._modalDialogs`
// without dispatching `close`.
function removeModalDialogsUnder(doc, subtree) {
  if (!doc || doc._modalDialogs.length === 0) return;
  for (let i = doc._modalDialogs.length - 1; i >= 0; i--) {
    const dlg = doc._modalDialogs[i];
    if (subtree.contains(dlg)) {
      dlg._isModal = false;
      doc._modalDialogs.splice(i, 1);
    }
  }
}

const RESERVED_EVENT_KEYS = new Set([
  "type",
  "target",
  "currentTarget",
  "eventPhase",
  "bubbles",
  "cancelable",
  "defaultPrevented",
  "_stopped",
]);

// Event phases, numbered as in the DOM `Event` interface.
export const NONE = 0;
export const AT_TARGET = 2;
export const BUBBLING_PHASE = 3;

// An event in dispatch: `target` is the node it was dispatched at and
// `currentTarget` the node whose listeners are running (null outside
// dispatch).
export class SimEvent {
  constructor(type, target, init = {}) {
    for (const [k, v] of Object.entries(init)) {
      if (!RESERVED_EVENT_KEYS.has(k)) this[k] = v;
    }
    this.type = type;
    this.target = target;
    this.currentTarget = null;
    this.eventPhase = NONE;
    if (type === "cancel") {
      this.bubbles = false;
      this.cancelable = Boolean(init.cancelable ?? false);
    } else if (Object.prototype.hasOwnProperty.call(EVENT_DEFAULTS, type)) {
      this.bubbles = EVENT_DEFAULTS[type].bubbles;
      this.cancelable = EVENT_DEFAULTS[type].cancelable;
    } else {
      this.bubbles = Boolean(init.bubbles ?? false);
      this.cancelable = Boolean(init.cancelable ?? false);
    }
    this.defaultPrevented = false;
    this._stopped = false;
    if (type === "keydown" || type === "keyup") {
      this.key = init.key ?? "";
      this.ctrlKey = Boolean(init.ctrlKey ?? false);
      this.altKey = Boolean(init.altKey ?? false);
      this.shiftKey = Boolean(init.shiftKey ?? false);
      this.metaKey = Boolean(init.metaKey ?? false);
      this.isComposing = Boolean(init.isComposing ?? false);
      this.keyCode = init.keyCode ?? 0;
      this.repeat = Boolean(init.repeat ?? false);
    } else if (type === "click") {
      this.button = init.button ?? 0;
      this.ctrlKey = Boolean(init.ctrlKey ?? false);
      this.altKey = Boolean(init.altKey ?? false);
      this.shiftKey = Boolean(init.shiftKey ?? false);
      this.metaKey = Boolean(init.metaKey ?? false);
    }
  }

  preventDefault() {
    if (this.cancelable) this.defaultPrevented = true;
  }

  stopPropagation() {
    this._stopped = true;
  }
}

// The nodes an event dispatched at `target` visits, innermost first: the
// target alone, or, when `bubbles`, the target, its ancestors up to `body`,
// and its owning document (or the root of a detached tree).
export function eventPath(target, bubbles) {
  const path = [target];
  if (!bubbles || target.nodeType === 9) return path;
  let cur = target;
  while (cur.parentNode && !(cur.nodeType === 1 && cur._tag === "body")) {
    cur = cur.parentNode;
    path.push(cur);
  }
  if (cur.nodeType === 1 && cur._tag === "body" && cur.ownerDocument) {
    path.push(cur.ownerDocument);
  }
  return path;
}

// Dispatches `type` on `target` following WHATWG propagation with snapshotted
// path, inter-listener microtask checkpoints, and default actions. Resolves to
// `{ event, defaultPrevented, handlersSettled }` once propagation and default
// actions complete without waiting for suspended async handlers.
async function dispatchOnTarget(target, type, init = {}) {
  const ev = new SimEvent(type, target, init);
  if (
    target.nodeType === 1 &&
    target._disabled &&
    FORM_CONTROL_TAGS.has(target._tag) &&
    (type === "click" || type === "input" || type === "change")
  ) {
    return { event: ev, defaultPrevented: false, handlersSettled: Promise.resolve() };
  }
  const path = eventPath(target, ev.bubbles);
  const running = [];
  for (let i = 0; i < path.length; i++) {
    const node = path[i];
    ev.currentTarget = node;
    ev.eventPhase = i === 0 ? AT_TARGET : BUBBLING_PHASE;
    const list = node.listeners?.get(ev.type);
    if (list && list.length > 0) {
      for (const fn of [...list]) {
        if (!list.includes(fn)) continue;
        let p = null;
        try {
          const ret = fn.call(node, ev);
          if (ret && typeof ret.then === "function") {
            p = Promise.resolve(ret);
          }
        } catch (err) {
          p = Promise.reject(err);
        }
        if (p) {
          // Suppress unhandled-rejection warnings during inter-listener checkpoints;
          // `handlersSettled` (`Promise.all(running)`) still surfaces the rejection.
          p.catch(() => {});
          running.push(p);
        }
        await Promise.resolve();
      }
    }
    if (ev._stopped) break;
  }
  ev.currentTarget = null;
  ev.eventPhase = NONE;
  if (
    target.nodeType === 1 &&
    type === "click" &&
    !ev.defaultPrevented &&
    target._tag === "button" &&
    target.attributes.get("type") === "submit"
  ) {
    let cur = target.parentNode;
    while (cur) {
      if (cur.nodeType === 1 && cur._tag === "form") {
        const sub = await cur.dispatchEvent("submit");
        sub.handlersSettled.catch(() => {});
        running.push(sub.handlersSettled);
        break;
      }
      cur = cur.parentNode;
    }
  }
  const handlersSettled = running.length > 0 ? Promise.all(running) : Promise.resolve();
  return { event: ev, defaultPrevented: ev.defaultPrevented, handlersSettled };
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
    const sel = this.nodeType === 1 && this._tag === "select" ? this : findEnclosingSelect(this);
    if (sel && !sel._selectionSet) {
      _syncInitialSelect(sel);
    }
    return child;
  }

  get isConnected() {
    const doc = this.ownerDocument;
    if (!doc || !doc.body) return false;
    let cur = this;
    while (cur) {
      if (cur === doc.body) return true;
      cur = cur.parentNode;
    }
    return false;
  }

  contains(node) {
    let cur = node;
    while (cur) {
      if (cur === this) return true;
      cur = cur.parentNode;
    }
    return false;
  }

  removeChild(child) {
    countOp(this);
    const doc = this.ownerDocument;
    if (doc) {
      if (doc._focusedElement && child.contains(doc._focusedElement)) {
        doc._focusedElement = null;
      }
      removeModalDialogsUnder(doc, child);
    }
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
    this._tag = asciiLower(tagName);
    this.tagName = asciiUpper(this._tag);
    this.attributes = new Map();
    this.listeners = new Map();
    this._value = "";
    this._disabled = false;
    this._selectedOption = null;
    this._selectionSet = false;
    this._isModal = false;
    if (this._tag === "input" || this._tag === "textarea") {
      this._selectionStart = 0;
      this._selectionEnd = 0;
      this._selectionDirection = "none";
    }
  }

  setAttribute(name, value) {
    countOp(this);
    const val = String(value);
    if (name === "value") {
      this._value = val;
      this.attributes.set("value", val);
      if (this._tag === "input" || this._tag === "textarea") {
        const len = val.length;
        this._selectionStart = len;
        this._selectionEnd = len;
        this._selectionDirection = "none";
      }
    } else if (name === "disabled") {
      this._disabled = true;
      this.attributes.set("disabled", "");
      if (this.ownerDocument?._focusedElement === this) {
        this.ownerDocument._focusedElement = null;
      }
    } else if (name === "selected") {
      this.attributes.set("selected", "");
      if (this._tag === "option") {
        const sel = findEnclosingSelect(this);
        if (sel && !sel._selectionSet) _syncInitialSelect(sel);
      }
    } else if (name === "open") {
      this.attributes.set("open", "");
    } else {
      this.attributes.set(name, val);
    }
  }

  removeAttribute(name) {
    countOp(this);
    if (name === "disabled") this._disabled = false;
    this.attributes.delete(name);
    if (name === "href" && this._tag === "a" && this.ownerDocument?._focusedElement === this) {
      this.ownerDocument._focusedElement = null;
    }
    if (name === "open" && this._tag === "dialog") {
      this._isModal = false;
      const doc = this.ownerDocument;
      if (doc) {
        const idx = doc._modalDialogs.indexOf(this);
        if (idx >= 0) doc._modalDialogs.splice(idx, 1);
        if (doc._focusedElement && this.contains(doc._focusedElement)) {
          doc._focusedElement = null;
        }
      }
    }
  }

  getAttribute(name) {
    return this.attributes.has(name) ? this.attributes.get(name) : null;
  }

  hasAttribute(name) {
    return this.attributes.has(name);
  }

  get value() {
    if (this._tag === "select") {
      if (this._selectedOption && this.contains(this._selectedOption)) {
        return this._selectedOption.getAttribute("value") ?? "";
      }
      for (const opt of collectOptions(this)) {
        if (!opt._disabled) return opt.getAttribute("value") ?? "";
      }
      return "";
    }
    return this._value;
  }

  set value(v) {
    countOp(this);
    this.setValueAsUser(v);
  }

  // Sets `.value` the way user interaction does, without counting a mutation or mutating the HTML attribute.
  setValueAsUser(v) {
    if (this._tag === "select") {
      const str = String(v);
      this._selectionSet = true;
      let match = null;
      for (const opt of collectOptions(this)) {
        if ((opt.getAttribute("value") ?? "") === str) {
          match = opt;
          break;
        }
      }
      this._selectedOption = match;
      return;
    }
    this._value = String(v);
    if (this._tag === "input" || this._tag === "textarea") {
      const len = this._value.length;
      this._selectionStart = len;
      this._selectionEnd = len;
      this._selectionDirection = "none";
    }
  }

  get selected() {
    if (this._tag !== "option") return undefined;
    const sel = findEnclosingSelect(this);
    if (sel) {
      if (sel._selectedOption && sel.contains(sel._selectedOption)) {
        return sel._selectedOption === this;
      }
      for (const opt of collectOptions(sel)) {
        if (!opt._disabled) return opt === this;
      }
      return false;
    }
    return this.hasAttribute("selected");
  }

  set selected(v) {
    if (this._tag !== "option") return;
    const sel = findEnclosingSelect(this);
    if (sel) {
      sel._selectionSet = true;
      if (v) sel._selectedOption = this;
      else if (sel._selectedOption === this) sel._selectedOption = null;
    }
  }

  get open() {
    return this.hasAttribute("open");
  }

  set open(v) {
    if (v) this.setAttribute("open", "");
    else this.removeAttribute("open");
  }

  showModal() {
    if (this._tag !== "dialog") return;
    if (this.open && this._isModal) return;
    if (!this.isConnected || (this.open && !this._isModal)) {
      throw Object.assign(
        new Error(
          !this.isConnected
            ? "InvalidStateError: dialog is not connected"
            : "InvalidStateError: dialog already has an open attribute"
        ),
        { name: "InvalidStateError" }
      );
    }
    this.setAttribute("open", "");
    this._isModal = true;
    const doc = this.ownerDocument;
    if (!doc._modalDialogs.includes(this)) {
      doc._modalDialogs.push(this);
    }
    const focusable = findFirstFocusableDescendant(this, doc);
    if (focusable) {
      const res = focusable.focus();
      res.then((r) => r?.handlersSettled?.catch(() => {}));
    } else {
      doc._focusedElement = this;
    }
  }

  close() {
    if (this._tag !== "dialog" || !this.open) return;
    this.removeAttribute("open");
    this._isModal = false;
    const doc = this.ownerDocument;
    if (doc) {
      const idx = doc._modalDialogs.indexOf(this);
      if (idx >= 0) doc._modalDialogs.splice(idx, 1);
      if (doc._focusedElement && this.contains(doc._focusedElement)) {
        doc._focusedElement = null;
      }
    }
    return this.dispatchEvent("close");
  }

  get selectionStart() {
    if (this._tag !== "input" && this._tag !== "textarea") return undefined;
    return this._selectionStart;
  }

  set selectionStart(n) {
    if (this._tag !== "input" && this._tag !== "textarea") return;
    const len = this._value.length;
    const s = Math.max(0, Math.min(len, Number(n) || 0));
    this._selectionStart = s;
    if (this._selectionEnd < s) this._selectionEnd = s;
  }

  get selectionEnd() {
    if (this._tag !== "input" && this._tag !== "textarea") return undefined;
    return this._selectionEnd;
  }

  set selectionEnd(n) {
    if (this._tag !== "input" && this._tag !== "textarea") return;
    const len = this._value.length;
    const e = Math.max(0, Math.min(len, Number(n) || 0));
    this._selectionEnd = e;
    if (this._selectionStart > e) this._selectionStart = e;
  }

  get selectionDirection() {
    if (this._tag !== "input" && this._tag !== "textarea") return undefined;
    return this._selectionDirection;
  }

  set selectionDirection(dir) {
    if (this._tag !== "input" && this._tag !== "textarea") return;
    this._selectionDirection = dir === "forward" || dir === "backward" ? dir : "none";
  }

  setSelectionRange(start, end, dir = "none") {
    if (this._tag !== "input" && this._tag !== "textarea") return;
    const len = this._value.length;
    let s = Math.max(0, Math.min(len, Number(start) || 0));
    let e = Math.max(0, Math.min(len, Number(end) || 0));
    if (e < s) s = e;
    this._selectionStart = s;
    this._selectionEnd = e;
    this._selectionDirection = dir === "forward" || dir === "backward" ? dir : "none";
  }

  get disabled() {
    return this._disabled;
  }

  set disabled(v) {
    countOp(this);
    this._disabled = Boolean(v);
    if (this._disabled) {
      this.attributes.set("disabled", "");
      if (this.ownerDocument?._focusedElement === this) {
        this.ownerDocument._focusedElement = null;
      }
    } else {
      this.attributes.delete("disabled");
    }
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
    const doc = this.ownerDocument;
    for (const c of this.childNodes) {
      if (doc) {
        if (doc._focusedElement && c.contains(doc._focusedElement)) {
          doc._focusedElement = null;
        }
        removeModalDialogsUnder(doc, c);
      }
      c.parentNode = null;
    }
    this.childNodes = [];
    if (this._tag === "textarea") {
      this._value = s;
      this.attributes.set("value", s);
      this._selectionStart = s.length;
      this._selectionEnd = s.length;
      this._selectionDirection = "none";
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
    if (typeof fn !== "function") return;
    let list = this.listeners.get(type);
    if (!list) {
      list = [];
      this.listeners.set(type, list);
    }
    if (!list.includes(fn)) list.push(fn);
  }

  removeEventListener(type, fn) {
    const list = this.listeners.get(type);
    if (!list) return;
    const idx = list.indexOf(fn);
    if (idx >= 0) list.splice(idx, 1);
  }

  querySelector(selector) {
    return querySelector(this, selector);
  }

  querySelectorAll(selector) {
    return querySelectorAll(this, selector);
  }

  isFocusable() {
    return Boolean(this.ownerDocument && this.ownerDocument._isFocusable(this));
  }

  dispatchEvent(type, init = {}) {
    return dispatchOnTarget(this, type, init);
  }

  // Focuses this element following WHATWG focusing steps: no-op if not
  // focusable or already `activeElement`; otherwise updates `activeElement`
  // synchronously and dispatches `focus` (non-bubbling) then `focusin` (bubbling).
  focus(_options) {
    const doc = this.ownerDocument;
    if (!doc || !doc._isFocusable(this)) {
      return Promise.resolve({ focused: false, handlersSettled: Promise.resolve() });
    }
    if (doc.activeElement === this) {
      return Promise.resolve({ focused: false, handlersSettled: Promise.resolve() });
    }
    doc._focusedElement = this;
    return this._dispatchFocusEvents();
  }

  async _dispatchFocusEvents() {
    const focusRes = await this.dispatchEvent("focus");
    focusRes.handlersSettled.catch(() => {});
    const focusinRes = await this.dispatchEvent("focusin");
    focusinRes.handlersSettled.catch(() => {});
    return {
      focused: true,
      event: focusinRes.event,
      defaultPrevented: false,
      handlersSettled: Promise.all([focusRes.handlersSettled, focusinRes.handlersSettled]),
    };
  }

  // Delegates to `focus()` for compatibility with existing callers.
  focusAsUser() {
    return this.focus();
  }

  cloneNode(deep = false) {
    const copy = adopt(new SimElement(this._tag), this.ownerDocument);
    for (const [k, v] of this.attributes) copy.attributes.set(k, v);
    copy._value = this._value;
    copy._disabled = this._disabled;
    if (this._tag === "input" || this._tag === "textarea") {
      copy._selectionStart = this._selectionStart;
      copy._selectionEnd = this._selectionEnd;
      copy._selectionDirection = this._selectionDirection;
    }
    if (deep) {
      for (const c of this.childNodes) {
        const cc = c.cloneNode(true);
        cc.parentNode = copy;
        copy.childNodes.push(cc);
      }
      if (this._tag === "select") {
        _syncInitialSelect(copy);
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

// A simulated document; `domOps` counts every mutation made to the nodes it owns.
export class SimDocument {
  constructor() {
    this.nodeType = 9;
    this.body = new SimElement("body");
    this.body.ownerDocument = this;
    this.domOps = 0;
    this.listeners = new Map();
    this._focusedElement = null;
    this._modalDialogs = [];
    this._userActivated = false;
  }

  get activeElement() {
    const el = this._focusedElement;
    if (el && this._isFocusable(el, { allowModalDialog: true })) {
      return el;
    }
    this._focusedElement = null;
    return this.body;
  }

  _isInert(node) {
    if (this._modalDialogs.length === 0) return false;
    const top = this._modalDialogs[this._modalDialogs.length - 1];
    if (!top) return false;
    return !top.contains(node);
  }

  _isFocusable(el, { allowModalDialog = false } = {}) {
    if (!el || el.nodeType !== 1) return false;
    if (!el.isConnected) return false;
    if (this._isInert(el)) return false;
    const tag = el._tag;
    if (tag === "button" || tag === "input" || tag === "textarea" || tag === "select") {
      return !el._disabled;
    }
    if (tag === "a") {
      return el.hasAttribute("href");
    }
    if (tag === "dialog") {
      return allowModalDialog && this._modalDialogs.includes(el);
    }
    return false;
  }

  createElement(tag) {
    return adopt(new SimElement(tag), this);
  }

  createTextNode(text) {
    return adopt(new SimText(text), this);
  }

  createComment(text) {
    return adopt(new SimComment(text), this);
  }

  createDocumentFragment() {
    const f = new SimFragment();
    f.ownerDocument = this;
    return f;
  }

  // New nodes parsed from markup, as cloning a `<template>` makes them:
  // one creation counted per node.
  createTemplate(html) {
    const frag = parseHtmlFragment(html);
    own(frag, this, true);
    return frag;
  }

  addEventListener(type, fn) {
    if (typeof fn !== "function") return;
    let list = this.listeners.get(type);
    if (!list) {
      list = [];
      this.listeners.set(type, list);
    }
    if (!list.includes(fn)) list.push(fn);
  }

  removeEventListener(type, fn) {
    const list = this.listeners.get(type);
    if (!list) return;
    const idx = list.indexOf(fn);
    if (idx >= 0) list.splice(idx, 1);
  }

  dispatchEvent(type, init = {}) {
    return dispatchOnTarget(this, type, init);
  }

  contains(node) {
    if (!node) return false;
    if (node === this) return true;
    return this.body.contains(node);
  }

  querySelector(selector) {
    return querySelector(this, selector);
  }

  querySelectorAll(selector) {
    return querySelectorAll(this, selector);
  }

  // Requests close of the topmost open modal dialog: dispatches `cancel`
  // (cancelable only while user activation is held), consuming activation if
  // canceled, otherwise closing the dialog and dispatching `close`.
  async requestCloseTopmostDialog() {
    if (this._modalDialogs.length === 0) return null;
    const top = this._modalDialogs[this._modalDialogs.length - 1];
    const cancelRes = await top.dispatchEvent("cancel", { cancelable: this._userActivated });
    if (cancelRes.defaultPrevented) {
      this._userActivated = false;
      return { outcome: "canceled", cancelRes, closeRes: null };
    }
    const closeRes = (await top.close()) ?? null;
    return { outcome: "closed", cancelRes, closeRes };
  }
}

// Creates a client document; `domOps` counts every mutation made to the nodes it owns.
export function createSimDocument() {
  return new SimDocument();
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
  if (doc._focusedElement !== undefined) doc._focusedElement = null;
  if (doc._modalDialogs !== undefined) doc._modalDialogs = [];
  if (doc._userActivated !== undefined) doc._userActivated = false;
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
        if (top._tag === closeTag) break;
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
        node._tag === "textarea" ||
        (node._tag === "input" &&
          node.attributes.get("type") !== "password" &&
          (node.attributes.has("value") || node._value !== ""))
      ) {
        attrMap.set("value", node._value);
      }
      const attrs = Array.from(attrMap.entries())
        .sort(([a], [b]) => (a < b ? -1 : a > b ? 1 : 0))
        .map(([k, v]) => (BOOL_ATTRS.has(k) ? k : `${k}=${JSON.stringify(v)}`));
      const attrPart = attrs.length > 0 ? " " + attrs.join(" ") : "";
      if (node._tag === "textarea" || node._tag === "input") {
        lines.push(`${pad}<${node._tag}${attrPart} />`);
        return;
      }
      const meaningfulChildren = node.childNodes.filter((c) => c.nodeType !== 8);
      if (meaningfulChildren.length === 0) {
        lines.push(`${pad}<${node._tag}${attrPart} />`);
      } else if (meaningfulChildren.length === 1 && meaningfulChildren[0].nodeType === 3) {
        lines.push(
          `${pad}<${node._tag}${attrPart}>${meaningfulChildren[0].data}</${node._tag}>`
        );
      } else {
        lines.push(`${pad}<${node._tag}${attrPart}>`);
        for (const c of meaningfulChildren) walk(c, depth + 1);
        lines.push(`${pad}</${node._tag}>`);
      }
    }
  };
  if (root.nodeType === 1 && root._tag === "body") {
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
  if (sel.tag && sel.tag !== "*" && el._tag !== sel.tag) return false;
  for (const a of sel.attrs) {
    if (!el.hasAttribute(a.name)) return false;
    if (a.value !== null && el.getAttribute(a.name) !== a.value) return false;
  }
  if (sel.nth !== null) {
    if (!el.parentNode) return false;
    let count = 0;
    for (const sib of el.parentNode.childNodes) {
      if (sib.nodeType === 1 && sib._tag === el._tag) {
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
  if (root.nodeType === 9) {
    walk(root.body);
  } else {
    walk(root);
  }
  return found;
}

export function querySelectorAll(root, selector) {
  const steps = parseSelectorChain(selector);
  if (steps.length === 0) return [];
  const out = [];
  const walk = (node) => {
    if (node.nodeType === 1 && node !== root && matchesChain(node, steps, steps.length - 1)) {
      out.push(node);
    }
    for (const c of node.childNodes) walk(c);
  };
  if (root.nodeType === 9) {
    walk(root.body);
  } else {
    walk(root);
  }
  return out;
}
