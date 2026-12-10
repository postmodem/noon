// Noon core cross-target runtime primitives, OrderKey, and Host utilities.

export const MAX_SAFE_INT = 9007199254740991;
export const MIN_SAFE_INT = -9007199254740991;

export class NoonTrap extends Error {
  constructor(code, message = code) {
    super(message);
    this.name = "NoonTrap";
    this.code = code;
  }
}

export function intCheck(n) {
  if (!Number.isInteger(n) || n < MIN_SAFE_INT || n > MAX_SAFE_INT) {
    throw new NoonTrap("IntOverflow", `integer overflow: ${n}`);
  }
  return n === 0 ? 0 : n;
}

// The Int operations take operands within ±(2^53 − 1). The IEEE result of
// `+`, `-`, and `*` on such operands is exact whenever the true result is in
// that range and has magnitude ≥ 2^53 otherwise, so one range check decides
// overflow exactly.

export function intAdd(a, b) {
  const s = a + b;
  if (s > 9007199254740991 || s < -9007199254740991) {
    throw new NoonTrap("IntOverflow", `integer overflow: ${s}`);
  }
  return s;
}

export function intSub(a, b) {
  const d = a - b;
  if (d > 9007199254740991 || d < -9007199254740991) {
    throw new NoonTrap("IntOverflow", `integer overflow: ${d}`);
  }
  return d;
}

export function intMul(a, b) {
  const p = a * b;
  if (p > 9007199254740991 || p < -9007199254740991) {
    throw new NoonTrap("IntOverflow");
  }
  return p === 0 ? 0 : p;
}

// `Math.trunc(a / b)` is the exact truncated quotient for |a| < 2^53, and
// `a % b` is exact; neither can leave the Int range.
export function intDiv(a, b) {
  if (b === 0) throw new NoonTrap("DivByZero");
  const q = Math.trunc(a / b);
  return q === 0 ? 0 : q;
}

export function intRem(a, b) {
  if (b === 0) throw new NoonTrap("DivByZero");
  const r = a % b;
  return r === 0 ? 0 : r;
}

export function intNeg(a) {
  return intCheck(-a);
}

export function intAbs(a) {
  return a === 0 ? 0 : Math.abs(a);
}

export function intMin(a, b) {
  return a < b ? a : b;
}

export function intMax(a, b) {
  return a > b ? a : b;
}

export function floatCanon(x) {
  return Object.is(x, -0) ? 0 : x;
}

export function floatAbs(x) {
  return floatCanon(Math.abs(x));
}

export function floatMin(a, b) {
  return floatCanon(a < b ? a : b);
}

export function floatMax(a, b) {
  return floatCanon(a > b ? a : b);
}

export function floatFinite(x) {
  if (!Number.isFinite(x)) {
    throw new NoonTrap("NonFiniteFloat");
  }
  return floatCanon(x);
}

// Float arithmetic: the raw operation, a finiteness check, and `-0.0`
// canonicalization (`r === 0` holds for both zeros).

export function floatAdd(a, b) {
  const r = a + b;
  if (!Number.isFinite(r)) throw new NoonTrap("NonFiniteFloat");
  return r === 0 ? 0 : r;
}

export function floatSub(a, b) {
  const r = a - b;
  if (!Number.isFinite(r)) throw new NoonTrap("NonFiniteFloat");
  return r === 0 ? 0 : r;
}

export function floatMul(a, b) {
  const r = a * b;
  if (!Number.isFinite(r)) throw new NoonTrap("NonFiniteFloat");
  return r === 0 ? 0 : r;
}

export function floatDiv(a, b) {
  const r = a / b;
  if (!Number.isFinite(r)) throw new NoonTrap("NonFiniteFloat");
  return r === 0 ? 0 : r;
}

export function floatRem(a, b) {
  const r = a % b;
  if (!Number.isFinite(r)) throw new NoonTrap("NonFiniteFloat");
  return r === 0 ? 0 : r;
}

// Float arithmetic without `-0.0` canonicalization, for call sites whose
// result is known not to be `-0.0`.

export function floatAddNoNegZero(a, b) {
  const r = a + b;
  if (!Number.isFinite(r)) throw new NoonTrap("NonFiniteFloat");
  return r;
}

export function floatSubNoNegZero(a, b) {
  const r = a - b;
  if (!Number.isFinite(r)) throw new NoonTrap("NonFiniteFloat");
  return r;
}

export function floatMulNoNegZero(a, b) {
  const r = a * b;
  if (!Number.isFinite(r)) throw new NoonTrap("NonFiniteFloat");
  return r;
}

export function floatDivNoNegZero(a, b) {
  const r = a / b;
  if (!Number.isFinite(r)) throw new NoonTrap("NonFiniteFloat");
  return r;
}

export function floatToInt(x) {
  floatFinite(x);
  return intCheck(Math.trunc(x));
}

export function floatFloor(x) {
  floatFinite(x);
  return intCheck(Math.floor(x));
}

export function floatCeil(x) {
  floatFinite(x);
  return intCheck(Math.ceil(x));
}

export function floatRound(x) {
  floatFinite(x);
  // Half away from zero: (0.5).round() == 1, (-0.5).round() == -1.
  // `x - t` is exact, so no sum rounds before the comparison.
  const t = Math.trunc(x);
  const r = Math.abs(x - t) >= 0.5 ? t + Math.sign(x) : t;
  return intCheck(r === 0 ? 0 : r);
}

// Strings are sequences of Unicode scalar values. A string with no surrogate
// code unit has one code unit per scalar, so its UTF-16 operations are exact.
const SURROGATE_RE = /[\uD800-\uDFFF]/;

export function strLen(s) {
  if (!SURROGATE_RE.test(s)) return s.length;
  let count = 0;
  for (const _ of s) count += 1;
  return count;
}

export function strSlice(s, start, end) {
  if (!SURROGATE_RE.test(s)) {
    if (
      !Number.isInteger(start) ||
      !Number.isInteger(end) ||
      start < 0 ||
      start > end ||
      end > s.length
    ) {
      throw new NoonTrap("OutOfBounds", `string slice (${start}, ${end}) out of bounds (len ${s.length})`);
    }
    return s.slice(start, end);
  }
  const chars = Array.from(s);
  if (
    !Number.isInteger(start) ||
    !Number.isInteger(end) ||
    start < 0 ||
    start > end ||
    end > chars.length
  ) {
    throw new NoonTrap("OutOfBounds", `string slice (${start}, ${end}) out of bounds (len ${chars.length})`);
  }
  return chars.slice(start, end).join("");
}

// Code-point order of two well-formed strings: compares UTF-16 code units and,
// at the first difference, moves surrogates (0xD800–0xDFFF) above
// 0xE000–0xFFFF, since every supplementary scalar sorts after every BMP one.
export function strCmp(a, b) {
  if (a === b) return 0;
  const la = a.length;
  const lb = b.length;
  const n = la < lb ? la : lb;
  for (let i = 0; i < n; i++) {
    let x = a.charCodeAt(i);
    let y = b.charCodeAt(i);
    if (x !== y) {
      if (x >= 0xd800 && y >= 0xd800) {
        x = x >= 0xe000 ? x - 0x800 : x + 0x2000;
        y = y >= 0xe000 ? y - 0x800 : y + 0x2000;
      }
      return x < y ? -1 : 1;
    }
  }
  return la < lb ? -1 : 1;
}

function isHighSurrogate(u) {
  return u >= 0xd800 && u <= 0xdbff;
}

function isLowSurrogate(u) {
  return u >= 0xdc00 && u <= 0xdfff;
}

// True when UTF-16 index `i` of `s` does not split a surrogate pair.
function isScalarBoundary(s, i) {
  return !(i > 0 && i < s.length && isLowSurrogate(s.charCodeAt(i)) && isHighSurrogate(s.charCodeAt(i - 1)));
}

export function strIndexOf(s, sub) {
  if (sub === "") return 0;
  if (!SURROGATE_RE.test(s)) {
    const idx = s.indexOf(sub);
    return idx < 0 ? null : idx;
  }
  let utf16Idx = s.indexOf(sub);
  while (utf16Idx >= 0 && !(isScalarBoundary(s, utf16Idx) && isScalarBoundary(s, utf16Idx + sub.length))) {
    utf16Idx = s.indexOf(sub, utf16Idx + 1);
  }
  if (utf16Idx < 0) return null;
  let count = 0;
  for (let i = 0; i < utf16Idx; ) {
    i += s.codePointAt(i) > 0xffff ? 2 : 1;
    count += 1;
  }
  return count;
}

export function strSplit(s, sep) {
  if (sep === "") return Array.from(s);
  return s.split(sep);
}

export function strReplace(s, from, to) {
  if (from === "") {
    const chars = Array.from(s);
    if (chars.length === 0) return to;
    return to + chars.join(to) + to;
  }
  return s.split(from).join(to);
}

const STRICT_INT_RE = /^-?[0-9]+$/;
const MIN_SAFE_BIGINT = BigInt(MIN_SAFE_INT);
const MAX_SAFE_BIGINT = BigInt(MAX_SAFE_INT);

export function parseIntStrict(s) {
  if (!STRICT_INT_RE.test(s)) return null;
  const big = BigInt(s);
  if (big < MIN_SAFE_BIGINT || big > MAX_SAFE_BIGINT) return null;
  const n = Number(big);
  return n === 0 ? 0 : n;
}

const STRICT_FLOAT_RE = /^-?(?:[0-9]+(?:\.[0-9]+)?|\.[0-9]+)(?:[eE][+-]?[0-9]+)?$/;

export function parseFloatStrict(s) {
  if (!STRICT_FLOAT_RE.test(s)) return null;
  const n = Number(s);
  if (!Number.isFinite(n)) return null;
  return floatCanon(n);
}

export function listFirst(xs) {
  return xs.length > 0 ? xs[0] : null;
}

export function listLast(xs) {
  return xs.length > 0 ? xs[xs.length - 1] : null;
}

export function listContains(xs, val) {
  for (let i = 0; i < xs.length; i++) {
    if (deepEq(xs[i], val)) return true;
  }
  return false;
}

export function listGet(xs, i) {
  if (!Number.isInteger(i) || i < 0 || i >= xs.length) {
    throw new NoonTrap("OutOfBounds", `list index ${i} out of bounds (len ${xs.length})`);
  }
  return xs[i];
}

export function listSlice(xs, start, end) {
  if (
    !Number.isInteger(start) ||
    !Number.isInteger(end) ||
    start < 0 ||
    start > end ||
    end > xs.length
  ) {
    throw new NoonTrap("OutOfBounds", `list slice (${start}, ${end}) out of bounds (len ${xs.length})`);
  }
  return xs.slice(start, end);
}

// The list without its repeated projected tuples, keeping the first of each:
// tuples of scalar columns compare by their JSON text, in which `-0` is `0`.
export function listDistinct(xs) {
  const seen = new Set();
  const out = [];
  for (const x of xs) {
    const k = JSON.stringify(x);
    if (!seen.has(k)) {
      seen.add(k);
      out.push(x);
    }
  }
  return out;
}

export function checkLimit(n) {
  if (!Number.isInteger(n) || n < 0) {
    throw new NoonTrap("InvalidLimit");
  }
  return n;
}

export function checkOffset(n) {
  if (!Number.isInteger(n) || n < 0) {
    throw new NoonTrap("InvalidOffset");
  }
  return n;
}

function mapKeyCmp(keyKind) {
  if (keyKind === "num") {
    return (a, b) => (a < b ? -1 : a > b ? 1 : 0);
  }
  if (keyKind === "bool") {
    return (a, b) => (a === b ? 0 : a ? 1 : -1);
  }
  return strCmp;
}

// B+ tree of order 32: every node holds at most 31 keys and every node but
// the root at least 15. Leaves hold the entries (`keys`, `vals`); internal
// nodes hold separators (`keys`) and children (`kids`), with every key in
// `kids[i]` < `keys[i]` <= every key in `kids[i + 1]`.
const MAP_MAX_KEYS = 31;
const MAP_MIN_KEYS = 15;

function mapLeaf(keys, vals) {
  return { leaf: true, keys, vals, kids: null };
}

function mapInner(keys, kids) {
  return { leaf: false, keys, vals: null, kids };
}

function mapClone(node) {
  if (node.leaf) return mapLeaf(node.keys.slice(), node.vals.slice());
  const kids = new Array(node.kids.length);
  for (let i = 0; i < kids.length; i++) kids[i] = mapClone(node.kids[i]);
  return mapInner(node.keys.slice(), kids);
}

function mapEachLeaf(node, fn) {
  if (node.leaf) {
    fn(node);
    return;
  }
  for (let i = 0; i < node.kids.length; i++) mapEachLeaf(node.kids[i], fn);
}

// Splits `n` items into `parts` runs whose lengths differ by at most one.
function mapRuns(n, parts) {
  const runs = [];
  let start = 0;
  for (let p = 0; p < parts; p++) {
    const end = start + Math.floor((n - start) / (parts - p));
    runs.push([start, end]);
    start = end;
  }
  return runs;
}

// Builds a tree from strictly increasing keys without comparisons.
function mapBuild(keys, vals) {
  if (keys.length <= MAP_MAX_KEYS) return mapLeaf(keys, vals);
  let nodes = [];
  let lows = [];
  for (const [s, e] of mapRuns(keys.length, Math.ceil(keys.length / MAP_MAX_KEYS))) {
    nodes.push(mapLeaf(keys.slice(s, e), vals.slice(s, e)));
    lows.push(keys[s]);
  }
  while (nodes.length > 1) {
    const nextNodes = [];
    const nextLows = [];
    const parts = Math.ceil(nodes.length / (MAP_MAX_KEYS + 1));
    for (const [s, e] of mapRuns(nodes.length, parts)) {
      nextNodes.push(mapInner(lows.slice(s + 1, e), nodes.slice(s, e)));
      nextLows.push(lows[s]);
    }
    nodes = nextNodes;
    lows = nextLows;
  }
  return nodes[0];
}

// `NoonMap` is a `Map<K, V>` stored as a B+ tree ordered by the canonical key
// comparator. Lookups and updates cost O(log n) comparisons; iteration,
// equality, and wire encoding walk the leaves in key order and compare nothing;
// copying costs O(n).
//
// Ownership API (the compiler's ownership pass decides which to call):
// - `m.setOwned(k, v)` / `m.removeOwned(k)` mutate `m` in place; the caller
//   owns `m`.
// - `m.copy()` returns a copy and counts one in `NoonMap.copies`.
//
// `NoonMap.copies` counts copies and `NoonMap.comparisons` counts key
// comparisons; `NoonMap.resetCounters()` sets both to 0.
export class NoonMap {
  static copies = 0;
  static comparisons = 0;

  static resetCounters() {
    NoonMap.copies = 0;
    NoonMap.comparisons = 0;
  }

  constructor(keyKind) {
    this._keyKind = keyKind;
    this._cmp = mapKeyCmp(keyKind);
    this._root = mapLeaf([], []);
    this._size = 0;
  }

  static empty(keyKind) {
    return new NoonMap(keyKind);
  }

  // Entries in strictly increasing key order build the tree directly; any
  // other order inserts each entry, and a later duplicate key wins.
  static fromEntries(keyKind, entries) {
    const m = new NoonMap(keyKind);
    const keys = new Array(entries.length);
    const vals = new Array(entries.length);
    let sorted = true;
    for (let i = 0; i < entries.length; i++) {
      keys[i] = entries[i][0];
      vals[i] = entries[i][1];
      if (sorted && i > 0) {
        NoonMap.comparisons++;
        if (m._cmp(keys[i - 1], keys[i]) >= 0) sorted = false;
      }
    }
    if (sorted) {
      m._root = mapBuild(keys, vals);
      m._size = keys.length;
    } else {
      for (let i = 0; i < keys.length; i++) m.setOwned(keys[i], vals[i]);
    }
    return m;
  }

  // Index of `k` in `keys` when present, otherwise `-(insertion point) - 1`.
  _search(keys, k) {
    const cmp = this._cmp;
    let lo = 0;
    let hi = keys.length;
    while (lo < hi) {
      const mid = (lo + hi) >>> 1;
      NoonMap.comparisons++;
      const c = cmp(k, keys[mid]);
      if (c === 0) return mid;
      if (c < 0) hi = mid;
      else lo = mid + 1;
    }
    return -lo - 1;
  }

  _child(node, k) {
    const i = this._search(node.keys, k);
    return i >= 0 ? i + 1 : -i - 1;
  }

  _leafFor(k) {
    let node = this._root;
    while (!node.leaf) node = node.kids[this._child(node, k)];
    return node;
  }

  copy() {
    NoonMap.copies++;
    const m = new NoonMap(this._keyKind);
    m._root = mapClone(this._root);
    m._size = this._size;
    return m;
  }

  setOwned(k, v) {
    const split = this._insert(this._root, k, v);
    if (split) this._root = mapInner([split[0]], [this._root, split[1]]);
  }

  // Returns `[separator, right]` when `node` splits.
  _insert(node, k, v) {
    if (node.leaf) {
      const i = this._search(node.keys, k);
      if (i >= 0) {
        node.vals[i] = v;
        return null;
      }
      const at = -i - 1;
      node.keys.splice(at, 0, k);
      node.vals.splice(at, 0, v);
      this._size++;
      if (node.keys.length <= MAP_MAX_KEYS) return null;
      const mid = node.keys.length >>> 1;
      const right = mapLeaf(node.keys.splice(mid), node.vals.splice(mid));
      return [right.keys[0], right];
    }
    const ci = this._child(node, k);
    const split = this._insert(node.kids[ci], k, v);
    if (!split) return null;
    node.keys.splice(ci, 0, split[0]);
    node.kids.splice(ci + 1, 0, split[1]);
    if (node.keys.length <= MAP_MAX_KEYS) return null;
    const mid = node.keys.length >>> 1;
    const rightKeys = node.keys.splice(mid);
    const sep = rightKeys.shift();
    return [sep, mapInner(rightKeys, node.kids.splice(mid + 1))];
  }

  removeOwned(k) {
    if (!this._delete(this._root, k)) return;
    if (!this._root.leaf && this._root.keys.length === 0) this._root = this._root.kids[0];
  }

  _delete(node, k) {
    if (node.leaf) {
      const i = this._search(node.keys, k);
      if (i < 0) return false;
      node.keys.splice(i, 1);
      node.vals.splice(i, 1);
      this._size--;
      return true;
    }
    const ci = this._child(node, k);
    if (!this._delete(node.kids[ci], k)) return false;
    if (node.kids[ci].keys.length < MAP_MIN_KEYS) this._rebalance(node, ci);
    return true;
  }

  // Restores the minimum fill of `parent.kids[i]` by borrowing from or
  // merging with a sibling.
  _rebalance(parent, i) {
    const node = parent.kids[i];
    const left = i > 0 ? parent.kids[i - 1] : null;
    const right = i + 1 < parent.kids.length ? parent.kids[i + 1] : null;
    if (left && left.keys.length > MAP_MIN_KEYS) {
      if (node.leaf) {
        node.keys.unshift(left.keys.pop());
        node.vals.unshift(left.vals.pop());
        parent.keys[i - 1] = node.keys[0];
      } else {
        node.keys.unshift(parent.keys[i - 1]);
        node.kids.unshift(left.kids.pop());
        parent.keys[i - 1] = left.keys.pop();
      }
      return;
    }
    if (right && right.keys.length > MAP_MIN_KEYS) {
      if (node.leaf) {
        node.keys.push(right.keys.shift());
        node.vals.push(right.vals.shift());
        parent.keys[i] = right.keys[0];
      } else {
        node.keys.push(parent.keys[i]);
        node.kids.push(right.kids.shift());
        parent.keys[i] = right.keys.shift();
      }
      return;
    }
    const at = left ? i - 1 : i;
    const a = parent.kids[at];
    const b = parent.kids[at + 1];
    if (a.leaf) {
      for (let j = 0; j < b.keys.length; j++) {
        a.keys.push(b.keys[j]);
        a.vals.push(b.vals[j]);
      }
    } else {
      a.keys.push(parent.keys[at]);
      for (let j = 0; j < b.keys.length; j++) a.keys.push(b.keys[j]);
      for (let j = 0; j < b.kids.length; j++) a.kids.push(b.kids[j]);
    }
    parent.keys.splice(at, 1);
    parent.kids.splice(at + 1, 1);
  }

  get(k) {
    const leaf = this._leafFor(k);
    const i = this._search(leaf.keys, k);
    return i >= 0 ? leaf.vals[i] : null;
  }

  has(k) {
    return this._search(this._leafFor(k).keys, k) >= 0;
  }

  get length() {
    return this._size;
  }

  // Calls `fn(key, value)` for every entry in key order.
  forEach(fn) {
    mapEachLeaf(this._root, (leaf) => {
      for (let i = 0; i < leaf.keys.length; i++) fn(leaf.keys[i], leaf.vals[i]);
    });
  }

  keys() {
    const out = [];
    mapEachLeaf(this._root, (leaf) => {
      for (let i = 0; i < leaf.keys.length; i++) out.push(leaf.keys[i]);
    });
    return out;
  }

  values() {
    const out = [];
    this.forEach((_k, v) => out.push(v));
    return out;
  }

  entries() {
    const out = [];
    this.forEach((k, v) => out.push({ key: k, value: v }));
    return out;
  }

  // Wire form: `[[key, f(value)], ...]` in key order.
  toWire(f) {
    const out = [];
    this.forEach((k, v) => out.push([k, f(v)]));
    return out;
  }

  toJSON() {
    const out = [];
    this.forEach((k, v) => out.push([k, v]));
    return out;
  }

  // Map equality: equal lengths, equal keys in order, and `valEq` on values.
  static equal(a, b, valEq) {
    if (a._size !== b._size) return false;
    const keys = new Array(a._size);
    const vals = new Array(a._size);
    let n = 0;
    a.forEach((k, v) => {
      keys[n] = k;
      vals[n] = v;
      n++;
    });
    let i = 0;
    let eq = true;
    b.forEach((k, v) => {
      if (eq && (keys[i] !== k || !valEq(vals[i], v))) eq = false;
      i++;
    });
    return eq;
  }
}

export function groupBy(xs, keyKind, keyFn) {
  const m = new NoonMap(keyKind);
  for (let i = 0; i < xs.length; i++) {
    const item = xs[i];
    const k = keyFn(item);
    const leaf = m._leafFor(k);
    const at = m._search(leaf.keys, k);
    if (at >= 0) leaf.vals[at].push(item);
    else m.setOwned(k, [item]);
  }
  return m;
}

export function sortBy(xs, keyFn, desc = false, nullsFirst = false) {
  const decorated = new Array(xs.length);
  for (let i = 0; i < xs.length; i++) {
    decorated[i] = [xs[i], keyFn(xs[i]), i];
  }
  decorated.sort((a, b) => {
    const ka = a[1];
    const kb = b[1];
    if (ka == null && kb == null) return a[2] - b[2];
    if (ka == null) return nullsFirst ? -1 : 1;
    if (kb == null) return nullsFirst ? 1 : -1;
    let c;
    if (typeof ka === "string") {
      c = strCmp(ka, kb);
    } else if (ka < kb) {
      c = -1;
    } else if (ka > kb) {
      c = 1;
    } else {
      c = 0;
    }
    if (c !== 0) return desc ? -c : c;
    return a[2] - b[2];
  });
  return decorated.map((d) => d[0]);
}

export function hydrateWireVal(v, spec) {
  if (v === null || v === undefined || !spec) return v ?? null;
  switch (spec.k) {
    case "map": {
      if (v instanceof NoonMap) return v;
      const entries = [];
      for (const [k, val] of v) {
        entries.push([k, hydrateWireVal(val, spec.val)]);
      }
      return NoonMap.fromEntries(spec.key_kind, entries);
    }
    case "option":
      return v === null ? null : hydrateWireVal(v, spec.inner);
    case "result":
      return v.__tag === "Ok"
        ? { __tag: "Ok", value: hydrateWireVal(v.value, spec.ok) }
        : { __tag: "Err", value: hydrateWireVal(v.value, spec.err) };
    case "list":
      return v.map((x) => hydrateWireVal(x, spec.inner));
    case "record": {
      const o = {};
      for (const [n, s] of spec.fields) {
        o[n] = hydrateWireVal(v[n], s);
      }
      return o;
    }
    case "payload_enum": {
      const fields = spec.variants[v.__tag] || [];
      const o = { __tag: v.__tag };
      for (const [n, s] of fields) {
        o[n] = hydrateWireVal(v[n], s);
      }
      return o;
    }
    default:
      return v;
  }
}

// Base-62 printable ASCII in strict code-point order: '0'..'9' < 'A'..'Z' < 'a'..'z'.
const B62 = "0123456789ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz";
const B62_LEN = B62.length;

function b62Index(ch) {
  const c = ch === undefined ? -1 : ch.charCodeAt(0);
  if (c >= 48 && c <= 57) return c - 48;
  if (c >= 65 && c <= 90) return c - 55;
  if (c >= 97 && c <= 122) return c - 61;
  throw new NoonTrap("InvalidOrderKey");
}

function okValidate(k) {
  if (typeof k !== "string" || k.length === 0) throw new NoonTrap("InvalidOrderKey");
  for (let i = 0; i < k.length; i++) b62Index(k[i]);
}

// Digits a head announces: `0`..`9` none, `A`..`Z` 26..1, `a`..`z` 1..26.
function okHeadDigits(h) {
  if (h <= 9) return 0;
  if (h <= 35) return 36 - h;
  return h - 35;
}

// Splits a key into its integer part (right-padded with `0` when the key is short) and fraction.
function okSplit(k) {
  const len = 1 + okHeadDigits(b62Index(k[0]));
  if (k.length < len) return { int: k + "0".repeat(len - k.length), frac: "", padded: true };
  return { int: k.slice(0, len), frac: k.slice(len), padded: false };
}

// Next integer part, or null after `z` followed by 26 `z`.
function okSucc(int) {
  const h = b62Index(int[0]);
  if (h <= 9) return h < 9 ? B62[h + 1] : "A" + "0".repeat(26);
  let i = int.length - 1;
  while (i >= 1 && int[i] === "z") i--;
  if (i >= 1) return int.slice(0, i) + B62[b62Index(int[i]) + 1] + "0".repeat(int.length - 1 - i);
  if (h >= 36) return h === 61 ? null : B62[h + 1] + "0".repeat(int.length);
  return h === 35 ? "a0" : B62[h + 1] + "0".repeat(int.length - 2);
}

// Previous integer part, or null below `0`.
function okPred(int) {
  const h = b62Index(int[0]);
  if (h <= 9) return h > 0 ? B62[h - 1] : null;
  let i = int.length - 1;
  while (i >= 1 && int[i] === "0") i--;
  if (i >= 1) return int.slice(0, i) + B62[b62Index(int[i]) - 1] + "z".repeat(int.length - 1 - i);
  if (h <= 35) return h === 10 ? "9" : B62[h - 1] + "z".repeat(int.length);
  return h === 36 ? "Zz" : B62[h - 1] + "z".repeat(int.length - 2);
}

// Shortest digit string strictly between `lo` and `hi` (`null` is unbounded), formed digit by
// digit at the midpoint and never ending in `0`. Requires `lo < hi` and `hi` not `lo` + `0`s.
function okMidFrac(lo, hi) {
  let out = "";
  for (let i = 0; ; i++) {
    const dl = i < lo.length ? b62Index(lo[i]) : 0;
    const dh = hi === null ? B62_LEN : b62Index(hi[i]);
    if (dh - dl > 1) return out + B62[(dl + dh) >> 1];
    if (dh === dl) {
      out += B62[dl];
      continue;
    }
    if (hi !== null && i + 1 < hi.length) return out + B62[dh];
    return out + B62[dl] + okMidFrac(i < lo.length ? lo.slice(i + 1) : "", null);
  }
}

function okAllZeros(s) {
  for (let i = 0; i < s.length; i++) if (s[i] !== "0") return false;
  return true;
}

export const OrderKey = {
  first() {
    return "a0";
  },
  after(a) {
    okValidate(a);
    const next = okSucc(okSplit(a).int);
    return next === null ? a + "V" : next;
  },
  before(b) {
    okValidate(b);
    const pb = okSplit(b);
    if (pb.frac.length > 0 && !pb.padded) return pb.int;
    const prev = okPred(pb.int);
    if (prev === null) {
      throw new NoonTrap("InvalidOrderKeyRange", `OrderKey.before has no key below ${b}`);
    }
    return prev;
  },
  between(a, b) {
    okValidate(a);
    okValidate(b);
    if (!(a < b)) {
      throw new NoonTrap("InvalidOrderKeyRange", `OrderKey.between requires a < b (${a} >= ${b})`);
    }
    if (b.startsWith(a) && okAllZeros(b.slice(a.length))) {
      throw new NoonTrap("InvalidOrderKeyRange", `OrderKey.between has no key between ${a} and ${b}`);
    }
    const pa = okSplit(a);
    const pb = okSplit(b);
    if (pa.int !== pb.int) {
      const next = okSucc(pa.int);
      if (next !== null && next < b) return next;
      return pa.int + okMidFrac(pa.frac, null);
    }
    return pa.int + okMidFrac(pa.frac, pb.frac);
  },
};

function isTrimSpace(c) {
  return (
    (c >= 0x09 && c <= 0x0d) ||
    c === 0x20 ||
    c === 0xa0 ||
    c === 0x1680 ||
    (c >= 0x2000 && c <= 0x200a) ||
    c === 0x2028 ||
    c === 0x2029 ||
    c === 0x202f ||
    c === 0x205f ||
    c === 0x3000 ||
    c === 0xfeff
  );
}

// Removes leading and trailing characters of the fixed `.trim` set.
export function strTrim(s) {
  let start = 0;
  let end = s.length;
  while (start < end && isTrimSpace(s.charCodeAt(start))) start++;
  while (end > start && isTrimSpace(s.charCodeAt(end - 1))) end--;
  return start === 0 && end === s.length ? s : s.slice(start, end);
}

// Maps `A`..`Z` to `a`..`z` and leaves every other character unchanged.
export function asciiLower(s) {
  return s.replace(/[A-Z]/g, (c) => String.fromCharCode(c.charCodeAt(0) + 32));
}

// Maps `a`..`z` to `A`..`Z` and leaves every other character unchanged.
export function asciiUpper(s) {
  return s.replace(/[a-z]/g, (c) => String.fromCharCode(c.charCodeAt(0) - 32));
}

function caseDeltaRanges(flat) {
  const n = flat.length / 4;
  const r = { start: new Int32Array(n), end: new Int32Array(n), stride: new Int32Array(n), delta: new Int32Array(n) };
  let start = 0;
  for (let i = 0; i < n; i++) {
    start += flat[4 * i];
    r.start[i] = start;
    r.end[i] = start + (flat[4 * i + 1] - 1) * flat[4 * i + 2];
    r.stride[i] = flat[4 * i + 2];
    r.delta[i] = flat[4 * i + 3];
  }
  return r;
}

function casePropRanges(flat) {
  const n = flat.length / 2;
  const r = { start: new Int32Array(n), end: new Int32Array(n) };
  let next = 0;
  for (let i = 0; i < n; i++) {
    r.start[i] = next + flat[2 * i];
    r.end[i] = r.start[i] + flat[2 * i + 1] - 1;
    next = r.end[i] + 1;
  }
  return r;
}

// Index of the last range whose start is at most `cp`, or -1.
function caseFind(starts, cp) {
  let lo = 0;
  let hi = starts.length - 1;
  let found = -1;
  while (lo <= hi) {
    const mid = (lo + hi) >> 1;
    if (starts[mid] <= cp) {
      found = mid;
      lo = mid + 1;
    } else {
      hi = mid - 1;
    }
  }
  return found;
}

function caseMapCp(r, cp) {
  const i = caseFind(r.start, cp);
  if (i < 0 || cp > r.end[i] || (cp - r.start[i]) % r.stride[i] !== 0) return cp;
  return cp + r.delta[i];
}

function caseHas(r, cp) {
  const i = caseFind(r.start, cp);
  return i >= 0 && cp <= r.end[i];
}

// Unicode default full case conversion (no locale tailoring) over a generated case table.
export class NoonCaseTable {
  constructor(t) {
    this.lowerRanges = caseDeltaRanges(t.lower);
    this.upperRanges = caseDeltaRanges(t.upper);
    this.lowerSpecial = new Map(t.lowerSpecial);
    this.upperSpecial = new Map(t.upperSpecial);
    this.cased = casePropRanges(t.cased);
    this.ignorable = casePropRanges(t.ignorable);
  }

  lower(s) {
    return this.convert(s, this.lowerRanges, this.lowerSpecial, true);
  }

  upper(s) {
    return this.convert(s, this.upperRanges, this.upperSpecial, false);
  }

  convert(s, ranges, special, lower) {
    let out = "";
    for (let i = 0; i < s.length; ) {
      const cp = s.codePointAt(i);
      const next = i + (cp > 0xffff ? 2 : 1);
      if (lower && cp === 0x3a3) {
        out += this.finalSigma(s, i, next) ? "ς" : "σ";
      } else {
        const sp = special.get(cp);
        out += sp !== undefined ? sp : String.fromCodePoint(caseMapCp(ranges, cp));
      }
      i = next;
    }
    return out;
  }

  // `Final_Sigma`: a cased letter before `s[start, end)` and none after, skipping case-ignorable characters.
  finalSigma(s, start, end) {
    let i = start;
    let before = false;
    while (i > 0) {
      let cp = s.charCodeAt(i - 1);
      i -= 1;
      if (cp >= 0xdc00 && cp <= 0xdfff && i > 0) {
        const hi = s.charCodeAt(i - 1);
        if (hi >= 0xd800 && hi <= 0xdbff) {
          cp = (hi - 0xd800) * 0x400 + (cp - 0xdc00) + 0x10000;
          i -= 1;
        }
      }
      if (caseHas(this.ignorable, cp)) continue;
      before = caseHas(this.cased, cp);
      break;
    }
    if (!before) return false;
    for (let j = end; j < s.length; ) {
      const cp = s.codePointAt(j);
      j += cp > 0xffff ? 2 : 1;
      if (caseHas(this.ignorable, cp)) continue;
      return !caseHas(this.cased, cp);
    }
    return true;
  }
}

export function createSeededRng(seedBigInt) {
  let state = BigInt.asUintN(64, BigInt(seedBigInt) || 1n);
  return {
    nextU32() {
      // SplitMix64 step -> deterministic 32-bit output.
      state = BigInt.asUintN(64, state + 0x9e3779b97f4a7c15n);
      let z = state;
      z = BigInt.asUintN(64, (z ^ (z >> 30n)) * 0xbf58476d1ce4e5b9n);
      z = BigInt.asUintN(64, (z ^ (z >> 27n)) * 0x94d049bb133111ebn);
      z = z ^ (z >> 31n);
      return Number(z & 0xffffffffn);
    },
  };
}

// UUIDv7 from the caller's instant (epoch ms) and the host RNG.
export function newUuidV7(host, instant) {
  const ms = BigInt(instant);
  const r1 = host.rng.nextU32();
  const r2 = host.rng.nextU32();
  const r3 = host.rng.nextU32();

  const bytes = new Uint8Array(16);
  bytes[0] = Number((ms >> 40n) & 0xffn);
  bytes[1] = Number((ms >> 32n) & 0xffn);
  bytes[2] = Number((ms >> 24n) & 0xffn);
  bytes[3] = Number((ms >> 16n) & 0xffn);
  bytes[4] = Number((ms >> 8n) & 0xffn);
  bytes[5] = Number(ms & 0xffn);
  bytes[6] = 0x70 | ((r1 >>> 24) & 0x0f);
  bytes[7] = (r1 >>> 16) & 0xff;
  bytes[8] = 0x80 | ((r1 >>> 8) & 0x3f);
  bytes[9] = r1 & 0xff;
  bytes[10] = (r2 >>> 24) & 0xff;
  bytes[11] = (r2 >>> 16) & 0xff;
  bytes[12] = (r2 >>> 8) & 0xff;
  bytes[13] = r2 & 0xff;
  bytes[14] = (r3 >>> 24) & 0xff;
  bytes[15] = (r3 >>> 16) & 0xff;

  const hex = Array.from(bytes, (b) => b.toString(16).padStart(2, "0")).join("");
  return `${hex.slice(0, 8)}-${hex.slice(8, 12)}-${hex.slice(12, 16)}-${hex.slice(16, 20)}-${hex.slice(20)}`;
}

export function idOf(val) {
  if (val && typeof val === "object" && typeof val.id === "string") {
    return val.id;
  }
  return val;
}

export function deepEq(a, b) {
  if (a === b) return true;
  if (a === null || b === null || a === undefined || b === undefined) return false;
  // Entity/Scope handle identity comparison against handle or Id<T> string.
  if (typeof a === "object" && typeof a.id === "string" && typeof b === "string") {
    return a.id === b;
  }
  if (typeof b === "object" && typeof b.id === "string" && typeof a === "string") {
    return b.id === a;
  }
  if (typeof a === "object" && typeof a.id === "string" && typeof b === "object" && typeof b.id === "string" && a.__noon_table === b.__noon_table && a.__noon_table !== undefined) {
    return a.id === b.id;
  }
  if (a instanceof NoonMap || b instanceof NoonMap) {
    if (!(a instanceof NoonMap && b instanceof NoonMap)) return false;
    return NoonMap.equal(a, b, deepEq);
  }
  if (a instanceof NoonRegexMatch || b instanceof NoonRegexMatch) {
    if (!(a instanceof NoonRegexMatch && b instanceof NoonRegexMatch)) return false;
    if (a.start !== b.start || a.end !== b.end || a.text !== b.text) return false;
    if (a._groups.length !== b._groups.length) return false;
    for (let i = 0; i < a._groups.length; i++) {
      if (a._groups[i] !== b._groups[i]) return false;
    }
    return true;
  }
  if (Array.isArray(a) && Array.isArray(b)) {
    if (a.length !== b.length) return false;
    for (let i = 0; i < a.length; i++) {
      if (!deepEq(a[i], b[i])) return false;
    }
    return true;
  }
  if (typeof a === "object" && typeof b === "object") {
    const ka = Object.keys(a);
    const kb = Object.keys(b);
    if (ka.length !== kb.length) return false;
    for (const k of ka) {
      if (!Object.prototype.hasOwnProperty.call(b, k) || !deepEq(a[k], b[k])) return false;
    }
    return true;
  }
  return false;
}

export function toS(val, enumNames = null) {
  if (enumNames && typeof val === "number") {
    return enumNames[val] ?? String(val);
  }
  if (typeof val === "number") {
    const c = floatCanon(val);
    return String(c);
  }
  if (typeof val === "boolean") return val ? "true" : "false";
  if (typeof val === "string") return val;
  if (val && typeof val === "object" && typeof val.id === "string") return val.id;
  return String(val);
}

const HTML_SPECIAL_RE = /[&<>"']/;
const HTML_SPECIAL_GLOBAL_RE = /[&<>"']/g;
const HTML_ENTITIES = { "&": "&amp;", "<": "&lt;", ">": "&gt;", '"': "&quot;", "'": "&#39;" };

function htmlEntity(ch) {
  return HTML_ENTITIES[ch];
}

export function escapeHtml(str) {
  const s = typeof str === "string" ? str : String(str);
  if (!HTML_SPECIAL_RE.test(s)) return s;
  return s.replace(HTML_SPECIAL_GLOBAL_RE, htmlEntity);
}

const TEXTAREA_SPECIAL_RE = /[&<>"'\r]/;
const TEXTAREA_SPECIAL_GLOBAL_RE = /[&<>"'\r]/g;

function textareaEntity(ch) {
  return ch === "\r" ? "&#13;" : HTML_ENTITIES[ch];
}

// A `textarea` value as markup: escaped, every CR as `&#13;`, and one extra
// line feed first when the value starts with one, so the HTML parser yields
// exactly the value.
export function escapeTextarea(str) {
  const s = str.charCodeAt(0) === 10 ? "\n" + str : str;
  if (!TEXTAREA_SPECIAL_RE.test(s)) return s;
  return s.replace(TEXTAREA_SPECIAL_GLOBAL_RE, textareaEntity);
}

// Decodes a route load in the wire shape by slice number, with the route's
// schema table `wire[snap.route]`: each row slice's columns become rows of
// its table (in slice order), each count slice's number and each `Query`
// slice's rows are stored under its derive key (built after the viewer
// tuple becomes the viewer row), and a `null` slot, a slice whose branch
// did not run, is skipped.
export function decodeSlices(wire, viewerOf, snap) {
  const tables = {};
  const aggregates = {};
  const querySlices = {};
  if (snap.status !== "ok") return { tables, aggregates, querySlices, viewer: null };
  const specs = wire[snap.route] ?? [];
  const viewer = viewerOf(snap.viewer ?? null);
  let keyed = false;
  for (let s = 0; s < specs.length; s++) {
    const spec = specs[s];
    if (spec.count || spec.query) {
      keyed = true;
      continue;
    }
    const cols = snap.slices[s];
    const n = cols[0].length;
    const rows = new Array(n);
    for (let i = 0; i < n; i++) rows[i] = spec.row(cols, i);
    tables[spec.table] = rows;
  }
  if (keyed) {
    const getRow = (table, id) => (tables[table] ?? []).find((r) => r.id === id) ?? null;
    for (let s = 0; s < specs.length; s++) {
      const spec = specs[s];
      const v = snap.slices[s];
      if (v === null || v === undefined) continue;
      if (spec.count) {
        aggregates[spec.count(snap.params, getRow, viewer)] = v;
      } else if (spec.query) {
        const n = v.length > 0 ? v[0].length : 0;
        const rows = new Array(n);
        for (let i = 0; i < n; i++) rows[i] = spec.row(v, i);
        querySlices[spec.query(snap.params, getRow, viewer)] = rows;
      }
    }
  }
  return { tables, aggregates, querySlices, viewer };
}

// The JSON text of a route load in the wire shape: the snapshot body and the
// SSR init payload.
export function snapshotJson(schemaVersion, path, snap) {
  return JSON.stringify({
    status: "ok",
    schema_version: schemaVersion,
    route: snap.route,
    path,
    params: snap.params,
    viewer: snap.viewer,
    slices: snap.slices,
  });
}

// The JSON text of the init payload of an SSR page whose route load was not
// found.
export function notFoundInitJson(schemaVersion, matched, path) {
  return JSON.stringify({
    status: "not_found",
    schema_version: schemaVersion,
    route: matched.name,
    path,
    params: matched.params,
  });
}

// Read access to a route load's slice rows for server rendering: rows by
// table in slice order, rows by id, the viewer, server-computed counts and
// `Query` slice rows, and client resources at their defaults. Client tags
// are empty and no action is pending. `memo` evaluates each derive instance
// once per render.
export class SliceReader {
  constructor(snap, resources, wire, viewerOf) {
    const d = decodeSlices(wire, viewerOf, snap);
    this.slices = d.tables;
    this.aggregates = d.aggregates;
    this.querySlices = d.querySlices;
    this.viewer = d.viewer;
    this.resources = resources;
    this.byId = new Map();
    this.memos = new Map();
  }

  getRows(table) {
    return this.slices[table] ?? [];
  }

  getRow(table, id) {
    let index = this.byId.get(table);
    if (!index) {
      index = new Map();
      for (const row of this.getRows(table)) index.set(row.id, row);
      this.byId.set(table, index);
    }
    return index.get(id) ?? null;
  }

  getViewer() {
    return this.viewer;
  }

  hasLocalTag() {
    return false;
  }

  isActionPending() {
    return false;
  }

  hasAggregate(key) {
    return Object.hasOwn(this.aggregates, key);
  }

  getAggregate(key) {
    return this.aggregates[key] ?? 0;
  }

  hasQuerySlice(key) {
    return Object.hasOwn(this.querySlices, key);
  }

  getQuerySlice(key) {
    return this.querySlices[key] ?? [];
  }

  memo(key, compute) {
    if (this.memos.has(key)) return this.memos.get(key);
    const value = compute();
    this.memos.set(key, value);
    return value;
  }
}

// The minimum Node version: `StatementSync.setReturnArrays` arrived in 22.16.
// Returns the refusal line for an older `version` (`process.versions.node`,
// with or without a leading `v`), or `null`.
export function nodeVersionError(version) {
  const v = String(version).startsWith("v") ? String(version).slice(1) : String(version);
  const m = /^(\d+)\.(\d+)/.exec(v);
  const major = m ? Number(m[1]) : 0;
  const minor = m ? Number(m[2]) : 0;
  if (major > 22 || (major === 22 && minor >= 16)) return null;
  return `error: Node 22.16 or newer is required (found \`v${v}\`); set \`NOON_NODE\` to a newer \`node\``;
}

const INIT_JSON_ESCAPES = {
  "<": "\\u003c",
  ">": "\\u003e",
  "&": "\\u0026",
  "\u2028": "\\u2028",
  "\u2029": "\\u2029",
};

// JSON text made safe inside a `<script>` element in one pass: `<`, `>`,
// `&`, U+2028, and U+2029 become `\uXXXX` escapes.
export function escapeInitJson(json) {
  return json.replace(/[<>&\u2028\u2029]/g, (c) => INIT_JSON_ESCAPES[c]);
}

function isAsciiWordCp(cp) {
  return (
    (cp >= 48 && cp <= 57) ||
    (cp >= 65 && cp <= 90) ||
    cp === 95 ||
    (cp >= 97 && cp <= 122)
  );
}

function checkRegexAssert(kind, cps, pos) {
  if (kind === 0) return pos === 0;
  if (kind === 1) return pos === cps.length;
  const before = pos > 0 && isAsciiWordCp(cps[pos - 1]);
  const after = pos < cps.length && isAsciiWordCp(cps[pos]);
  if (kind === 2) return before !== after;
  return before === after;
}

function matchRegexClass(neg, ranges, cp) {
  let lo = 0;
  let hi = (ranges.length >>> 1) - 1;
  let hit = false;
  while (lo <= hi) {
    const mid = (lo + hi) >>> 1;
    const rLo = ranges[mid * 2];
    const rHi = ranges[mid * 2 + 1];
    if (cp < rLo) {
      hi = mid - 1;
    } else if (cp > rHi) {
      lo = mid + 1;
    } else {
      hit = true;
      break;
    }
  }
  return neg ? !hit : hit;
}

function pikeMatch(prog, cps, startPos) {
  const groupCount = prog[0];
  const insts = prog[1];
  const numInsts = insts.length;
  const numSlots = (groupCount + 1) * 2;
  const visited = new Int32Array(numInsts);
  let gen = 0;

  function addThread(list, startPc, startSlots, pos, g) {
    const stack = [[startPc, startSlots]];
    while (stack.length > 0) {
      const top = stack.pop();
      const pc = top[0];
      const slots = top[1];
      if (visited[pc] === g) continue;
      visited[pc] = g;
      const inst = insts[pc];
      const op = inst[0];
      if (op === 5) {
        stack.push([inst[1], slots]);
      } else if (op === 6) {
        stack.push([inst[2], slots]);
        stack.push([inst[1], slots]);
      } else if (op === 4) {
        const ns = slots.slice();
        ns[inst[1]] = pos;
        stack.push([pc + 1, ns]);
      } else if (op === 3) {
        if (checkRegexAssert(inst[1], cps, pos)) {
          stack.push([pc + 1, slots]);
        }
      } else {
        list.push([pc, slots]);
      }
    }
  }

  let cur = [];
  let curGen = ++gen;
  let matched = null;

  for (let pos = startPos; pos <= cps.length; pos++) {
    if (matched === null) {
      const fresh = new Int32Array(numSlots);
      fresh.fill(-1);
      addThread(cur, 0, fresh, pos, curGen);
    }
    if (cur.length === 0) break;

    const next = [];
    const nextGen = ++gen;
    const hasChar = pos < cps.length;
    const cp = hasChar ? cps[pos] : -1;

    for (let i = 0; i < cur.length; i++) {
      const pc = cur[i][0];
      const slots = cur[i][1];
      const inst = insts[pc];
      const op = inst[0];
      if (op === 7) {
        matched = slots;
        break;
      }
      if (!hasChar) continue;
      if (op === 0) {
        if (cp === inst[1]) addThread(next, pc + 1, slots, pos + 1, nextGen);
      } else if (op === 1) {
        if (cp !== 10) addThread(next, pc + 1, slots, pos + 1, nextGen);
      } else if (op === 2) {
        if (matchRegexClass(inst[1] === 1, inst[2], cp)) {
          addThread(next, pc + 1, slots, pos + 1, nextGen);
        }
      }
    }

    cur = next;
    curGen = nextGen;
  }

  return matched;
}

export class NoonRegexMatch {
  constructor(text, start, end, groups) {
    this.text = text;
    this.start = start;
    this.end = end;
    this._groups = groups;
  }

  group(index) {
    if (!Number.isInteger(index) || index < 1 || index > this._groups.length) {
      return null;
    }
    return this._groups[index - 1];
  }
}

function buildRegexMatch(chars, slots, groupCount) {
  const start = slots[0];
  const end = slots[1];
  const text = chars.slice(start, end).join("");
  const groups = new Array(groupCount);
  for (let g = 1; g <= groupCount; g++) {
    const gs = slots[g * 2];
    const ge = slots[g * 2 + 1];
    groups[g - 1] = gs >= 0 && ge >= gs ? chars.slice(gs, ge).join("") : null;
  }
  return new NoonRegexMatch(text, start, end, groups);
}

function toCodePoints(chars) {
  const cps = new Int32Array(chars.length);
  for (let i = 0; i < chars.length; i++) {
    cps[i] = chars[i].codePointAt(0);
  }
  return cps;
}

export class NoonRegex {
  constructor(prog) {
    this._prog = prog;
  }

  test(text) {
    const chars = Array.from(text);
    const cps = toCodePoints(chars);
    return pikeMatch(this._prog, cps, 0) !== null;
  }

  find(text) {
    const chars = Array.from(text);
    const cps = toCodePoints(chars);
    const slots = pikeMatch(this._prog, cps, 0);
    return slots ? buildRegexMatch(chars, slots, this._prog[0]) : null;
  }

  findAll(text) {
    const chars = Array.from(text);
    const cps = toCodePoints(chars);
    const out = [];
    let pos = 0;
    while (pos <= cps.length) {
      const slots = pikeMatch(this._prog, cps, pos);
      if (!slots) break;
      const m = buildRegexMatch(chars, slots, this._prog[0]);
      out.push(m);
      pos = m.end > m.start ? m.end : m.start + 1;
    }
    return out;
  }

  replace(text, replacement) {
    const chars = Array.from(text);
    const cps = toCodePoints(chars);
    const parts = [];
    let lastEnd = 0;
    let pos = 0;
    while (pos <= cps.length) {
      const slots = pikeMatch(this._prog, cps, pos);
      if (!slots) break;
      const start = slots[0];
      const end = slots[1];
      if (start > lastEnd) {
        parts.push(chars.slice(lastEnd, start).join(""));
      }
      parts.push(replacement);
      lastEnd = end;
      pos = end > start ? end : start + 1;
    }
    if (lastEnd < chars.length) {
      parts.push(chars.slice(lastEnd).join(""));
    }
    return parts.join("");
  }
}

function asciiLowerCode(c) {
  return c >= 0x41 && c <= 0x5a ? c + 0x20 : c;
}

function hasPrefixAsciiCI(s, lowerPrefix) {
  if (s.length < lowerPrefix.length) return false;
  for (let i = 0; i < lowerPrefix.length; i++) {
    if (asciiLowerCode(s.charCodeAt(i)) !== lowerPrefix.charCodeAt(i)) return false;
  }
  return true;
}

function checkUrlAuthority(s, start) {
  let seen = false;
  for (let i = start; i < s.length; i++) {
    const c = s.charCodeAt(i);
    if (c === 0x2f || c === 0x3f || c === 0x23) return seen;
    if (c === 0x5c || c === 0x40) return false;
    seen = true;
  }
  return seen;
}

export function safeUrl(raw, kind) {
  if (typeof raw !== "string" || raw.length === 0) return false;
  if (kind !== "image" && kind !== "link") return false;
  for (let i = 0; i < raw.length; i++) {
    const c = raw.charCodeAt(i);
    if (c <= 0x20 || c === 0x7f) return false;
  }
  if (hasPrefixAsciiCI(raw, "https://")) return checkUrlAuthority(raw, 8);
  if (hasPrefixAsciiCI(raw, "http://")) return checkUrlAuthority(raw, 7);
  if (kind === "link") {
    return hasPrefixAsciiCI(raw, "mailto:") && raw.length > 7;
  }
  if (kind === "image") {
    if (raw.charCodeAt(0) !== 0x2f) return false;
    if (raw.length === 1) return true;
    const next = raw.charCodeAt(1);
    return next !== 0x2f && next !== 0x5c;
  }
  return false;
}

// The route URL codec (`src/query_codec.rs`, `proofs/Noon/QueryCodec.lean`):
// RFC 3986 percent-encoding, strict percent-decoding, kebab-case wire names,
// scalar wire forms, and a route's query parameters. A parameter type is
// "s" (`String`), "d" (`Id`, `Entity`, or `Scope`: a non-empty string), "i"
// (`Int`), "b" (`Bool`), or `{ e: [variant names], w: [wire names] }` (a unit
// `enum`, whose run-time value is its variant name). A query schema is a list
// of `{ n: name, t: type, o: isOption, d: default }`.
const QC_ENCODER = new TextEncoder();
const QC_DECODER = new TextDecoder("utf-8", { fatal: true });
const QC_HEX = "0123456789ABCDEF";
const QC_UNRESERVED_RE = /^[A-Za-z0-9\-_.~]*$/;
const QC_INT_RE = /^(0|-?[1-9][0-9]*)$/;

function qcUnreserved(b) {
  return (b >= 0x41 && b <= 0x5a) || (b >= 0x61 && b <= 0x7a) || (b >= 0x30 && b <= 0x39) ||
    b === 0x2d || b === 0x5f || b === 0x2e || b === 0x7e;
}

function qcHexVal(b) {
  if (b >= 0x30 && b <= 0x39) return b - 0x30;
  if (b >= 0x61 && b <= 0x66) return b - 0x57;
  if (b >= 0x41 && b <= 0x46) return b - 0x37;
  return -1;
}

// Percent-encodes UTF-8 bytes.
export function percentEncodeBytes(bytes) {
  let out = "";
  for (const b of bytes) {
    out += qcUnreserved(b) ? String.fromCharCode(b) : "%" + QC_HEX[b >> 4] + QC_HEX[b & 15];
  }
  return out;
}

// Percent-encodes the UTF-8 bytes of a well-formed string.
export function percentEncode(s) {
  if (QC_UNRESERVED_RE.test(s)) return s;
  if (!s.isWellFormed()) throw new NoonTrap("InvalidRoute");
  return percentEncodeBytes(QC_ENCODER.encode(s));
}

// Percent-decodes bytes into a strict UTF-8 string with no NUL, or null:
// `%XX` is its byte, `+` is a space when `plusSpace` holds, and every other
// byte stands for itself.
export function percentDecodeBytes(raw, plusSpace) {
  const out = new Uint8Array(raw.length);
  let n = 0;
  for (let i = 0; i < raw.length; ) {
    const b = raw[i];
    if (b === 0x25) {
      if (i + 2 >= raw.length) return null;
      const hi = qcHexVal(raw[i + 1]);
      const lo = qcHexVal(raw[i + 2]);
      if (hi < 0 || lo < 0) return null;
      out[n++] = (hi << 4) | lo;
      i += 3;
    } else {
      out[n++] = plusSpace && b === 0x2b ? 0x20 : b;
      i += 1;
    }
  }
  const bytes = out.subarray(0, n);
  if (bytes.includes(0)) return null;
  try {
    return QC_DECODER.decode(bytes);
  } catch {
    return null;
  }
}

// Percent-decodes a well-formed string (a query key or value when
// `plusSpace` holds, a path segment otherwise), or null.
export function percentDecode(s, plusSpace = true) {
  if (!s.isWellFormed()) return null;
  return percentDecodeBytes(QC_ENCODER.encode(s), plusSpace);
}

// The kebab-case wire name of a unit `enum` variant name.
export function toKebab(name) {
  let out = "";
  for (let i = 0; i < name.length; i++) {
    const c = name.charCodeAt(i);
    if (c >= 0x41 && c <= 0x5a) {
      const p = i > 0 ? name.charCodeAt(i - 1) : -1;
      if ((p >= 0x61 && p <= 0x7a) || (p >= 0x30 && p <= 0x39)) out += "-";
      out += String.fromCharCode(c + 32);
    } else {
      out += name[i];
    }
  }
  return out;
}

// Parses the decoded wire text of one scalar, or null.
export function parseScalar(t, text) {
  if (t === "s") return text;
  if (t === "d") return text.length > 0 ? text : null;
  if (t === "i") {
    if (text.length > 17 || !QC_INT_RE.test(text)) return null;
    const n = Number(text);
    return n >= MIN_SAFE_INT && n <= MAX_SAFE_INT ? n : null;
  }
  if (t === "b") return text === "true" ? true : text === "false" ? false : null;
  const i = t.w.indexOf(text);
  return i < 0 ? null : t.e[i];
}

// The wire text of one scalar value, before percent-encoding.
export function formatScalar(t, v) {
  if (t === "i") return String(v);
  if (t === "b") return v ? "true" : "false";
  if (typeof t === "object") return t.w[t.e.indexOf(v)];
  return idOf(v);
}

// The `[decoded key, raw value bytes]` pairs of raw query bytes.
function qcPairs(raw) {
  let start = raw.length > 0 && raw[0] === 0x3f ? 1 : 0;
  const pairs = [];
  for (let i = start; i <= raw.length; i++) {
    if (i < raw.length && raw[i] !== 0x26) continue;
    const seg = raw.subarray(start, i);
    start = i + 1;
    if (seg.length === 0) continue;
    const eq = seg.indexOf(0x3d);
    const k = percentDecodeBytes(eq < 0 ? seg : seg.subarray(0, eq), true);
    if (k !== null) pairs.push([k, eq < 0 ? seg.subarray(seg.length) : seg.subarray(eq + 1)]);
  }
  return pairs;
}

// Parses a route's query parameters from raw query bytes, in declared order:
// the first pair with a parameter's key, decoded and parsed, or its default.
export function parseQueryBytes(schema, raw) {
  const pairs = qcPairs(raw);
  return schema.map((p) => {
    const pair = pairs.find((kv) => kv[0] === p.n);
    if (pair === undefined) return p.d;
    const text = percentDecodeBytes(pair[1], true);
    if (text === null) return p.d;
    const v = parseScalar(p.t, text);
    return v === null ? p.d : v;
  });
}

// Parses a route's query parameters from a raw query string.
export function parseQuery(schema, raw) {
  if (!raw.isWellFormed()) return schema.map((p) => p.d);
  return parseQueryBytes(schema, QC_ENCODER.encode(raw));
}

// Formats a route's query parameter values in declared order, omitting each
// value equal to its default: "" or `?` and `&`-joined `name=value` pairs.
export function formatQuery(schema, vals) {
  const parts = [];
  for (let i = 0; i < schema.length; i++) {
    const p = schema[i];
    if (vals[i] === p.d) continue;
    parts.push(percentEncode(p.n) + "=" + percentEncode(formatScalar(p.t, vals[i])));
  }
  return parts.length === 0 ? "" : "?" + parts.join("&");
}

// The URL of a route: its path segments (static text, or a typed parameter
// `{ p: name, t: type }`) with `pathArgs` in order, then its query string.
// Traps `InvalidRoute` for a parameter segment that encodes to "", ".", or
// "..", or to `_noon` in the first position.
export function routeUrl(route, pathArgs, queryVals) {
  let path = "";
  let k = 0;
  for (let i = 0; i < route.segs.length; i++) {
    const s = route.segs[i];
    if (typeof s === "string") {
      path += "/" + percentEncode(s);
      continue;
    }
    const enc = percentEncode(formatScalar(s.t, pathArgs[k++]));
    if (enc === "" || enc === "." || enc === ".." || (i === 0 && enc === "_noon")) {
      throw new NoonTrap("InvalidRoute");
    }
    path += "/" + enc;
  }
  return (path === "" ? "/" : path) + formatQuery(route.query, queryVals);
}

const QC_TARGET_FORBIDDEN_RE = /[#\u0000-\u001f\u007f-\u009f]/;

// Matches a request target (path and query, exactly as received) against
// routes in specificity order. `{ badRequest: true }` for a target that does
// not start with a single `/`, is not well-formed, carries `#` or a control
// character, exceeds 2048 UTF-8 bytes, or has a path segment that does not
// decode or decodes to "." or ".."; null when the first segment is `_noon`,
// no route has the target's shape, or the first route with its shape has a
// typed segment that does not parse; otherwise the route's name, its
// parameters, and its canonical path and query.
export function matchRouteTable(routes, target) {
  if (
    typeof target !== "string" ||
    !target.startsWith("/") ||
    target.startsWith("//") ||
    !target.isWellFormed() ||
    QC_TARGET_FORBIDDEN_RE.test(target) ||
    QC_ENCODER.encode(target).length > 2048
  ) {
    return { badRequest: true };
  }
  const q = target.indexOf("?");
  const pathname = q < 0 ? target : target.slice(0, q);
  const rawQuery = q < 0 ? "" : target.slice(q + 1);
  const segs = [];
  for (const raw of pathname.split("/")) {
    if (raw === "") continue;
    const d = percentDecode(raw, false);
    if (d === null || d === "." || d === "..") return { badRequest: true };
    segs.push(d);
  }
  if (segs.length > 0 && segs[0] === "_noon") return null;
  const route = routes.find(
    (r) => r.segs.length === segs.length && r.segs.every((s, i) => typeof s !== "string" || s === segs[i])
  );
  if (route === undefined) return null;
  const params = {};
  let path = "";
  for (let i = 0; i < segs.length; i++) {
    const s = route.segs[i];
    if (typeof s === "string") {
      path += "/" + percentEncode(s);
      continue;
    }
    const v = parseScalar(s.t, segs[i]);
    if (v === null) return null;
    params[s.p] = v;
    path += "/" + percentEncode(formatScalar(s.t, v));
  }
  const vals = parseQuery(route.query, rawQuery);
  for (let i = 0; i < route.query.length; i++) params[route.query[i].n] = vals[i];
  return {
    name: route.name,
    params,
    canonicalPath: (path === "" ? "/" : path) + formatQuery(route.query, vals),
  };
}
