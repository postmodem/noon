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

export function intAdd(a, b) {
  return intCheck(a + b);
}

export function intSub(a, b) {
  return intCheck(a - b);
}

export function intMul(a, b) {
  const big = BigInt(a) * BigInt(b);
  if (big < BigInt(MIN_SAFE_INT) || big > BigInt(MAX_SAFE_INT)) {
    throw new NoonTrap("IntOverflow");
  }
  const n = Number(big);
  return n === 0 ? 0 : n;
}

export function intDiv(a, b) {
  if (b === 0) throw new NoonTrap("DivByZero");
  const q = Math.trunc(a / b);
  return intCheck(q === 0 ? 0 : q);
}

export function intRem(a, b) {
  if (b === 0) throw new NoonTrap("DivByZero");
  const r = a % b;
  return intCheck(r === 0 ? 0 : r);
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
  const r = x >= 0 ? Math.floor(x + 0.5) : Math.ceil(x - 0.5);
  return intCheck(r === 0 ? 0 : r);
}

export function strLen(s) {
  let count = 0;
  for (const _ of s) count += 1;
  return count;
}

export function strSlice(s, start, end) {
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

export function strCmp(a, b) {
  const ca = Array.from(a);
  const cb = Array.from(b);
  const n = Math.min(ca.length, cb.length);
  for (let i = 0; i < n; i++) {
    const da = ca[i].codePointAt(0);
    const db = cb[i].codePointAt(0);
    if (da !== db) return da < db ? -1 : 1;
  }
  return ca.length < cb.length ? -1 : ca.length > cb.length ? 1 : 0;
}

export function strIndexOf(s, sub) {
  if (sub === "") return 0;
  const utf16Idx = s.indexOf(sub);
  if (utf16Idx < 0) return null;
  let count = 0;
  for (let i = 0; i < utf16Idx; ) {
    const cp = s.codePointAt(i);
    i += cp > 0xffff ? 2 : 1;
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
  return xs.length > 0 ? shareMap(xs[0]) : null;
}

export function listLast(xs) {
  return xs.length > 0 ? shareMap(xs[xs.length - 1]) : null;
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

export class NoonMap {
  constructor(keyKind, entriesMap = null, shared = false) {
    this._keyKind = keyKind;
    this._cmp = mapKeyCmp(keyKind);
    this._map = entriesMap ? entriesMap : new Map();
    this._shared = shared;
  }

  static empty(keyKind) {
    return new NoonMap(keyKind);
  }

  static fromEntries(keyKind, entries, shared = false) {
    const m = new Map();
    for (const [k, v] of entries) {
      m.set(k, v);
    }
    return new NoonMap(keyKind, m, shared);
  }

  set(k, v) {
    if (this._shared) {
      const next = new Map(this._map);
      next.set(k, v);
      return new NoonMap(this._keyKind, next, false);
    }
    this._map.set(k, v);
    return this;
  }

  remove(k) {
    if (this._shared) {
      if (!this._map.has(k)) return this;
      const next = new Map(this._map);
      next.delete(k);
      return new NoonMap(this._keyKind, next, false);
    }
    this._map.delete(k);
    return this;
  }

  get(k) {
    if (!this._map.has(k)) return null;
    const v = this._map.get(k);
    if (v instanceof NoonMap) v._shared = true;
    return v;
  }

  has(k) {
    return this._map.has(k);
  }

  get length() {
    return this._map.size;
  }

  keys() {
    return Array.from(this._map.keys()).sort(this._cmp);
  }

  values() {
    return this.keys().map((k) => {
      const v = this._map.get(k);
      if (v instanceof NoonMap) v._shared = true;
      return v;
    });
  }

  entries() {
    return this.keys().map((k) => {
      const v = this._map.get(k);
      if (v instanceof NoonMap) v._shared = true;
      return { key: k, value: v };
    });
  }

  toJSON() {
    return this.keys().map((k) => [k, this._map.get(k)]);
  }
}

export function shareMap(v) {
  if (v instanceof NoonMap) v._shared = true;
  return v;
}

export function groupBy(xs, keyKind, keyFn) {
  const m = new Map();
  for (let i = 0; i < xs.length; i++) {
    const item = xs[i];
    const k = keyFn(item);
    let bucket = m.get(k);
    if (!bucket) {
      bucket = [];
      m.set(k, bucket);
    }
    bucket.push(item);
  }
  return new NoonMap(keyKind, m, false);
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
      if (v instanceof NoonMap) {
        v._shared = true;
        return v;
      }
      const entries = [];
      for (const [k, val] of v) {
        entries.push([k, hydrateWireVal(val, spec.val)]);
      }
      return NoonMap.fromEntries(spec.key_kind, entries, true);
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
  const idx = B62.indexOf(ch);
  if (idx < 0) throw new NoonTrap("InvalidOrderKey");
  return idx;
}

export const OrderKey = {
  first() {
    return "V";
  },
  after(a) {
    if (typeof a !== "string" || a.length === 0) {
      throw new NoonTrap("InvalidOrderKey");
    }
    const last = b62Index(a[a.length - 1]);
    if (last + 1 < B62_LEN) {
      return a.slice(0, -1) + B62[Math.min(B62_LEN - 1, last + Math.max(1, Math.floor((B62_LEN - 1 - last) / 2)))];
    }
    return a + "V";
  },
  before(b) {
    if (typeof b !== "string" || b.length === 0) {
      throw new NoonTrap("InvalidOrderKey");
    }
    for (let i = b.length - 1; i >= 0; i--) {
      const d = b62Index(b[i]);
      if (d > 0) {
        const mid = Math.floor(d / 2);
        const prefix = b.slice(0, i) + B62[mid];
        if (strCmp(prefix, b) < 0) return prefix;
      }
    }
    throw new NoonTrap("InvalidOrderKeyRange");
  },
  between(a, b) {
    if (typeof a !== "string" || typeof b !== "string" || strCmp(a, b) >= 0) {
      throw new NoonTrap("InvalidOrderKeyRange", `OrderKey.between requires a < b (${a} >= ${b})`);
    }
    let prefix = "";
    let i = 0;
    while (true) {
      const da = i < a.length ? b62Index(a[i]) : 0;
      const db = i < b.length ? b62Index(b[i]) : B62_LEN;
      if (db - da > 1) {
        const mid = da + Math.floor((db - da) / 2);
        const cand = prefix + B62[mid];
        if (strCmp(a, cand) < 0 && strCmp(cand, b) < 0) {
          return cand;
        }
      }
      if (i < a.length) {
        prefix += a[i];
      } else {
        prefix += B62[0];
      }
      i += 1;
      if (i > 1024) throw new NoonTrap("InvalidOrderKeyRange");
    }
  },
};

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

export function newUuidV7(host) {
  const ms = BigInt(host.clock.now());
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
    if (a._map.size !== b._map.size) return false;
    for (const [k, v] of a._map) {
      if (!b._map.has(k) || !deepEq(v, b._map.get(k))) return false;
    }
    return true;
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

export function escapeHtml(str) {
  return String(str)
    .replaceAll("&", "&amp;")
    .replaceAll("<", "&lt;")
    .replaceAll(">", "&gt;")
    .replaceAll('"', "&quot;")
    .replaceAll("'", "&#39;");
}

export function escapeInitJson(obj) {
  return JSON.stringify(obj)
    .replaceAll("<", "\\u003c")
    .replaceAll(">", "\\u003e")
    .replaceAll("&", "\\u0026")
    .replaceAll("\u2028", "\\u2028")
    .replaceAll("\u2029", "\\u2029");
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
