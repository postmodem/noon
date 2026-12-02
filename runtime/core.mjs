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
