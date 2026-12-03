// Transaction memory for write routing: the change list
// (`[table, old, new, oldExtras, newExtras]`), the write log
// (`[sqlTable, assignedColumns | null]`), and the policy answers made in the
// transaction by key.
function __txNew() {
  return { changes: [], w: [], ans: new Map() };
}

// Records an answer: it reads `deps` (SQL table names) and the columns
// `cols` (`null` for every column) of its subject's table `subj`.
function __txAns(tx, key, ok, deps, subj, cols) {
  tx.ans.set(key, { ok, at: tx.w.length, deps, subj, cols });
}

// Whether a write in `tx.w[from..to)` can change answer `a`.
function __txHit(tx, a, from, to) {
  for (let i = from; i < to; i++) {
    const [t, cs] = tx.w[i];
    if (a.deps.includes(t)) return true;
    if (t === a.subj && (cs === null || a.cols === null || cs.some((c) => a.cols.includes(c)))) return true;
  }
  return false;
}

// The conjunction of the answers to `keys` as they are now, or with
// `before` as they were before the transaction wrote anything they read;
// `undefined` when one is not known.
function __txAll(tx, keys, before) {
  let ok = true;
  for (const k of keys) {
    const a = tx.ans.get(k);
    if (a === undefined) return undefined;
    if (before ? __txHit(tx, a, 0, a.at) : __txHit(tx, a, a.at, tx.w.length)) return undefined;
    ok = ok && a.ok;
  }
  return ok;
}

// Whether the transaction wrote one of `tables` (SQL names).
function __txWrote(tx, tables) {
  return tx.w.some(([t]) => tables.includes(t));
}

// An image with its tag and component presence flags.
function __withX(row, x) {
  if (x === null || x === undefined) return row;
  return Object.assign({}, row, x);
}

// Folds the change list per (table, id) in write order into one old and one
// final image each, with presence flags carried from the writes that know
// them. A row inserted and deleted in the same transaction leaves no change.
function __foldChanges(changes) {
  const by = new Map();
  const order = [];
  for (const [t, o, n, xo, xn] of changes) {
    const id = (n !== null ? n : o).id;
    const k = t + "\u0000" + id;
    const cur = by.get(k);
    if (cur === undefined) {
      by.set(k, { t, o, n, xo: Object.assign({}, xo), xn: Object.assign({}, xn) });
      order.push(k);
      continue;
    }
    if (xo) {
      for (const f of Object.keys(xo)) {
        if (!(f in cur.xo) && !(f in cur.xn)) cur.xo[f] = xo[f];
      }
    }
    const nx = Object.assign({}, xn);
    for (const f of Object.keys(cur.xn)) {
      if (!(f in nx)) nx[f] = cur.xn[f];
    }
    cur.n = n;
    cur.xn = nx;
  }
  const out = [];
  for (const k of order) {
    const c = by.get(k);
    if (c.o === null && c.n === null) continue;
    out.push([c.t, c.o === null ? null : __withX(c.o, c.xo), c.n === null ? null : __withX(c.n, c.xn)]);
  }
  return out;
}

// The reply body with its frames, viewer tuple, and route outcome after the
// body's own keys.
function __withReply(body, reply) {
  if (reply === null) return body;
  const out = Object.assign({}, body);
  if (reply.frames !== undefined && reply.frames.length > 0) out.frames = reply.frames;
  if (reply.viewer !== undefined) out.viewer = reply.viewer;
  if (reply.notFound) out.route = "not_found";
  return out;
}

// One slice instance's pending frame: rows to upsert and ids to remove by
// id, or a re-query.
function __acc() {
  return { up: new Map(), rm: new Set(), req: false };
}

function __accUp(a, img) {
  a.rm.delete(img.id);
  a.up.set(img.id, img);
}

function __accRm(a, id) {
  a.up.delete(id);
  a.rm.add(id);
}

// Whether two images agree on `cols`.
function __sameCols(o, n, cols) {
  for (const c of cols) {
    if (o[c] !== n[c]) return false;
  }
  return true;
}

// Columnar values of rows, one array per column.
function __columns(rows, ncols) {
  const out = [];
  for (let j = 0; j < ncols; j++) out.push([]);
  for (const r of rows) {
    for (let j = 0; j < ncols; j++) out[j].push(r[j]);
  }
  return out;
}

// The `u`/`r` frame of slice `s` instance `k`, or `null` when it is empty.
// `wire(img)` is an image's row in the slice's `wire:` order, or `null`
// when the row is not readable.
function __deltaFrame(s, k, a, ncols, wire) {
  const ids = [...a.up.keys()].sort(strCmp);
  const rows = [];
  for (const id of ids) {
    const r = wire(a.up.get(id));
    if (r !== null) rows.push(r);
  }
  const rm = [...a.rm].sort(strCmp);
  if (rows.length === 0 && rm.length === 0) return null;
  const f = { s, k };
  if (rows.length > 0) f.u = __columns(rows, ncols);
  if (rm.length > 0) f.r = rm;
  return f;
}
