// Client reactive store: slice instances updated by route loads and reply frames, incremental
// derive engine with stats, viewer & pending-action state, client tags, client resources,
// per-batch change sets flushed to the mounted route, and the client request queue.

import { NoonMap, NoonRegexMatch, strCmp } from "./core.mjs";

function structuralEq(a, b) {
  if (a === b) return true;
  if (a === null || b === null || typeof a !== "object" || typeof b !== "object") return false;
  if (a instanceof NoonMap || b instanceof NoonMap) {
    if (!(a instanceof NoonMap && b instanceof NoonMap)) return false;
    return NoonMap.equal(a, b, structuralEq);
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
  if (Array.isArray(a) !== Array.isArray(b)) return false;
  if (Array.isArray(a)) {
    if (a.length !== b.length) return false;
    for (let i = 0; i < a.length; i++) {
      if (!structuralEq(a[i], b[i])) return false;
    }
    return true;
  }
  const ka = Object.keys(a);
  const kb = Object.keys(b);
  if (ka.length !== kb.length) return false;
  for (const k of ka) {
    if (!Object.prototype.hasOwnProperty.call(b, k) || !structuralEq(a[k], b[k])) return false;
  }
  return true;
}

export class ClientStore {
  constructor(initialResources = {}, wire = {}, viewerOf = (v) => v) {
    this._initialResources = initialResources;
    // Schema tables of the wire: route -> slice number -> table and row builder or count key
    this.wire = wire;
    this.viewerOf = viewerOf;
    // Map<TableName, Map<id, rowObject>>: every row some slice instance holds
    this.tables = new Map();
    // Route and parameters of the current route load
    this.route = null;
    this.params = {};
    // Map<slice number, { table, key, rows: Map<id, rowObject> }>: one instance per row slice
    this.instances = new Map();
    // Map<AggregateKey, number> for server-computed scalar count slices
    this.aggregates = new Map();
    // Map<DeriveKey, rows> for server-computed `Query` slices (a page, distinct
    // tuples, or `EXISTS`-filtered rows), and the key each slot holds
    this.querySlices = new Map();
    this.querySlotKeys = new Map();
    // Map<TagName, Set<id>>
    this.localTags = new Map();
    // Authenticated viewer (projected non-server User row or null)
    this.viewer = null;
    // Map<ActionName, number> counts of queued calls whose results are not yet delivered
    this.pendingActions = new Map();
    // Holds flushes between session_changed resetAll() and the next route load
    this.awaitingSessionSync = false;
    // Client resources by name
    this.resources = {};
    for (const [k, v] of Object.entries(initialResources)) {
      this.resources[k] = { ...v };
    }
    // Registered incremental derives by key
    this.derives = new Map();
    this.deriveStatsByName = new Map();
    this.maxDerives = 256;
    this._deriveSeq = 0;
    // The change set of the current batch: `all` after a reset, `keys` of the
    // changed sources (`T:Table`, `D:Derive`, `G:Tag`, `R:Res`, `R:Res.field`,
    // `V`, `P:Action`, `Q`), client tag ids by tag, and relational derive row
    // arrays changed in place.
    this.changes = null;
    this.flushQueued = false;
    // Receives each flushed change set (the mounted route)
    this.onFlush = null;
  }

  // The change set of the current batch.
  change() {
    if (this.changes === null) {
      this.changes = { all: false, keys: new Set(), tags: new Map(), values: new Set() };
    }
    return this.changes;
  }

  touchTag(tag, id) {
    const ch = this.change();
    ch.keys.add("G:" + tag);
    ch.keys.add("Q");
    let ids = ch.tags.get(tag);
    if (!ids) ch.tags.set(tag, (ids = new Set()));
    ids.add(id);
  }

  // Ends the batch of a handler's synchronous part once it yields.
  scheduleFlush() {
    if (this.flushQueued) return;
    this.flushQueued = true;
    queueMicrotask(() => this.flush());
  }

  // Delivers the batch's changes once; held while a session change waits for
  // its route load.
  flush() {
    this.flushQueued = false;
    if (this.awaitingSessionSync || this.changes === null) return;
    const ch = this.changes;
    this.changes = null;
    this.onFlush?.(ch);
  }

  resetStepStats() {
    for (const st of this.deriveStatsByName.values()) {
      st.recomputations = 0;
      st.deltas = 0;
    }
  }

  getDeriveStats(name) {
    return this.deriveStatsByName.get(name) ?? { recomputations: 0, deltas: 0 };
  }

  ensureStats(name) {
    if (!this.deriveStatsByName.has(name)) {
      this.deriveStatsByName.set(name, { recomputations: 0, deltas: 0 });
    }
    return this.deriveStatsByName.get(name);
  }

  getViewer() {
    return this.viewer;
  }

  isActionPending(name) {
    return (this.pendingActions.get(name) ?? 0) > 0;
  }

  beginAction(name) {
    const prev = this.pendingActions.get(name) ?? 0;
    this.pendingActions.set(name, prev + 1);
    if (prev === 0) this.notifyLocalChange({ pending: name });
  }

  endAction(name) {
    const prev = this.pendingActions.get(name) ?? 0;
    const next = prev > 1 ? prev - 1 : 0;
    if (next === 0) this.pendingActions.delete(name);
    else this.pendingActions.set(name, next);
    if (prev > 0 && next === 0) this.notifyLocalChange({ pending: name });
  }

  // Hard sync-cache reset on session_changed (login, logout, account switch).
  // Leaves pendingActions intact; every view slot updates on the next route
  // load's flush.
  resetAll() {
    this.change().all = true;
    this.tables.clear();
    this.instances.clear();
    this.aggregates.clear();
    this.querySlices.clear();
    this.querySlotKeys.clear();
    this.localTags.clear();
    this.derives.clear();
    this.viewer = null;
    this.resources = {};
    for (const [k, v] of Object.entries(this._initialResources)) {
      this.resources[k] = { ...v };
    }
    this.awaitingSessionSync = true;
  }

  hasAggregate(key) {
    return this.aggregates.has(key);
  }

  getAggregate(key) {
    return this.aggregates.get(key) ?? 0;
  }

  hasQuerySlice(key) {
    return this.querySlices.has(key);
  }

  getQuerySlice(key) {
    return this.querySlices.get(key) ?? [];
  }

  getRow(table, id) {
    return this.tables.get(table)?.get(id) ?? null;
  }

  getRows(table) {
    const m = this.tables.get(table);
    return m ? Array.from(m.values()) : [];
  }

  hasLocalTag(tag, id) {
    return this.localTags.get(tag)?.has(id) ?? false;
  }

  addLocalTag(tag, id) {
    if (!this.localTags.has(tag)) this.localTags.set(tag, new Set());
    const set = this.localTags.get(tag);
    if (!set.has(id)) {
      set.add(id);
      this.touchTag(tag, id);
      this.notifyLocalChange({ tag });
    }
  }

  removeLocalTag(tag, id) {
    const set = this.localTags.get(tag);
    if (set && set.delete(id)) {
      this.touchTag(tag, id);
      this.notifyLocalChange({ tag });
    }
  }

  clearLocalTag(tag) {
    const set = this.localTags.get(tag);
    if (set && set.size > 0) {
      for (const id of set) this.touchTag(tag, id);
      set.clear();
      this.notifyLocalChange({ tag });
    }
  }

  getLocalTagIds(tag) {
    const set = this.localTags.get(tag);
    return set ? Array.from(set).sort(strCmp) : [];
  }

  setResourceField(resName, field, value) {
    if (!this.resources[resName]) this.resources[resName] = {};
    if (!structuralEq(this.resources[resName][field], value)) {
      this.resources[resName][field] = value;
      const ch = this.change();
      ch.keys.add("R:" + resName);
      ch.keys.add("R:" + resName + "." + field);
      this.notifyLocalChange({ resource: resName });
    }
  }

  // Records a client-side change (`{ tag }`, `{ resource }`, or `{ pending }`),
  // updates the derives that read it, and ends the batch when the handler's
  // synchronous part yields.
  notifyLocalChange(local) {
    if (local.pending !== undefined) this.change().keys.add("P:" + local.pending);
    this.propagateDeltas(new Map(), local, false);
    this.scheduleFlush();
  }

  // Applies a route load in the wire shape (a snapshot body or the init payload)
  // as one batch.
  applyWireSnapshot(snap) {
    return this.applyBatch([{ snapshot: snap }]);
  }

  // Applies, in order and as one batch, route loads (`{ snapshot }`) and reply
  // frame sets (`{ frames, viewer, route }`): `u` upserts rows by id, `r`
  // removes ids, and `all` replaces a slice instance's rows (or a `Query`
  // slice's rows); `n` sets a count; `viewer` replaces the viewer. A `null`
  // slot is a slice whose branch did not run. A table holds a row while any
  // slice instance holds it, and table, count, `Query` slice, and viewer
  // changes are computed from the resulting rows and flushed once. Returns
  // `{ notFound }`, true when a reply carried `route: "not_found"`.
  applyBatch(items) {
    const touched = new Map();
    const touch = (table, id) => {
      let set = touched.get(table);
      if (!set) touched.set(table, (set = new Set()));
      set.add(id);
    };
    const copied = new Set();
    const getRow = (table, id) => this.instanceRow(table, id);
    let snapshotApplied = false;
    let aggregatesReplaced = null;
    const aggregateSets = new Map();
    let queriesReplaced = null;
    const querySets = new Map();
    let viewer = undefined;
    let notFound = false;

    for (const item of items) {
      if (item.snapshot) {
        const snap = item.snapshot;
        for (const inst of this.instances.values()) {
          for (const id of inst.rows.keys()) touch(inst.table, id);
        }
        this.instances.clear();
        copied.clear();
        aggregateSets.clear();
        querySets.clear();
        this.route = snap.route ?? null;
        this.params = snap.params ?? {};
        // The viewer first: `Count` and `Query` keys may read it.
        viewer = this.viewerOf(snap.viewer ?? null);
        const specs = this.wire[this.route] ?? [];
        for (let i = 0; i < specs.length; i++) {
          const spec = specs[i];
          if (spec.count || spec.query) continue;
          const rows = decodeRows(spec, snap.slices[i]);
          this.instances.set(i + 1, { table: spec.table, key: undefined, rows });
          copied.add(i + 1);
          for (const id of rows.keys()) touch(spec.table, id);
        }
        aggregatesReplaced = new Map();
        queriesReplaced = new Map();
        this.querySlotKeys = new Map();
        for (let i = 0; i < specs.length; i++) {
          const v = snap.slices[i];
          if (v === null || v === undefined) continue;
          if (specs[i].count) {
            aggregatesReplaced.set(specs[i].count(this.params, getRow, viewer), v);
          } else if (specs[i].query) {
            const key = specs[i].query(this.params, getRow, viewer);
            queriesReplaced.set(key, decodeQueryRows(specs[i], v));
            this.querySlotKeys.set(i + 1, key);
          }
        }
        snapshotApplied = true;
        continue;
      }
      const specs = this.wire[this.route] ?? [];
      // The viewer a reply's keys read: the one it carries, else the current one.
      const keyViewer = Object.prototype.hasOwnProperty.call(item, "viewer")
        ? this.viewerOf(item.viewer)
        : viewer !== undefined
          ? viewer
          : this.viewer;
      for (const f of item.frames ?? []) {
        const spec = specs[f.s - 1];
        if (!spec) continue;
        if (spec.count) {
          aggregateSets.set(spec.count(this.params, getRow, keyViewer), f.n);
          continue;
        }
        if (spec.query) {
          const key = spec.query(this.params, getRow, keyViewer);
          const prev = this.querySlotKeys.get(f.s);
          if (prev !== undefined && prev !== key) querySets.set(prev, null);
          querySets.set(key, decodeQueryRows(spec, f.all));
          this.querySlotKeys.set(f.s, key);
          continue;
        }
        let inst = this.instances.get(f.s);
        if (f.all) {
          if (inst) for (const id of inst.rows.keys()) touch(spec.table, id);
          inst = { table: spec.table, key: f.k, rows: decodeRows(spec, f.all) };
          this.instances.set(f.s, inst);
          copied.add(f.s);
          for (const id of inst.rows.keys()) touch(spec.table, id);
          continue;
        }
        if (!inst) {
          inst = { table: spec.table, key: f.k, rows: new Map() };
          this.instances.set(f.s, inst);
          copied.add(f.s);
        } else if (!copied.has(f.s)) {
          inst = { table: inst.table, key: f.k, rows: new Map(inst.rows) };
          this.instances.set(f.s, inst);
          copied.add(f.s);
        }
        if (f.u) {
          for (const [id, row] of decodeRows(spec, f.u)) {
            inst.rows.set(id, row);
            touch(spec.table, id);
          }
        }
        if (f.r) {
          for (const id of f.r) {
            if (inst.rows.delete(id)) touch(spec.table, id);
          }
        }
      }
      if (Object.prototype.hasOwnProperty.call(item, "viewer")) viewer = this.viewerOf(item.viewer);
      if (item.route === "not_found") notFound = true;
    }

    const tableDeltas = new Map();
    for (const [table, ids] of touched) {
      let map = this.tables.get(table);
      if (!map) this.tables.set(table, (map = new Map()));
      const deltas = [];
      for (const id of ids) {
        const prev = map.get(id) ?? null;
        const next = this.instanceRow(table, id);
        if (next === null) {
          if (prev !== null) {
            map.delete(id);
            deltas.push({ op: "delete", id, oldRow: prev, newRow: null });
          }
        } else if (prev === null) {
          map.set(id, next);
          deltas.push({ op: "insert", id, oldRow: null, newRow: next });
        } else if (!structuralEq(prev, next)) {
          map.set(id, next);
          deltas.push({ op: "update", id, oldRow: prev, newRow: next });
        }
      }
      if (map.size === 0) this.tables.delete(table);
      if (deltas.length > 0) {
        tableDeltas.set(table, deltas);
        const keys = this.change().keys;
        keys.add("T:" + table);
        keys.add("Q");
      }
    }

    const aggregateDeltas = new Set();
    if (aggregatesReplaced !== null) {
      for (const [k, v] of aggregatesReplaced) {
        if (this.aggregates.get(k) !== v) aggregateDeltas.add(k);
      }
      for (const k of this.aggregates.keys()) {
        if (!aggregatesReplaced.has(k)) aggregateDeltas.add(k);
      }
      this.aggregates = aggregatesReplaced;
    }
    for (const [k, v] of aggregateSets) {
      if (this.aggregates.get(k) !== v) {
        this.aggregates.set(k, v);
        aggregateDeltas.add(k);
      }
    }

    // `Query` slice keys whose rows changed, compared structurally.
    const querySliceDeltas = new Set();
    if (queriesReplaced !== null) {
      for (const [k, rows] of queriesReplaced) {
        if (!this.querySlices.has(k) || !structuralEq(this.querySlices.get(k), rows)) {
          querySliceDeltas.add(k);
        }
      }
      for (const k of this.querySlices.keys()) {
        if (!queriesReplaced.has(k)) querySliceDeltas.add(k);
      }
      this.querySlices = queriesReplaced;
    }
    for (const [k, rows] of querySets) {
      if (rows === null) {
        if (this.querySlices.delete(k)) querySliceDeltas.add(k);
      } else if (!this.querySlices.has(k) || !structuralEq(this.querySlices.get(k), rows)) {
        this.querySlices.set(k, rows);
        querySliceDeltas.add(k);
      }
    }

    const viewerChanged = viewer !== undefined && !structuralEq(this.viewer, viewer);
    if (viewer !== undefined) this.viewer = viewer;
    if (viewerChanged) {
      this.change().keys.add("V");
      this.change().keys.add("Q");
    }
    if (snapshotApplied) this.awaitingSessionSync = false;

    this.propagateDeltas(tableDeltas, null, viewerChanged, aggregateDeltas, querySliceDeltas);
    this.flush();
    return { notFound };
  }

  _touchDerive(node) {
    this._deriveSeq += 1;
    node.lastUsed = this._deriveSeq;
  }

  // Registers a derive node under its key (`JSON.stringify([name, ...args])`),
  // recording its argument count in `node.params`.
  _registerDerive(key, node) {
    node.params = JSON.parse(key).length - 1;
    this._touchDerive(node);
    this.derives.set(key, node);
    this._evictOverflowDerives(key);
  }

  _collectDeriveDeps(node, out) {
    if (!node || !node.spec) return;
    const deps = [];
    if (node.spec.sourceDeriveKey) deps.push(node.spec.sourceDeriveKey);
    if (Array.isArray(node.spec.depKeys)) deps.push(...node.spec.depKeys);
    for (const dk of deps) {
      if (!out.has(dk)) {
        out.add(dk);
        this._collectDeriveDeps(this.derives.get(dk), out);
      }
    }
  }

  // Keeps the cache within `maxDerives`: evicts the least recently used
  // parameterized derive (`node.params > 0`) that `keepKey` does not depend
  // on; a derive with no parameters stays pinned.
  _evictOverflowDerives(keepKey) {
    while (this.derives.size > this.maxDerives) {
      const keep = new Set([keepKey]);
      this._collectDeriveDeps(this.derives.get(keepKey), keep);
      let victimKey = null;
      let victimSeq = Infinity;
      for (const [k, node] of this.derives) {
        if (!(node.params > 0) || keep.has(k)) continue;
        const seq = node.lastUsed ?? 0;
        if (seq < victimSeq) {
          victimSeq = seq;
          victimKey = k;
        }
      }
      if (victimKey === null) break;
      this.derives.delete(victimKey);
    }
  }

  // The row of `table` with `id` as the slice instances hold it, merged over
  // the instances in slice order, or null when no instance holds it.
  instanceRow(table, id) {
    let row = null;
    for (const inst of this.instances.values()) {
      if (inst.table !== table) continue;
      const r = inst.rows.get(id);
      if (r === undefined) continue;
      row = row === null ? r : { ...row, ...r };
    }
    return row;
  }

  evalAggregateDerive(name, key) {
    this.ensureStats(name);
    let node = this.derives.get(key);
    if (!node || node.kind !== "aggregate") {
      node = {
        kind: "aggregate",
        name,
        key,
        value: this.getAggregate(key),
      };
      this._registerDerive(key, node);
    } else {
      this._touchDerive(node);
    }
    return node.value;
  }

  // A query loaded as a `Query` slice: its rows as the server computed them
  // (the row or `null` with `isFirst`); `[]` for a key no slice loaded. The
  // node follows the slice's rows in place as reply frames change them.
  evalQuerySliceDerive(name, key, isFirst, isTuple) {
    this.ensureStats(name);
    let node = this.derives.get(key);
    if (!node || node.kind !== "query_slice") {
      node = {
        kind: "query_slice",
        name,
        key,
        first: isFirst,
        tuple: isTuple,
        rows: this.getQuerySlice(key).slice(),
      };
      this._registerDerive(key, node);
    } else {
      this._touchDerive(node);
    }
    return isFirst ? (node.rows[0] ?? null) : node.rows;
  }

  evalRelationalCountDerive(name, key, spec) {
    this.ensureStats(name);
    let node = this.derives.get(key);
    if (!node || node.kind !== "relational_count") {
      let count = 0;
      for (const r of spec.fetchSource(this)) {
        if (spec.matches(r, this)) count += 1;
      }
      node = {
        kind: "relational_count",
        name,
        key,
        spec,
        count,
      };
      this._registerDerive(key, node);
    } else {
      this._touchDerive(node);
    }
    return node.count;
  }

  // Registers or retrieves an incremental relational derive over a table or upstream derive.
  evalRelationalDerive(name, key, spec) {
    this.ensureStats(name);
    let node = this.derives.get(key);
    if (!node) {
      const initialRows = spec.computeFull(this);
      node = {
        kind: "relational",
        name,
        key,
        spec,
        rows: initialRows,
        lastDeltas: [],
      };
      this._registerDerive(key, node);
    } else {
      this._touchDerive(node);
    }
    return node.rows;
  }

  evalComputeDerive(name, key, spec) {
    this.ensureStats(name);
    let node = this.derives.get(key);
    if (!node) {
      const value = spec.compute(this);
      node = {
        kind: "compute",
        name,
        key,
        spec,
        value,
      };
      this._registerDerive(key, node);
    } else {
      this._touchDerive(node);
    }
    return node.value;
  }

  // Updates every registered derive in registration (topological) order from
  // table changes, a client-side change (`local`), a viewer change, server
  // count changes, and `Query` slice changes, recording each changed derive in
  // the change set.
  propagateDeltas(
    tableDeltas,
    local,
    viewerChanged = false,
    aggregateDeltas = new Set(),
    querySliceDeltas = new Set(),
  ) {
    const deriveDeltas = new Map();
    const changedNames = new Set();
    const localChanged = local !== null;
    const changed = (node, deltas) => {
      deriveDeltas.set(node.key, deltas);
      changedNames.add(node.name);
      const ch = this.change();
      ch.keys.add("D:" + node.name);
      if (Array.isArray(node.rows)) ch.values.add(node.rows);
    };

    for (const node of this.derives.values()) {
      const stats = this.ensureStats(node.name);
      if (node.kind === "query_slice") {
        if (querySliceDeltas.has(node.key)) {
          const nextRows = this.getQuerySlice(node.key);
          const outDeltas =
            node.tuple || node.first
              ? structuralEq(node.rows, nextRows)
                ? []
                : [{ op: "update" }]
              : diffRowArrays(node.rows, nextRows);
          if (outDeltas.length > 0) {
            replaceRows(node, nextRows.slice());
            stats.recomputations += 1;
            stats.deltas += outDeltas.length;
            changed(node, outDeltas);
          }
        }
      } else if (node.kind === "aggregate") {
        if (aggregateDeltas.has(node.key)) {
          const nextVal = this.getAggregate(node.key);
          if (nextVal !== node.value) {
            node.value = nextVal;
            stats.recomputations += 1;
            stats.deltas += 1;
            changed(node, [{ op: "update" }]);
          }
        }
      } else if (node.kind === "relational_count") {
        if ((node.spec.usesLocal && localChanged) || (node.spec.usesViewer && viewerChanged)) {
          let nextCount = 0;
          for (const r of node.spec.fetchSource(this)) {
            if (node.spec.matches(r, this)) nextCount += 1;
          }
          if (nextCount !== node.count) {
            node.count = nextCount;
            stats.recomputations += 1;
            stats.deltas += 1;
            changed(node, [{ op: "update" }]);
          }
          continue;
        }
        let upstream = null;
        if (node.spec.sourceTable) {
          upstream = tableDeltas.get(node.spec.sourceTable) ?? [];
        } else if (node.spec.sourceDeriveKey) {
          upstream = deriveDeltas.get(node.spec.sourceDeriveKey) ?? [];
        }
        if (!upstream || upstream.length === 0) {
          continue;
        }
        let delta = 0;
        let touched = 0;
        for (const d of upstream) {
          const oldMatch = d.oldRow !== null && node.spec.matches(d.oldRow, this);
          const newMatch = d.newRow !== null && node.spec.matches(d.newRow, this);
          if (!oldMatch && newMatch) {
            delta += 1;
            touched += 1;
          } else if (oldMatch && !newMatch) {
            delta -= 1;
            touched += 1;
          }
        }
        if (delta !== 0) {
          node.count += delta;
          stats.recomputations += 1;
          stats.deltas += touched;
          changed(node, [{ op: "update" }]);
        }
      } else if (node.kind === "relational") {
        let upstream = null;
        if (node.spec.sourceTable) {
          upstream = tableDeltas.get(node.spec.sourceTable) ?? [];
        } else if (node.spec.sourceDeriveKey) {
          upstream = deriveDeltas.get(node.spec.sourceDeriveKey) ?? [];
        }

        const extraTableChanged = Array.isArray(node.spec.extraTables)
          ? node.spec.extraTables.some((t) => (tableDeltas.get(t)?.length ?? 0) > 0)
          : false;
        const anyUpstreamChanged =
          (upstream && upstream.length > 0) || extraTableChanged;

        if (
          (node.spec.usesLocal && localChanged) ||
          (node.spec.usesViewer && viewerChanged) ||
          (node.spec.fullRecompute && anyUpstreamChanged)
        ) {
          const nextRows = node.spec.computeFull(this);
          if (Array.isArray(nextRows) && Array.isArray(node.rows) && !node.spec.noIdRows) {
            const outDeltas = diffRowArrays(node.rows, nextRows);
            if (outDeltas.length > 0) {
              replaceRows(node, nextRows);
              stats.recomputations += 1;
              stats.deltas += outDeltas.length;
              changed(node, outDeltas);
            }
          } else if (!structuralEq(node.rows, nextRows)) {
            replaceRows(node, nextRows);
            stats.recomputations += 1;
            stats.deltas += 1;
            changed(node, [{ op: "update" }]);
          }
          continue;
        }

        if (!upstream || upstream.length === 0) {
          continue;
        }

        // Row-level filter: a derive that no changed row matches does no work.
        const outDeltas = [];
        for (const d of upstream) {
          const oldMatch = d.oldRow !== null && node.spec.matches(d.oldRow, this);
          const newMatch = d.newRow !== null && node.spec.matches(d.newRow, this);
          if (!oldMatch && !newMatch) {
            continue;
          }
          if (!oldMatch && newMatch) {
            outDeltas.push({ op: "insert", id: d.id, oldRow: null, newRow: d.newRow });
          } else if (oldMatch && !newMatch) {
            outDeltas.push({ op: "delete", id: d.id, oldRow: d.oldRow, newRow: null });
          } else {
            outDeltas.push({ op: "update", id: d.id, oldRow: d.oldRow, newRow: d.newRow });
          }
        }

        if (outDeltas.length > 0) {
          const cmp = node.spec.compare ?? compareIds;
          for (const d of outDeltas) applySorted(node.rows, d, cmp);
          stats.recomputations += 1;
          stats.deltas += outDeltas.length;
          changed(node, outDeltas);
        }
      } else if (node.kind === "compute") {
        if (computeSourceChanged(node.spec, tableDeltas, changedNames, deriveDeltas, local, viewerChanged)) {
          const nextVal = node.spec.compute(this);
          if (!structuralEq(node.value, nextVal)) {
            node.value = nextVal;
            stats.recomputations += 1;
            stats.deltas += 1;
            changed(node, [{ op: "update" }]);
          }
        }
      }
    }
  }
}

// Whether a compute derive reads a source that changed: `spec.sources` names
// the derives, tables, client tags, and resources it reads, and whether it
// reads the viewer.
function computeSourceChanged(spec, tableDeltas, changedNames, deriveDeltas, local, viewerChanged) {
  const src = spec.sources;
  if (!src) {
    return (
      (spec.usesLocal && local !== null) ||
      (spec.usesViewer && viewerChanged) ||
      spec.depKeys.some((dk) => (deriveDeltas.get(dk)?.length ?? 0) > 0)
    );
  }
  if (src.viewer && viewerChanged) return true;
  if (src.derives.some((d) => changedNames.has(d))) return true;
  if (src.tables.some((t) => tableDeltas.has(t))) return true;
  if (local !== null) {
    if (local.tag !== undefined && src.tags.includes(local.tag)) return true;
    if (local.resource !== undefined && src.resources.includes(local.resource)) return true;
  }
  return false;
}

function compareIds(a, b) {
  return strCmp(a.id, b.id);
}

// The index of `row` in `rows`, sorted by `cmp`, or -1.
function sortedFind(rows, row, cmp) {
  let lo = 0;
  let hi = rows.length;
  while (lo < hi) {
    const mid = (lo + hi) >> 1;
    const c = cmp(rows[mid], row);
    if (c === 0) {
      return rows[mid].id === row.id ? mid : rows.findIndex((r) => r.id === row.id);
    }
    if (c < 0) lo = mid + 1;
    else hi = mid;
  }
  return rows.findIndex((r) => r.id === row.id);
}

// The index at which `row` keeps `rows` sorted by `cmp`.
function sortedInsertAt(rows, row, cmp) {
  let lo = 0;
  let hi = rows.length;
  while (lo < hi) {
    const mid = (lo + hi) >> 1;
    if (cmp(rows[mid], row) < 0) lo = mid + 1;
    else hi = mid;
  }
  return lo;
}

// Applies one row change to a sorted row array in place: one binary search
// and one splice, or a replacement in place when an update keeps its position.
function applySorted(rows, d, cmp) {
  if (d.op === "insert") {
    rows.splice(sortedInsertAt(rows, d.newRow, cmp), 0, d.newRow);
    return;
  }
  const i = sortedFind(rows, d.oldRow, cmp);
  if (d.op === "delete") {
    if (i >= 0) rows.splice(i, 1);
    return;
  }
  if (
    i >= 0 &&
    (i === 0 || cmp(rows[i - 1], d.newRow) < 0) &&
    (i === rows.length - 1 || cmp(d.newRow, rows[i + 1]) < 0)
  ) {
    rows[i] = d.newRow;
    return;
  }
  if (i >= 0) rows.splice(i, 1);
  rows.splice(sortedInsertAt(rows, d.newRow, cmp), 0, d.newRow);
}

// Replaces a relational derive's rows, keeping the array in place so a value
// a handler read before an `await` holds the current rows after it.
function replaceRows(node, nextRows) {
  if (Array.isArray(node.rows) && Array.isArray(nextRows) && node.rows !== nextRows) {
    node.rows.length = 0;
    for (const r of nextRows) node.rows.push(r);
  } else {
    node.rows = nextRows;
  }
}

function diffRowArrays(prevRows, nextRows) {
  const prevMap = new Map(prevRows.map((r) => [r.id, r]));
  const nextMap = new Map(nextRows.map((r) => [r.id, r]));
  const deltas = [];
  for (const r of nextRows) {
    const p = prevMap.get(r.id);
    if (!p) deltas.push({ op: "insert", id: r.id, oldRow: null, newRow: r });
    else if (!structuralEq(p, r)) deltas.push({ op: "update", id: r.id, oldRow: p, newRow: r });
  }
  for (const r of prevRows) {
    if (!nextMap.has(r.id)) deltas.push({ op: "delete", id: r.id, oldRow: r, newRow: null });
  }
  if (deltas.length === 0 && prevRows.length === nextRows.length) {
    for (let i = 0; i < prevRows.length; i++) {
      if (prevRows[i].id !== nextRows[i].id) {
        deltas.push({ op: "reorder", id: nextRows[i].id, oldRow: prevRows[i], newRow: nextRows[i] });
        break;
      }
    }
  }
  return deltas;
}

// Rows of a row slice, by id, from its columns in the slice's `wire:` order.
function decodeRows(spec, cols) {
  const rows = new Map();
  const n = cols && cols.length > 0 ? cols[0].length : 0;
  for (let i = 0; i < n; i++) {
    const row = spec.row(cols, i);
    rows.set(row.id, row);
  }
  return rows;
}

// Rows of a `Query` slice in slice order, from its columns in the slice's
// `wire:` order.
function decodeQueryRows(spec, cols) {
  const n = cols && cols.length > 0 ? cols[0].length : 0;
  const rows = new Array(n);
  for (let i = 0; i < n; i++) rows[i] = spec.row(cols, i);
  return rows;
}

// One client's request queue. Mutations (`run`), server actions (`call`),
// snapshot loads, and navigations are served in the order they are queued, one
// at a time. A reply's frames are applied when it arrives with nothing else
// queued; otherwise they are held, and every held frame set is applied, in
// arrival order, in one batch when the queue drains. `transport` performs the
// requests: `mutate(envelope)`, `action(envelope)`, and `snapshot(path)`
// return the parsed reply, `navigate(path)` loads a route and returns
// `{ status, redirects }`, `notFound()` mounts the route's `not_found` block,
// and `reload()` reloads the page after a schema mismatch.
export class ClientSession {
  constructor(store, transport, opts) {
    this.store = store;
    this.transport = transport;
    // Rejection value of a canceled `call`
    this.cancel = opts.cancel;
    this.schemaVersion = opts.schemaVersion;
    // The current route path, sent in envelopes; null before any route load
    this.path = opts.path ?? null;
    this.newClientId = opts.newClientId;
    this.clientId = opts.clientId ?? this.newClientId();
    this.nextMutationId = 1;
    // Serves the queue on its own after each enqueue (browser)
    this.autoServe = opts.autoServe === true;
    this.serving = false;
    this.queue = [];
    this.inFlight = null;
    // Frame sets of replies that arrived while more requests were queued
    this.held = [];
    // Calls whose replies arrived and that resolve when the queue drains
    this.waiters = [];
    // Advances on page loads outside the queue; replies to older requests are ignored
    this.generation = 0;
  }

  // `run`: queues the mutation and returns at once.
  run(mutation, args) {
    this.enqueue({ kind: "mutation", mutation, args, overrides: {}, done: null });
  }

  // `call`: queues the server action and resolves with its value once its
  // reply's frames are applied. It rejects with the cancel value when the
  // action fails or a navigation discards its frames. `Name.pending?` holds
  // from here until then.
  call(action, args) {
    const store = this.store;
    store.beginAction(action);
    return new Promise((resolve, reject) => {
      this.enqueue({ kind: "action", action, args, store, call: { resolve, reject }, done: null });
    });
  }

  // `navigate`: queues a route load that runs after every earlier request's reply.
  navigate(path) {
    this.enqueue({ kind: "navigate", path, done: null });
  }

  // A mutation with envelope overrides; resolves with the reply when it arrives.
  mutateRaw(mutation, args, overrides) {
    return new Promise((done) => {
      this.enqueue({ kind: "mutation", mutation, args, overrides, done });
    });
  }

  // A server action; resolves with the reply when it arrives.
  actionRaw(action, args) {
    return new Promise((done) => {
      this.enqueue({ kind: "action", action, args, store: this.store, call: null, done });
    });
  }

  // A snapshot load of the current route; resolves with `{ status, redirects }`.
  loadSnapshot() {
    return new Promise((done) => {
      this.enqueue({ kind: "snapshot", done });
    });
  }

  enqueue(item) {
    this.queue.push(item);
    if (this.autoServe) this.serve();
  }

  // Serves queued requests until the queue is empty.
  serve() {
    if (this.serving) return;
    this.serving = true;
    queueMicrotask(async () => {
      try {
        while (this.queue.length > 0) {
          try {
            await this.serveNext();
          } catch (err) {
            console.error(err);
          }
        }
      } finally {
        this.serving = false;
      }
    });
  }

  // Sends the next queued request and processes its reply; false when the
  // queue is empty or a request is in flight.
  async serveNext() {
    if (this.inFlight !== null || this.queue.length === 0) return false;
    const item = this.queue.shift();
    this.inFlight = item;
    try {
      await this.process(item);
    } catch (err) {
      this.fail(item);
      throw err;
    } finally {
      this.inFlight = null;
    }
    return true;
  }

  async process(item) {
    const gen = this.generation;
    if (item.kind === "mutation") {
      const o = item.overrides;
      const data = await this.transport.mutate({
        client_id: o.client_id ?? this.clientId,
        mutation_id: o.mutation_id ?? this.nextMutationId++,
        schema_version: o.schema_version ?? this.schemaVersion,
        path: this.path,
        mutation: item.mutation,
        args: item.args,
      });
      if (gen === this.generation) {
        if (data.status === "schema_mismatch") this.transport.reload?.();
        this.arrive(data.status === "ok" ? data : null, null);
        if (data.status === "ok" && data.resync === true) {
          this.enqueue({ kind: "snapshot", done: null });
        }
      }
      item.done?.(data);
      return;
    }
    if (item.kind === "action") {
      const data = await this.transport.action({
        schema_version: this.schemaVersion,
        path: this.path,
        action: item.action,
        args: item.args,
      });
      if (gen !== this.generation || data.status !== "ok") {
        const done = item.done;
        item.done = null;
        this.fail(item);
        if (gen === this.generation) {
          if (data.status === "schema_mismatch") this.transport.reload?.();
          this.arrive(null, null);
        }
        done?.(data);
        return;
      }
      const sessionChanged = data.session_changed === true;
      if (sessionChanged) {
        this.store.resetAll();
        this.held = [];
        this.clientId = this.newClientId();
        this.nextMutationId = 1;
      }
      this.arrive(sessionChanged ? null : data, item.call ? { item, value: data.value } : null);
      if (sessionChanged) this.enqueue({ kind: "snapshot", done: null });
      item.done?.(data);
      return;
    }
    if (item.kind === "snapshot") {
      // A navigation queued behind the load replaces the route anyway.
      if (this.path === null || this.queue.some((i) => i.kind === "navigate")) {
        item.done?.(null);
        return;
      }
      const data = await this.transport.snapshot(this.path);
      if (gen !== this.generation) {
        item.done?.(null);
        return;
      }
      if (data.status === "redirect" && data.location) {
        const r = await this.load(data.location);
        item.done?.({ status: r.status, redirects: [data.location, ...r.redirects] });
        return;
      }
      if (data.status === "ok") {
        this.arrive({ snapshot: data }, null);
      } else {
        this.held = [];
        this.store.awaitingSessionSync = false;
        this.transport.notFound();
        this.arrive(null, null);
      }
      item.done?.({ status: data.status, redirects: [] });
      return;
    }
    const r = await this.load(item.path);
    item.done?.(r);
  }

  // Records a reply: its frame set is held, with the call waiting on it. When
  // nothing else is queued, every held frame set is applied in one batch and
  // the waiting calls resolve.
  arrive(frameSet, waiter) {
    if (frameSet !== null && carriesFrames(frameSet)) this.held.push(frameSet);
    if (waiter !== null) this.waiters.push(waiter);
    if (this.queue.length > 0) return;
    const sets = this.held.splice(0);
    const waiters = this.waiters.splice(0);
    if (sets.length > 0 && this.store.applyBatch(sets).notFound) this.transport.notFound();
    for (const w of waiters) {
      w.item.store.endAction(w.item.action);
      w.item.call.resolve(w.value);
    }
  }

  // Leaves the current route for `path`: held frames are discarded and the
  // calls waiting on them are canceled.
  async load(path) {
    this.held = [];
    for (const w of this.waiters.splice(0)) this.fail(w.item);
    return this.transport.navigate(path);
  }

  // A page load outside the queue: queued requests are dropped, held frames
  // discarded, waiting calls canceled, and replies to requests in flight ignored.
  reset(store, path) {
    for (const item of this.queue.splice(0)) this.fail(item);
    this.held = [];
    for (const w of this.waiters.splice(0)) this.fail(w.item);
    this.generation += 1;
    this.store = store;
    this.path = path;
  }

  // Ends a request that gets no reply to act on: a call is canceled.
  fail(item) {
    if (item.call) {
      const call = item.call;
      item.call = null;
      item.store.endAction(item.action);
      call.reject(this.cancel);
    }
    if (item.done) {
      const done = item.done;
      item.done = null;
      done(null);
    }
  }
}

// Whether a reply or route load changes the store when applied.
function carriesFrames(set) {
  return (
    set.snapshot !== undefined ||
    (Array.isArray(set.frames) && set.frames.length > 0) ||
    Object.prototype.hasOwnProperty.call(set, "viewer") ||
    set.route === "not_found"
  );
}
