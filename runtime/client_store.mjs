// Client reactive store: snapshot-to-delta diffing, incremental derive engine with stats,
// viewer & pending-action state, client tags, client resources, and fine-grained DOM subscriptions.

import { strCmp } from "./core.mjs";

function structuralEq(a, b) {
  if (a === b) return true;
  if (a === null || b === null || typeof a !== "object" || typeof b !== "object") return false;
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
  constructor(initialResources = {}) {
    this._initialResources = initialResources;
    // Map<TableName, Map<id, rowObject>>
    this.tables = new Map();
    // Map<TagName, Set<id>>
    this.localTags = new Map();
    // Authenticated viewer (projected non-server User row or null)
    this.viewer = null;
    // Map<ActionName, number> in-flight RPC reference counts (owned by dispatchAction try/finally)
    this.pendingActions = new Map();
    // Pauses subscriber renders between session_changed resetAll() and navigate/applySnapshot
    this.awaitingSessionSync = false;
    // Client resources by name
    this.resources = {};
    for (const [k, v] of Object.entries(initialResources)) {
      this.resources[k] = { ...v };
    }
    // Registered incremental derives by key
    this.derives = new Map();
    this.deriveStatsByName = new Map();
    this.listeners = new Set();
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
    this.pendingActions.set(name, (this.pendingActions.get(name) ?? 0) + 1);
    this.notifyLocalChange();
  }

  endAction(name) {
    const prev = this.pendingActions.get(name) ?? 0;
    const next = prev > 1 ? prev - 1 : 0;
    if (next === 0) this.pendingActions.delete(name);
    else this.pendingActions.set(name, next);
    if (!this.awaitingSessionSync) {
      this.notifyLocalChange();
    }
  }

  // Hard sync-cache reset on session_changed (login, logout, account switch).
  // Leaves pendingActions and listeners intact, and pauses renders until navigate/applySnapshot.
  resetAll() {
    this.tables.clear();
    this.localTags.clear();
    this.derives.clear();
    this.viewer = null;
    this.resources = {};
    for (const [k, v] of Object.entries(this._initialResources)) {
      this.resources[k] = { ...v };
    }
    this.awaitingSessionSync = true;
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
      this.notifyLocalChange();
    }
  }

  removeLocalTag(tag, id) {
    const set = this.localTags.get(tag);
    if (set && set.delete(id)) {
      this.notifyLocalChange();
    }
  }

  clearLocalTag(tag) {
    const set = this.localTags.get(tag);
    if (set && set.size > 0) {
      set.clear();
      this.notifyLocalChange();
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
      this.notifyLocalChange();
    }
  }

  subscribe(fn) {
    this.listeners.add(fn);
    return () => this.listeners.delete(fn);
  }

  notify() {
    if (this.awaitingSessionSync) return;
    for (const fn of this.listeners) fn();
  }

  notifyLocalChange() {
    this.propagateDeltas(new Map(), true, false);
    this.notify();
  }

  // Applies a fresh snapshot (map of tableName -> array of row objects) and optional viewer,
  // computing exact row-level deltas and propagating incrementally through registered derives.
  applySnapshot(snapshotTables, viewer = undefined) {
    const tableDeltas = new Map();
    const nextTableNames = new Set(Object.keys(snapshotTables || {}));

    // Clear tables that were previously present but absent from the new snapshot.
    for (const [tableName, prevMap] of Array.from(this.tables.entries())) {
      if (!nextTableNames.has(tableName)) {
        const deltas = [];
        for (const [id, prev] of prevMap) {
          deltas.push({ op: "delete", id, oldRow: prev, newRow: null });
        }
        this.tables.delete(tableName);
        if (deltas.length > 0) {
          tableDeltas.set(tableName, deltas);
        }
      }
    }

    for (const [tableName, rows] of Object.entries(snapshotTables || {})) {
      const prevMap = this.tables.get(tableName) ?? new Map();
      const nextMap = new Map();
      const deltas = [];

      for (const row of rows) {
        const prev = prevMap.get(row.id);
        nextMap.set(row.id, row);
        if (!prev) {
          deltas.push({ op: "insert", id: row.id, oldRow: null, newRow: row });
        } else if (!structuralEq(prev, row)) {
          deltas.push({ op: "update", id: row.id, oldRow: prev, newRow: row });
        }
      }
      for (const [id, prev] of prevMap) {
        if (!nextMap.has(id)) {
          deltas.push({ op: "delete", id, oldRow: prev, newRow: null });
        }
      }

      this.tables.set(tableName, nextMap);
      if (deltas.length > 0) {
        tableDeltas.set(tableName, deltas);
      }
    }

    const viewerChanged = viewer !== undefined && !structuralEq(this.viewer, viewer);
    if (viewer !== undefined) {
      this.viewer = viewer;
    }
    this.awaitingSessionSync = false;

    this.propagateDeltas(tableDeltas, false, viewerChanged);
    this.notify();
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
      this.derives.set(key, node);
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
      this.derives.set(key, node);
    }
    return node.value;
  }

  propagateDeltas(tableDeltas, localChanged, viewerChanged = false) {
    // Evaluate registered derives in insertion (topological) order.
    const deriveDeltas = new Map();

    for (const node of this.derives.values()) {
      const stats = this.ensureStats(node.name);
      if (node.kind === "relational") {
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
              node.rows = nextRows;
              stats.recomputations += 1;
              stats.deltas += outDeltas.length;
              deriveDeltas.set(node.key, outDeltas);
            }
          } else if (!structuralEq(node.rows, nextRows)) {
            node.rows = nextRows;
            stats.recomputations += 1;
            stats.deltas += 1;
            deriveDeltas.set(node.key, [{ op: "update" }]);
          }
          continue;
        }

        if (!upstream || upstream.length === 0) {
          continue;
        }

        // Apply row-level filter & sort delta check so unaffected derives do ZERO work.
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
          // Maintain sorted list incrementally by applying only changed rows.
          const byId = new Map(node.rows.map((r) => [r.id, r]));
          for (const d of outDeltas) {
            if (d.op === "delete") byId.delete(d.id);
            else byId.set(d.id, d.newRow);
          }
          const nextRows = Array.from(byId.values());
          if (node.spec.compare) {
            nextRows.sort(node.spec.compare);
          }
          node.rows = nextRows;
          stats.recomputations += 1;
          stats.deltas += outDeltas.length;
          deriveDeltas.set(node.key, outDeltas);
        }
      } else if (node.kind === "compute") {
        const depChanged =
          (node.spec.usesLocal && localChanged) ||
          (node.spec.usesViewer && viewerChanged) ||
          node.spec.depKeys.some((dk) => (deriveDeltas.get(dk)?.length ?? 0) > 0);
        if (depChanged) {
          const nextVal = node.spec.compute(this);
          if (!structuralEq(node.value, nextVal)) {
            node.value = nextVal;
            stats.recomputations += 1;
            stats.deltas += 1;
            deriveDeltas.set(node.key, [{ op: "update" }]);
          }
        }
      }
    }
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
