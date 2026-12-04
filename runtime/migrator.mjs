// Fail-closed SQLite migration executor, 12-step table rebuilds, WAL-safe backups,
// checksum verification, and PRAGMA-based live structural drift detection.

import fs from "node:fs";
import {
  bootstrapSystemTables,
  getDbMeta,
  hasTable,
  isEmptyDb,
  setDbMeta,
} from "./server_host.mjs";
import { asciiUpper, strTrim } from "./core.mjs";

const IGNORED_CATALOG_TABLES = new Set(["noon_meta", "noon_migrations"]);

function qIdent(name) {
  return `"${String(name).replaceAll('"', '""')}"`;
}

function unquoteIdent(name) {
  const s = strTrim(String(name ?? ""));
  if (s.startsWith('"') && s.endsWith('"')) {
    return s.slice(1, -1).replaceAll('""', '"');
  }
  if (s.startsWith("`") && s.endsWith("`")) {
    return s.slice(1, -1).replaceAll("``", "`");
  }
  return s;
}

function parseTableEnumChecks(createSql) {
  const out = new Map();
  if (!createSql) return out;
  const re = /CHECK\s*\(\s*["`]?([A-Za-z0-9_]+)["`]?\s+IN\s*\(([^)]+)\)\s*\)/gi;
  let m;
  while ((m = re.exec(createSql)) !== null) {
    const col = m[1];
    const body = m[2];
    const variants = [];
    const vre = /'((?:[^']|'')*)'/g;
    let vm;
    while ((vm = vre.exec(body)) !== null) {
      variants.push(vm[1].replaceAll("''", "'"));
    }
    if (variants.length > 0) {
      variants.sort();
      out.set(col, variants);
    }
  }
  return out;
}

function parseTableCheckKinds(createSql) {
  const out = new Map();
  if (!createSql) return out;
  const boolRe = /CHECK\s*\(\s*["`]?([A-Za-z0-9_]+)["`]?\s+IN\s*\(\s*0\s*,\s*1\s*\)\s*\)/gi;
  let m;
  while ((m = boolRe.exec(createSql)) !== null) {
    out.set(m[1], "bool");
  }
  const intRangeRe =
    /CHECK\s*\(\s*["`]?([A-Za-z0-9_]+)["`]?\s*>=\s*-9007199254740991\s+AND\s+["`]?([A-Za-z0-9_]+)["`]?\s*<=\s*9007199254740991\s*\)/gi;
  while ((m = intRangeRe.exec(createSql)) !== null) {
    if (m[1] === m[2]) out.set(m[1], "safe_int");
  }
  const intBetweenRe =
    /CHECK\s*\(\s*["`]?([A-Za-z0-9_]+)["`]?\s+BETWEEN\s+-9007199254740991\s+AND\s+9007199254740991\s*\)/gi;
  while ((m = intBetweenRe.exec(createSql)) !== null) {
    out.set(m[1], "safe_int");
  }
  return out;
}

function isStrictTableSql(createSql) {
  if (!createSql) return false;
  const trimmed = strTrim(createSql).replace(/;+\s*$/, "");
  return /\bSTRICT\s*$/i.test(trimmed);
}

/**
 * Inspects the live SQLite catalog and compares it structurally against an expected
 * compiler-embedded `CatalogSnapshot`. Ignores column order and SQL whitespace/quoting.
 */
export function verifyCatalogDrift(sql, expectedCatalog) {
  const rawTables = sql.all(
    "SELECT name, sql FROM sqlite_schema WHERE type = 'table' AND name NOT LIKE 'sqlite_%' ORDER BY name"
  );
  const liveMap = new Map();
  for (const row of rawTables) {
    if (IGNORED_CATALOG_TABLES.has(row.name)) continue;
    liveMap.set(row.name, row.sql || "");
  }

  const expectedTables = expectedCatalog.tables || {};

  // Check missing or extra tables.
  for (const tname of Object.keys(expectedTables).sort()) {
    if (!liveMap.has(tname)) {
      throw new Error(`database schema drift detected on table \`${tname}\`: missing table`);
    }
  }
  for (const tname of liveMap.keys()) {
    if (!Object.prototype.hasOwnProperty.call(expectedTables, tname)) {
      throw new Error(`database schema drift detected on table \`${tname}\`: unexpected extra table`);
    }
  }

  // Per-table structural comparison.
  for (const tname of Object.keys(expectedTables).sort()) {
    const exp = expectedTables[tname];
    const createSql = liveMap.get(tname);
    if (!isStrictTableSql(createSql)) {
      throw new Error(`database schema drift detected on table \`${tname}\`: table is not STRICT`);
    }

    // 1. Columns (map by name; column order ignored).
    const liveCols = new Map();
    for (const c of sql.all(`PRAGMA table_info(${qIdent(tname)})`)) {
      liveCols.set(c.name, {
        type: asciiUpper(String(c.type || "")),
        notnull: Number(c.notnull) !== 0,
        pk: Number(c.pk) !== 0,
      });
    }
    const liveEnumChecks = parseTableEnumChecks(createSql);
    const liveCheckKinds = parseTableCheckKinds(createSql);

    for (const [cname, ec] of Object.entries(exp.columns)) {
      const lc = liveCols.get(cname);
      if (!lc) {
        throw new Error(
          `database schema drift detected on table \`${tname}\`: missing column \`${cname}\``
        );
      }
      if (lc.type !== ec.sqlite_type) {
        throw new Error(
          `database schema drift detected on table \`${tname}\`: column \`${cname}\` type is \`${lc.type}\`, expected \`${ec.sqlite_type}\``
        );
      }
      if (lc.pk !== ec.pk) {
        throw new Error(
          `database schema drift detected on table \`${tname}\`: column \`${cname}\` primary key flag mismatch`
        );
      }
      if (!ec.pk && lc.notnull !== ec.notnull) {
        throw new Error(
          `database schema drift detected on table \`${tname}\`: column \`${cname}\` nullability mismatch`
        );
      }
      if (ec.enum_variants) {
        const lv = liveEnumChecks.get(cname);
        const expectedSorted = [...ec.enum_variants].sort();
        if (
          !lv ||
          lv.length !== expectedSorted.length ||
          lv.some((v, i) => v !== expectedSorted[i])
        ) {
          throw new Error(
            `database schema drift detected on table \`${tname}\`: column \`${cname}\` enum CHECK constraint mismatch`
          );
        }
      }
      if (ec.check_kind && liveCheckKinds.get(cname) !== ec.check_kind) {
        throw new Error(
          `database schema drift detected on table \`${tname}\`: column \`${cname}\` CHECK constraint mismatch`
        );
      }
    }
    for (const cname of liveCols.keys()) {
      if (!Object.prototype.hasOwnProperty.call(exp.columns, cname)) {
        throw new Error(
          `database schema drift detected on table \`${tname}\`: unexpected extra column \`${cname}\``
        );
      }
    }

    // 2. Non-autoindex indexes (map by index name; column order within each index preserved).
    const liveIdxs = new Map();
    for (const idx of sql.all(`PRAGMA index_list(${qIdent(tname)})`)) {
      if (idx.origin === "u") {
        throw new Error(
          `database schema drift detected on table \`${tname}\`: unexpected inline UNIQUE constraint \`${idx.name}\``
        );
      }
      if (idx.origin === "pk" || String(idx.name).startsWith("sqlite_autoindex_")) {
        continue;
      }
      const cols = sql
        .all(`PRAGMA index_info(${qIdent(idx.name)})`)
        .sort((a, b) => Number(a.seqno) - Number(b.seqno))
        .map((c) => c.name);
      liveIdxs.set(idx.name, { unique: Number(idx.unique) !== 0, columns: cols });
    }
    for (const [iname, ei] of Object.entries(exp.indexes)) {
      const li = liveIdxs.get(iname);
      if (!li) {
        throw new Error(
          `database schema drift detected on table \`${tname}\`: missing index \`${iname}\``
        );
      }
      if (
        li.unique !== ei.unique ||
        li.columns.length !== ei.columns.length ||
        li.columns.some((c, i) => c !== ei.columns[i])
      ) {
        throw new Error(
          `database schema drift detected on table \`${tname}\`: index \`${iname}\` definition mismatch`
        );
      }
    }
    for (const iname of liveIdxs.keys()) {
      if (!Object.prototype.hasOwnProperty.call(exp.indexes, iname)) {
        throw new Error(
          `database schema drift detected on table \`${tname}\`: unexpected extra index \`${iname}\``
        );
      }
    }

    // 3. Foreign keys (set of unquoted `(from, target, to, on_delete)` tuples).
    const liveFks = new Set();
    for (const fk of sql.all(`PRAGMA foreign_key_list(${qIdent(tname)})`)) {
      const key = `${unquoteIdent(fk.from)}|${unquoteIdent(fk.table)}|${unquoteIdent(fk.to)}|${asciiUpper(String(fk.on_delete || ""))}`;
      liveFks.add(key);
    }
    const expFks = new Set();
    for (const fk of exp.fks) {
      const key = `${fk.from_col}|${fk.target_table}|${fk.to_col}|${asciiUpper(String(fk.on_delete))}`;
      expFks.add(key);
    }
    for (const k of expFks) {
      if (!liveFks.has(k)) {
        throw new Error(
          `database schema drift detected on table \`${tname}\`: missing foreign key \`${k}\``
        );
      }
    }
    for (const k of liveFks) {
      if (!expFks.has(k)) {
        throw new Error(
          `database schema drift detected on table \`${tname}\`: unexpected extra foreign key \`${k}\``
        );
      }
    }
  }
}

/**
 * Runs §2.5.1 pre-flight checks (empty detection, mode/env consistency, ledger & checksum
 * integrity, and live structural drift check). Returns state summary.
 */
export function preflightCheck(host, app, opts = {}) {
  const empty = isEmptyDb(host.sql.raw);
  if (empty) {
    return {
      empty: true,
      env: opts.env ?? "dev",
      mode: app.hasMigrations ? "migrated" : "direct",
      schema_version: null,
      applied: [],
      pending: app.hasMigrations ? [...app.migrations] : [],
    };
  }

  const meta = getDbMeta(host.sql.raw);
  if (!meta) {
    throw new Error(
      "database has existing tables without `noon_meta`; initialize a fresh database or run `noon migrate baseline <file> --db <path>`"
    );
  }
  if (meta.env === "prod" && opts.env === "dev") {
    throw new Error("cannot downgrade production database to dev");
  }
  if (meta.mode === "direct" && app.hasMigrations) {
    const first = app.migrations[0];
    const firstLabel = first ? `${first.version}_${first.name}` : "0001_...";
    throw new Error(
      `database is in \`direct\` mode; run \`noon migrate baseline <file> --db <path>\` to adopt \`${firstLabel}\``
    );
  }
  if (meta.mode === "migrated" && !app.hasMigrations) {
    throw new Error(
      "database is managed by migrations (`mode = migrated`), but no `migrations/` directory was loaded; pass `--migrations DIR`"
    );
  }

  if (meta.mode === "direct") {
    if (meta.schema_version !== app.schemaVersion) {
      throw new Error(
        `database schema_version \`${meta.schema_version}\` does not match compiled \`${app.schemaVersion}\``
      );
    }
    verifyCatalogDrift(host.sql.raw, app.expectedDirectCatalog);
    return {
      empty: false,
      env: meta.env || "dev",
      mode: "direct",
      schema_version: meta.schema_version,
      applied: [],
      pending: [],
    };
  }

  // Migrated mode: verify `noon_migrations` ledger & checksums.
  if (!hasTable(host.sql.raw, "noon_migrations")) {
    throw new Error(
      "database is in `migrated` mode but `noon_migrations` table is missing"
    );
  }
  const rows = host.sql.raw.all(
    "SELECT version, name, checksum, target_schema_version, applied_at, status FROM noon_migrations ORDER BY version ASC"
  );
  for (const r of rows) {
    if (r.status === "failed") {
      throw new Error(
        `migration \`${r.version}_${r.name}\` is recorded with status \`failed\`; resolve before continuing`
      );
    }
  }
  if (rows.length > app.migrations.length) {
    const extra = rows[app.migrations.length];
    throw new Error(
      `database is ahead of compiled migrations (applied \`${extra.version}_${extra.name}\` not found in binary)`
    );
  }
  for (let i = 0; i < rows.length; i++) {
    const r = rows[i];
    const m = app.migrations[i];
    if (r.version !== m.version || r.name !== m.name) {
      throw new Error(
        `migration history mismatch at position ${i + 1}: db has \`${r.version}_${r.name}\`, compiled has \`${m.version}_${m.name}\``
      );
    }
    if (r.checksum !== m.checksum) {
      throw new Error(
        `migration \`${m.version}_${m.name}\` checksum mismatch (db: ${r.checksum.slice(0, 8)}, compiled: ${m.checksum.slice(0, 8)})`
      );
    }
  }

  const lastApplied = rows.length > 0 ? app.migrations[rows.length - 1] : null;
  if (lastApplied) {
    if (meta.schema_version !== lastApplied.targetSchemaVersion) {
      throw new Error(
        `database schema_version \`${meta.schema_version}\` does not match last applied migration \`${lastApplied.version}_${lastApplied.name}\` (\`${lastApplied.targetSchemaVersion}\`)`
      );
    }
    verifyCatalogDrift(host.sql.raw, lastApplied.targetCatalog);
  }

  return {
    empty: false,
    env: meta.env || "dev",
    mode: "migrated",
    schema_version: meta.schema_version || null,
    applied: rows.map((r) => ({
      version: r.version,
      name: r.name,
      checksum: r.checksum,
      target_schema_version: r.target_schema_version,
      applied_at: r.applied_at,
    })),
    pending: app.migrations.slice(rows.length),
  };
}

function formatUtcStamp(ms) {
  const d = new Date(ms);
  const pad2 = (n) => String(n).padStart(2, "0");
  return `${d.getUTCFullYear()}${pad2(d.getUTCMonth() + 1)}${pad2(d.getUTCDate())}T${pad2(d.getUTCHours())}${pad2(d.getUTCMinutes())}${pad2(d.getUTCSeconds())}Z`;
}

function resolveParams(host, paramKinds) {
  if (!paramKinds || paramKinds.length === 0) return [];
  return paramKinds.map((k) => {
    if (k === "clock_now") return host.instant;
    return null;
  });
}

function createPreMigrationBackup(host, dbPath, firstPendingVersion) {
  const stamp = formatUtcStamp(host.instant);
  const basePath = `${dbPath}.pre-${firstPendingVersion}-${stamp}.bak.db`;
  let candidate = basePath;
  let suffix = 1;
  while (fs.existsSync(candidate)) {
    candidate = `${dbPath}.pre-${firstPendingVersion}-${stamp}-${suffix}.bak.db`;
    suffix += 1;
  }
  host.sql.raw.run("VACUUM INTO ?", [candidate]);
  return candidate;
}

async function applySingleMigration(host, mig, envValue) {
  const now = host.instant;

  if (mig.hasPasswordBackfill) {
    // Sole-step async Password.hash backfill: hash before opening BEGIN IMMEDIATE.
    let txOpen = false;
    function ensureTx() {
      if (txOpen) return;
      host.sql.raw.exec("BEGIN IMMEDIATE;");
      txOpen = true;
    }
    try {
      for (const step of mig.steps) {
        if (step.kind === "backfill") {
          await step.fn(rawHost(host), { ensureTx, markAwait: () => {} });
        }
      }
      ensureTx();
      host.sql.raw.run(
        "INSERT INTO noon_migrations(version, name, checksum, target_schema_version, applied_at, status) VALUES (?, ?, ?, ?, ?, 'applied')",
        [mig.version, mig.name, mig.checksum, mig.targetSchemaVersion, now]
      );
      setDbMeta(host.sql.raw, "schema_version", mig.targetSchemaVersion);
      setDbMeta(host.sql.raw, "mode", "migrated");
      if (envValue) setDbMeta(host.sql.raw, "env", envValue);
      host.sql.raw.run("DELETE FROM noon_clients;");
      host.sql.raw.exec("COMMIT;");
      txOpen = false;
    } catch (err) {
      if (txOpen) {
        try {
          host.sql.raw.exec("ROLLBACK;");
        } catch {}
      }
      throw err;
    }
    return;
  }

  if (mig.hasRebuild) {
    // SQLite 12-step rebuild: disable foreign_keys OUTSIDE transaction and assert 0!
    host.sql.raw.exec("PRAGMA foreign_keys = OFF;");
    const fkOff = Number(host.sql.raw.get("PRAGMA foreign_keys;").foreign_keys);
    if (fkOff !== 0) {
      throw new Error("failed to disable PRAGMA foreign_keys before 12-step table rebuild");
    }
    let txOpen = false;
    try {
      host.sql.raw.exec("BEGIN IMMEDIATE;");
      txOpen = true;
      for (const step of mig.steps) {
        await executeStepInTx(host, step);
      }
      const fkErrors = host.sql.raw.all("PRAGMA foreign_key_check;");
      if (fkErrors.length > 0) {
        const first = fkErrors[0];
        throw new Error(
          `foreign_key_check failed after migration \`${mig.version}_${mig.name}\` on table \`${first.table}\` (rowid ${first.rowid}, parent \`${first.parent}\`, fkid ${first.fkid})`
        );
      }
      host.sql.raw.run(
        "INSERT INTO noon_migrations(version, name, checksum, target_schema_version, applied_at, status) VALUES (?, ?, ?, ?, ?, 'applied')",
        [mig.version, mig.name, mig.checksum, mig.targetSchemaVersion, now]
      );
      setDbMeta(host.sql.raw, "schema_version", mig.targetSchemaVersion);
      setDbMeta(host.sql.raw, "mode", "migrated");
      if (envValue) setDbMeta(host.sql.raw, "env", envValue);
      host.sql.raw.run("DELETE FROM noon_clients;");
      host.sql.raw.exec("COMMIT;");
      txOpen = false;
    } catch (err) {
      if (txOpen) {
        try {
          host.sql.raw.exec("ROLLBACK;");
        } catch {}
      }
      throw err;
    } finally {
      host.sql.raw.exec("PRAGMA foreign_keys = ON;");
    }
    return;
  }

  // Standard non-rebuild migration: PRAGMA foreign_keys stays ON throughout BEGIN IMMEDIATE..COMMIT.
  let txOpen = false;
  try {
    host.sql.raw.exec("BEGIN IMMEDIATE;");
    txOpen = true;
    for (const step of mig.steps) {
      await executeStepInTx(host, step);
    }
    host.sql.raw.run(
      "INSERT INTO noon_migrations(version, name, checksum, target_schema_version, applied_at, status) VALUES (?, ?, ?, ?, ?, 'applied')",
      [mig.version, mig.name, mig.checksum, mig.targetSchemaVersion, now]
    );
    setDbMeta(host.sql.raw, "schema_version", mig.targetSchemaVersion);
    setDbMeta(host.sql.raw, "mode", "migrated");
    if (envValue) setDbMeta(host.sql.raw, "env", envValue);
    host.sql.raw.run("DELETE FROM noon_clients;");
    host.sql.raw.exec("COMMIT;");
    txOpen = false;
  } catch (err) {
    if (txOpen) {
      try {
        host.sql.raw.exec("ROLLBACK;");
      } catch {}
    }
    throw err;
  }
}

/**
 * Thrown when a `fill:` or `using:` guard query finds a row whose evaluation traps.
 * `migrateUp` completes the message with the migration name.
 */
export class MigrationTrapError extends Error {
  constructor(guard, rowId, trap) {
    super(`\`${trap}\` in \`${guard.clause}:\` for \`${guard.table}.${guard.column}\` (row \`${rowId}\`)`);
    this.migrationTrap = true;
    this.trap = trap;
    this.clause = guard.clause;
    this.table = guard.table;
    this.column = guard.column;
    this.rowId = rowId;
    this.migration = null;
  }
}

// The host a backfill body runs against: its `sql` takes statement text,
// since backfills run against intermediate schemas.
function rawHost(host) {
  return Object.create(host, { sql: { value: host.sql.raw } });
}

function runTrapGuard(host, guard) {
  if (!guard) return;
  const row = host.sql.raw.get(guard.sql);
  if (!row) return;
  const [rowId, trap] = Object.values(row);
  throw new MigrationTrapError(guard, rowId, trap);
}

async function executeStepInTx(host, step) {
  if (step.kind === "sql") {
    for (const stmt of step.statements) {
      runTrapGuard(host, stmt.guard);
      const params = resolveParams(host, stmt.params);
      if (params.length > 0) {
        host.sql.raw.run(stmt.sql, params);
      } else {
        host.sql.raw.exec(stmt.sql);
      }
    }
  } else if (step.kind === "rebuild") {
    host.sql.raw.exec(step.createNewSql);
    runTrapGuard(host, step.insertSelect.guard);
    const insParams = resolveParams(host, step.insertSelect.params);
    if (insParams.length > 0) {
      host.sql.raw.run(step.insertSelect.sql, insParams);
    } else {
      host.sql.raw.exec(step.insertSelect.sql);
    }
    host.sql.raw.exec(step.dropOldSql);
    host.sql.raw.exec(step.renameNewSql);
    for (const idxSql of step.recreateIndexesSql) {
      host.sql.raw.exec(idxSql);
    }
  } else if (step.kind === "backfill") {
    await step.fn(rawHost(host), { ensureTx: () => {}, markAwait: () => {} });
  }
}

export function formatMigrationSqlLines(mig) {
  const lines = [];
  for (const step of mig.steps) {
    if (step.kind === "sql") {
      for (const stmt of step.statements) {
        if (stmt.guard) lines.push(stmt.guard.sql);
        lines.push(stmt.displaySql);
      }
    } else if (step.kind === "rebuild") {
      lines.push(`-- 12-step rebuild: ${step.sqlTable}`);
      lines.push(step.createNewSql);
      if (step.insertSelect.guard) lines.push(step.insertSelect.guard.sql);
      lines.push(step.insertSelect.displaySql);
      lines.push(step.dropOldSql);
      lines.push(step.renameNewSql);
      for (const idxSql of step.recreateIndexesSql) {
        lines.push(idxSql);
      }
    } else if (step.kind === "backfill") {
      lines.push(`-- backfill: ${step.fnName}${step.usesPassword ? " (Password.hash)" : ""}`);
    }
  }
  return lines;
}

/**
 * Registers the SQL functions that lowered `fill:` and `using:` expressions call:
 * `noon_trim(x)` is `.trim`, and `noon_lower(x)` / `noon_upper(x)` are `.to_lower` /
 * `.to_upper` over the app's case table (present when a migration calls them).
 * Each maps `NULL` to `NULL`.
 */
function registerMigrationFunctions(host, app) {
  const opts = { deterministic: true, directOnly: true };
  host.db.function("noon_trim", opts, (s) => (s === null ? null : strTrim(s)));
  const table = app.migrationCaseTable;
  if (table) {
    host.db.function("noon_lower", opts, (s) => (s === null ? null : table.lower(s)));
    host.db.function("noon_upper", opts, (s) => (s === null ? null : table.upper(s)));
  }
}

export async function migrateUp(host, app, dbPath, opts = {}) {
  if (!app.hasMigrations) {
    throw new Error("no `migrations/` directory was loaded; pass `--migrations DIR`");
  }
  const state = preflightCheck(host, app, { env: opts.env });
  let pending = state.pending;

  if (opts.toVersion) {
    const idx = app.migrations.findIndex((m) => m.version === opts.toVersion);
    if (idx < 0) {
      throw new Error(`unknown migration version \`${opts.toVersion}\``);
    }
    const appliedCount = state.applied.length;
    if (idx + 1 < appliedCount) {
      throw new Error(
        `cannot migrate backwards to \`${opts.toVersion}\` (already at \`${state.applied[appliedCount - 1].version}\`)`
      );
    }
    pending = app.migrations.slice(appliedCount, idx + 1);
  }

  if (pending.length === 0) {
    if (state.empty) {
      bootstrapSystemTables(host.sql.raw);
      setDbMeta(host.sql.raw, "env", opts.env ?? "dev");
      setDbMeta(host.sql.raw, "mode", "migrated");
      setDbMeta(host.sql.raw, "schema_version", app.schemaVersion);
    } else if (opts.env === "prod" && state.env !== "prod") {
      // Allow explicit dev -> prod promotion when requested on an up-to-date DB.
      setDbMeta(host.sql.raw, "env", "prod");
    }
    return {
      applied: [],
      backup_path: null,
      schema_version: state.schema_version || app.schemaVersion,
    };
  }

  // One instant for the whole run: backups, `applied_at`, and backfills.
  host = Object.create(host, { instant: { value: host.clock.now() } });
  registerMigrationFunctions(host, app);

  // Destructive gate on populated databases (never blocks brand-new empty DBs).
  if (!state.empty && !opts.allowDestructive) {
    const destructive = pending.filter((m) => m.risk === "destructive");
    if (destructive.length > 0) {
      const names = destructive.map((m) => `\`${m.version}_${m.name}\``).join(", ");
      throw new Error(
        `refusing to apply destructive migration(s) (${names}) without \`--allow-destructive\``
      );
    }
  }

  // Pre-migration WAL-safe backup before rebuilds or destructive drops on populated file DBs.
  let backupPath = null;
  const needsBackup =
    !state.empty &&
    !opts.noBackup &&
    dbPath &&
    dbPath !== ":memory:" &&
    pending.some((m) => m.risk === "destructive" || m.hasRebuild);
  if (needsBackup) {
    backupPath = createPreMigrationBackup(host, dbPath, pending[0].version);
  }

  // Bootstrap system tables before applying migrations.
  bootstrapSystemTables(host.sql.raw);

  const envToWrite = state.empty
    ? opts.env ?? "dev"
    : opts.env === "prod"
      ? "prod"
      : null;

  const applied = [];
  for (const mig of pending) {
    try {
      await applySingleMigration(host, mig, envToWrite);
    } catch (err) {
      if (err instanceof MigrationTrapError) {
        err.migration = `${mig.version}_${mig.name}`;
        err.message = `migration \`${err.migration}\` aborted: ${err.message}`;
      }
      throw err;
    }
    applied.push({
      version: mig.version,
      name: mig.name,
      risk: mig.risk,
      target_schema_version: mig.targetSchemaVersion,
    });
  }

  return {
    applied,
    backup_path: backupPath,
    schema_version: pending[pending.length - 1].targetSchemaVersion,
  };
}

export function migrateBaseline(host, app, opts = {}) {
  if (!app.hasMigrations || app.migrations.length === 0) {
    throw new Error("no migrations found to baseline against");
  }
  if (isEmptyDb(host.sql.raw)) {
    throw new Error(
      "cannot baseline an empty database; run `noon migrate up <file> --db <path>` instead"
    );
  }
  const existingMeta = getDbMeta(host.sql.raw);
  if (existingMeta && existingMeta.env === "prod" && opts.env === "dev") {
    throw new Error("cannot downgrade production database to dev");
  }
  if (hasTable(host.sql.raw, "noon_migrations")) {
    const countRow = host.sql.raw.get("SELECT COUNT(*) AS cnt FROM noon_migrations");
    if (Number(countRow ? countRow.cnt : 0) > 0) {
      throw new Error(
        "cannot baseline a database that already has recorded migrations in `noon_migrations`"
      );
    }
  }

  const m1 = app.migrations[0];
  verifyCatalogDrift(host.sql.raw, m1.targetCatalog);

  bootstrapSystemTables(host.sql.raw);
  const now = host.clock.now();
  const envVal =
    existingMeta && existingMeta.env === "prod"
      ? "prod"
      : opts.env ?? (existingMeta ? existingMeta.env : "dev") ?? "dev";

  host.sql.raw.exec("BEGIN IMMEDIATE;");
  try {
    host.sql.raw.run(
      "INSERT INTO noon_migrations(version, name, checksum, target_schema_version, applied_at, status) VALUES (?, ?, ?, ?, ?, 'applied')",
      [m1.version, m1.name, m1.checksum, m1.targetSchemaVersion, now]
    );
    setDbMeta(host.sql.raw, "mode", "migrated");
    setDbMeta(host.sql.raw, "schema_version", m1.targetSchemaVersion);
    setDbMeta(host.sql.raw, "env", envVal);
    host.sql.raw.exec("COMMIT;");
  } catch (err) {
    try {
      host.sql.raw.exec("ROLLBACK;");
    } catch {}
    throw err;
  }

  return {
    baselined: `${m1.version}_${m1.name}`,
    mode: "migrated",
    env: envVal,
    schema_version: m1.targetSchemaVersion,
  };
}

/**
 * Startup policy for `noon run` and `noon seed` (§2.5.3):
 * - Brand-new empty DB: bootstraps system tables, runs all migrations (if present) or `app.ddl` (direct mode).
 * - Populated DB: runs strict pre-flight verification and fails closed if any pending migration,
 *   checksum mismatch, mode mismatch, schema_version mismatch, or structural drift exists.
 */
export async function prepareRuntimeDb(host, app, opts = {}) {
  const empty = isEmptyDb(host.sql.raw);
  if (empty) {
    const envVal = opts.env ?? "dev";
    if (app.hasMigrations) {
      await migrateUp(host, app, ":memory:", {
        env: envVal,
        allowDestructive: true,
        noBackup: true,
      });
    } else {
      bootstrapSystemTables(host.sql.raw);
      if (app.ddl && strTrim(app.ddl).length > 0) {
        host.sql.raw.exec(app.ddl);
      }
      setDbMeta(host.sql.raw, "env", envVal);
      setDbMeta(host.sql.raw, "mode", "direct");
      setDbMeta(host.sql.raw, "schema_version", app.schemaVersion);
    }
    return;
  }

  const state = preflightCheck(host, app, { env: opts.env });
  if (state.pending.length > 0) {
    const names = state.pending.map((m) => `\`${m.version}_${m.name}\``).join(", ");
    throw new Error(
      `database has ${state.pending.length} pending migration(s) (${names}); run \`noon migrate up <file> --db <path>\``
    );
  }
}
