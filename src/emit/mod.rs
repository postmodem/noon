//! ESM bundle emitter and `noon build` / `noon run` / `noon drive` execution.

#[cfg(test)]
mod harness;
mod js;
pub mod lean;
mod link;
mod nir_js;
#[cfg(test)]
mod oracle;
mod reply;
mod server;
mod ssr;
mod stmts;
mod view;
mod wire;

pub use server::cascade_children;

use std::path::{Path, PathBuf};
use std::process::Stdio;

use crate::migrate::{
    CatalogSnapshot, CompiledMigration, CompiledMigrationSet, CompiledStep, SqlParamKind,
    SqlStatementPlan,
};
use crate::nir::NirProgram;
use crate::rir::RirProgram;
use crate::tir::TirProgram;
use crate::vir::VirProgram;

use js::{EmitSide, JsEmitter};

const CORE_MJS: &str = include_str!("../../runtime/core.mjs");
const SIM_DOM_MJS: &str = include_str!("../../runtime/sim_dom.mjs");
const CLIENT_STORE_MJS: &str = include_str!("../../runtime/client_store.mjs");
const CLIENT_VIEW_MJS: &str = include_str!("../../runtime/client_view.mjs");
const SERVER_HOST_MJS: &str = include_str!("../../runtime/server_host.mjs");
const MIGRATOR_MJS: &str = include_str!("../../runtime/migrator.mjs");
const DRIVER_MJS: &str = include_str!("../../runtime/driver.mjs");

/// Text primitives imported by `server.mjs` and `client.mjs`.
const TEXT_IMPORTS: &str = "import { NoonCaseTable, strTrim, asciiLower } from \"./core.mjs\";\n";

/// Core primitives imported by `server.mjs`, `client.mjs`, and the differential harness.
const CORE_IMPORTS: &str = "import { NoonTrap, intAdd, intSub, intMul, intDiv, intRem, intNeg, intAbs, intMin, intMax, floatAddNoNegZero, floatSubNoNegZero, floatMul, floatDiv, floatRem, floatCanon, floatFinite, floatAbs, floatMin, floatMax, floatToInt, floatFloor, floatCeil, floatRound, strLen, strSlice, strCmp, strIndexOf, strSplit, strReplace, parseIntStrict, parseFloatStrict, listGet, listSlice, listDistinct, listFirst, listLast, checkLimit, checkOffset, NoonMap, NoonRegex, hydrateWireVal, OrderKey, newUuidV7, idOf, escapeHtml, routeUrl } from \"./core.mjs\";\n";

/// Seed of the differential harness's random inputs.
#[cfg(test)]
const HARNESS_SEED: u64 = 0x0007_2026_1202;

pub fn emit_backfill_js(
    synth_tir: &TirProgram,
    block: &crate::ast::Block,
    fn_name: &str,
) -> String {
    JsEmitter::emit_backfill_function(synth_tir, block, fn_name)
}

pub fn emit_bundle(
    tir: &TirProgram,
    rir: &RirProgram,
    vir: &VirProgram,
    nir: &NirProgram,
    migrations: Option<&CompiledMigrationSet>,
    out_dir: &Path,
) -> Result<(), String> {
    std::fs::create_dir_all(out_dir)
        .map_err(|e| format!("cannot create `{}`: {e}", out_dir.display()))?;

    let client_js = build_client_mjs(tir, rir, nir);
    let assets = asset_paths_js(&client_js, &vir.css);
    let (server_js, plan) = build_server(tir, rir, nir, migrations, &assets, &|_| {});
    let run_js = build_run_entry_mjs();
    let drive_js = build_drive_entry_mjs();
    let seed_js = build_seed_entry_mjs();
    let migrate_js = build_migrate_entry_mjs();

    write_file(out_dir, "schema.sql", &rir.ddl)?;
    write_file(out_dir, "app.css", &vir.css)?;
    write_file(out_dir, "core.mjs", CORE_MJS)?;
    write_file(out_dir, "sim_dom.mjs", SIM_DOM_MJS)?;
    write_file(out_dir, "server_host.mjs", SERVER_HOST_MJS)?;
    write_file(out_dir, "migrator.mjs", MIGRATOR_MJS)?;
    write_file(out_dir, "driver.mjs", DRIVER_MJS)?;
    write_file(out_dir, "server.mjs", &server_js)?;
    write_file(out_dir, "client.mjs", &client_js)?;
    write_file(out_dir, "run.mjs", &run_js)?;
    write_file(out_dir, "drive_entry.mjs", &drive_js)?;
    write_file(out_dir, "seed_entry.mjs", &seed_js)?;
    write_file(out_dir, "migrate_entry.mjs", &migrate_js)?;
    write_file(out_dir, "manifest.json", &manifest_json(rir, &plan.stmts))?;
    Ok(())
}

/// Writes the bundle with the policy oracle: `server.mjs` checks each SQL
/// policy decision against `oracle.mjs`.
#[cfg(test)]
pub fn emit_oracle_bundle(
    tir: &TirProgram,
    rir: &RirProgram,
    vir: &VirProgram,
    nir: &NirProgram,
    migrations: Option<&CompiledMigrationSet>,
    out_dir: &Path,
) -> Result<(), String> {
    emit_bundle(tir, rir, vir, nir, migrations, out_dir)?;
    let assets = asset_paths_js(&build_client_mjs(tir, rir, nir), &vir.css);
    let server = build_server(tir, rir, nir, migrations, &assets, &|js| js.oracle = true).0;
    write_file(out_dir, "server.mjs", &server)?;
    write_file(
        out_dir,
        "driver.mjs",
        &oracle::driver_with_step_hook(DRIVER_MJS),
    )?;
    write_file(
        out_dir,
        "oracle.mjs",
        &oracle::build_oracle_mjs(tir, rir, nir),
    )
}

/// Writes `core.mjs` and the interpreter-vs-JS differential harness
/// `harness.mjs` (`inputs` seeded cases per function) to `out_dir`.
#[cfg(test)]
pub fn emit_harness(
    tir: &TirProgram,
    rir: &RirProgram,
    nir: &NirProgram,
    inputs: usize,
    out_dir: &Path,
) -> Result<(), String> {
    std::fs::create_dir_all(out_dir)
        .map_err(|e| format!("cannot create `{}`: {e}", out_dir.display()))?;
    let harness = harness::build_harness(tir, rir, nir, inputs, HARNESS_SEED);
    write_file(out_dir, "core.mjs", CORE_MJS)?;
    write_file(out_dir, "harness.mjs", &harness)
}

fn write_file(dir: &Path, name: &str, contents: &str) -> Result<(), String> {
    let path = dir.join(name);
    std::fs::write(&path, contents).map_err(|e| format!("cannot write `{}`: {e}", path.display()))
}

/// The plan-driven server of a program: its statement table and the count
/// tree of every statement owner.
pub fn server_plan(tir: &TirProgram, rir: &RirProgram, nir: &NirProgram) -> crate::nir::ServerPlan {
    build_server(tir, rir, nir, None, "", &|_| {}).1
}

/// `server.mjs` and the plan behind it; `assets` is the `assetPaths` export.
fn build_server(
    tir: &TirProgram,
    rir: &RirProgram,
    nir: &NirProgram,
    migrations: Option<&CompiledMigrationSet>,
    assets: &str,
    configure: &dyn Fn(&mut JsEmitter),
) -> (String, crate::nir::ServerPlan) {
    let mut js = JsEmitter::new(tir, rir, nir, EmitSide::Server);
    js.stmts = Some(stmts::StmtRegistry::default());
    configure(&mut js);
    let mut out = String::new();
    out.push_str(CORE_IMPORTS);
    out.push_str(TEXT_IMPORTS);
    out.push_str("import { escapeTextarea, SliceReader, matchRouteTable } from \"./core.mjs\";\n");
    #[cfg(test)]
    if js.oracle {
        out.push_str("import * as __ORACLE from \"./oracle.mjs\";\n");
        out.push_str("export { step as __oracleStep } from \"./oracle.mjs\";\n");
    }
    out.push_str(
        "import { SESSION_IDLE_TTL_MS, SESSION_ABSOLUTE_TTL_MS, formatSessionCookie, formatClearSessionCookie, sessionRenewal } from \"./server_host.mjs\";\n\n",
    );
    out.push_str(&format!(
        "export const schemaVersion = {:?};\n",
        rir.schema_version
    ));
    out.push_str("const SCHEMA_VERSION = schemaVersion;\n");
    out.push_str(&format!("export const ddl = {:?};\n", rir.ddl));
    out.push_str(&format!(
        "export const hasAuth = {};\n",
        tir.auth_user.is_some()
    ));
    out.push_str(&format!(
        "export const hasMigrations = {};\n",
        migrations.is_some()
    ));
    out.push_str(assets);
    let direct_catalog = crate::migrate::fold::SchemaState::from_tir(tir).to_catalog_snapshot();
    out.push_str(&format!(
        "export const expectedDirectCatalog = {};\n\n",
        serialize_catalog_js(&direct_catalog)
    ));

    let mut body = String::new();
    body.push_str(&js.emit_regexes());
    body.push_str(&js.emit_consts());
    body.push_str(&js.emit_initial_resources());
    body.push('\n');
    body.push_str(&js.emit_shared_header());
    body.push_str(&js.emit_server_logic());
    body.push_str(&emit_migrations_js(migrations));
    let migrations_use_case_table =
        migrations.is_some_and(|m| m.migrations.iter().any(|m| m.uses_case_table));
    if migrations_use_case_table {
        js.uses_case_table = true;
        body.push_str("export const migrationCaseTable = __NOON_CASE;\n\n");
    } else {
        body.push_str("export const migrationCaseTable = null;\n\n");
    }
    body.push_str(&wire::emit_wire_schema(&js));
    body.push_str(&ssr::emit_ssr_views(&mut js));
    body.push_str(&js.emit_nir_helpers());
    let reg = js.stmts.take().expect("statement table");
    let (body, texts) = reg.finish(&body);
    let mut plan = reg.plan();
    plan.viewer_cols = js.viewer_cols();
    plan.viewer_wire = js.viewer_wire();
    plan.viewer_policy = js.viewer_policy();
    out.push_str(js.emit_case_table());
    out.push_str("export const __STMTS = [\n");
    for t in &texts {
        out.push_str(&format!("  {},\n", crate::nir_interp::json_string(t)));
    }
    out.push_str("];\n\n");
    out.push_str(&body);
    (out, plan)
}

fn serialize_catalog_js(cat: &CatalogSnapshot) -> String {
    let mut t_entries = Vec::new();
    for (tname, tbl) in &cat.tables {
        let mut c_entries = Vec::new();
        for (cname, col) in &tbl.columns {
            let ev = match &col.enum_variants {
                Some(vars) => {
                    let qs: Vec<String> = vars.iter().map(|v| format!("{v:?}")).collect();
                    format!("[{}]", qs.join(", "))
                }
                None => "null".into(),
            };
            let ck = match col.check_kind {
                Some(k) => format!("{k:?}"),
                None => "null".into(),
            };
            c_entries.push(format!(
                "{cname:?}: {{ sqlite_type: {:?}, notnull: {}, pk: {}, enum_variants: {ev}, check_kind: {ck} }}",
                col.sqlite_type, col.notnull, col.pk
            ));
        }
        let mut i_entries = Vec::new();
        for (iname, idx) in &tbl.indexes {
            let cs: Vec<String> = idx.columns.iter().map(|c| format!("{c:?}")).collect();
            i_entries.push(format!(
                "{iname:?}: {{ unique: {}, columns: [{}] }}",
                idx.unique,
                cs.join(", ")
            ));
        }
        let fks: Vec<String> = tbl
            .fks
            .iter()
            .map(|fk| {
                format!(
                    "{{ from_col: {:?}, target_table: {:?}, to_col: {:?}, on_delete: {:?} }}",
                    fk.from_col, fk.target_table, fk.to_col, fk.on_delete
                )
            })
            .collect();
        t_entries.push(format!(
            "{tname:?}: {{ columns: {{ {} }}, indexes: {{ {} }}, fks: [{}] }}",
            c_entries.join(", "),
            i_entries.join(", "),
            fks.join(", ")
        ));
    }
    format!("{{ tables: {{ {} }} }}", t_entries.join(", "))
}

fn emit_migrations_js(migrations: Option<&CompiledMigrationSet>) -> String {
    let Some(mset) = migrations else {
        return "export const migrations = [];\n\n".into();
    };
    let mut out = String::new();
    for m in &mset.migrations {
        for step in &m.steps {
            if let CompiledStep::Backfill { js_code, .. } = step {
                out.push_str(js_code);
                out.push('\n');
            }
        }
    }
    out.push_str("export const migrations = [\n");
    for m in &mset.migrations {
        out.push_str(&serialize_migration_js(m));
        out.push_str(",\n");
    }
    out.push_str("];\n\n");
    out
}

fn serialize_sql_params(params: &[SqlParamKind]) -> String {
    let ps: Vec<&str> = params
        .iter()
        .map(|p| match p {
            SqlParamKind::ClockNow => "\"clock_now\"",
        })
        .collect();
    format!("[{}]", ps.join(", "))
}

fn serialize_sql_statement_js(s: &SqlStatementPlan) -> String {
    let guard = match &s.guard {
        Some(gd) => format!(
            ", guard: {{ sql: {:?}, clause: {:?}, table: {:?}, column: {:?} }}",
            gd.sql, gd.clause, gd.table, gd.column
        ),
        None => String::new(),
    };
    format!(
        "{{ sql: {:?}, displaySql: {:?}, params: {}{guard} }}",
        s.sql,
        s.display_sql,
        serialize_sql_params(&s.params)
    )
}

fn serialize_migration_js(m: &CompiledMigration) -> String {
    let rebuilds: Vec<String> = m.rebuild_tables.iter().map(|t| format!("{t:?}")).collect();
    let mut step_js = Vec::new();
    for step in &m.steps {
        match step {
            CompiledStep::Sql(stmts) => {
                let s_list: Vec<String> = stmts.iter().map(serialize_sql_statement_js).collect();
                step_js.push(format!(
                    "{{ kind: \"sql\", statements: [{}] }}",
                    s_list.join(", ")
                ));
            }
            CompiledStep::Rebuild {
                sql_table,
                create_new_sql,
                insert_select,
                drop_old_sql,
                rename_new_sql,
                recreate_indexes_sql,
            } => {
                let idxs: Vec<String> = recreate_indexes_sql
                    .iter()
                    .map(|s| format!("{s:?}"))
                    .collect();
                step_js.push(format!(
                    "{{ kind: \"rebuild\", sqlTable: {sql_table:?}, createNewSql: {create_new_sql:?}, insertSelect: {}, dropOldSql: {drop_old_sql:?}, renameNewSql: {rename_new_sql:?}, recreateIndexesSql: [{}] }}",
                    serialize_sql_statement_js(insert_select),
                    idxs.join(", ")
                ));
            }
            CompiledStep::Backfill {
                fn_name,
                uses_password,
                ..
            } => {
                step_js.push(format!(
                    "{{ kind: \"backfill\", fnName: {fn_name:?}, usesPassword: {uses_password}, fn: {fn_name} }}"
                ));
            }
        }
    }
    let cat_js = serialize_catalog_js(&m.target_catalog);
    format!(
        "  {{ version: {:?}, name: {:?}, checksum: {:?}, targetSchemaVersion: {:?}, risk: {:?}, stepCount: {}, rebuildTables: [{}], hasRebuild: {}, hasPasswordBackfill: {}, exposesServerData: {}, steps: [{}], targetCatalog: {cat_js} }}",
        m.version,
        m.name,
        m.checksum,
        m.target_schema_version,
        m.risk.as_str(),
        m.step_count,
        rebuilds.join(", "),
        m.has_rebuild,
        m.has_password_backfill,
        m.exposes_server_data,
        step_js.join(", ")
    )
}

fn build_client_mjs(tir: &TirProgram, rir: &RirProgram, nir: &NirProgram) -> String {
    let mut js = JsEmitter::new(tir, rir, nir, EmitSide::Client);
    let mut out = String::new();
    let mut body = String::new();
    body.push_str(&js.emit_regexes());
    body.push_str(&js.emit_consts());
    body.push_str(&js.emit_initial_resources());
    body.push('\n');
    body.push_str(&js.emit_shared_header());
    body.push_str(&js.emit_local_defs());
    body.push_str(&wire::emit_wire_schema(&js));
    body.push_str(&view::emit_client_views(&mut js));
    body.push_str(&js.emit_nir_helpers());
    out.push_str(js.emit_case_table());
    out.push_str(&body);
    link::link_client(&out)
}

/// The URL path of a hashed asset: `/_noon/<stem>.<h>.<ext>`, where `<h>` is
/// the first 16 hex characters of the SHA-256 of its bytes.
fn hashed_asset_path(stem: &str, ext: &str, bytes: &str) -> String {
    let h = crate::sha256::sha256_hex_prefix(bytes.as_bytes(), 16);
    format!("/_noon/{stem}.{h}.{ext}")
}

/// The `server.mjs` export naming the hashed URL paths of `client.mjs` and
/// `app.css`.
fn asset_paths_js(client_js: &str, css: &str) -> String {
    format!(
        "export const assetPaths = {{ client: {:?}, css: {:?} }};\n",
        hashed_asset_path("client", "mjs", client_js),
        hashed_asset_path("app", "css", css)
    )
}

/// The first lines of every bundle entry module: refuse a Node older than
/// 22.16 before any other module loads.
const NODE_CHECK_JS: &str = r#"import { nodeVersionError } from "./core.mjs";

const __nodeError = nodeVersionError(process.versions.node);
if (__nodeError !== null) {
  if (process.env.NOON_CLEANUP_BUNDLE === "1") {
    try {
      const { rmSync } = await import("node:fs");
      const { dirname } = await import("node:path");
      const { fileURLToPath } = await import("node:url");
      rmSync(dirname(fileURLToPath(import.meta.url)), { recursive: true, force: true });
    } catch {}
  }
  process.stderr.write(`${__nodeError}\n`);
  process.exit(1);
}
"#;

fn build_run_entry_mjs() -> String {
    NODE_CHECK_JS.to_string()
        + r#"
const { default: fs } = await import("node:fs");
const { default: path } = await import("node:path");
const { fileURLToPath } = await import("node:url");
const app = await import("./server.mjs");
const { createSqliteHost, startHttpServer } = await import("./server_host.mjs");
const { prepareRuntimeDb } = await import("./migrator.mjs");

const dir = path.dirname(fileURLToPath(import.meta.url));
const assets = {
  css: fs.readFileSync(path.join(dir, "app.css")),
  client: fs.readFileSync(path.join(dir, "client.mjs")),
};
if (process.env.NOON_CLEANUP_BUNDLE === "1") {
  try {
    fs.rmSync(dir, { recursive: true, force: true });
  } catch {}
}

const port = Number(process.argv[2] ?? "3000");
const dbPath = process.argv[3] ?? ":memory:";
const rest = process.argv.slice(4);
const secureCookies = rest.includes("--secure-cookies");
let envArg = null;
let seedArg = null;
for (let i = 0; i < rest.length; i++) {
  if (rest[i] === "--env" && i + 1 < rest.length) envArg = rest[++i];
  else if (rest[i] === "--seed" && i + 1 < rest.length) seedArg = rest[++i];
}

const host = createSqliteHost(dbPath, "", { stmts: app.__STMTS });
try {
  await prepareRuntimeDb(host, app, { env: envArg ?? undefined });
  if (seedArg) {
    await app.executeSeed(host, seedArg, {}, { env: envArg ?? undefined });
  }
} catch (err) {
  host.sql.close();
  process.stderr.write(`noon: ${err && err.message ? err.message : String(err)}\n`);
  process.exit(1);
}

// The values a certificate's header and `manifest.json` carry.
const { createHash } = await import("node:crypto");
const stmtTableSha256 = createHash("sha256")
  .update(app.__STMTS.map((s) => `${s}\n`).join(""), "utf8")
  .digest("hex");
process.stdout.write(`schema_version ${app.schemaVersion}, stmt_table_sha256 ${stmtTableSha256}\n`);

startHttpServer(app, host, assets, port, { secureCookies });
"#
}

/// `manifest.json`: the compiler version, `schema_version`, and
/// `stmt_table_sha256` (the SHA-256 of the statement texts in id order, each
/// followed by `\n`), in that order, then a newline.
fn manifest_json(rir: &RirProgram, stmts: &[String]) -> String {
    format!(
        "{{\"noon\":{},\"schema_version\":{},\"stmt_table_sha256\":{}}}\n",
        crate::nir_interp::json_string(env!("CARGO_PKG_VERSION")),
        crate::nir_interp::json_string(&rir.schema_version),
        crate::nir_interp::json_string(&lean::stmt_table_sha256(stmts))
    )
}

fn build_seed_entry_mjs() -> String {
    NODE_CHECK_JS.to_string()
        + r#"
const app = await import("./server.mjs");
const { createSqliteHost } = await import("./server_host.mjs");
const { prepareRuntimeDb } = await import("./migrator.mjs");

if (process.env.NOON_CLEANUP_BUNDLE === "1") {
  try {
    const { rmSync } = await import("node:fs");
    const { dirname } = await import("node:path");
    const { fileURLToPath } = await import("node:url");
    rmSync(dirname(fileURLToPath(import.meta.url)), { recursive: true, force: true });
  } catch {}
}

const args = process.argv.slice(2);
const seedName = args[0];
const dbPath = args[1];
let envArg = null;
let jsonArg = "{}";
let jsonOut = false;
for (let i = 2; i < args.length; i++) {
  if (args[i] === "--env" && i + 1 < args.length) envArg = args[++i];
  else if (args[i] === "--arg" && i + 1 < args.length) jsonArg = args[++i];
  else if (args[i] === "--json") jsonOut = true;
}

if (!seedName || !dbPath) {
  process.stderr.write("noon: seed_entry requires <SeedName> <dbPath>\n");
  process.exit(2);
}

let parsedArgs;
try {
  parsedArgs = JSON.parse(jsonArg);
} catch (e) {
  process.stderr.write(`noon: invalid --arg JSON: ${e.message}\n`);
  process.exit(1);
}

const host = createSqliteHost(dbPath, "", { stmts: app.__STMTS });
try {
  await prepareRuntimeDb(host, app, { env: envArg ?? undefined });
  const out = await app.executeSeed(host, seedName, parsedArgs, { env: envArg ?? undefined });
  if (jsonOut) {
    process.stdout.write(`${JSON.stringify(out)}\n`);
  } else {
    process.stdout.write(`seed ${out.seed} ok\n`);
  }
} catch (err) {
  process.stderr.write(`noon: ${err && err.message ? err.message : String(err)}\n`);
  process.exit(1);
} finally {
  host.sql.close();
}
"#
}

fn build_migrate_entry_mjs() -> String {
    NODE_CHECK_JS.to_string()
        + r#"
const app = await import("./server.mjs");
const { createSqliteHost } = await import("./server_host.mjs");
const { formatMigrationSqlLines, migrateBaseline, migrateUp, preflightCheck } = await import(
  "./migrator.mjs"
);

if (process.env.NOON_CLEANUP_BUNDLE === "1") {
  try {
    const { rmSync } = await import("node:fs");
    const { dirname } = await import("node:path");
    const { fileURLToPath } = await import("node:url");
    rmSync(dirname(fileURLToPath(import.meta.url)), { recursive: true, force: true });
  } catch {}
}

const args = process.argv.slice(2);
const subcmd = args[0];
let dbPath = null;
let envArg = null;
let allowDestructive = false;
let noBackup = false;
let jsonOut = false;
for (let i = 1; i < args.length; i++) {
  if (args[i] === "--db" && i + 1 < args.length) dbPath = args[++i];
  else if (args[i] === "--env" && i + 1 < args.length) envArg = args[++i];
  else if (args[i] === "--allow-destructive") allowDestructive = true;
  else if (args[i] === "--no-backup") noBackup = true;
  else if (args[i] === "--json") jsonOut = true;
}

function renderMigrationPlanItem(m) {
  const tags = [m.risk];
  if (m.rebuildTables.length > 0) tags.push(`rebuild: ${m.rebuildTables.join(", ")}`);
  if (m.exposesServerData) tags.push("exposes server data to clients");
  return {
    version: m.version,
    name: m.name,
    risk: m.risk,
    rebuild_tables: m.rebuildTables,
    exposes_server_data: m.exposesServerData,
    checksum: m.checksum,
    target_schema_version: m.targetSchemaVersion,
    sql: formatMigrationSqlLines(m),
    header: `${m.version}_${m.name} [${tags.join(", ")}]`,
  };
}

let host = null;
try {
  if (subcmd === "plan") {
    if (!app.hasMigrations) {
      throw new Error("no `migrations/` directory was loaded; pass `--migrations DIR`");
    }
    let list;
    if (dbPath) {
      host = createSqliteHost(dbPath, "", { stmts: app.__STMTS });
      const st = preflightCheck(host, app);
      list = st.pending;
    } else {
      list = app.migrations;
    }
    const items = list.map(renderMigrationPlanItem);
    if (jsonOut) {
      process.stdout.write(`${JSON.stringify({ pending: items })}\n`);
    } else if (items.length === 0) {
      process.stdout.write("no pending migrations\n");
    } else {
      for (const it of items) {
        process.stdout.write(`-- ${it.header}\n`);
        for (const line of it.sql) {
          process.stdout.write(`${line}\n`);
        }
        process.stdout.write("\n");
      }
    }
  } else if (subcmd === "up") {
    host = createSqliteHost(dbPath, "", { stmts: app.__STMTS });
    const res = await migrateUp(host, app, dbPath, {
      env: envArg ?? undefined,
      allowDestructive,
      noBackup,
    });
    if (jsonOut) {
      process.stdout.write(`${JSON.stringify(res)}\n`);
    } else {
      if (res.backup_path) {
        process.stdout.write(`backup: ${res.backup_path}\n`);
      }
      if (res.applied.length === 0) {
        process.stdout.write("database is up to date (0 applied)\n");
      } else {
        for (const a of res.applied) {
          process.stdout.write(`applied ${a.version}_${a.name} [${a.risk}]\n`);
        }
      }
    }
  } else if (subcmd === "status") {
    host = createSqliteHost(dbPath, "", { stmts: app.__STMTS });
    const st = preflightCheck(host, app);
    const out = {
      empty: st.empty,
      env: st.env,
      mode: st.mode,
      schema_version: st.schema_version,
      applied: st.applied.map((a) => `${a.version}_${a.name}`),
      pending: st.pending.map((m) => `${m.version}_${m.name}`),
    };
    if (jsonOut) {
      process.stdout.write(`${JSON.stringify(out)}\n`);
    } else {
      process.stdout.write(`env: ${out.env}\n`);
      process.stdout.write(`mode: ${out.mode}\n`);
      process.stdout.write(`schema_version: ${out.schema_version ?? "none"}\n`);
      process.stdout.write(`applied (${out.applied.length}): ${out.applied.join(", ") || "none"}\n`);
      process.stdout.write(`pending (${out.pending.length}): ${out.pending.join(", ") || "none"}\n`);
    }
  } else if (subcmd === "verify") {
    host = createSqliteHost(dbPath, "", { stmts: app.__STMTS });
    const st = preflightCheck(host, app);
    const out = {
      ok: true,
      mode: st.mode,
      env: st.env,
      schema_version: st.schema_version,
      applied: st.applied.length,
      pending: st.pending.length,
    };
    if (jsonOut) {
      process.stdout.write(`${JSON.stringify(out)}\n`);
    } else {
      process.stdout.write(
        `verify ok (mode: ${out.mode}, env: ${out.env}, schema_version: ${out.schema_version ?? "none"}, applied: ${out.applied}, pending: ${out.pending})\n`
      );
    }
  } else if (subcmd === "baseline") {
    host = createSqliteHost(dbPath, "", { stmts: app.__STMTS });
    const res = migrateBaseline(host, app, { env: envArg ?? undefined });
    if (jsonOut) {
      process.stdout.write(`${JSON.stringify(res)}\n`);
    } else {
      process.stdout.write(
        `baselined ${res.baselined} (mode: ${res.mode}, env: ${res.env}, schema_version: ${res.schema_version})\n`
      );
    }
  } else {
    throw new Error(`unknown migrate subcommand \`${subcmd}\``);
  }
} catch (err) {
  const prefix = err && err.migrationTrap ? "error" : "noon";
  process.stderr.write(`${prefix}: ${err && err.message ? err.message : String(err)}\n`);
  process.exit(1);
} finally {
  if (host) host.sql.close();
}
"#
}

fn build_drive_entry_mjs() -> String {
    NODE_CHECK_JS.to_string()
        + r#"
const { default: fs } = await import("node:fs");
const { default: path } = await import("node:path");
const { fileURLToPath } = await import("node:url");
const app = await import("./server.mjs");
const clientMod = await import("./client.mjs");
const { runDriveScript, readScriptFile, DriveError } = await import("./driver.mjs");

const dir = path.dirname(fileURLToPath(import.meta.url));
const assets = {
  css: fs.readFileSync(path.join(dir, "app.css")),
  client: fs.readFileSync(path.join(dir, "client.mjs")),
};
if (process.env.NOON_CLEANUP_BUNDLE === "1") {
  try {
    fs.rmSync(dir, { recursive: true, force: true });
  } catch {}
}

const scriptArg = process.argv[2] ?? "-";
const scriptText = readScriptFile(scriptArg);
try {
  await runDriveScript(app, clientMod, assets, scriptText);
} catch (err) {
  if (!(err instanceof DriveError)) throw err;
  process.stderr.write(`noon: ${err.message}\n`);
  process.exit(1);
}
"#
}

pub fn run_drive(
    tir: &TirProgram,
    rir: &RirProgram,
    vir: &VirProgram,
    nir: &NirProgram,
    migrations: Option<&CompiledMigrationSet>,
    script: Option<&Path>,
) -> u8 {
    let tmp = temp_bundle_dir("drive");
    if let Err(msg) = emit_bundle(tir, rir, vir, nir, migrations, &tmp) {
        let _ = std::fs::remove_dir_all(&tmp);
        eprintln!("noon: {msg}");
        return 1;
    }

    let script_arg = script
        .map(|p| p.to_string_lossy().into_owned())
        .unwrap_or_else(|| "-".to_string());

    let mut cmd = crate::node_command();
    cmd.arg("--disable-warning=ExperimentalWarning")
        .arg(tmp.join("drive_entry.mjs"))
        .arg(script_arg);
    exec_node_bundle(cmd, &tmp)
}

pub struct RunServerOpts<'a> {
    pub port: u16,
    pub db: Option<&'a Path>,
    pub secure_cookies: bool,
    pub env: Option<&'a str>,
    pub seed: Option<&'a str>,
}

pub fn run_server(
    tir: &TirProgram,
    rir: &RirProgram,
    vir: &VirProgram,
    nir: &NirProgram,
    migrations: Option<&CompiledMigrationSet>,
    opts: &RunServerOpts<'_>,
) -> u8 {
    let tmp = temp_bundle_dir("run");
    if let Err(msg) = emit_bundle(tir, rir, vir, nir, migrations, &tmp) {
        let _ = std::fs::remove_dir_all(&tmp);
        eprintln!("noon: {msg}");
        return 1;
    }

    let db_arg = opts
        .db
        .map(|p| p.to_string_lossy().into_owned())
        .unwrap_or_else(|| ":memory:".to_string());

    let mut cmd = crate::node_command();
    cmd.arg("--disable-warning=ExperimentalWarning")
        .arg(tmp.join("run.mjs"))
        .arg(opts.port.to_string())
        .arg(db_arg);
    if opts.secure_cookies {
        cmd.arg("--secure-cookies");
    }
    if let Some(e) = opts.env {
        cmd.arg("--env").arg(e);
    }
    if let Some(s) = opts.seed {
        cmd.arg("--seed").arg(s);
    }
    exec_node_bundle(cmd, &tmp)
}

pub struct RunSeedOpts<'a> {
    pub seed_name: &'a str,
    pub db: &'a Path,
    pub env: Option<&'a str>,
    pub arg_json: Option<&'a str>,
    pub json_out: bool,
}

pub fn run_seed(
    tir: &TirProgram,
    rir: &RirProgram,
    vir: &VirProgram,
    nir: &NirProgram,
    migrations: Option<&CompiledMigrationSet>,
    opts: &RunSeedOpts<'_>,
) -> u8 {
    let tmp = temp_bundle_dir("seed");
    if let Err(msg) = emit_bundle(tir, rir, vir, nir, migrations, &tmp) {
        let _ = std::fs::remove_dir_all(&tmp);
        eprintln!("noon: {msg}");
        return 1;
    }

    let mut cmd = crate::node_command();
    cmd.arg("--disable-warning=ExperimentalWarning")
        .arg(tmp.join("seed_entry.mjs"))
        .arg(opts.seed_name)
        .arg(opts.db);
    if let Some(e) = opts.env {
        cmd.arg("--env").arg(e);
    }
    if let Some(j) = opts.arg_json {
        cmd.arg("--arg").arg(j);
    }
    if opts.json_out {
        cmd.arg("--json");
    }
    exec_node_bundle(cmd, &tmp)
}

pub struct RunMigrateOpts<'a> {
    pub subcmd: &'a str,
    pub db: Option<&'a Path>,
    pub env: Option<&'a str>,
    pub allow_destructive: bool,
    pub no_backup: bool,
    pub json_out: bool,
}

pub fn run_migrate(
    tir: &TirProgram,
    rir: &RirProgram,
    vir: &VirProgram,
    nir: &NirProgram,
    migrations: Option<&CompiledMigrationSet>,
    opts: &RunMigrateOpts<'_>,
) -> u8 {
    let tmp = temp_bundle_dir("migrate");
    if let Err(msg) = emit_bundle(tir, rir, vir, nir, migrations, &tmp) {
        let _ = std::fs::remove_dir_all(&tmp);
        eprintln!("noon: {msg}");
        return 1;
    }

    let mut cmd = crate::node_command();
    cmd.arg("--disable-warning=ExperimentalWarning")
        .arg(tmp.join("migrate_entry.mjs"))
        .arg(opts.subcmd);
    if let Some(db) = opts.db {
        cmd.arg("--db").arg(db);
    }
    if let Some(e) = opts.env {
        cmd.arg("--env").arg(e);
    }
    if opts.allow_destructive {
        cmd.arg("--allow-destructive");
    }
    if opts.no_backup {
        cmd.arg("--no-backup");
    }
    if opts.json_out {
        cmd.arg("--json");
    }
    exec_node_bundle(cmd, &tmp)
}

fn exec_node_bundle(mut cmd: std::process::Command, tmp: &Path) -> u8 {
    cmd.env("NOON_CLEANUP_BUNDLE", "1")
        .stdin(Stdio::inherit())
        .stdout(Stdio::inherit())
        .stderr(Stdio::inherit());

    #[cfg(unix)]
    {
        use std::io::Write;
        use std::os::unix::process::CommandExt;
        let _ = std::io::stdout().flush();
        let _ = std::io::stderr().flush();
        let err = cmd.exec();
        let _ = std::fs::remove_dir_all(tmp);
        eprintln!("noon: failed to launch node: {err}");
        1
    }

    #[cfg(not(unix))]
    {
        let code = match cmd.status() {
            Ok(status) => status.code().unwrap_or(1) as u8,
            Err(e) => {
                eprintln!("noon: failed to launch node: {e}");
                1
            }
        };
        let _ = std::fs::remove_dir_all(tmp);
        code
    }
}

fn temp_bundle_dir(kind: &str) -> PathBuf {
    let nanos = std::time::SystemTime::now()
        .duration_since(std::time::UNIX_EPOCH)
        .map(|d| d.as_nanos())
        .unwrap_or(0);
    std::env::temp_dir().join(format!("noon_{kind}_{}_{nanos}", std::process::id()))
}

#[cfg(test)]
pub(crate) mod server_plan_tests {
    use crate::nir::OwnerKind;
    use std::path::Path;

    pub(crate) fn compile(
        path: &Path,
    ) -> (
        crate::tir::TirProgram,
        crate::rir::RirProgram,
        crate::vir::VirProgram,
        crate::nir::NirProgram,
    ) {
        let mut sources = crate::source::SourceMap::new();
        let (program, _) = crate::loader::load_program(&mut sources, path, None)
            .unwrap_or_else(|_| panic!("load `{}`", path.display()));
        let tir =
            crate::check::check(program).unwrap_or_else(|_| panic!("check `{}`", path.display()));
        let vir = crate::vir::build(&tir);
        let nir = crate::nir_lower::lower(&tir, &vir)
            .unwrap_or_else(|_| panic!("lower `{}`", path.display()));
        let rir = crate::rir::build(&tir);
        (tir, rir, vir, nir)
    }

    /// Route loads, mutations, and the statement table of the screenplay
    /// example: the counts `noon plan` prints and `noon drive` checks.
    #[test]
    fn v07_screenplay_statement_counts() {
        let root = Path::new(env!("CARGO_MANIFEST_DIR"));
        let (tir, rir, _, nir) = compile(&root.join("examples/screenplay.noon"));
        let plan = super::server_plan(&tir, &rir, &nir);
        // A route with guards or slices: the viewer, BEGIN DEFERRED and COMMIT, then its own.
        let route = |p: &str| {
            let own = plan.count(OwnerKind::Route, p);
            let tx = if plan.statements(OwnerKind::Route, p).is_empty() {
                0
            } else {
                2
            };
            own.plus(1 + tx).to_string()
        };
        assert_eq!(route("/"), "4");
        assert_eq!(route("/scripts/:script"), "6");
        assert_eq!(route("/login"), "1");
        assert_eq!(route("/signup"), "1");
        // A mutation: the viewer and the six envelope statements, then its body.
        let mutation = |m: &str| plan.count(OwnerKind::Mutation, m).plus(7).to_string();
        assert_eq!(mutation("UpdateBlockText"), "9");
        assert_eq!(mutation("SplitBlock"), "10");
        assert_eq!(mutation("ArchiveScreenplay"), "9");
        let body = plan.statements(OwnerKind::Mutation, "UpdateBlockText");
        assert_eq!(body.len(), 2);
        assert!(plan.stmts[body[0]].starts_with("SELECT t.\"id\", t.\"_scope\", t.\"order_key\", t.\"kind\", t.\"text\", t.\"updated_at\", EXISTS (SELECT 1 FROM \"membership\" AS p1 WHERE p1.\"screenplay\" = t.\"_scope\" AND p1.\"user\" = ? LIMIT 1) AS read_ok, (EXISTS"), "{}", plan.stmts[body[0]]);
        assert_eq!(
            plan.stmts[body[1]],
            "UPDATE \"block\" SET \"text\" = ?, \"updated_at\" = ? WHERE \"id\" = ?"
        );
        // Public and signed-in route loads share the slice statement.
        assert_eq!(
            plan.stmts
                .iter()
                .filter(|s| s.contains("JOIN \"screenplay\" AS t ON t.\"id\" = p1.\"screenplay\""))
                .count(),
            1
        );
    }

    /// Server action counts are the most any path runs: a `return` ends its
    /// path, the write transaction opens once per path, and the session
    /// statements follow the request's token.
    #[test]
    fn v07_action_counts_follow_paths() {
        use crate::nir::CountPart;
        let root = Path::new(env!("CARGO_MANIFEST_DIR"));
        let (tir, rir, _, nir) = compile(&root.join("examples/screenplay.noon"));
        let plan = super::server_plan(&tir, &rir, &nir);
        // The viewer statement, then the action's own.
        let total = |a: &str| plan.count(OwnerKind::ServerAction, a).plus(1).to_string();
        assert_eq!(total("Login"), "at most 8");
        assert_eq!(total("ChangePassword"), "at most 9");
        let part = |a: &str, p| plan.count_part(OwnerKind::ServerAction, a, p).to_string();
        assert_eq!(part("Login", CountPart::Transaction), "at most 5");
        assert_eq!(part("Login", CountPart::Body), "at most 2");
        let tree = plan.tree(OwnerKind::ServerAction, "Login").unwrap();
        assert_eq!(
            plan.count_tree(tree),
            plan.count(OwnerKind::ServerAction, "Login")
        );
        // Mutation counts stay exact.
        let mutation = |m: &str| plan.count(OwnerKind::Mutation, m).plus(7).to_string();
        assert_eq!(mutation("UpdateBlockText"), "9");
        assert_eq!(mutation("SplitBlock"), "10");
        assert_eq!(mutation("ArchiveScreenplay"), "9");
    }

    /// A count is exact only when every path runs the same statements:
    /// branches with equal counts over different statements print `at most`.
    #[test]
    fn v07_exact_counts_need_the_same_statements() {
        use crate::nir::{CountNode, ServerPlan};
        let plan = ServerPlan::default();
        let alt = |a: CountNode, b: CountNode| {
            plan.count_tree(&CountNode::Seq(vec![
                CountNode::Stmt(0),
                CountNode::Alt(vec![a, b]),
            ]))
            .to_string()
        };
        assert_eq!(alt(CountNode::Stmt(1), CountNode::Stmt(2)), "at most 2");
        assert_eq!(alt(CountNode::Stmt(1), CountNode::Stmt(1)), "2");
        assert_eq!(
            alt(
                CountNode::Seq(vec![CountNode::Stmt(1), CountNode::Stmt(2)]),
                CountNode::Seq(vec![CountNode::Stmt(2), CountNode::Stmt(1)])
            ),
            "at most 3"
        );
        let root = Path::new(env!("CARGO_MANIFEST_DIR"));
        let (tir, rir, _, nir) = compile(&root.join("tests/plan/v07_statement_bounds.noon"));
        let plan = super::server_plan(&tir, &rir, &nir);
        assert_eq!(
            plan.count(OwnerKind::Mutation, "EditOrDrop").to_string(),
            "at most 2"
        );
    }

    /// A loop that issues statements makes the count unbounded, located at
    /// the loop as `file:line:col`.
    #[test]
    fn v07_unbounded_loop_location() {
        let dir = super::temp_bundle_dir("loop_loc");
        std::fs::create_dir_all(&dir).unwrap();
        let src = dir.join("app.noon");
        std::fs::write(
            &src,
            "synced entity Note {\n  text: String\n}\n\npolicy Note {\n  allow [Action::Read, Action::Insert, Action::Update] for Public\n}\n\nserver action Fill(n: Int) -> Int {\n  i <- 0\n  while i < n {\n    spawn Note(id: Id.new(), text: \"x\")\n    i <- i + 1\n  }\n  i\n}\n\npolicy Fill {\n  allow [Action::Call] for Public\n}\n\nserver action Touch() -> Int {\n  notes = Note.all()\n  notes.each { n =>\n    n.update!(text: \"y\")\n  }\n  notes.length()\n}\n\npolicy Touch {\n  allow [Action::Call] for Public\n}\n",
        )
        .unwrap();
        let mut sources = crate::source::SourceMap::new();
        let (program, _) = crate::loader::load_program(&mut sources, &src, None)
            .unwrap_or_else(|_| panic!("load"));
        let tir = crate::check::check(program).unwrap_or_else(|_| panic!("check"));
        let vir = crate::vir::build(&tir);
        let nir = crate::nir_lower::lower(&tir, &vir).unwrap_or_else(|_| panic!("lower"));
        let rir = crate::rir::build(&tir);
        let mut plan = super::server_plan(&tir, &rir, &nir);
        plan.locate(&sources);
        // The file is named as diagnostics name it (here, as it was given).
        let file = sources.file(sources.root().unwrap()).name.clone();
        assert_eq!(
            plan.count(OwnerKind::ServerAction, "Fill").to_string(),
            format!("unbounded (loop at {file}:11:3)")
        );
        assert_eq!(
            plan.count(OwnerKind::ServerAction, "Touch").to_string(),
            format!("unbounded (loop at {file}:24:3)")
        );
        assert!(file.ends_with("app.noon"));
        let _ = std::fs::remove_dir_all(&dir);
    }

    /// Residual policies: the route load and the mutation run exactly the
    /// counts the drive program asserts, and the viewer statement selects
    /// only the user columns the program reads.
    #[test]
    fn v07_residual_counts_and_viewer_columns() {
        let root = Path::new(env!("CARGO_MANIFEST_DIR"));
        let (tir, rir, _, nir) = compile(&root.join("tests/drive/v07_policy_residual.noon"));
        let plan = super::server_plan(&tir, &rir, &nir);
        assert_eq!(plan.count(OwnerKind::Route, "/").plus(3).to_string(), "4");
        assert_eq!(
            plan.count(OwnerKind::Mutation, "SetCode")
                .plus(7)
                .to_string(),
            "9"
        );
        assert_eq!(plan.viewer_cols, ["id"]);
        assert_eq!(plan.viewer_wire, ["id"]);
        let (tir, rir, _, nir) = compile(&root.join("examples/screenplay.noon"));
        let plan = super::server_plan(&tir, &rir, &nir);
        assert_eq!(
            plan.viewer_cols,
            ["id", "email", "display_name", "password_hash"]
        );
        assert_eq!(plan.viewer_wire, ["id", "email", "display_name"]);
    }

    /// A despawn runs one SELECT per cascading child table before its DELETE.
    #[test]
    fn v07_cascade_statements() {
        let root = Path::new(env!("CARGO_MANIFEST_DIR"));
        let (tir, rir, _, nir) = compile(&root.join("tests/drive/v07_cascade.noon"));
        let plan = super::server_plan(&tir, &rir, &nir);
        assert_eq!(
            plan.count(OwnerKind::Mutation, "DeleteBoard")
                .plus(6)
                .to_string(),
            "9"
        );
        let body: Vec<&str> = plan
            .statements(OwnerKind::Mutation, "DeleteBoard")
            .iter()
            .map(|&i| plan.stmts[i].as_str())
            .collect();
        assert_eq!(
            body[1..],
            [
                "SELECT t.\"id\", t.\"board\", t.\"text\" FROM \"card\" AS t WHERE t.\"board\" = ?",
                "DELETE FROM \"board\" WHERE \"id\" = ?",
            ]
        );
    }
}
