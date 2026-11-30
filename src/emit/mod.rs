//! ESM bundle emitter and `noon build` / `noon run` / `noon drive` execution.

mod js;
mod view;

use std::path::{Path, PathBuf};
use std::process::Stdio;

use crate::rir::RirProgram;
use crate::tir::TirProgram;
use crate::vir::VirProgram;

use js::{EmitSide, JsEmitter};

const CORE_MJS: &str = include_str!("../../runtime/core.mjs");
const SIM_DOM_MJS: &str = include_str!("../../runtime/sim_dom.mjs");
const CLIENT_STORE_MJS: &str = include_str!("../../runtime/client_store.mjs");
const SERVER_HOST_MJS: &str = include_str!("../../runtime/server_host.mjs");
const DRIVER_MJS: &str = include_str!("../../runtime/driver.mjs");

pub fn emit_bundle(
    tir: &TirProgram,
    rir: &RirProgram,
    vir: &VirProgram,
    out_dir: &Path,
) -> Result<(), String> {
    std::fs::create_dir_all(out_dir)
        .map_err(|e| format!("cannot create `{}`: {e}", out_dir.display()))?;

    let server_js = build_server_mjs(tir, rir, vir);
    let client_js = build_client_mjs(tir, rir, vir);
    let run_js = build_run_entry_mjs();
    let drive_js = build_drive_entry_mjs();

    write_file(out_dir, "schema.sql", &rir.ddl)?;
    write_file(out_dir, "app.css", &vir.css)?;
    write_file(out_dir, "core.mjs", CORE_MJS)?;
    write_file(out_dir, "sim_dom.mjs", SIM_DOM_MJS)?;
    write_file(out_dir, "client_store.mjs", CLIENT_STORE_MJS)?;
    write_file(out_dir, "server_host.mjs", SERVER_HOST_MJS)?;
    write_file(out_dir, "driver.mjs", DRIVER_MJS)?;
    write_file(out_dir, "server.mjs", &server_js)?;
    write_file(out_dir, "client.mjs", &client_js)?;
    write_file(out_dir, "run.mjs", &run_js)?;
    write_file(out_dir, "drive_entry.mjs", &drive_js)?;
    Ok(())
}

fn write_file(dir: &Path, name: &str, contents: &str) -> Result<(), String> {
    let path = dir.join(name);
    std::fs::write(&path, contents).map_err(|e| format!("cannot write `{}`: {e}", path.display()))
}

fn build_server_mjs(tir: &TirProgram, rir: &RirProgram, vir: &VirProgram) -> String {
    let mut js = JsEmitter::new(tir, rir, vir, EmitSide::Server);
    let mut out = String::new();
    out.push_str(
        "import { intAdd, intSub, intMul, intDiv, intRem, intNeg, floatCanon, floatFinite, floatToInt, floatFloor, floatCeil, floatRound, strLen, strSlice, strCmp, listGet, listSlice, checkLimit, OrderKey, newUuidV7, idOf, deepEq, toS, escapeHtml } from \"./core.mjs\";\n",
    );
    out.push_str("import { ClientStore } from \"./client_store.mjs\";\n");
    out.push_str(
        "import { SESSION_IDLE_TTL_MS, SESSION_ABSOLUTE_TTL_MS, formatSessionCookie, formatClearSessionCookie } from \"./server_host.mjs\";\n\n",
    );
    out.push_str(&format!(
        "export const schemaVersion = {:?};\n",
        rir.schema_version
    ));
    out.push_str("const SCHEMA_VERSION = schemaVersion;\n");
    out.push_str(&format!("export const ddl = {:?};\n", rir.ddl));
    out.push_str(&format!(
        "export const hasAuth = {};\n\n",
        tir.auth_user.is_some()
    ));

    out.push_str(&js.emit_initial_resources());
    out.push('\n');
    out.push_str(&js.emit_shared_header());
    out.push_str(&js.emit_server_logic());
    out.push_str(&view::emit_ssr_views(&mut js));
    out
}

fn build_client_mjs(tir: &TirProgram, rir: &RirProgram, vir: &VirProgram) -> String {
    let mut js = JsEmitter::new(tir, rir, vir, EmitSide::Client);
    let mut out = String::new();
    out.push_str(
        "import { intAdd, intSub, intMul, intDiv, intRem, intNeg, floatCanon, floatFinite, floatToInt, floatFloor, floatCeil, floatRound, strLen, strSlice, strCmp, listGet, listSlice, checkLimit, OrderKey, newUuidV7, idOf, deepEq, toS, escapeHtml } from \"./core.mjs\";\n",
    );
    out.push_str("import { ClientStore } from \"./client_store.mjs\";\n\n");

    out.push_str(&js.emit_initial_resources());
    out.push('\n');
    out.push_str(&js.emit_shared_header());
    out.push_str(&js.emit_local_defs());
    out.push_str(&view::emit_client_views(&mut js));
    out
}

fn build_run_entry_mjs() -> String {
    r#"import fs from "node:fs";
import path from "node:path";
import { fileURLToPath } from "node:url";
import * as app from "./server.mjs";
import { createSqliteHost, startHttpServer } from "./server_host.mjs";

const dir = path.dirname(fileURLToPath(import.meta.url));
const port = Number(process.argv[2] ?? "3000");
const dbPath = process.argv[3] ?? ":memory:";
const secureCookies = process.argv.includes("--secure-cookies");

const assets = {
  css: fs.readFileSync(path.join(dir, "app.css"), "utf8"),
  modules: {
    "client.mjs": fs.readFileSync(path.join(dir, "client.mjs"), "utf8"),
    "core.mjs": fs.readFileSync(path.join(dir, "core.mjs"), "utf8"),
    "sim_dom.mjs": fs.readFileSync(path.join(dir, "sim_dom.mjs"), "utf8"),
    "client_store.mjs": fs.readFileSync(path.join(dir, "client_store.mjs"), "utf8"),
  },
};

const host = createSqliteHost(dbPath, app.ddl);
startHttpServer(app, host, assets, port, { secureCookies });
"#
    .to_string()
}

fn build_drive_entry_mjs() -> String {
    r#"import fs from "node:fs";
import path from "node:path";
import { fileURLToPath } from "node:url";
import * as app from "./server.mjs";
import * as clientMod from "./client.mjs";
import { runDriveScript, readScriptFile } from "./driver.mjs";

const dir = path.dirname(fileURLToPath(import.meta.url));
const scriptArg = process.argv[2] ?? "-";

const assets = {
  css: fs.readFileSync(path.join(dir, "app.css"), "utf8"),
  modules: {
    "client.mjs": fs.readFileSync(path.join(dir, "client.mjs"), "utf8"),
    "core.mjs": fs.readFileSync(path.join(dir, "core.mjs"), "utf8"),
    "sim_dom.mjs": fs.readFileSync(path.join(dir, "sim_dom.mjs"), "utf8"),
    "client_store.mjs": fs.readFileSync(path.join(dir, "client_store.mjs"), "utf8"),
  },
};

const scriptText = readScriptFile(scriptArg);
await runDriveScript(app, clientMod, assets, scriptText);
"#
    .to_string()
}

pub fn run_drive(
    tir: &TirProgram,
    rir: &RirProgram,
    vir: &VirProgram,
    script: Option<&Path>,
) -> u8 {
    let tmp = temp_bundle_dir("drive");
    if let Err(msg) = emit_bundle(tir, rir, vir, &tmp) {
        eprintln!("noon: {msg}");
        return 1;
    }

    let script_arg = script
        .map(|p| p.to_string_lossy().into_owned())
        .unwrap_or_else(|| "-".to_string());

    let mut cmd = crate::node_command();
    cmd.arg("--disable-warning=ExperimentalWarning")
        .arg(tmp.join("drive_entry.mjs"))
        .arg(script_arg)
        .stdin(Stdio::inherit())
        .stdout(Stdio::inherit())
        .stderr(Stdio::inherit());

    let code = match cmd.status() {
        Ok(status) => status.code().unwrap_or(1) as u8,
        Err(e) => {
            eprintln!("noon: failed to launch node: {e}");
            1
        }
    };
    let _ = std::fs::remove_dir_all(&tmp);
    code
}

pub fn run_server(
    tir: &TirProgram,
    rir: &RirProgram,
    vir: &VirProgram,
    port: u16,
    db: Option<&Path>,
    secure_cookies: bool,
) -> u8 {
    let tmp = temp_bundle_dir("run");
    if let Err(msg) = emit_bundle(tir, rir, vir, &tmp) {
        eprintln!("noon: {msg}");
        return 1;
    }

    let db_arg = db
        .map(|p| p.to_string_lossy().into_owned())
        .unwrap_or_else(|| ":memory:".to_string());

    let mut cmd = crate::node_command();
    cmd.arg("--disable-warning=ExperimentalWarning")
        .arg(tmp.join("run.mjs"))
        .arg(port.to_string())
        .arg(db_arg);
    if secure_cookies {
        cmd.arg("--secure-cookies");
    }
    cmd.stdin(Stdio::inherit())
        .stdout(Stdio::inherit())
        .stderr(Stdio::inherit());

    let code = match cmd.status() {
        Ok(status) => status.code().unwrap_or(1) as u8,
        Err(e) => {
            eprintln!("noon: failed to launch node: {e}");
            1
        }
    };
    let _ = std::fs::remove_dir_all(&tmp);
    code
}

fn temp_bundle_dir(kind: &str) -> PathBuf {
    let nanos = std::time::SystemTime::now()
        .duration_since(std::time::UNIX_EPOCH)
        .map(|d| d.as_nanos())
        .unwrap_or(0);
    std::env::temp_dir().join(format!("noon_{kind}_{}_{nanos}", std::process::id()))
}
