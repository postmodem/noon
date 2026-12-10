use std::io::{BufRead, BufReader};
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};

fn noon_bin() -> PathBuf {
    if let Ok(path) = std::env::var("NOON_BIN") {
        return PathBuf::from(path);
    }
    PathBuf::from(env!("CARGO_BIN_EXE_noon"))
}

fn node_bin() -> String {
    std::env::var("NOON_NODE").unwrap_or_else(|_| "node".into())
}

struct IsolatedTmpDir {
    path: PathBuf,
}

impl IsolatedTmpDir {
    fn new(tag: &str) -> Self {
        use std::sync::atomic::{AtomicU64, Ordering};
        static COUNTER: AtomicU64 = AtomicU64::new(0);
        let n = COUNTER.fetch_add(1, Ordering::Relaxed);
        let path =
            std::env::temp_dir().join(format!("noon_test_tmp_{tag}_{}_{n}", std::process::id()));
        let _ = std::fs::remove_dir_all(&path);
        std::fs::create_dir_all(&path).expect("create isolated TMPDIR");
        Self { path }
    }

    fn path(&self) -> &Path {
        &self.path
    }

    fn assert_empty(&self, context: &str) {
        let entries: Vec<PathBuf> = std::fs::read_dir(&self.path)
            .unwrap_or_else(|e| panic!("read TMPDIR `{}` ({context}): {e}", self.path.display()))
            .filter_map(|e| e.ok().map(|e| e.path()))
            .collect();
        assert!(
            entries.is_empty(),
            "expected TMPDIR `{}` to be empty after {context}, found: {entries:?}",
            self.path.display()
        );
    }
}

impl Drop for IsolatedTmpDir {
    fn drop(&mut self) {
        let _ = std::fs::remove_dir_all(&self.path);
    }
}

/// Runs a bundle-launching `noon` command (`drive`, `seed`, `migrate`, or a
/// short-lived `run`) with an isolated `TMPDIR` and verifies that `TMPDIR` is
/// empty after the child exits.
fn run_noon_bundle<I, S>(args: I) -> std::process::Output
where
    I: IntoIterator<Item = S>,
    S: AsRef<std::ffi::OsStr>,
{
    let args_vec: Vec<std::ffi::OsString> = args
        .into_iter()
        .map(|s| s.as_ref().to_os_string())
        .collect();
    let label = args_vec
        .first()
        .map(|s| s.to_string_lossy().into_owned())
        .unwrap_or_else(|| "noon".into());
    let tmp = IsolatedTmpDir::new(&label);
    let out = Command::new(noon_bin())
        .args(&args_vec)
        .env("TMPDIR", tmp.path())
        .output()
        .expect("run noon bundle command");
    tmp.assert_empty(&format!("noon {args_vec:?}"));
    out
}

/// Spawns a bundle-launching `noon` child (`run` or piped `drive`) with an
/// isolated `TMPDIR`, returning the child and its `TMPDIR` guard so the caller
/// can assert emptiness after startup and exit.
fn spawn_noon_bundle<I, S>(
    args: I,
    stdin: Stdio,
    stdout: Stdio,
    stderr: Stdio,
) -> (std::process::Child, IsolatedTmpDir)
where
    I: IntoIterator<Item = S>,
    S: AsRef<std::ffi::OsStr>,
{
    let args_vec: Vec<std::ffi::OsString> = args
        .into_iter()
        .map(|s| s.as_ref().to_os_string())
        .collect();
    let label = args_vec
        .first()
        .map(|s| s.to_string_lossy().into_owned())
        .unwrap_or_else(|| "noon".into());
    let tmp = IsolatedTmpDir::new(&label);
    let child = Command::new(noon_bin())
        .args(&args_vec)
        .env("TMPDIR", tmp.path())
        .stdin(stdin)
        .stdout(stdout)
        .stderr(stderr)
        .spawn()
        .expect("spawn noon bundle command");
    (child, tmp)
}

fn update_expect() -> bool {
    std::env::var("UPDATE_EXPECT").as_deref() == Ok("1")
}

fn assert_golden(expected_path: &Path, actual: &str) {
    if update_expect() {
        std::fs::write(expected_path, actual).expect("write expected golden");
        return;
    }
    let expected = std::fs::read_to_string(expected_path).unwrap_or_else(|_| {
        panic!(
            "missing golden file `{}`; re-run with UPDATE_EXPECT=1",
            expected_path.display()
        )
    });
    assert_eq!(
        actual,
        expected,
        "mismatch in `{}` (run with UPDATE_EXPECT=1 to update)",
        expected_path.display()
    );
}

#[test]
fn cli_version_and_help() {
    let out = Command::new(noon_bin())
        .arg("--version")
        .output()
        .expect("run noon --version");
    assert!(out.status.success());
    let stdout = String::from_utf8_lossy(&out.stdout);
    assert_eq!(stdout, format!("noon {}\n", env!("CARGO_PKG_VERSION")));
}

#[test]
fn fail_programs() {
    let fail_dir = PathBuf::from("tests/fail");
    let mut entries: Vec<PathBuf> = std::fs::read_dir(&fail_dir)
        .expect("read tests/fail")
        .filter_map(|e| e.ok().map(|e| e.path()))
        .filter(|p| p.extension().and_then(|s| s.to_str()) == Some("noon"))
        .collect();
    entries.sort();
    assert!(!entries.is_empty(), "tests/fail must contain .noon tests");

    for path in entries {
        let mut cmd = Command::new(noon_bin());
        cmd.args(["check", path.to_str().unwrap()]);
        // `tests/fail/NAME/migrations/` holds the migrations of `NAME.noon`, when present.
        let mig_dir = path.with_extension("").join("migrations");
        if mig_dir.is_dir() {
            cmd.arg("--migrations").arg(&mig_dir);
        }
        let out = cmd.output().expect("run noon check");
        assert!(
            !out.status.success(),
            "expected `{}` to fail `noon check`, but it succeeded",
            path.display()
        );
        let stderr = String::from_utf8_lossy(&out.stderr);
        let err_path = path.with_extension("err");
        assert_golden(&err_path, &stderr);
    }
}

#[test]
fn plan_programs() {
    let mut dirs = vec![PathBuf::from("tests/plan"), PathBuf::from("tests/drive")];
    if PathBuf::from("examples").is_dir() {
        dirs.push(PathBuf::from("examples"));
    }
    let mut count = 0usize;
    for dir in dirs {
        let mut entries: Vec<PathBuf> = std::fs::read_dir(&dir)
            .expect("read plan dir")
            .filter_map(|e| e.ok().map(|e| e.path()))
            .filter(|p| p.extension().and_then(|s| s.to_str()) == Some("noon"))
            .collect();
        entries.sort();
        for path in entries {
            let plan_path = path.with_extension("plan");
            if dir.as_os_str() == "examples" && !plan_path.exists() && !update_expect() {
                continue;
            }
            // A drive program has its plan checked when it has a `.plan` golden.
            if dir.as_os_str() == "tests/drive" && !plan_path.exists() {
                continue;
            }
            count += 1;
            let out = Command::new(noon_bin())
                .args(["plan", path.to_str().unwrap()])
                .output()
                .expect("run noon plan");
            assert!(
                out.status.success(),
                "noon plan `{}` failed: {}",
                path.display(),
                String::from_utf8_lossy(&out.stderr)
            );
            let stdout = String::from_utf8_lossy(&out.stdout);
            assert_golden(&plan_path, &stdout);

            let out2 = Command::new(noon_bin())
                .args(["plan", path.to_str().unwrap()])
                .output()
                .expect("run noon plan twice");
            assert_eq!(out.stdout, out2.stdout, "noon plan must be deterministic");
        }
    }
    assert!(count > 0, "expected at least one plan golden");
}

#[test]
fn sim_programs() {
    let mut dirs = vec![PathBuf::from("tests/drive")];
    if PathBuf::from("examples").is_dir() {
        dirs.push(PathBuf::from("examples"));
    }
    let mut count = 0usize;
    for dir in dirs {
        let mut entries: Vec<PathBuf> = std::fs::read_dir(&dir)
            .expect("read drive dir")
            .filter_map(|e| e.ok().map(|e| e.path()))
            .filter(|p| p.extension().and_then(|s| s.to_str()) == Some("noon"))
            .collect();
        entries.sort();

        for path in entries {
            let drive_path = path.with_extension("drive");
            if !drive_path.exists() || path.with_extension("err").exists() {
                continue;
            }
            count += 1;
            let out = run_noon_bundle([
                "drive",
                path.to_str().unwrap(),
                drive_path.to_str().unwrap(),
            ]);
            assert!(
                out.status.success(),
                "noon drive `{}` failed:\nstdout:\n{}\nstderr:\n{}",
                path.display(),
                String::from_utf8_lossy(&out.stdout),
                String::from_utf8_lossy(&out.stderr)
            );
            let stdout = String::from_utf8_lossy(&out.stdout);
            let expected_path = path.with_extension("out");
            assert_golden(&expected_path, &stdout);

            // Determinism: identical second invocation matches byte for byte.
            let out2 = run_noon_bundle([
                "drive",
                path.to_str().unwrap(),
                drive_path.to_str().unwrap(),
            ]);
            assert_eq!(
                out.stdout,
                out2.stdout,
                "noon drive `{}` must be byte-for-byte deterministic",
                path.display()
            );
        }
    }
    assert!(count > 0, "expected at least one drive test");
}

#[test]
fn sim_programs_expected_failures() {
    let mut entries: Vec<PathBuf> = std::fs::read_dir("tests/drive")
        .expect("read drive dir")
        .filter_map(|e| e.ok().map(|e| e.path()))
        .filter(|p| p.extension().and_then(|s| s.to_str()) == Some("err"))
        .collect();
    entries.sort();
    assert!(
        !entries.is_empty(),
        "expected at least one failing drive test"
    );

    for err_path in entries {
        let program = err_path.with_extension("noon");
        let drive_path = err_path.with_extension("drive");
        let out = run_noon_bundle([
            "drive",
            program.to_str().unwrap(),
            drive_path.to_str().unwrap(),
        ]);
        assert!(
            !out.status.success(),
            "noon drive `{}` should fail:\nstdout:\n{}",
            program.display(),
            String::from_utf8_lossy(&out.stdout)
        );
        assert_golden(&err_path, &String::from_utf8_lossy(&out.stderr));
    }
}

#[test]
fn v07_screenplay_drives() {
    let program = PathBuf::from("examples/screenplay.noon");
    let mut scripts: Vec<PathBuf> = std::fs::read_dir("tests/drive/v07")
        .expect("read tests/drive/v07")
        .filter_map(|e| e.ok().map(|e| e.path()))
        .filter(|p| p.extension().and_then(|s| s.to_str()) == Some("drive"))
        .collect();
    scripts.sort();
    assert!(
        !scripts.is_empty(),
        "expected at least one v07 drive script"
    );

    for script in scripts {
        let run =
            || run_noon_bundle(["drive", program.to_str().unwrap(), script.to_str().unwrap()]);
        let out = run();
        assert!(
            out.status.success(),
            "noon drive `{}` failed:\nstdout:\n{}\nstderr:\n{}",
            script.display(),
            String::from_utf8_lossy(&out.stdout),
            String::from_utf8_lossy(&out.stderr)
        );
        assert_golden(
            &script.with_extension("out"),
            &String::from_utf8_lossy(&out.stdout),
        );
        assert_eq!(
            out.stdout,
            run().stdout,
            "noon drive `{}` must be byte-for-byte deterministic",
            script.display()
        );
    }
}

#[test]
fn primitive_exactness() {
    let script = r#"
import assert from "node:assert/strict";
import {
  MAX_SAFE_INT, intAdd, intDiv, intRem, floatCanon, floatFinite, floatRound,
  strLen, strSlice, strCmp, OrderKey, NoonTrap
} from "./runtime/core.mjs";

assert.throws(() => intAdd(MAX_SAFE_INT, 1), (e) => e instanceof NoonTrap && e.code === "IntOverflow");
assert.equal(intDiv(-7, 2), -3);
assert.equal(intRem(-7, 2), -1);
assert.throws(() => intDiv(1, 0), (e) => e instanceof NoonTrap && e.code === "DivByZero");
assert.ok(Object.is(floatCanon(-0.0), 0));
assert.throws(() => floatFinite(NaN), (e) => e instanceof NoonTrap && e.code === "NonFiniteFloat");
assert.throws(() => floatFinite(Infinity), (e) => e instanceof NoonTrap && e.code === "NonFiniteFloat");
assert.equal(floatRound(0.5), 1);
assert.equal(floatRound(-0.5), -1);
assert.equal(floatRound(2.5), 3);
assert.equal(floatRound(-2.5), -3);
assert.ok(Object.is(floatRound(0.49999999999999994), 0));
assert.ok(Object.is(floatRound(-0.4), 0));
assert.equal(floatRound(4503599627370497), 4503599627370497);
assert.equal(floatRound(-4503599627370497), -4503599627370497);
assert.equal(strLen("a😀b"), 3);
assert.equal(strSlice("a😀b", 1, 2), "😀");
assert.throws(() => strSlice("a😀b", 0, 4), (e) => e instanceof NoonTrap && e.code === "OutOfBounds");
assert.ok(strCmp("B", "a") < 0);
const k1 = OrderKey.first();
const k2 = OrderKey.after(k1);
const mid = OrderKey.between(k1, k2);
assert.ok(strCmp(k1, mid) < 0 && strCmp(mid, k2) < 0);
assert.throws(() => OrderKey.between(k2, k1), (e) => e instanceof NoonTrap && e.code === "InvalidOrderKeyRange");
assert.throws(() => OrderKey.between(k1, k1), (e) => e instanceof NoonTrap && e.code === "InvalidOrderKeyRange");

import { createSqliteHost } from "./runtime/server_host.mjs";
const prodHost = createSqliteHost(":memory:", "");
const rA = prodHost.crypto.randomBytes(16).toString("hex");
const rB = prodHost.crypto.randomBytes(16).toString("hex");
assert.notEqual(rA, rB, "production randomBytes must not reuse a fixed seed");
const phc = await prodHost.crypto.hashPassword("correct-horse");
assert.ok(phc.startsWith("$scrypt$n=65536,r=8,p=2$"), `expected OWASP scrypt PHC, got ${phc}`);
assert.equal(await prodHost.crypto.verifyPassword("correct-horse", phc), true);
assert.equal(await prodHost.crypto.verifyPassword("wrong-horse", phc), false);
assert.equal(await prodHost.crypto.verifyPassword("any-password", null), false);
assert.equal(await prodHost.crypto.verifyPassword("any-password", "not-a-phc-hash"), false);
prodHost.sql.close();
"#;
    let out = Command::new(node_bin())
        .args(["--input-type=module", "-e", script])
        .env_remove("LD_LIBRARY_PATH")
        .output()
        .expect("run primitive_exactness in node");
    assert!(
        out.status.success(),
        "primitive_exactness failed:\n{}",
        String::from_utf8_lossy(&out.stderr)
    );
}

#[test]
fn build_determinism() {
    let base = std::env::temp_dir().join(format!("noon_det_{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&base);

    for (idx, prog) in [
        "tests/drive/reactivity_and_ssr.noon",
        "examples/screenplay.noon",
    ]
    .iter()
    .enumerate()
    {
        let d1 = base.join(format!("a_{idx}"));
        let d2 = base.join(format!("b_{idx}"));

        for d in [&d1, &d2] {
            let out = Command::new(noon_bin())
                .args(["build", prog, "-o", d.to_str().unwrap()])
                .output()
                .expect("run noon build");
            assert!(
                out.status.success(),
                "noon build `{prog}` failed: {}",
                String::from_utf8_lossy(&out.stderr)
            );
        }

        // Every file of both bundles: the same set, byte for byte.
        let files1 = bundle_files(&d1);
        let files2 = bundle_files(&d2);
        assert_eq!(
            files1, files2,
            "build of `{prog}` wrote different file sets"
        );
        for file in ["server.mjs", "client.mjs", "schema.sql", "app.css"] {
            assert!(
                files1.iter().any(|f| f == file),
                "build of `{prog}` has no `{file}`"
            );
        }
        for file in &files1 {
            let a = std::fs::read(d1.join(file)).unwrap();
            let b = std::fs::read(d2.join(file)).unwrap();
            assert_eq!(
                a, b,
                "non-deterministic build output in `{prog}` -> `{file}`"
            );
        }
    }

    let _ = std::fs::remove_dir_all(&base);
}

/// Every file under `dir`, as sorted relative paths with `/` separators.
fn bundle_files(dir: &Path) -> Vec<String> {
    fn walk(root: &Path, dir: &Path, out: &mut Vec<String>) {
        for e in std::fs::read_dir(dir).unwrap() {
            let p = e.unwrap().path();
            if p.is_dir() {
                walk(root, &p, out);
            } else {
                let rel = p.strip_prefix(root).unwrap();
                let parts: Vec<String> = rel
                    .components()
                    .map(|c| c.as_os_str().to_string_lossy().into_owned())
                    .collect();
                out.push(parts.join("/"));
            }
        }
    }
    let mut out = Vec::new();
    walk(dir, dir, &mut out);
    out.sort();
    out
}

#[test]
fn live_http_server_smoke() {
    let base = std::env::temp_dir().join(format!("noon_http_{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&base);
    std::fs::create_dir_all(&base).unwrap();
    let db_path = base.join("app.db");

    // Pick examples/screenplay.noon once it exists, otherwise tests/drive/auth_and_policies.noon.
    let prog = if Path::new("examples/screenplay.noon").exists() {
        "examples/screenplay.noon"
    } else {
        "tests/drive/auth_and_policies.noon"
    };

    // Build DDL + schema_version first so we can seed SQLite cleanly.
    let sql_out = Command::new(noon_bin())
        .args(["emit-sql", prog])
        .output()
        .expect("emit-sql");
    assert!(sql_out.status.success());

    let plan_out = Command::new(noon_bin())
        .args(["plan", prog])
        .output()
        .expect("plan");
    assert!(plan_out.status.success());
    let plan_str = String::from_utf8_lossy(&plan_out.stdout);
    let schema_ver = plan_str
        .lines()
        .find_map(|l| l.strip_prefix("schema_version: "))
        .expect("schema_version in plan")
        .trim()
        .to_string();

    // Seed the database using first-class `noon seed --json` (zero raw SQLite inserts).
    let seed_out = run_noon_bundle([
        "seed",
        prog,
        "DemoScreenplay",
        "--db",
        db_path.to_str().unwrap(),
        "--json",
    ]);
    assert!(
        seed_out.status.success(),
        "noon seed failed:\n{}",
        String::from_utf8_lossy(&seed_out.stderr)
    );
    let seed_json_str = String::from_utf8_lossy(&seed_out.stdout).trim().to_string();

    // Start `noon run --port 0 --db <tmp>` against the seeded database.
    let (mut child, run_tmp) = spawn_noon_bundle(
        [
            "run",
            prog,
            "--port",
            "0",
            "--db",
            db_path.to_str().unwrap(),
        ],
        Stdio::null(),
        Stdio::piped(),
        Stdio::piped(),
    );

    let stdout = child.stdout.take().unwrap();
    let mut reader = BufReader::new(stdout);
    let mut line = String::new();
    reader.read_line(&mut line).expect("read start-up line");
    let manifest_dir = std::env::temp_dir().join(format!("noon_manifest_{}", std::process::id()));
    let built = Command::new(noon_bin())
        .args(["build", "examples/screenplay.noon", "-o"])
        .arg(&manifest_dir)
        .output()
        .expect("run noon build");
    assert!(built.status.success());
    let manifest = std::fs::read_to_string(manifest_dir.join("manifest.json")).unwrap();
    let _ = std::fs::remove_dir_all(&manifest_dir);
    let field = |k: &str| {
        let i = manifest.find(&format!("\"{k}\":\"")).unwrap() + k.len() + 4;
        manifest[i..i + manifest[i..].find('"').unwrap()].to_string()
    };
    assert!(manifest.starts_with("{\"noon\":\"") && manifest.ends_with("\"}\n"));
    assert_eq!(
        line,
        format!(
            "schema_version {}, stmt_table_sha256 {}\n",
            field("schema_version"),
            field("stmt_table_sha256")
        ),
        "the start-up line names the manifest's values"
    );
    line.clear();
    reader.read_line(&mut line).expect("read listening line");
    let base_url = line
        .trim()
        .strip_prefix("listening ")
        .unwrap_or_else(|| panic!("expected `listening http://...`, got `{line}`"))
        .to_string();

    // Run Node HTTP verification script against the live server (zero raw SQLite inserts).
    let verify_js = format!(
        r#"
import assert from "node:assert/strict";

const seeded = JSON.parse({seed_json:?}).result;
const scriptId = seeded.script;
const b1Id = seeded.b1;
const base = {base_url:?};

// 0. Authenticate seeded Alice via real POST /_noon/action Login (real OWASP scrypt verify).
const rLogin = await fetch(`${{base}}/_noon/action`, {{
  method: "POST",
  headers: {{ "content-type": "application/json", "x-noon-request": "1" }},
  body: JSON.stringify({{ schema_version: {schema_ver:?}, path: null, action: "Login", args: {{ email: "alice@example.com", password: "alice-dev-pass" }} }}),
}});
assert.equal(rLogin.status, 200);
const loginCookie = (rLogin.headers.get("set-cookie") ?? "").split(";")[0];
assert.ok(loginCookie.startsWith("noon_session="), `expected noon_session cookie, got ${{loginCookie}}`);
const jLogin = await rLogin.json();
assert.equal(jLogin.status, "ok");
assert.equal(jLogin.value.__tag, "Ok");
const cookie = loginCookie;

// Mutate b1 to include a `</script>` payload so we verify XSS escaping in __noon_init.
const rXss = await fetch(`${{base}}/_noon/mutate`, {{
  method: "POST",
  headers: {{ cookie, "content-type": "application/json", "x-noon-request": "1" }},
  body: JSON.stringify({{ client_id: "c_xss", mutation_id: 1, schema_version: {schema_ver:?}, path: null, mutation: "UpdateBlockText", args: {{ block: b1Id, text: "INT. LAB </script> - DAY" }} }}),
}});
assert.equal(rXss.status, 200);

// 1. SSR HTML 200 + XSS-safe __noon_init escaping + no raw password_hash
const r1 = await fetch(`${{base}}/scripts/${{scriptId}}`, {{ headers: {{ cookie }} }});
assert.equal(r1.status, 200);
const html1 = await r1.text();
assert.ok(html1.includes("\\u003c/script\\u003e"), "expected escaped </script> in __noon_init");
assert.ok(!html1.includes("$scrypt$"), "server column must never appear in HTML");

// 2. JSON snapshot 200
const r2 = await fetch(`${{base}}/scripts/${{scriptId}}`, {{ headers: {{ cookie, accept: "application/vnd.noon+json" }} }});
assert.equal(r2.status, 200);
const j2 = await r2.json();
assert.equal(j2.status, "ok");

// 3. CSS 200 at its hashed URL
const cssPath = /\/_noon\/app\.[0-9a-f]{{16}}\.css/.exec(html1)[0];
const r3 = await fetch(`${{base}}${{cssPath}}`);
assert.equal(r3.status, 200);
assert.ok((await r3.text()).includes("@layer reset"));

// 4. CSRF rejection without X-Noon-Request: 1
const r4 = await fetch(`${{base}}/_noon/mutate`, {{
  method: "POST",
  headers: {{ cookie, "content-type": "application/json" }},
  body: JSON.stringify({{ client_id: "c_smoke", mutation_id: 1, schema_version: {schema_ver:?}, path: null, mutation: "UpdateBlockText", args: {{ block: b1Id, text: "nope" }} }}),
}});
assert.equal(r4.status, 403);

// 5. Valid mutation + SQLite persistence
const r5 = await fetch(`${{base}}/_noon/mutate`, {{
  method: "POST",
  headers: {{ cookie, "content-type": "application/json", "x-noon-request": "1" }},
  body: JSON.stringify({{ client_id: "c_smoke", mutation_id: 1, schema_version: {schema_ver:?}, path: null, mutation: "UpdateBlockText", args: {{ block: b1Id, text: "EXT. ROOFTOP - NIGHT" }} }}),
}});
assert.equal(r5.status, 200);
const j5 = await r5.json();
assert.equal(j5.status, "ok");

// 6. Subsequent SSR reflects updated text + auth cache headers
const r6 = await fetch(`${{base}}/scripts/${{scriptId}}`, {{ headers: {{ cookie }} }});
assert.equal(r6.status, 200);
assert.equal(r6.headers.get("cache-control"), "private, no-store");
assert.ok((r6.headers.get("vary") ?? "").toLowerCase().includes("cookie"));
const html6 = await r6.text();
assert.ok(html6.includes("EXT. ROOFTOP - NIGHT"));

// 7. Anonymous GET on protected route returns 302 -> /login (HTML) and JSON redirect
const r7a = await fetch(`${{base}}/scripts/${{scriptId}}`, {{ redirect: "manual" }});
assert.equal(r7a.status, 302);
assert.equal(r7a.headers.get("location"), "/login");
assert.equal(r7a.headers.get("cache-control"), "private, no-store");
assert.ok((r7a.headers.get("vary") ?? "").toLowerCase().includes("cookie"));

const r7b = await fetch(`${{base}}/scripts/${{scriptId}}`, {{ headers: {{ accept: "application/vnd.noon+json" }} }});
assert.equal(r7b.status, 200);
const j7b = await r7b.json();
assert.equal(j7b.status, "redirect");
assert.equal(j7b.location, "/login");

// 8. CSRF rejection on /_noon/action (missing X-Noon-Request & cross-site Sec-Fetch-Site)
const r8a = await fetch(`${{base}}/_noon/action`, {{
  method: "POST",
  headers: {{ "content-type": "application/json" }},
  body: JSON.stringify({{ schema_version: {schema_ver:?}, path: null, action: "SignUp", args: {{ email: "x@example.com", display_name: "X", password: "password123" }} }}),
}});
assert.equal(r8a.status, 403);

const r8b = await fetch(`${{base}}/_noon/action`, {{
  method: "POST",
  headers: {{ "content-type": "application/json", "x-noon-request": "1", "sec-fetch-site": "cross-site" }},
  body: JSON.stringify({{ schema_version: {schema_ver:?}, path: null, action: "SignUp", args: {{ email: "x@example.com", display_name: "X", password: "password123" }} }}),
}});
assert.equal(r8b.status, 403);

// 9. Live SignUp via POST /_noon/action -> real scrypt hash + Set-Cookie + zero password_hash in payload
const r9 = await fetch(`${{base}}/_noon/action`, {{
  method: "POST",
  headers: {{ "content-type": "application/json", "x-noon-request": "1" }},
  body: JSON.stringify({{ schema_version: {schema_ver:?}, path: null, action: "SignUp", args: {{ email: "Live@Example.com", display_name: "Live User", password: "live-password-1" }} }}),
}});
assert.equal(r9.status, 200);
const setCookie9 = r9.headers.get("set-cookie") ?? "";
assert.ok(setCookie9.startsWith("noon_session="), `expected noon_session cookie, got ${{setCookie9}}`);
assert.ok(setCookie9.includes("HttpOnly") && setCookie9.includes("SameSite=Lax"));
const liveCookie = setCookie9.split(";")[0];
const j9 = await r9.json();
assert.equal(j9.status, "ok");
assert.equal(j9.session_changed, true);
assert.equal(j9.value.__tag, "Ok");
assert.equal(j9.value.value.email, "live@example.com");
assert.equal("password_hash" in j9.value.value, false);

// 10. CreateScreenplay with new session cookie + SSR view renders display_name & never password_hash
const r10 = await fetch(`${{base}}/_noon/action`, {{
  method: "POST",
  headers: {{ cookie: liveCookie, "content-type": "application/json", "x-noon-request": "1" }},
  body: JSON.stringify({{ schema_version: {schema_ver:?}, path: null, action: "CreateScreenplay", args: {{ title: "Live Script" }} }}),
}});
assert.equal(r10.status, 200);
const j10 = await r10.json();
assert.equal(j10.status, "ok");
assert.equal(j10.value.__tag, "Ok");
const newScriptId = j10.value.value.id;

const r10b = await fetch(`${{base}}/scripts/${{newScriptId}}`, {{ headers: {{ cookie: liveCookie }} }});
assert.equal(r10b.status, 200);
const html10 = await r10b.text();
assert.ok(html10.includes("Live Script"));
assert.ok(html10.includes("Live User"));
assert.ok(!html10.includes("$scrypt$"));

// 11. ChangePassword rotates session cookie, Logout clears cookie, Login verifies new password
const r11a = await fetch(`${{base}}/_noon/action`, {{
  method: "POST",
  headers: {{ cookie: liveCookie, "content-type": "application/json", "x-noon-request": "1" }},
  body: JSON.stringify({{ schema_version: {schema_ver:?}, path: null, action: "ChangePassword", args: {{ current_password: "live-password-1", new_password: "live-password-2" }} }}),
}});
assert.equal(r11a.status, 200);
const rotatedCookie = (r11a.headers.get("set-cookie") ?? "").split(";")[0];
assert.ok(rotatedCookie.startsWith("noon_session=") && rotatedCookie !== liveCookie);

const r11b = await fetch(`${{base}}/_noon/action`, {{
  method: "POST",
  headers: {{ cookie: rotatedCookie, "content-type": "application/json", "x-noon-request": "1" }},
  body: JSON.stringify({{ schema_version: {schema_ver:?}, path: null, action: "Logout", args: {{}} }}),
}});
assert.equal(r11b.status, 200);
assert.ok((r11b.headers.get("set-cookie") ?? "").includes("Max-Age=0"));

// Old cookie after Logout redirects to /login
const r11c = await fetch(`${{base}}/scripts/${{newScriptId}}`, {{ headers: {{ cookie: rotatedCookie }}, redirect: "manual" }});
assert.equal(r11c.status, 302);
assert.equal(r11c.headers.get("location"), "/login");

// Login with wrong password returns Error; Login with new password returns Ok + fresh cookie
const r11d = await fetch(`${{base}}/_noon/action`, {{
  method: "POST",
  headers: {{ "content-type": "application/json", "x-noon-request": "1" }},
  body: JSON.stringify({{ schema_version: {schema_ver:?}, path: null, action: "Login", args: {{ email: "live@example.com", password: "live-password-1" }} }}),
}});
assert.equal(r11d.status, 200);
const j11d = await r11d.json();
assert.equal(j11d.value.__tag, "Error");

const r11e = await fetch(`${{base}}/_noon/action`, {{
  method: "POST",
  headers: {{ "content-type": "application/json", "x-noon-request": "1" }},
  body: JSON.stringify({{ schema_version: {schema_ver:?}, path: null, action: "Login", args: {{ email: "live@example.com", password: "live-password-2" }} }}),
}});
assert.equal(r11e.status, 200);
const j11e = await r11e.json();
assert.equal(j11e.value.__tag, "Ok");
assert.ok((r11e.headers.get("set-cookie") ?? "").startsWith("noon_session="));

// 12. Compression by Accept-Encoding, hashed assets, and the document shell.
const http = await import("node:http");
const zlib = await import("node:zlib");
const {{ createHash }} = await import("node:crypto");
function raw(path, headers = {{}}) {{
  return new Promise((resolve, reject) => {{
    const req = http.request(`${{base}}${{path}}`, {{ headers }}, (res) => {{
      const chunks = [];
      res.on("data", (c) => chunks.push(c));
      res.on("end", () => resolve({{ status: res.statusCode, headers: res.headers, body: Buffer.concat(chunks) }}));
    }});
    req.on("error", reject);
    req.end();
  }});
}}
const page = `/scripts/${{scriptId}}`;
const plain = await raw(page, {{ cookie }});
assert.equal(plain.status, 200);
assert.equal(plain.headers["content-encoding"], undefined);
assert.ok(plain.body.length >= 1024, `SSR body is ${{plain.body.length}} bytes`);
assert.equal(plain.headers["vary"], "Cookie, Accept-Encoding");
const brPage = await raw(page, {{ cookie, "accept-encoding": "br" }});
assert.equal(brPage.headers["content-encoding"], "br");
assert.ok(zlib.brotliDecompressSync(brPage.body).equals(plain.body));
assert.equal(brPage.headers["vary"], "Cookie, Accept-Encoding");
const gzPage = await raw(page, {{ cookie, "accept-encoding": "gzip" }});
assert.equal(gzPage.headers["content-encoding"], "gzip");
assert.ok(zlib.gunzipSync(gzPage.body).equals(plain.body));
const starPage = await raw(page, {{ cookie, "accept-encoding": "*" }});
assert.equal(starPage.headers["content-encoding"], "br");
assert.ok(zlib.brotliDecompressSync(starPage.body).equals(plain.body));
const idPage = await raw(page, {{ cookie, "accept-encoding": "identity;q=0" }});
assert.equal(idPage.headers["content-encoding"], undefined);
assert.ok(idPage.body.equals(plain.body));

// Responses under 1,024 bytes are uncompressed.
const small = await raw("/_noon/client.mjs", {{ "accept-encoding": "br, gzip" }});
assert.ok(small.body.length < 1024);
assert.equal(small.headers["content-encoding"], undefined);
assert.ok(!(small.headers["vary"] ?? "").includes("Accept-Encoding"));

// The shell: one module script, each hashed asset referenced once.
const html = plain.body.toString("utf8");
const clientRefs = html.match(/\/_noon\/client\.[0-9a-f]{{16}}\.mjs/g) ?? [];
const cssRefs = html.match(/\/_noon\/app\.[0-9a-f]{{16}}\.css/g) ?? [];
assert.equal(clientRefs.length, 1, "client module referenced once");
assert.equal(cssRefs.length, 1, "stylesheet referenced once");
assert.equal((html.match(/<script type="module"/g) ?? []).length, 1);
assert.equal((html.match(/<script/g) ?? []).length, 2);
assert.ok(html.startsWith(`<!doctype html><html><head><meta charset="utf-8"><link rel="stylesheet" href="${{cssRefs[0]}}"><script type="module" src="${{clientRefs[0]}}"></script></head><body>`));
assert.ok(/<script id="__noon_init" type="application\/json">[^<]*<\/script><\/body><\/html>$/.test(html));

// Hashed assets: immutable caching, the hash of their bytes, precompressed bodies.
for (const [assetPath, type] of [[clientRefs[0], "text/javascript"], [cssRefs[0], "text/css"]]) {{
  const a = await raw(assetPath);
  assert.equal(a.status, 200, assetPath);
  assert.equal(a.headers["cache-control"], "public, max-age=31536000, immutable");
  assert.ok(a.headers["content-type"].startsWith(type));
  const h = createHash("sha256").update(a.body).digest("hex").slice(0, 16);
  assert.ok(assetPath.includes(`.${{h}}.`), `${{assetPath}} names the hash of its bytes`);
  if (a.body.length >= 1024) {{
    const b = await raw(assetPath, {{ "accept-encoding": "gzip, br" }});
    assert.equal(b.headers["content-encoding"], "br");
    assert.equal(b.headers["cache-control"], "public, max-age=31536000, immutable");
    assert.ok(zlib.brotliDecompressSync(b.body).equals(a.body));
    const g = await raw(assetPath, {{ "accept-encoding": "gzip" }});
    assert.equal(g.headers["content-encoding"], "gzip");
    assert.ok(zlib.gunzipSync(g.body).equals(a.body));
  }}
}}
const clientSrc = (await raw(clientRefs[0])).body.toString("utf8");
assert.ok(!/^import /m.test(clientSrc), "client module imports nothing");

// The unhashed paths are gone.
assert.equal((await raw("/_noon/client.mjs")).status, 404);
assert.equal((await raw("/_noon/app.css")).status, 404);
assert.equal((await raw("/_noon/core.mjs")).status, 404);
assert.equal((await raw(clientRefs[0].replace(/\.[0-9a-f]{{16}}\./, ".0000000000000000."))).status, 404);

// HTML and JSON keep private caching.
const snapRes = await raw(page, {{ cookie, accept: "application/vnd.noon+json", "accept-encoding": "br" }});
assert.equal(snapRes.headers["cache-control"], "private, no-store");
assert.equal(plain.headers["cache-control"], "private, no-store");
"#,
        seed_json = seed_json_str,
        base_url = base_url,
        schema_ver = schema_ver,
    );

    let check = Command::new(node_bin())
        .args([
            "--disable-warning=ExperimentalWarning",
            "--input-type=module",
            "-e",
            &verify_js,
        ])
        .env_remove("LD_LIBRARY_PATH")
        .output()
        .expect("run live HTTP check");

    let _ = child.kill();
    let _ = child.wait();
    run_tmp.assert_empty("live_http_server_smoke noon run");
    let _ = std::fs::remove_dir_all(&base);

    assert!(
        check.status.success(),
        "live_http_server_smoke failed:\nstdout:\n{}\nstderr:\n{}",
        String::from_utf8_lossy(&check.stdout),
        String::from_utf8_lossy(&check.stderr)
    );
}

#[test]
fn v02_color_and_overlay_determinism() {
    let base = std::env::temp_dir().join(format!("noon_v02_css_{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&base);
    std::fs::create_dir_all(&base).unwrap();

    let prog_a = r##"
theme Studio {
  color {
    bg: Color.rgba(246, 244, 239, 255)
    ink: Color.hex("#1c1917ff")
  }
  when Media::Dark {
    color {
      bg: Color.hex("#141312")
    }
  }
}

style BoxA {
  bg: Color.rgba(28, 25, 23, 128)
  when State::Hover {
    ink: Theme.color.ink
  }
  when Media::Print {
    bg: Color.hex("#1c191780")
  }
}

style BoxB {
  bg: Color.hex("#1c191780")
}

route "/" to Home {
  when Route::Loading {
    P("...")
  }
  when Route::NotFound {
    P("...")
  }
}

view Home {
  Main(style: BoxA) {
    P("hi", style: BoxB)
  }
}
"##;

    // Reverse theme overlay and style overlay declaration order; output must be byte-identical.
    let prog_b = r##"
theme Studio {
  when Media::Dark {
    color {
      bg: Color.hex("#141312")
    }
  }
  color {
    bg: Color.hex("#f6f4ef")
    ink: Color.rgb(28, 25, 23)
  }
}

style BoxA {
  when Media::Print {
    bg: Color.rgba(28, 25, 23, 128)
  }
  when State::Hover {
    ink: Theme.color.ink
  }
  bg: Color.hex("#1c191780")
}

style BoxB {
  bg: Color.rgba(28, 25, 23, 128)
}

route "/" to Home {
  when Route::Loading {
    P("...")
  }
  when Route::NotFound {
    P("...")
  }
}

view Home {
  Main(style: BoxA) {
    P("hi", style: BoxB)
  }
}
"##;

    let path_a = base.join("a.noon");
    let path_b = base.join("b.noon");
    std::fs::write(&path_a, prog_a).unwrap();
    std::fs::write(&path_b, prog_b).unwrap();

    let css_a = Command::new(noon_bin())
        .args(["emit-css", path_a.to_str().unwrap()])
        .output()
        .expect("emit-css a");
    let css_b = Command::new(noon_bin())
        .args(["emit-css", path_b.to_str().unwrap()])
        .output()
        .expect("emit-css b");

    assert!(
        css_a.status.success(),
        "emit-css a failed: {}",
        String::from_utf8_lossy(&css_a.stderr)
    );
    assert!(
        css_b.status.success(),
        "emit-css b failed: {}",
        String::from_utf8_lossy(&css_b.stderr)
    );

    let sa = String::from_utf8_lossy(&css_a.stdout);
    let sb = String::from_utf8_lossy(&css_b.stdout);
    assert_eq!(
        sa, sb,
        "CSS must be independent of theme/style overlay order and Color form"
    );
    assert!(sa.contains("--c-bg:#f6f4ef"));
    assert!(sa.contains("--c-ink:#1c1917"));
    assert!(sa.contains("background-color:rgb(28 25 23 / 0.502)"));
    assert_eq!(
        sa.matches("background-color:rgb(28 25 23 / 0.502)").count(),
        2,
        "expected exactly 1 deduped base rule + 1 print rule:\n{sa}"
    );
    assert!(sa.contains("pre{margin:0}"), "missing pre reset:\n{sa}");
    assert!(
        sa.contains("table{border-collapse:collapse}"),
        "missing table reset:\n{sa}"
    );
    assert!(
        sa.contains("select{font:inherit;color:inherit}"),
        "missing select reset:\n{sa}"
    );
    assert!(
        sa.contains("dialog{border:0;padding:0;color:inherit;background:transparent;max-width:100vw;max-height:100vh}"),
        "missing dialog reset:\n{sa}"
    );
    assert!(
        sa.contains("dialog::backdrop{background:rgb(0 0 0 / 0.5)}"),
        "missing dialog::backdrop reset:\n{sa}"
    );

    let _ = std::fs::remove_dir_all(&base);
}

#[test]
fn v03_query_and_css_checks() {
    let base = std::env::temp_dir().join(format!("noon_v03_check_{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&base);
    std::fs::create_dir_all(&base).unwrap();

    // Zero-parameter `query` declaration and call check cleanly under `noon check`.
    let query_prog = r#"
synced entity Post {
  title: String
  published: Bool
}

policy Post {
  allow [Action::Read] for Public
}

query PublicPosts() {
  Post.all().where { p => p.published }
}

view Feed {
  posts = PublicPosts()
  Main {
    posts.each(key: { p => p.id }) { p =>
      P(p.title)
    }
  }
}
"#;
    let qpath = base.join("zero_arg_query.noon");
    std::fs::write(&qpath, query_prog).unwrap();
    let check_out = Command::new(noon_bin())
        .args(["check", qpath.to_str().unwrap()])
        .output()
        .expect("noon check zero_arg_query");
    assert!(
        check_out.status.success(),
        "expected zero-arg query to pass `noon check`, got:\n{}",
        String::from_utf8_lossy(&check_out.stderr)
    );

    // Spec 0003 style properties emit canonical CSS.
    let css_out = Command::new(noon_bin())
        .args(["emit-css", "tests/drive/v03_cleanup.noon"])
        .output()
        .expect("emit-css v03_cleanup");
    assert!(
        css_out.status.success(),
        "emit-css v03_cleanup failed: {}",
        String::from_utf8_lossy(&css_out.stderr)
    );
    let css = String::from_utf8_lossy(&css_out.stdout);
    for expected in [
        "background-color:transparent",
        "color:inherit",
        "font-size:inherit",
        "font-size:14px",
        "text-align:center",
        "text-align:right",
        "width:100%",
        "width:fit-content",
        "height:fit-content",
        "@page{size:letter;",
    ] {
        assert!(
            css.contains(expected),
            "expected `{expected}` in emitted CSS:\n{css}"
        );
    }

    let _ = std::fs::remove_dir_all(&base);
}

#[test]
fn v05_slice1_enum_schema_version_and_pragmas() {
    let base = std::env::temp_dir().join(format!("noon_v05_slice1_{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&base);
    std::fs::create_dir_all(&base).unwrap();

    // 1. Unit enum TEXT CHECK with sorted variants, COLLATE BINARY on ORDER BY,
    //    declaration-order independence of schema_version, and true `_ =` discard.
    let prog_a = r##"
enum Role {
  Reader
  Owner
  Editor
}

scope Project {
  name: String
  stamped updated_at: Instant
}

policy Project {
  allow [Action::Read] for Public
}

synced entity Member in Project {
  email: String
  role: Role
  server secret_note: String = ""
  index [role]
  unique index [email]
}

policy Member {
  allow [Action::Read] for Public
}

query MembersByRole(p: Project) {
  Member.in(p).order { m => m.role }
}

function discard_demo() -> Int {
  _ = 42
  _ = "different type"
  _ = Role::Owner
  7
}

route "/p/:p" to Page(p: Project) {
  when Route::Loading {
    P("Loading...")
  }
  when Route::NotFound {
    P("Not found")
  }
}
view Page(p: Project) {
  rows = MembersByRole(p: p)
  Main {
    rows.each(key: { m => m.id }) { m =>
      P("#{m.email}:#{m.role}")
    }
  }
}
"##;

    // Reorder enum variants, columns, indexes, and table declarations.
    let prog_b = r##"
enum Role {
  Owner
  Editor
  Reader
}

synced entity Member in Project {
  server secret_note: String = ""
  role: Role
  email: String
  unique index [email]
  index [role]
}

policy Member {
  allow [Action::Read] for Public
}

scope Project {
  stamped updated_at: Instant
  name: String
}

policy Project {
  allow [Action::Read] for Public
}

query MembersByRole(p: Project) {
  Member.in(p).order { m => m.role }
}

route "/p/:p" to Page(p: Project) {
  when Route::Loading {
    P("Loading...")
  }
  when Route::NotFound {
    P("Not found")
  }
}
view Page(p: Project) {
  rows = MembersByRole(p: p)
  Main {
    rows.each(key: { m => m.id }) { m =>
      P("#{m.email}:#{m.role}")
    }
  }
}
"##;

    // Toggling `server` column -> `synced` must change schema_version.
    let prog_c = prog_a.replace(
        "server secret_note: String = \"\"",
        "secret_note: String = \"\"",
    );

    // Toggling `stamped` must change schema_version.
    let prog_d = prog_a.replace("stamped updated_at: Instant", "updated_at: Instant");

    let pa = base.join("a.noon");
    let pb = base.join("b.noon");
    let pc = base.join("c.noon");
    let pd = base.join("d.noon");
    std::fs::write(&pa, prog_a).unwrap();
    std::fs::write(&pb, prog_b).unwrap();
    std::fs::write(&pc, &prog_c).unwrap();
    std::fs::write(&pd, &prog_d).unwrap();

    let extract_ver = |path: &Path| -> String {
        let out = Command::new(noon_bin())
            .args(["plan", path.to_str().unwrap()])
            .output()
            .expect("noon plan");
        assert!(
            out.status.success(),
            "noon plan failed for {}:\n{}",
            path.display(),
            String::from_utf8_lossy(&out.stderr)
        );
        let s = String::from_utf8_lossy(&out.stdout);
        s.lines()
            .find_map(|l| l.strip_prefix("schema_version: "))
            .expect("schema_version line")
            .to_string()
    };

    let va = extract_ver(&pa);
    let vb = extract_ver(&pb);
    let vc = extract_ver(&pc);
    let vd = extract_ver(&pd);
    assert_eq!(
        va, vb,
        "reordering enum variants, columns, indexes, and tables must preserve schema_version"
    );
    assert_ne!(
        va, vc,
        "toggling server/synced column modifier must change schema_version"
    );
    assert_ne!(
        va, vd,
        "toggling stamped column modifier must change schema_version"
    );

    let sql_out = Command::new(noon_bin())
        .args(["emit-sql", pa.to_str().unwrap()])
        .output()
        .expect("emit-sql");
    assert!(sql_out.status.success());
    let sql = String::from_utf8_lossy(&sql_out.stdout);
    assert!(
        sql.contains("\"role\" TEXT NOT NULL CHECK(\"role\" IN ('Editor', 'Owner', 'Reader'))"),
        "expected sorted TEXT CHECK for unit enum:\n{sql}"
    );
    assert!(
        sql.contains("ORDER BY t.\"role\" COLLATE BINARY ASC"),
        "expected COLLATE BINARY on unit enum ORDER BY:\n{sql}"
    );

    // 2. Verify SQLite PRAGMAs and bootstrapSystemTables in runtime/server_host.mjs.
    let db_path = base.join("pragmas.db");
    let host_js = Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("runtime")
        .join("server_host.mjs");
    let probe = format!(
        r#"
import assert from "node:assert/strict";
import {{ createSqliteHost, bootstrapSystemTables }} from {host_js:?};

const host = createSqliteHost({db_path:?}, "");
bootstrapSystemTables(host.sql.raw);
assert.equal(Number(host.sql.raw.get("PRAGMA foreign_keys;").foreign_keys), 1);
assert.equal(Number(host.sql.raw.get("PRAGMA busy_timeout;").timeout), 5000);
assert.equal(String(host.sql.raw.get("PRAGMA journal_mode;").journal_mode).toLowerCase(), "wal");
assert.equal(Number(host.sql.raw.get("PRAGMA synchronous;").synchronous), 1);
const tables = host.sql.raw.all("SELECT name FROM sqlite_schema WHERE type = 'table' AND name NOT LIKE 'sqlite_%' ORDER BY name;").map((r) => r.name);
assert.deepEqual(tables, ["noon_clients", "noon_meta", "noon_migrations"]);
host.sql.close();
"#,
        host_js = host_js.to_str().unwrap(),
        db_path = db_path.to_str().unwrap(),
    );
    let probe_path = base.join("probe.mjs");
    std::fs::write(&probe_path, probe).unwrap();
    let run = Command::new(node_bin())
        .arg(&probe_path)
        .output()
        .expect("run pragma probe");
    assert!(
        run.status.success(),
        "pragma probe failed:\nstdout:\n{}\nstderr:\n{}",
        String::from_utf8_lossy(&run.stdout),
        String::from_utf8_lossy(&run.stderr)
    );

    let _ = std::fs::remove_dir_all(&base);
}

#[test]
fn v05_slice2_seed_cli_and_prod_guard() {
    let base = std::env::temp_dir().join(format!("noon_v05_slice2_{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&base);
    std::fs::create_dir_all(&base).unwrap();

    let prog = "tests/drive/v05_seeding.noon";

    // 1. `noon plan` includes sorted `seeds:` section.
    let plan_out = Command::new(noon_bin())
        .args(["plan", prog])
        .output()
        .expect("noon plan v05_seeding");
    assert!(
        plan_out.status.success(),
        "noon plan failed:\n{}",
        String::from_utf8_lossy(&plan_out.stderr)
    );
    let plan = String::from_utf8_lossy(&plan_out.stdout);
    assert!(
        plan.contains("seeds:\n"),
        "expected seeds section in plan:\n{plan}"
    );
    assert!(
        plan.contains("bootstrap seed BaseWorkspace(label: String) [prod] -> Workspace"),
        "expected bootstrap seed line:\n{plan}"
    );
    assert!(
        plan.contains("seed DemoUsers [dev/test] -> (alice: User, bob: User)\n    writes: user\n    uses: Password.hash"),
        "expected DemoUsers plan entry:\n{plan}"
    );
    assert!(
        plan.contains("applies: BaseWorkspace, DemoUsers\n    writes: member, user, workspace\n    uses: Password.hash (via DemoUsers)"),
        "expected sorted DemoApp plan entry:\n{plan}"
    );

    // 2. `noon seed --json` executes dev seed on dev DB, returns handle IDs (no password_hash),
    //    produces RFC 4122 UUIDv5 for Id.named, and is idempotent on re-run.
    let dev_db = base.join("dev.db");
    let run1 = run_noon_bundle([
        "seed",
        prog,
        "DemoApp",
        "--db",
        dev_db.to_str().unwrap(),
        "--json",
    ]);
    assert!(
        run1.status.success(),
        "noon seed DemoApp failed:\n{}",
        String::from_utf8_lossy(&run1.stderr)
    );
    let s1 = String::from_utf8_lossy(&run1.stdout);
    assert!(
        !s1.contains("password_hash") && !s1.contains("$scrypt$"),
        "seed JSON must never leak server columns:\n{s1}"
    );

    let run2 = run_noon_bundle([
        "seed",
        prog,
        "DemoApp",
        "--db",
        dev_db.to_str().unwrap(),
        "--json",
    ]);
    assert!(run2.status.success());
    let s2 = String::from_utf8_lossy(&run2.stdout);
    assert_eq!(
        s1, s2,
        "re-running idempotent DemoApp must return identical IDs"
    );

    // Verify UUIDv5 version nibble (5) and RFC 4122 variant nibble (8/9/a/b) on ws ID.
    let check_uuid = format!(
        r#"
import assert from "node:assert/strict";
const j = JSON.parse({s1:?});
assert.equal(j.seed, "DemoApp");
assert.match(j.result.ws, /^[0-9a-f]{{8}}-[0-9a-f]{{4}}-5[0-9a-f]{{3}}-[89ab][0-9a-f]{{3}}-[0-9a-f]{{12}}$/);
assert.equal(typeof j.result.alice, "string");
"#,
    );
    let u_script = base.join("check_uuid.mjs");
    std::fs::write(&u_script, check_uuid).unwrap();
    let u_out = Command::new(node_bin()).arg(&u_script).output().unwrap();
    assert!(
        u_out.status.success(),
        "UUIDv5 check failed:\n{}",
        String::from_utf8_lossy(&u_out.stderr)
    );

    // 3. Prod guard: dev/test seed refused with --env prod; bootstrap seed succeeds on prod DB;
    //    subsequent dev/test seed without --env is STILL refused because noon_meta.env == 'prod'.
    let prod_db = base.join("prod.db");
    let refuse1 = run_noon_bundle([
        "seed",
        prog,
        "DemoApp",
        "--db",
        prod_db.to_str().unwrap(),
        "--env",
        "prod",
    ]);
    assert!(
        !refuse1.status.success(),
        "dev seed must fail with --env prod"
    );
    let err1 = String::from_utf8_lossy(&refuse1.stderr);
    assert!(
        err1.contains("cannot run dev/test seed `DemoApp` against a production database"),
        "expected prod refusal diagnostic:\n{err1}"
    );

    let boot_ok = run_noon_bundle([
        "seed",
        prog,
        "BaseWorkspace",
        "--db",
        prod_db.to_str().unwrap(),
        "--env",
        "prod",
        "--arg",
        r#"{"label":"prod-hq"}"#,
        "--json",
    ]);
    assert!(
        boot_ok.status.success(),
        "bootstrap seed must succeed on prod DB:\n{}",
        String::from_utf8_lossy(&boot_ok.stderr)
    );

    let refuse2 = run_noon_bundle(["seed", prog, "DemoApp", "--db", prod_db.to_str().unwrap()]);
    assert!(
        !refuse2.status.success(),
        "dev seed must fail on prod-tagged DB even without --env prod"
    );

    // 4. `noon run --seed` validates unknown seed name before opening DB / binding port.
    let bad_run = run_noon_bundle(["run", prog, "--seed", "NoSuchSeed"]);
    assert!(!bad_run.status.success());
    assert!(String::from_utf8_lossy(&bad_run.stderr).contains("unknown seed `NoSuchSeed`"));

    let _ = std::fs::remove_dir_all(&base);
}

#[test]
fn v05_slice3_migration_fold_and_create() {
    let base = std::env::temp_dir().join(format!("noon_v05_slice3_{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&base);
    std::fs::create_dir_all(&base).unwrap();

    let app_path = base.join("app.noon");
    let mig_dir = base.join("migrations");

    let v1 = r#"
enum Role {
  Owner
  Reader
  Guest
}

enum UiTone {
  Info
  Warn
}

synced entity User {
  email: String
  server password_hash: String
  unique index [email]
}

policy User {
  allow [Action::Read] for Public
}

auth User

scope Screenplay {
  title: String
  subtitle: Option<String>
  stamped updated_at: Instant
}

policy Screenplay {
  allow [Action::Read] for Public
}

synced entity Block in Screenplay {
  text: String
  role: Role
  server internal_flag: Bool = false
}

policy Block {
  allow [Action::Read] for Public
}

function clean_label(s: String) -> String {
  s.trim().to_lower()
}

function read_user_email(u: User) -> String {
  u.email
}
"#;
    std::fs::write(&app_path, v1).unwrap();

    // 1. `noon migrate create` scaffolds `0001_initial.noon` cleanly and passes `noon check`.
    let c1 = Command::new(noon_bin())
        .args([
            "migrate",
            "create",
            app_path.to_str().unwrap(),
            "--name",
            "initial",
            "--json",
        ])
        .output()
        .expect("migrate create 0001");
    assert!(
        c1.status.success(),
        "migrate create 0001 failed:\n{}",
        String::from_utf8_lossy(&c1.stderr)
    );
    let c1_out = String::from_utf8_lossy(&c1.stdout);
    assert!(
        c1_out.contains("\"version\":\"0001\"") && c1_out.contains("\"risk\":\"safe\""),
        "{c1_out}"
    );
    let m1_src = std::fs::read_to_string(mig_dir.join("0001_initial.noon")).unwrap();
    assert!(
        !m1_src.contains("UiTone"),
        "UI-only enum must not appear in migration:\n{m1_src}"
    );

    let chk1 = Command::new(noon_bin())
        .args(["check", app_path.to_str().unwrap()])
        .output()
        .unwrap();
    assert!(
        chk1.status.success(),
        "noon check after 0001 failed:\n{}",
        String::from_utf8_lossy(&chk1.stderr)
    );

    // 2. Re-running `migrate create` when up-to-date reports up_to_date.
    let c_noop = Command::new(noon_bin())
        .args([
            "migrate",
            "create",
            app_path.to_str().unwrap(),
            "--name",
            "noop",
            "--json",
        ])
        .output()
        .unwrap();
    assert!(c_noop.status.success());
    assert!(String::from_utf8_lossy(&c_noop.stdout).contains("\"up_to_date\":true"));

    // 3. Evolve schema: rename Block.text -> body, add Screenplay.archived (no default),
    //    drop Role::Guest, expose Block.internal_flag (`server -> synced`).
    let v2 = v1
        .replace("  Guest\n", "")
        .replace("  text: String\n", "  body: String\n")
        .replace("  title: String\n", "  title: String\n  archived: Bool\n")
        .replace(
            "  server internal_flag: Bool = false\n",
            "  internal_flag: Bool = false\n",
        );
    std::fs::write(&app_path, &v2).unwrap();

    // `noon check` must fail with concrete divergence + create hint.
    let div_chk = Command::new(noon_bin())
        .args(["check", app_path.to_str().unwrap()])
        .output()
        .unwrap();
    assert!(!div_chk.status.success());
    let div_err = String::from_utf8_lossy(&div_chk.stderr);
    assert!(
        div_err.contains("migration schema diverges") && div_err.contains("noon migrate create"),
        "{div_err}"
    );

    // Without flags, `migrate create` refuses ambiguous column drop+add without writing a file.
    let amb = Command::new(noon_bin())
        .args([
            "migrate",
            "create",
            app_path.to_str().unwrap(),
            "--name",
            "v2_evolve",
        ])
        .output()
        .unwrap();
    assert!(!amb.status.success());
    assert!(!mig_dir.join("0002_v2_evolve.noon").exists());

    // With explicit `--rename`, `--map-variant`, `--fill`, `migrate create` succeeds!
    let c2 = Command::new(noon_bin())
        .args([
            "migrate",
            "create",
            app_path.to_str().unwrap(),
            "--name",
            "v2_evolve",
            "--rename",
            "Block.text=body",
            "--map-variant",
            "Role::Guest=Reader",
            "--fill",
            "Screenplay.archived=false",
        ])
        .output()
        .unwrap();
    assert!(
        c2.status.success(),
        "migrate create 0002 failed:\n{}",
        String::from_utf8_lossy(&c2.stderr)
    );

    // `noon plan` lists both migrations, rebuild tables, and `exposes server data to clients`!
    let plan_out = Command::new(noon_bin())
        .args(["plan", app_path.to_str().unwrap()])
        .output()
        .unwrap();
    assert!(
        plan_out.status.success(),
        "noon plan failed:\n{}",
        String::from_utf8_lossy(&plan_out.stderr)
    );
    let plan = String::from_utf8_lossy(&plan_out.stdout);
    assert!(
        plan.contains("migrations: 2 (head: 0002_v2_evolve)"),
        "{plan}"
    );
    assert!(plan.contains("0001_initial [safe]"), "{plan}");
    assert!(plan.contains("exposes server data to clients"), "{plan}");
    assert!(plan.contains("rebuild: block, screenplay"), "{plan}");

    // 4. Narrowing `Screenplay.subtitle: Option<String> -> String` is refused by `migrate create`
    //    and succeeds with explicit `alter_column ... using { r => match r.subtitle ... }` + `backfill` calling schema-independent `clean_label`.
    let v3 = v2.replace("  subtitle: Option<String>\n", "  subtitle: String\n");
    std::fs::write(&app_path, &v3).unwrap();
    let narrow_refuse = Command::new(noon_bin())
        .args([
            "migrate",
            "create",
            app_path.to_str().unwrap(),
            "--name",
            "narrow_sub",
        ])
        .output()
        .unwrap();
    assert!(!narrow_refuse.status.success());
    assert!(String::from_utf8_lossy(&narrow_refuse.stderr).contains("using { r =>"));

    let m3_path = mig_dir.join("0003_narrow_sub.noon");
    std::fs::write(
        &m3_path,
        r##"migration 0003 "narrow_sub" {
  alter_column Screenplay.subtitle: String using { r => match r.subtitle { Some(v) { v.trim().to_lower() } None { "default-#{r.title}" } } }
  backfill {
    rows = Screenplay.all()
    rows.each { s =>
      s.update!(subtitle: clean_label(s.subtitle))
    }
  }
}
"##,
    )
    .unwrap();
    let chk3 = Command::new(noon_bin())
        .args(["check", app_path.to_str().unwrap()])
        .output()
        .unwrap();
    assert!(
        chk3.status.success(),
        "noon check on 0003 alter_column + backfill failed:\n{}",
        String::from_utf8_lossy(&chk3.stderr)
    );

    // 5. Negative static checks: schema-dependent function in backfill, `.despawn!()` in rebuild migration,
    //    `Password.hash` with DDL, and bad header `migration 1`.
    let bad_dir = base.join("bad_migs");
    std::fs::create_dir_all(&bad_dir).unwrap();
    std::fs::copy(
        mig_dir.join("0001_initial.noon"),
        bad_dir.join("0001_initial.noon"),
    )
    .unwrap();
    std::fs::copy(
        mig_dir.join("0002_v2_evolve.noon"),
        bad_dir.join("0002_v2_evolve.noon"),
    )
    .unwrap();
    std::fs::write(
        bad_dir.join("0003_bad_backfill.noon"),
        r#"migration 0003 "bad_backfill" {
  alter_column Screenplay.subtitle: String using { r => match r.subtitle { Some(v) { v } None { "" } } }
  backfill {
    _ = Password.hash("secret")
    users = User.all()
    users.each { u =>
      _ = read_user_email(u)
      u.despawn!()
    }
  }
}
"#,
    )
    .unwrap();
    let bad_chk = Command::new(noon_bin())
        .args([
            "check",
            app_path.to_str().unwrap(),
            "--migrations",
            bad_dir.to_str().unwrap(),
        ])
        .output()
        .unwrap();
    assert!(!bad_chk.status.success());
    let bad_err = String::from_utf8_lossy(&bad_chk.stderr);
    assert!(
        bad_err.contains(
            "cannot call schema-dependent `function` `read_user_email` inside `backfill`"
        ),
        "{bad_err}"
    );
    assert!(
        bad_err.contains(
            "cannot call `.despawn!()` inside `backfill` in a migration that rebuilds tables"
        ),
        "{bad_err}"
    );
    assert!(
        bad_err
            .contains("`backfill` calling `Password.hash` must be the only step in its migration"),
        "{bad_err}"
    );

    // Strict 4-digit header check (`migration 1` rejected).
    let bad_hdr_dir = base.join("bad_hdr");
    std::fs::create_dir_all(&bad_hdr_dir).unwrap();
    std::fs::write(
        bad_hdr_dir.join("0001_bad.noon"),
        "migration 1 \"bad\" {\n}\n",
    )
    .unwrap();
    let bad_hdr = Command::new(noon_bin())
        .args([
            "check",
            app_path.to_str().unwrap(),
            "--migrations",
            bad_hdr_dir.to_str().unwrap(),
        ])
        .output()
        .unwrap();
    assert!(!bad_hdr.status.success());
    assert!(
        String::from_utf8_lossy(&bad_hdr.stderr).contains("expected a 4-digit decimal version")
    );

    let _ = std::fs::remove_dir_all(&base);
}

#[test]
fn v05_slice4_multi_version_migrations_and_drive() {
    let base = std::env::temp_dir().join(format!("noon_v05_s4_multi_{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&base);
    std::fs::create_dir_all(&base).unwrap();
    let mig_dir = base.join("migrations");
    std::fs::create_dir_all(&mig_dir).unwrap();

    let app_path = base.join("app.noon");
    std::fs::write(
        &app_path,
        r##"
enum Priority {
  Medium
  High
  Urgent
}

synced entity User {
  email: String
  display_name: String
  server password_hash: String

  unique index [email]
}

policy User {
  allow [Action::Read] for Viewer { user, u =>
    u.id == user.id
  }
}

auth User

scope Project {
  name: String
}

synced entity Card in Project {
  heading: String
  subtitle: Option<String>
  tag_line: Option<String>
  score: Int
  body: String
  priority: Priority
  stamped updated_at: Instant

  unique index [heading]
}

synced component Note on Card {
  memo: String
}

policy Project {
  allow [Action::Read, Action::Insert, Action::Update, Action::Delete] for Viewer
}

policy Card {
  allow [Action::Read, Action::Insert, Action::Update, Action::Delete] for Viewer
}

policy Note {
  allow [Action::Read, Action::Insert, Action::Update, Action::Delete] for Viewer
}

seed SeedV2() -> (user: User, project: Project, card: Card) {
  pw = Password.hash("seed-pass")
  u = ensure User by [email] (
    email: "seed@example.com",
    display_name: "Seeder",
    password_hash: pw,
  )
  p = ensure Project by [id] (id: Id.named("main"), name: "Seeded Project")
  c = ensure Card by [heading] (
    scope: p,
    heading: "Seeded Card",
    subtitle: None,
    tag_line: Some("seeded"),
    score: 42,
    body: "Ready",
    priority: Priority::Urgent,
  )
  (user: u, project: p, card: c)
}

mutation BumpScore(card: Card) {
  card.update!(score: card.score + 1)
}

server action Login(email: String, password: String) -> Result<User, String> {
  found = User.all().where { u => u.email == email }.first()
  stored = found.map { u => u.password_hash }
  if !Password.verify?(password, stored) {
    return Error("invalid")
  }
  match found {
    Some(u) {
      Session.create!(u)
      Ok(u)
    }
    None {
      Error("invalid")
    }
  }
}

policy Login {
  allow [Action::Call] for Public
}

query ProjectCards(project: Project) -> [Card] {
  Card.in(project).order { c => c.heading }
}

route "/projects/:project" to ProjectPage(project: Project) {
  when Route::Unauthenticated { goto Routes::LoginPage }
  when Route::Loading {
    P("Loading...")
  }
  when Route::NotFound {
    P("Not found.")
  }
}

route "/login" to LoginPage {
  when Route::Loading {
    P("Loading...")
  }
  when Route::NotFound {
    P("Not found.")
  }
}

view ProjectPage(project: Project) {
  cards = ProjectCards(project: project)
  Column {
    H1(project.name)
    cards.each { card =>
      tag_val = match card.tag_line {
        Some(t) { t }
        None { "none" }
      }
      P("#{card.heading}|#{card.body}|#{card.score}|#{card.priority}|#{tag_val}")
    }
  }
}

view LoginPage {
  P("login")
}
"##,
    )
    .unwrap();

    // 0001_initial: Board, Card(title, body: Option<String>, legacy_note, priority: Low|Med|High), Note, User.
    std::fs::write(
        mig_dir.join("0001_initial.noon"),
        r##"
migration 0001 "initial" {
  create enum Priority {
    Low
    Med
    High
  }

  create synced entity User {
    email: String
    display_name: String
    server password_hash: String
    unique index [email]
  }

  set_auth User

  create scope Board {
    name: String
  }

  create synced entity Card in Board {
    title: String
    body: Option<String>
    legacy_note: String
    priority: Priority
  }

  create synced component Note on Card {
    memo: String
  }
}
"##,
    )
    .unwrap();

    // 0002_evolve_schema: rename_table, rename_column, add_column (Option w/ & w/o fill, NOT NULL w/ fill, stamped),
    // alter_column Option<String> -> String, enum add/rename/drop with map_to, add_unique_index, drop_column, and backfill.
    std::fs::write(
        mig_dir.join("0002_evolve_schema.noon"),
        r##"
migration 0002 "evolve_schema" {
  rename_table Board to Project
  rename_column Card.title to heading
  add_column Card.subtitle: Option<String>
  add_column Card.tag_line: Option<String> fill { r => Some("sub-#{r.heading}") }
  add_column Card.score: Int fill { r => 10 }
  add_column stamped Card.updated_at: Instant
  alter_column Card.body: String using { r => match r.body { Some(v) { v } None { "empty" } } }
  add_enum_variant Priority::Urgent
  rename_enum_variant Priority::Med to Priority::Medium
  drop_enum_variant Priority::Low map_to Priority::Medium
  add_unique_index Card [heading]
  drop_column Card.legacy_note

  backfill {
    cards = Card.all()
    cards.each { c =>
      if c.priority == Priority::High {
        c.update!(score: c.score + 5)
      }
    }
  }
}
"##,
    )
    .unwrap();

    // 0003_hash_passwords: sole-step Password.hash backfill hashing a placeholder password for existing users.
    std::fs::write(
        mig_dir.join("0003_hash_passwords.noon"),
        r##"
migration 0003 "hash_passwords" {
  backfill {
    new_hash = Password.hash("migrated-secret")
    users = User.all()
    users.each { u =>
      u.update!(password_hash: new_hash)
    }
  }
}
"##,
    )
    .unwrap();

    // 1. Static check passes.
    let chk = Command::new(noon_bin())
        .args(["check", app_path.to_str().unwrap()])
        .output()
        .unwrap();
    assert!(
        chk.status.success(),
        "check failed:\n{}",
        String::from_utf8_lossy(&chk.stderr)
    );

    // 2. End-to-end `noon drive` multi-version migration test (`migrate_to 0001` -> v1 rows -> `migrate_up --allow-destructive` -> v2).
    let drive_path = base.join("multi.drive");
    std::fs::write(
        &drive_path,
        r##"
seed 7
clock 1700000000000
migrate_to 0001
sql INSERT INTO user(id, email, display_name, password_hash) VALUES ('u1', 'alice@example.com', 'Alice', 'legacy_plain');
sql INSERT INTO board(id, name) VALUES ('p1', 'Alpha');
sql INSERT INTO card(id, _scope, title, body, legacy_note, priority) VALUES ('c1', 'p1', 'First', NULL, 'dropme', 'Low');
sql INSERT INTO card(id, _scope, title, body, legacy_note, priority) VALUES ('c2', 'p1', 'Second', 'Hello', 'dropme2', 'High');
sql INSERT INTO note(entity_id, memo) VALUES ('c1', 'keep-fk');
sql INSERT INTO noon_clients(client_id, last_mutation_id, last_response_json) VALUES ('stale_c', 1, '{}');
client alice as u1
migrate_up --allow-destructive
connect alice /projects/p1
dom alice
mutate alice BumpScore {"card":"c1"}
dom alice
assert ssr_parity alice
client anon as public
action anon Login {"email":"alice@example.com","password":"migrated-secret"}
connect anon /projects/p1
dom anon
"##,
    )
    .unwrap();

    let drive_out = run_noon_bundle([
        "drive",
        app_path.to_str().unwrap(),
        drive_path.to_str().unwrap(),
    ]);
    assert!(
        drive_out.status.success(),
        "drive failed:\nstdout:\n{}\nstderr:\n{}",
        String::from_utf8_lossy(&drive_out.stdout),
        String::from_utf8_lossy(&drive_out.stderr)
    );
    let drive_stdout = String::from_utf8_lossy(&drive_out.stdout);
    assert!(
        drive_stdout.contains("migrate_to 0001 -> ok (1 applied)"),
        "{drive_stdout}"
    );
    assert!(
        drive_stdout.contains("migrate_up -> ok (2 applied: 0002, 0003)"),
        "{drive_stdout}"
    );
    assert!(
        drive_stdout.contains("First|empty|10|Medium|sub-First"),
        "{drive_stdout}"
    );
    assert!(
        drive_stdout.contains("Second|Hello|15|High|sub-Second"),
        "{drive_stdout}"
    );
    assert!(
        drive_stdout.contains("First|empty|11|Medium|sub-First"),
        "{drive_stdout}"
    );
    assert!(
        drive_stdout.contains("assert ssr_parity alice -> ok"),
        "{drive_stdout}"
    );
    assert!(
        drive_stdout.contains("action anon Login -> ok (Ok)"),
        "{drive_stdout}"
    );

    // 3. Offline `noon migrate plan` (no --db) prints full chain and SQL.
    let plan_offline = run_noon_bundle(["migrate", "plan", app_path.to_str().unwrap(), "--json"]);
    assert!(
        plan_offline.status.success(),
        "{}",
        String::from_utf8_lossy(&plan_offline.stderr)
    );
    let plan_offline_str = String::from_utf8_lossy(&plan_offline.stdout);
    assert!(plan_offline_str.contains("\"0001\""), "{plan_offline_str}");
    assert!(plan_offline_str.contains("\"0002\""), "{plan_offline_str}");
    assert!(plan_offline_str.contains("\"0003\""), "{plan_offline_str}");
    assert!(
        plan_offline_str.contains("\"destructive\""),
        "{plan_offline_str}"
    );

    // 4. File-backed DB with apostrophe in path: initialize at 0001, insert rows, test plan --db, destructive gate,
    //    automatic WAL-safe VACUUM INTO ? backup, status, and verify.
    let db_path = base.join("it's_app.db");
    let init_0001_js = format!(
        r#"
import {{ DatabaseSync }} from "node:sqlite";
import {{ createHash }} from "node:crypto";

const db = new DatabaseSync({db:?});
db.exec(`
  PRAGMA foreign_keys = ON;
  CREATE TABLE noon_meta (key TEXT PRIMARY KEY, value TEXT NOT NULL) STRICT;
  CREATE TABLE noon_migrations (
    version TEXT PRIMARY KEY,
    name TEXT NOT NULL,
    checksum TEXT NOT NULL,
    target_schema_version TEXT NOT NULL,
    applied_at INTEGER NOT NULL,
    status TEXT NOT NULL CHECK(status IN ('applied', 'failed'))
  ) STRICT;
  CREATE TABLE noon_clients (
    client_id TEXT PRIMARY KEY,
    last_mutation_id INTEGER NOT NULL,
    last_response_json TEXT NOT NULL
  ) STRICT;
  CREATE TABLE user (
    id TEXT PRIMARY KEY,
    email TEXT NOT NULL,
    display_name TEXT NOT NULL,
    password_hash TEXT NOT NULL
  ) STRICT;
  CREATE UNIQUE INDEX idx_user_email ON user(email);
  CREATE TABLE noon_sessions (
    token_hash TEXT PRIMARY KEY,
    user_id TEXT NOT NULL REFERENCES user(id) ON DELETE CASCADE,
    created_at INTEGER NOT NULL CHECK (created_at BETWEEN -9007199254740991 AND 9007199254740991),
    expires_at INTEGER NOT NULL CHECK (expires_at BETWEEN -9007199254740991 AND 9007199254740991)
  ) STRICT;
  CREATE INDEX idx_noon_sessions_user_id ON noon_sessions(user_id);
  CREATE INDEX idx_noon_sessions_expires_at ON noon_sessions(expires_at);
  CREATE TABLE board (
    id TEXT PRIMARY KEY,
    name TEXT NOT NULL
  ) STRICT;
  CREATE TABLE card (
    id TEXT PRIMARY KEY,
    _scope TEXT NOT NULL REFERENCES board(id) ON DELETE CASCADE,
    title TEXT NOT NULL,
    body TEXT,
    legacy_note TEXT NOT NULL,
    priority TEXT NOT NULL CHECK(priority IN ('High', 'Low', 'Med'))
  ) STRICT;
  CREATE INDEX idx_card__scope ON card(_scope);
  CREATE TABLE note (
    entity_id TEXT PRIMARY KEY REFERENCES card(id) ON DELETE CASCADE,
    memo TEXT NOT NULL
  ) STRICT;
  INSERT INTO user(id, email, display_name, password_hash) VALUES ('u1', 'a@example.com', 'Alice', 'old_pw');
  INSERT INTO board(id, name) VALUES ('p1', 'PreBackupBoard');
  INSERT INTO card(id, _scope, title, body, legacy_note, priority) VALUES ('c1', 'p1', 'OrigTitle', NULL, 'legacy', 'Low');
  INSERT INTO note(entity_id, memo) VALUES ('c1', 'fk-memo');
  INSERT INTO noon_clients(client_id, last_mutation_id, last_response_json) VALUES ('stale_c', 7, '{{}}');
`);
const hash = createHash("sha256").update("keep_tok").digest("hex");
db.prepare("INSERT INTO noon_sessions(token_hash, user_id, created_at, expires_at) VALUES (?, ?, ?, ?)").run(hash, "u1", 1000, 9999999999999);
db.close();
"#,
        db = db_path.to_str().unwrap()
    );
    let init_st = Command::new(node_bin())
        .args([
            "--disable-warning=ExperimentalWarning",
            "--input-type=module",
            "-e",
            &init_0001_js,
        ])
        .output()
        .unwrap();
    assert!(
        init_st.status.success(),
        "init_0001 failed:\n{}",
        String::from_utf8_lossy(&init_st.stderr)
    );

    // Baseline it against 0001 first (so it sits cleanly at 0001 with 0002 & 0003 pending).
    // Wait: remove noon_meta first so we exercise baseline on a pre-0.5-style DB as well, OR keep noon_meta empty.
    // Here noon_meta is empty -> baseline handles it cleanly!
    let bl = run_noon_bundle([
        "migrate",
        "baseline",
        app_path.to_str().unwrap(),
        "--db",
        db_path.to_str().unwrap(),
        "--json",
    ]);
    assert!(
        bl.status.success(),
        "baseline failed:\n{}",
        String::from_utf8_lossy(&bl.stderr)
    );

    // `noon migrate plan --db` prints only pending (0002, 0003) and does not modify DB.
    let plan_db = run_noon_bundle([
        "migrate",
        "plan",
        app_path.to_str().unwrap(),
        "--db",
        db_path.to_str().unwrap(),
        "--json",
    ]);
    assert!(
        plan_db.status.success(),
        "{}",
        String::from_utf8_lossy(&plan_db.stderr)
    );
    let plan_db_str = String::from_utf8_lossy(&plan_db.stdout);
    assert!(
        !plan_db_str.contains("\"version\":\"0001\""),
        "0001 should not be pending: {plan_db_str}"
    );
    assert!(
        plan_db_str.contains("\"version\":\"0002\""),
        "{plan_db_str}"
    );
    assert!(
        plan_db_str.contains("\"version\":\"0003\""),
        "{plan_db_str}"
    );

    // `noon migrate up` WITHOUT `--allow-destructive` refuses on populated DB!
    let up_refused = run_noon_bundle([
        "migrate",
        "up",
        app_path.to_str().unwrap(),
        "--db",
        db_path.to_str().unwrap(),
    ]);
    assert!(!up_refused.status.success());
    let up_refused_err = String::from_utf8_lossy(&up_refused.stderr);
    assert!(
        up_refused_err.contains("--allow-destructive"),
        "{up_refused_err}"
    );

    // `noon migrate up --allow-destructive --json` succeeds and creates readable WAL-safe `.bak.db`!
    let up_ok = run_noon_bundle([
        "migrate",
        "up",
        app_path.to_str().unwrap(),
        "--db",
        db_path.to_str().unwrap(),
        "--allow-destructive",
        "--json",
    ]);
    assert!(
        up_ok.status.success(),
        "migrate up failed:\n{}",
        String::from_utf8_lossy(&up_ok.stderr)
    );
    let up_json_str = String::from_utf8_lossy(&up_ok.stdout).trim().to_string();
    assert!(
        up_json_str.contains(".pre-0002-") && up_json_str.contains(".bak.db"),
        "expected backup_path in JSON: {up_json_str}"
    );

    // Verify backup contents AND live DB contents (including surviving noon_sessions, cleared noon_clients, FK check).
    let check_backup_js = format!(
        r#"
import assert from "node:assert/strict";
import {{ DatabaseSync }} from "node:sqlite";

const res = JSON.parse({up_json:?});
assert.ok(res.backup_path && res.backup_path.includes("it's_app.db.pre-0002-"));

// Open backup and verify pre-migration `board` and `card` rows exist!
const bak = new DatabaseSync(res.backup_path, {{ readOnly: true }});
const oldBoard = bak.prepare("SELECT id, name FROM board WHERE id = 'p1'").get();
assert.equal(oldBoard.name, "PreBackupBoard");
const oldCard = bak.prepare("SELECT title, priority, legacy_note FROM card WHERE id = 'c1'").get();
assert.equal(oldCard.title, "OrigTitle");
assert.equal(oldCard.priority, "Low");
assert.equal(oldCard.legacy_note, "legacy");
bak.close();

// Open live DB and verify post-migration state.
const db = new DatabaseSync({db:?});
assert.equal(db.prepare("PRAGMA foreign_key_check;").all().length, 0);
assert.equal(db.prepare("SELECT COUNT(*) AS n FROM noon_clients").get().n, 0);
assert.equal(db.prepare("SELECT COUNT(*) AS n FROM noon_sessions").get().n, 1);
const proj = db.prepare("SELECT id, name FROM project WHERE id = 'p1'").get();
assert.equal(proj.name, "PreBackupBoard");
const card = db.prepare("SELECT heading, body, tag_line, score, priority FROM card WHERE id = 'c1'").get();
assert.equal(card.heading, "OrigTitle");
assert.equal(card.body, "empty");
assert.equal(card.tag_line, "sub-OrigTitle");
assert.equal(card.score, 10);
assert.equal(card.priority, "Medium");
const note = db.prepare("SELECT memo FROM note WHERE entity_id = 'c1'").get();
assert.equal(note.memo, "fk-memo");
const user = db.prepare("SELECT password_hash FROM user WHERE id = 'u1'").get();
assert.ok(user.password_hash.startsWith("$scrypt$n=65536,"), "expected real OWASP scrypt hash from 0003 backfill");
db.close();
"#,
        up_json = up_json_str,
        db = db_path.to_str().unwrap()
    );
    let chk_bak = Command::new(node_bin())
        .args([
            "--disable-warning=ExperimentalWarning",
            "--input-type=module",
            "-e",
            &check_backup_js,
        ])
        .output()
        .unwrap();
    assert!(
        chk_bak.status.success(),
        "backup/live verification failed:\n{}",
        String::from_utf8_lossy(&chk_bak.stderr)
    );

    // `noon migrate status` and `noon migrate verify` both pass cleanly.
    let st = run_noon_bundle([
        "migrate",
        "status",
        app_path.to_str().unwrap(),
        "--db",
        db_path.to_str().unwrap(),
        "--json",
    ]);
    assert!(
        st.status.success(),
        "{}",
        String::from_utf8_lossy(&st.stderr)
    );
    let st_out = String::from_utf8_lossy(&st.stdout);
    assert!(st_out.contains("\"pending\":[]"), "{st_out}");

    let ver = run_noon_bundle([
        "migrate",
        "verify",
        app_path.to_str().unwrap(),
        "--db",
        db_path.to_str().unwrap(),
        "--json",
    ]);
    assert!(
        ver.status.success(),
        "verify failed:\n{}",
        String::from_utf8_lossy(&ver.stderr)
    );
    assert!(String::from_utf8_lossy(&ver.stdout).contains("\"ok\":true"));

    // 5. Brand-new empty DB: `noon migrate up` succeeds WITHOUT `--allow-destructive`, creates NO `.bak.db`,
    //    and NEVER runs `SeedV2` automatically (user table stays empty).
    let fresh_db = base.join("fresh.db");
    let up_fresh = run_noon_bundle([
        "migrate",
        "up",
        app_path.to_str().unwrap(),
        "--db",
        fresh_db.to_str().unwrap(),
        "--json",
    ]);
    assert!(
        up_fresh.status.success(),
        "fresh migrate up failed:\n{}",
        String::from_utf8_lossy(&up_fresh.stderr)
    );
    let fresh_json = String::from_utf8_lossy(&up_fresh.stdout);
    assert!(
        fresh_json.contains("\"backup_path\":null"),
        "empty DB must not create backup: {fresh_json}"
    );
    let check_fresh_js = format!(
        r#"
import assert from "node:assert/strict";
import {{ DatabaseSync }} from "node:sqlite";
const db = new DatabaseSync({db:?}, {{ readOnly: true }});
assert.equal(db.prepare("SELECT COUNT(*) AS n FROM user").get().n, 0, "migrate up must never run seeds");
db.close();
"#,
        db = fresh_db.to_str().unwrap()
    );
    let chk_fresh = Command::new(node_bin())
        .args([
            "--disable-warning=ExperimentalWarning",
            "--input-type=module",
            "-e",
            &check_fresh_js,
        ])
        .output()
        .unwrap();
    assert!(
        chk_fresh.status.success(),
        "{}",
        String::from_utf8_lossy(&chk_fresh.stderr)
    );

    let _ = std::fs::remove_dir_all(&base);
}

#[test]
fn v05_slice4_drift_tamper_startup_and_baseline() {
    let base = std::env::temp_dir().join(format!("noon_v05_s4_guard_{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&base);
    std::fs::create_dir_all(&base).unwrap();
    let mig_dir = base.join("migrations");
    std::fs::create_dir_all(&mig_dir).unwrap();

    let app_v1 = base.join("app_v1.noon");
    let app_v2 = base.join("app_v2.noon");
    std::fs::write(
        &app_v1,
        r#"
synced entity Item {
  title: String
}

policy Item {
  allow [Action::Read, Action::Insert, Action::Update, Action::Delete] for Public
}

route "/" to Home {
  when Route::Loading {
    P("loading")
  }
  when Route::NotFound {
    P("not found")
  }
}

view Home {
  P("ok")
}
"#,
    )
    .unwrap();
    std::fs::write(
        &app_v2,
        r#"
synced entity Item {
  title: String
  note: Option<String>
}

policy Item {
  allow [Action::Read, Action::Insert, Action::Update, Action::Delete] for Public
}

route "/" to Home {
  when Route::Loading {
    P("loading")
  }
  when Route::NotFound {
    P("not found")
  }
}

view Home {
  P("ok")
}
"#,
    )
    .unwrap();

    let m1_path = mig_dir.join("0001_initial.noon");
    let m1_src = r#"migration 0001 "initial" {
  create synced entity Item {
    title: String
  }
}
"#;
    std::fs::write(&m1_path, m1_src).unwrap();
    std::fs::write(
        mig_dir.join("0002_add_note.noon"),
        r#"migration 0002 "add_note" {
  add_column Item.note: Option<String>
}
"#,
    )
    .unwrap();

    // 1. Migrate a fresh DB to head (0002) and verify clean.
    let db_clean = base.join("clean.db");
    let up = run_noon_bundle([
        "migrate",
        "up",
        app_v2.to_str().unwrap(),
        "--db",
        db_clean.to_str().unwrap(),
        "--migrations",
        mig_dir.to_str().unwrap(),
    ]);
    assert!(
        up.status.success(),
        "{}",
        String::from_utf8_lossy(&up.stderr)
    );

    // 2. Checksum tampering: edit 0001_initial.noon -> verify, migrate up, and noon run all fail!
    std::fs::write(&m1_path, format!("{m1_src}# tampered\n")).unwrap();
    for args in [
        vec![
            "migrate",
            "verify",
            app_v2.to_str().unwrap(),
            "--db",
            db_clean.to_str().unwrap(),
            "--migrations",
            mig_dir.to_str().unwrap(),
        ],
        vec![
            "migrate",
            "up",
            app_v2.to_str().unwrap(),
            "--db",
            db_clean.to_str().unwrap(),
            "--migrations",
            mig_dir.to_str().unwrap(),
        ],
        vec![
            "run",
            app_v2.to_str().unwrap(),
            "--port",
            "0",
            "--db",
            db_clean.to_str().unwrap(),
            "--migrations",
            mig_dir.to_str().unwrap(),
        ],
    ] {
        let out = run_noon_bundle(&args);
        assert!(!out.status.success(), "expected failure for {args:?}");
        let err = String::from_utf8_lossy(&out.stderr);
        assert!(
            err.contains("checksum mismatch"),
            "expected checksum mismatch for {args:?}, got: {err}"
        );
    }
    // Restore 0001_initial.noon.
    std::fs::write(&m1_path, m1_src).unwrap();

    // 3. Out-of-band structural drift: ALTER TABLE item ADD COLUMN rogue TEXT -> verify & noon run fail!
    let drift_js = format!(
        r#"
import {{ DatabaseSync }} from "node:sqlite";
const db = new DatabaseSync({db:?});
db.exec("ALTER TABLE item ADD COLUMN rogue TEXT;");
db.close();
"#,
        db = db_clean.to_str().unwrap()
    );
    let dr = Command::new(node_bin())
        .args([
            "--disable-warning=ExperimentalWarning",
            "--input-type=module",
            "-e",
            &drift_js,
        ])
        .output()
        .unwrap();
    assert!(dr.status.success());

    for args in [
        vec![
            "migrate",
            "verify",
            app_v2.to_str().unwrap(),
            "--db",
            db_clean.to_str().unwrap(),
            "--migrations",
            mig_dir.to_str().unwrap(),
        ],
        vec![
            "run",
            app_v2.to_str().unwrap(),
            "--port",
            "0",
            "--db",
            db_clean.to_str().unwrap(),
            "--migrations",
            mig_dir.to_str().unwrap(),
        ],
    ] {
        let out = run_noon_bundle(&args);
        assert!(!out.status.success(), "expected drift failure for {args:?}");
        let err = String::from_utf8_lossy(&out.stderr);
        assert!(
            err.contains("database schema drift detected on table `item`"),
            "got: {err}"
        );
    }

    // 4. `noon migrate baseline` refuses empty DB & mismatched DB; adopts `direct`-mode DB matching 0001!
    let empty_db = base.join("empty.db");
    let bl_empty = run_noon_bundle([
        "migrate",
        "baseline",
        app_v2.to_str().unwrap(),
        "--db",
        empty_db.to_str().unwrap(),
        "--migrations",
        mig_dir.to_str().unwrap(),
    ]);
    assert!(!bl_empty.status.success());
    assert!(
        String::from_utf8_lossy(&bl_empty.stderr).contains("cannot baseline an empty database")
    );

    // Create a `direct`-mode DB using app_v1 (no migrations dir) via `noon run`, then stop it.
    let direct_dir = base.join("direct_only");
    std::fs::create_dir_all(&direct_dir).unwrap();
    let direct_app = direct_dir.join("app.noon");
    std::fs::copy(&app_v1, &direct_app).unwrap();
    let direct_db = base.join("direct.db");

    let (mut srv, srv_tmp) = spawn_noon_bundle(
        [
            "run",
            direct_app.to_str().unwrap(),
            "--port",
            "0",
            "--db",
            direct_db.to_str().unwrap(),
        ],
        Stdio::null(),
        Stdio::piped(),
        Stdio::piped(),
    );
    {
        let mut reader = BufReader::new(srv.stdout.take().unwrap());
        let mut line = String::new();
        reader.read_line(&mut line).unwrap();
        assert!(line.starts_with("schema_version "), "{line}");
        line.clear();
        reader.read_line(&mut line).unwrap();
        assert!(line.starts_with("listening "), "{line}");
    }
    let _ = srv.kill();
    let _ = srv.wait();
    srv_tmp.assert_empty("v05_slice4 direct noon run");

    // `noon run` with app_v2 + migrations refuses `direct`-mode DB.
    let run_direct_refused = run_noon_bundle([
        "run",
        app_v2.to_str().unwrap(),
        "--port",
        "0",
        "--db",
        direct_db.to_str().unwrap(),
        "--migrations",
        mig_dir.to_str().unwrap(),
    ]);
    assert!(!run_direct_refused.status.success());
    assert!(
        String::from_utf8_lossy(&run_direct_refused.stderr)
            .contains("database is in `direct` mode")
    );

    // Baseline the `direct`-mode DB into `migrated` mode at 0001.
    let bl_ok = run_noon_bundle([
        "migrate",
        "baseline",
        app_v2.to_str().unwrap(),
        "--db",
        direct_db.to_str().unwrap(),
        "--migrations",
        mig_dir.to_str().unwrap(),
    ]);
    assert!(
        bl_ok.status.success(),
        "{}",
        String::from_utf8_lossy(&bl_ok.stderr)
    );

    // Now `noon run` refuses because 0002 is pending!
    let run_pending = run_noon_bundle([
        "run",
        app_v2.to_str().unwrap(),
        "--port",
        "0",
        "--db",
        direct_db.to_str().unwrap(),
        "--migrations",
        mig_dir.to_str().unwrap(),
    ]);
    assert!(!run_pending.status.success());
    assert!(
        String::from_utf8_lossy(&run_pending.stderr).contains("pending migration(s)"),
        "{}",
        String::from_utf8_lossy(&run_pending.stderr)
    );

    // Apply 0002 with `--env prod` -> succeeds, promotes DB to `prod`.
    let up_prod = run_noon_bundle([
        "migrate",
        "up",
        app_v2.to_str().unwrap(),
        "--db",
        direct_db.to_str().unwrap(),
        "--migrations",
        mig_dir.to_str().unwrap(),
        "--env",
        "prod",
    ]);
    assert!(
        up_prod.status.success(),
        "{}",
        String::from_utf8_lossy(&up_prod.stderr)
    );

    // Now `noon run --env dev` against the `prod`-tagged DB refuses!
    let run_downgrade = run_noon_bundle([
        "run",
        app_v2.to_str().unwrap(),
        "--port",
        "0",
        "--db",
        direct_db.to_str().unwrap(),
        "--migrations",
        mig_dir.to_str().unwrap(),
        "--env",
        "dev",
    ]);
    assert!(!run_downgrade.status.success());
    assert!(
        String::from_utf8_lossy(&run_downgrade.stderr)
            .contains("cannot downgrade production database to dev")
    );

    // Baseline refuses a DB whose live schema does not match 0001 (e.g., missing column).
    let mismatch_db = base.join("mismatch.db");
    let mm_js = format!(
        r#"
import {{ DatabaseSync }} from "node:sqlite";
const db = new DatabaseSync({db:?});
db.exec("CREATE TABLE item (id TEXT PRIMARY KEY, wrong_col TEXT NOT NULL) STRICT;");
db.close();
"#,
        db = mismatch_db.to_str().unwrap()
    );
    assert!(
        Command::new(node_bin())
            .args([
                "--disable-warning=ExperimentalWarning",
                "--input-type=module",
                "-e",
                &mm_js
            ])
            .status()
            .unwrap()
            .success()
    );
    let bl_mm = run_noon_bundle([
        "migrate",
        "baseline",
        app_v2.to_str().unwrap(),
        "--db",
        mismatch_db.to_str().unwrap(),
        "--migrations",
        mig_dir.to_str().unwrap(),
    ]);
    assert!(!bl_mm.status.success());
    assert!(String::from_utf8_lossy(&bl_mm.stderr).contains("database schema drift detected"));

    // Baseline adopts a pre-0.5 DB (matching 0001 tables + noon_clients, NO noon_meta) cleanly!
    let legacy_db = base.join("legacy_pre05.db");
    let leg_js = format!(
        r#"
import {{ DatabaseSync }} from "node:sqlite";
const db = new DatabaseSync({db:?});
db.exec(`
  CREATE TABLE noon_clients (client_id TEXT PRIMARY KEY, last_mutation_id INTEGER NOT NULL, last_response_json TEXT NOT NULL) STRICT;
  CREATE TABLE item (id TEXT PRIMARY KEY, title TEXT NOT NULL) STRICT;
  INSERT INTO item(id, title) VALUES ('i1', 'LegacyRow');
`);
db.close();
"#,
        db = legacy_db.to_str().unwrap()
    );
    assert!(
        Command::new(node_bin())
            .args([
                "--disable-warning=ExperimentalWarning",
                "--input-type=module",
                "-e",
                &leg_js
            ])
            .status()
            .unwrap()
            .success()
    );
    let bl_leg = run_noon_bundle([
        "migrate",
        "baseline",
        app_v2.to_str().unwrap(),
        "--db",
        legacy_db.to_str().unwrap(),
        "--migrations",
        mig_dir.to_str().unwrap(),
    ]);
    assert!(
        bl_leg.status.success(),
        "{}",
        String::from_utf8_lossy(&bl_leg.stderr)
    );
    let up_leg = run_noon_bundle([
        "migrate",
        "up",
        app_v2.to_str().unwrap(),
        "--db",
        legacy_db.to_str().unwrap(),
        "--migrations",
        mig_dir.to_str().unwrap(),
    ]);
    assert!(
        up_leg.status.success(),
        "{}",
        String::from_utf8_lossy(&up_leg.stderr)
    );
    let ver_leg = run_noon_bundle([
        "migrate",
        "verify",
        app_v2.to_str().unwrap(),
        "--db",
        legacy_db.to_str().unwrap(),
        "--migrations",
        mig_dir.to_str().unwrap(),
    ]);
    assert!(
        ver_leg.status.success(),
        "{}",
        String::from_utf8_lossy(&ver_leg.stderr)
    );

    let _ = std::fs::remove_dir_all(&base);
}

#[test]
fn v06_slice1_multifile_split_invariance_and_migrate_create() {
    let base = std::env::temp_dir().join(format!("noon_v06_slice1_split_{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&base);
    std::fs::create_dir_all(&base).unwrap();

    // Build a rich application exercising cross-file const forward references (including in
    // entity column defaults and client resource defaults), diamond requires, route specificity
    // (`/items/new` vs `/items/:b`), derives, mutations, server actions, seeds, styles, and views.
    let consts_part = r#"
DEFAULT_STATUS = Status::Open
GREETING_LIMIT = BASE_LIMIT + 5
BASE_LIMIT = 10
"#;
    let schema_part = r#"
enum Status {
  Open
  Closed
}

scope Board {
  title: String
  stamped updated_at: Instant
}

synced entity Item in Board {
  title: String
  status: Status = Status::Open
  index [title]
}

synced component Details on Item {
  note: String = "none"
}

synced tag Pinned on Board

client resource UiState {
  limit: Int = GREETING_LIMIT
}
"#;
    let policies_part = r#"
predicate always_ok?(b: Board) {
  b.title != ""
}

policy Board {
  allow [Action::Read, Action::Insert, Action::Update] for Public { b =>
    always_ok?(b)
  }
}
"#;
    let domain_part = r##"
query AllBoards() {
  Board.all().order { b => b.title }
}

query BoardItems(b: Board) {
  Item.in(b).order { it => it.title }
}

derive ItemCount(b: Board) {
  BoardItems(b: b).length()
}

function format_item(it: Item) -> String {
  "#{it.title}"
}

mutation RenameItem(it: Item, title: String) {
  it.update!(title: title)
}

server action Ping(msg: String) -> String {
  "pong:#{msg}"
}

policy Ping {
  allow [Action::Call] for Public
}
"##;
    let theme_part = r##"
theme Studio {
  color {
    bg: Color.hex("#ffffff")
    ink: Color.hex("#111111")
  }
  space {
    sm: 8px
  }
}

style Shell {
  bg: Theme.color.bg
  ink: Theme.color.ink
  pad: Theme.space.sm
}
"##;
    let views_part = r##"
view HomePage {
  boards = AllBoards()
  Main(layout: Layout::Column, style: Shell) {
    H1("Boards (#{UiState.limit})")
    boards.each { b =>
      Link(b.title, to: Routes::BoardPage(b: b))
    }
  }
}

view NewItemPage {
  Main(layout: Layout::Column, style: Shell) {
    H1("New Item")
  }
}

view BoardPage(b: Board) {
  items = BoardItems(b: b)
  Main(layout: Layout::Column, style: Shell) {
    H1("#{b.title} (#{ItemCount(b: b)})")
    items.each { it =>
      P(format_item(it))
    }
  }
}
"##;
    let seeds_part = r#"
seed DemoBoard() -> (board: Board, item: Item) {
  b = ensure Board by [id] (id: Id.named("main-board"), title: "Main")
  it = ensure Item by [id] (id: Id.named("first-item"), scope: b, title: "Alpha", status: DEFAULT_STATUS)
  (board: b, item: it)
}
"#;
    // Deliberately put `/items/:b` BEFORE `/items/new` to verify canonical specificity ordering
    // always matches `/items/new` before `/items/:b`.
    let routes_part = r#"
route "/items/:b" to BoardPage(b: Board) {
  when Route::Loading {
    P("Loading...")
  }
  when Route::NotFound {
    P("Not found.")
  }
}

route "/items/new" to NewItemPage {
  when Route::Loading {
    P("Loading...")
  }
  when Route::NotFound {
    P("Not found.")
  }
}

route "/" to HomePage {
  when Route::Loading {
    P("Loading...")
  }
  when Route::NotFound {
    P("Not found.")
  }
}
"#;

    // 1. Single-file app
    let single_dir = base.join("single");
    std::fs::create_dir_all(&single_dir).unwrap();
    let single_app = single_dir.join("app.noon");
    let single_src = format!(
        "{routes_part}\n{views_part}\n{domain_part}\n{policies_part}\n{schema_part}\n{theme_part}\n{seeds_part}\n{consts_part}\n"
    );
    std::fs::write(&single_app, &single_src).unwrap();

    // 2. Multi-file app across subdirectories with diamond `require "views/theme"`
    let multi_dir = base.join("multi");
    std::fs::create_dir_all(multi_dir.join("domain")).unwrap();
    std::fs::create_dir_all(multi_dir.join("views")).unwrap();
    std::fs::write(multi_dir.join("domain/consts.noon"), consts_part).unwrap();
    std::fs::write(
        multi_dir.join("schema.noon"),
        format!("require \"domain/consts\"\n{schema_part}"),
    )
    .unwrap();
    std::fs::write(multi_dir.join("policies.noon"), policies_part).unwrap();
    std::fs::write(multi_dir.join("domain/logic.noon"), domain_part).unwrap();
    std::fs::write(multi_dir.join("views/theme.noon"), theme_part).unwrap();
    std::fs::write(
        multi_dir.join("views/pages.noon"),
        format!("require \"theme\"\n{views_part}"),
    )
    .unwrap();
    std::fs::write(multi_dir.join("seeds.noon"), seeds_part).unwrap();

    let multi_app = multi_dir.join("app.noon");
    std::fs::write(
        &multi_app,
        format!(
            "require \"schema\"\nrequire \"policies\"\nrequire \"domain/logic\"\nrequire \"views/theme\"\nrequire \"views/pages\"\nrequire \"seeds\"\n{routes_part}"
        ),
    )
    .unwrap();

    // 3. Reordered require order in a second entry file
    let multi_reordered = multi_dir.join("app_reordered.noon");
    std::fs::write(
        &multi_reordered,
        format!(
            "require \"seeds\"\nrequire \"views/pages\"\nrequire \"views/theme\"\nrequire \"domain/logic\"\nrequire \"policies\"\nrequire \"schema\"\n{routes_part}"
        ),
    )
    .unwrap();

    let run_cmd = |args: &[&str]| -> String {
        let out = run_noon_bundle(args);
        assert!(
            out.status.success(),
            "noon {:?} failed:\nstdout:\n{}\nstderr:\n{}",
            args,
            String::from_utf8_lossy(&out.stdout),
            String::from_utf8_lossy(&out.stderr)
        );
        String::from_utf8_lossy(&out.stdout).into_owned()
    };

    // Assert byte-for-byte emit-sql and emit-css invariance across single, multi, and reordered.
    let sql_single = run_cmd(&["emit-sql", single_app.to_str().unwrap()]);
    let sql_multi = run_cmd(&["emit-sql", multi_app.to_str().unwrap()]);
    let sql_reord = run_cmd(&["emit-sql", multi_reordered.to_str().unwrap()]);
    assert_eq!(
        sql_single, sql_multi,
        "emit-sql must be file-split invariant"
    );
    assert_eq!(
        sql_multi, sql_reord,
        "emit-sql must be require-order invariant"
    );

    let css_single = run_cmd(&["emit-css", single_app.to_str().unwrap()]);
    let css_multi = run_cmd(&["emit-css", multi_app.to_str().unwrap()]);
    let css_reord = run_cmd(&["emit-css", multi_reordered.to_str().unwrap()]);
    assert_eq!(
        css_single, css_multi,
        "emit-css must be file-split invariant"
    );
    assert_eq!(
        css_multi, css_reord,
        "emit-css must be require-order invariant"
    );

    // Assert byte-for-byte noon build invariance (schema.sql, app.css, server.mjs, client.mjs).
    let d1 = base.join("dist_single");
    let d2 = base.join("dist_multi");
    let d3 = base.join("dist_reord");
    run_cmd(&[
        "build",
        single_app.to_str().unwrap(),
        "-o",
        d1.to_str().unwrap(),
    ]);
    run_cmd(&[
        "build",
        multi_app.to_str().unwrap(),
        "-o",
        d2.to_str().unwrap(),
    ]);
    run_cmd(&[
        "build",
        multi_reordered.to_str().unwrap(),
        "-o",
        d3.to_str().unwrap(),
    ]);
    for fname in ["schema.sql", "app.css", "server.mjs", "client.mjs"] {
        let a = std::fs::read_to_string(d1.join(fname)).unwrap();
        let b = std::fs::read_to_string(d2.join(fname)).unwrap();
        let c = std::fs::read_to_string(d3.join(fname)).unwrap();
        assert_eq!(
            a, b,
            "dist/{fname} differs between single-file and multi-file"
        );
        assert_eq!(
            b, c,
            "dist/{fname} differs when require lines are reordered"
        );
    }

    // Assert noon plan includes sorted `files:` header on multi-file and matches single-file modulo `files:`.
    let plan_single = run_cmd(&["plan", single_app.to_str().unwrap()]);
    let plan_multi = run_cmd(&["plan", multi_app.to_str().unwrap()]);
    assert!(
        !plan_single.contains("files:"),
        "single-file plan must omit files: header"
    );
    assert!(
        plan_multi.contains(
            "files: app.noon, domain/consts.noon, domain/logic.noon, policies.noon, schema.noon, seeds.noon, views/pages.noon, views/theme.noon\n"
        ),
        "expected canonical sorted files: header:\n{plan_multi}"
    );
    let plan_multi_stripped: String = plan_multi
        .lines()
        .filter(|l| !l.starts_with("files: "))
        .collect::<Vec<_>>()
        .join("\n")
        + "\n";
    assert_eq!(
        plan_single, plan_multi_stripped,
        "noon plan must be split-invariant modulo files: header"
    );

    // Assert noon drive output is byte-identical and `/items/new` matches before `/items/:b`.
    let drive_script = base.join("test.drive");
    std::fs::write(
        &drive_script,
        r#"seed 7
clock 1764500000000
run_seed DemoBoard as d
client c as public
connect c /
dom c
assert ssr_parity c
connect c /items/new
dom c
assert ssr_parity c
connect c /items/$d.board
dom c
assert ssr_parity c
quit
"#,
    )
    .unwrap();
    let drv_single = run_cmd(&[
        "drive",
        single_app.to_str().unwrap(),
        drive_script.to_str().unwrap(),
    ]);
    let drv_multi = run_cmd(&[
        "drive",
        multi_app.to_str().unwrap(),
        drive_script.to_str().unwrap(),
    ]);
    assert_eq!(
        drv_single, drv_multi,
        "noon drive output must be split-invariant"
    );
    assert!(
        drv_multi.contains("Boards (15)"),
        "expected forward-referenced const in INITIAL_RESOURCES (10 + 5 = 15):\n{drv_multi}"
    );
    assert!(
        drv_multi.contains("New Item"),
        "expected /items/new to match before /items/:b:\n{drv_multi}"
    );

    // 4. Verify `noon migrate create` slices column defaults from non-root `require`d files cleanly.
    let mig_create_out = run_cmd(&[
        "migrate",
        "create",
        multi_app.to_str().unwrap(),
        "--name",
        "initial",
    ]);
    assert!(mig_create_out.contains("0001_initial.noon"));
    let mig_0001 = std::fs::read_to_string(multi_dir.join("migrations/0001_initial.noon")).unwrap();
    assert!(
        mig_0001.contains("status: Status = Status::Open"),
        "expected default sliced from schema.noon, got:\n{mig_0001}"
    );
    assert!(
        mig_0001.contains("note: String = \"none\""),
        "expected component default sliced from schema.noon, got:\n{mig_0001}"
    );
    run_cmd(&["check", multi_app.to_str().unwrap()]);

    let _ = std::fs::remove_dir_all(&base);
}

#[test]
fn v06_slice1_require_diagnostics() {
    let base = std::env::temp_dir().join(format!("noon_v06_slice1_errs_{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&base);
    std::fs::create_dir_all(&base).unwrap();

    let check_err = |path: &Path| -> String {
        let out = Command::new(noon_bin())
            .args(["check", path.to_str().unwrap()])
            .output()
            .unwrap();
        assert!(
            !out.status.success(),
            "expected failure for {}, got stdout:\n{}",
            path.display(),
            String::from_utf8_lossy(&out.stdout)
        );
        String::from_utf8_lossy(&out.stderr).into_owned()
    };

    // 1. Cycle detection with multi-hop notes
    let cyc = base.join("cycle");
    std::fs::create_dir_all(&cyc).unwrap();
    std::fs::write(cyc.join("a.noon"), "require \"b\"\nVAL_A = 1\n").unwrap();
    std::fs::write(cyc.join("b.noon"), "require \"a\"\nVAL_B = 2\n").unwrap();
    let cyc_err = check_err(&cyc.join("a.noon"));
    assert!(
        cyc_err.contains("circular `require`") && cyc_err.contains("requires"),
        "expected cycle diagnostic with notes:\n{cyc_err}"
    );

    // 2. Self-require
    let self_f = cyc.join("self.noon");
    std::fs::write(&self_f, "require \"self\"\nVAL_X = 1\n").unwrap();
    let self_err = check_err(&self_f);
    assert!(
        self_err.contains("circular `require`"),
        "expected self-require error:\n{self_err}"
    );

    // 3. Duplicate require in same file
    let dup_dir = base.join("dup");
    std::fs::create_dir_all(&dup_dir).unwrap();
    std::fs::write(dup_dir.join("common.noon"), "VAL_C = 1\n").unwrap();
    std::fs::write(
        dup_dir.join("app.noon"),
        "require \"common\"\nrequire \"common\"\nVAL_D = 2\n",
    )
    .unwrap();
    let dup_err = check_err(&dup_dir.join("app.noon"));
    assert!(
        dup_err.contains("duplicate `require \"common\"`")
            && dup_err.contains("first required here"),
        "expected duplicate require error:\n{dup_err}"
    );

    // 4. Path validation errors (.noon suffix, .., ., absolute, backslash, Windows reserved name)
    let path_dir = base.join("paths");
    std::fs::create_dir_all(&path_dir).unwrap();
    for (name, req_lit, expected) in [
        ("ext.noon", "schema.noon", "omit `.noon`"),
        ("parent.noon", "../escape", "cannot contain `..`"),
        ("dot.noon", "./schema", "cannot contain `.`"),
        ("abs.noon", "/etc/passwd", "must be relative"),
        ("bs.noon", "a\\\\b", "must use `/`"),
        ("win.noon", "CON", "reserved device name"),
    ] {
        let f = path_dir.join(name);
        std::fs::write(&f, format!("require \"{req_lit}\"\nVAL_X = 1\n")).unwrap();
        let err = check_err(&f);
        assert!(
            err.contains(expected),
            "expected `{expected}` for {name}, got:\n{err}"
        );
    }

    // 5. Case mismatch on disk
    let case_dir = base.join("case_check");
    std::fs::create_dir_all(&case_dir).unwrap();
    std::fs::write(case_dir.join("Schema.noon"), "VAL_X = 1\n").unwrap();
    std::fs::write(case_dir.join("app.noon"), "require \"schema\"\nVAL_Y = 2\n").unwrap();
    let case_err = check_err(&case_dir.join("app.noon"));
    assert!(
        case_err.contains("does not match on-disk casing") && case_err.contains("Schema.noon"),
        "expected disk-case error:\n{case_err}"
    );

    // 6. Symlink escaping program_dir
    #[cfg(unix)]
    {
        let outer = base.join("outer.noon");
        std::fs::write(&outer, "SECRET = 1\n").unwrap();
        let sym_dir = base.join("sym_app");
        std::fs::create_dir_all(&sym_dir).unwrap();
        std::os::unix::fs::symlink(&outer, sym_dir.join("link.noon")).unwrap();
        std::fs::write(sym_dir.join("app.noon"), "require \"link\"\nVAL_Y = 2\n").unwrap();
        let sym_err = check_err(&sym_dir.join("app.noon"));
        assert!(
            sym_err.contains("escapes the application directory"),
            "expected symlink escape error:\n{sym_err}"
        );
    }

    // 7. Requiring a file inside migrations/
    let mig_dir = base.join("mig_req");
    std::fs::create_dir_all(mig_dir.join("migrations")).unwrap();
    std::fs::write(
        mig_dir.join("migrations/0001_init.noon"),
        "migration 0001 \"init\" {\n}\n",
    )
    .unwrap();
    std::fs::write(
        mig_dir.join("app.noon"),
        "require \"migrations/0001_init\"\nVAL_X = 1\n",
    )
    .unwrap();
    let mig_err = check_err(&mig_dir.join("app.noon"));
    assert!(
        mig_err.contains("migrations are loaded automatically"),
        "expected migration require rejection:\n{mig_err}"
    );

    // 7b. `require` inside a migration file is rejected
    let mig_req_in = base.join("mig_req_in");
    std::fs::create_dir_all(mig_req_in.join("migrations")).unwrap();
    std::fs::write(
        mig_req_in.join("app.noon"),
        "synced entity Item {\n  title: String\n}\npolicy Item {\n  allow [Action::Read] for Public\n}\n",
    )
    .unwrap();
    std::fs::write(
        mig_req_in.join("migrations/0001_init.noon"),
        "require \"../app\"\nmigration 0001 \"init\" {\n  create synced entity Item {\n    title: String\n  }\n}\n",
    )
    .unwrap();
    let mig_in_err = check_err(&mig_req_in.join("app.noon"));
    assert!(
        mig_in_err.contains("`require` is not allowed inside migration files"),
        "expected migration-file require error:\n{mig_in_err}"
    );

    // 7c. Misplaced `migration 0001` in a required file is rejected
    let bad_mig = base.join("bad_mig");
    std::fs::create_dir_all(&bad_mig).unwrap();
    std::fs::write(bad_mig.join("extra.noon"), "migration 0001 \"bad\" {\n}\n").unwrap();
    std::fs::write(bad_mig.join("app.noon"), "require \"extra\"\nVAL_X = 1\n").unwrap();
    let bad_mig_err = check_err(&bad_mig.join("app.noon"));
    assert!(
        bad_mig_err.contains("migrations are loaded automatically"),
        "expected misplaced migration error:\n{bad_mig_err}"
    );

    // 8. Directory argument hint
    let dir_err = check_err(&dup_dir);
    assert!(
        dir_err.contains("is a directory") && dir_err.contains("app.noon"),
        "expected directory hint suggesting app.noon:\n{dir_err}"
    );

    let _ = std::fs::remove_dir_all(&base);
}

#[test]
fn v06_slice2_pushdown_count_and_offset() {
    let base = std::env::temp_dir().join(format!("noon_v06_slice2_{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&base);
    std::fs::create_dir_all(&base).unwrap();

    let app_path = base.join("app.noon");
    std::fs::write(
        &app_path,
        r##"
enum Status {
  Open
  Closed
}

synced entity User {
  email: String
  unique index [email]
}

policy User {
  allow [Action::Read] for Public
}

auth User

synced entity Task {
  title: String
  status: Status = Status::Open
  archived: Bool = false
  assignee: Option<String> = None
  priority: Int = 0
  index [status]
}

policy Task {
  allow [Action::Read, Action::Insert, Action::Update] for Public
}

synced entity SecretNote {
  owner: Id<User>
  text: String
}

policy SecretNote {
  allow [Action::Read] for Viewer { viewer, n =>
    n.owner == viewer.id
  }
}

function title_starts_a?(t: Task) -> Bool {
  t.title == "Alpha" || t.title == "Apricot"
}

query AllTasks() {
  Task.all().order { t => t.title }
}

query OpenCount() -> Int {
  Task.all().where { t => t.status == Status::Open }.count()
}

query ClosedCount() -> Int {
  Task.all().where { t => t.status == Status::Closed }.count()
}

derive ClosedBanner() -> String {
  "Closed=#{ClosedCount()}"
}

query MyNotesCount() -> Int {
  SecretNote.all().count()
}

query NotBobAndActive() {
  Task.all()
    .where { t => !(t.archived || t.assignee == Some("bob")) }
    .order { t => t.title }
}

query UnassignedTasks() {
  Task.all()
    .where { t => t.assignee == None }
    .order { t => t.title }
}

query NotBobViaNeq() {
  Task.all()
    .where { t => t.assignee != Some("bob") }
    .order { t => t.title }
}

query PagedTasks(skip: Int, take: Int) {
  Task.all()
    .order(desc: true) { t => t.priority }
    .offset(skip)
    .limit(take)
}

query PageSlice(skip: Int, take: Int) -> [Task] {
  Task.all()
    .where { t => !t.archived }
    .order(desc: true) { t => t.priority }
    .offset(skip)
    .limit(take)
}

query SkipOnly(skip: Int) -> [Task] {
  Task.all()
    .order(desc: true) { t => t.priority }
    .offset(skip)
}

query ResidualPaged(skip: Int, take: Int) -> [Task] {
  Task.all()
    .where { t => t.status == Status::Open && title_starts_a?(t) }
    .order { t => t.title }
    .offset(skip)
    .limit(take)
}

query CountByAssignee(who: Option<String>) -> Int {
  Task.all()
    .where { t => t.assignee == who }
    .count()
}

mutation RenameTask(t: Task, title: String) {
  t.update!(title: title)
}

mutation SetStatus(t: Task, status: Status) {
  t.update!(status: status)
}

server action RunQueries(skip: Int, take: Int) -> String {
  p1 = PageSlice(skip: skip, take: take)
  p2 = SkipOnly(skip: skip)
  p3 = ResidualPaged(skip: 0, take: 1)
  c_none = CountByAssignee(who: None)
  c_bob = CountByAssignee(who: Some("bob"))
  c_open = Task.all().where { t => t.status == Status::Open }.count()
  p1_t = p1.length() > 0 ? p1[0].title : "empty"
  p3_t = p3.length() > 0 ? p3[0].title : "empty"
  "p1=#{p1.length()}:#{p1_t}|p2=#{p2.length()}|p3=#{p3.length()}:#{p3_t}|cn=#{c_none}|cb=#{c_bob}|co=#{c_open}"
}

policy RunQueries {
  allow [Action::Call] for Public
}

server action SignOut() -> Unit {
  Session.revoke!()
}

policy SignOut {
  allow [Action::Call] for Public
}

seed Demo() -> (u1: User, u2: User, t_open: Task, t_closed: Task) {
  u1 = ensure User by [email] (email: "alice@example.com")
  u2 = ensure User by [email] (email: "bob@example.com")
  t1 = ensure Task by [id] (id: Id.named("t1"), title: "Alpha", status: Status::Open, archived: false, assignee: None, priority: 30)
  _t2 = ensure Task by [id] (id: Id.named("t2"), title: "Beta", status: Status::Open, archived: false, assignee: Some("bob"), priority: 20)
  t3 = ensure Task by [id] (id: Id.named("t3"), title: "Gamma", status: Status::Closed, archived: false, assignee: Some("alice"), priority: 10)
  _t4 = ensure Task by [id] (id: Id.named("t4"), title: "Apricot", status: Status::Open, archived: true, assignee: None, priority: 40)
  _n1 = ensure SecretNote by [id] (id: Id.named("n1"), owner: u1, text: "a1")
  _n2 = ensure SecretNote by [id] (id: Id.named("n2"), owner: u1, text: "a2")
  _n3 = ensure SecretNote by [id] (id: Id.named("n3"), owner: u2, text: "b1")
  (u1: u1, u2: u2, t_open: t1, t_closed: t3)
}

route "/counts" to CountsPage {
  when Route::Loading {
    P("...")
  }
  when Route::NotFound {
    P("...")
  }
}

route "/all" to AllTasksPage {
  when Route::Loading {
    P("...")
  }
  when Route::NotFound {
    P("...")
  }
}

route "/nulls" to NullsPage {
  when Route::Loading {
    P("...")
  }
  when Route::NotFound {
    P("...")
  }
}

view CountsPage {
  Main(layout: Layout::Column) {
    H1("#{ClosedBanner()} Notes=#{MyNotesCount()}")
  }
}

view AllTasksPage {
  tasks = AllTasks()
  Main(layout: Layout::Column) {
    H1("Open=#{OpenCount()}")
    tasks.each { t =>
      P(t.title)
    }
  }
}

view NullsPage {
  a = NotBobAndActive()
  u = UnassignedTasks()
  n = NotBobViaNeq()
  pg = PagedTasks(skip: 1, take: 2)
  Main(layout: Layout::Column) {
    P("not_bob_active=#{a.length()}|unassigned=#{u.length()}|neq_bob=#{n.length()}|paged=#{pg.length()}")
    pg.each { t =>
      P("pg:#{t.title}")
    }
  }
}
"##,
    )
    .unwrap();

    // 1. Build and inspect generated `server.mjs` SQL lowering.
    let dist_dir = base.join("dist");
    let build_out = Command::new(noon_bin())
        .args([
            "build",
            app_path.to_str().unwrap(),
            "-o",
            dist_dir.to_str().unwrap(),
        ])
        .output()
        .unwrap();
    assert!(
        build_out.status.success(),
        "build failed:\n{}",
        String::from_utf8_lossy(&build_out.stderr)
    );
    let server_mjs = std::fs::read_to_string(dist_dir.join("server.mjs")).unwrap();
    assert!(
        server_mjs.contains("LIMIT ? OFFSET ?"),
        "expected SQLite LIMIT ? OFFSET ? pushdown in server.mjs"
    );
    assert!(
        server_mjs.contains("LIMIT -1 OFFSET ?"),
        "expected SQLite LIMIT -1 OFFSET ? pushdown for offset-only query"
    );
    assert!(
        server_mjs.contains(
            "SELECT COUNT(*) AS count FROM \\\"task\\\" AS t WHERE t.\\\"assignee\\\" IS ?"
        ),
        "expected SQLite Option IS ? count pushdown in server.mjs"
    );
    assert!(
        server_mjs.contains("t.\\\"archived\\\" = 0 AND t.\\\"assignee\\\" IS NOT ?"),
        "expected De Morgan NULL-safe pushdown in server.mjs"
    );

    // 2. Drive end-to-end tests: scalar counts, session_changed aggregate clear,
    //    O(delta) client relational_count, 3-valued NULL pushdown, offset/limit, and InvalidOffset trap.
    let drive_path = base.join("slice2.drive");
    std::fs::write(
        &drive_path,
        r##"
seed 7
clock 1764500000000
run_seed Demo as d
client alice as $d.u1
connect alice /counts
dom alice
assert ssr_parity alice
mutate alice SetStatus {"t":"$d.t_open","status":"Closed"}
dom alice
assert ssr_parity alice
action alice SignOut {}
connect alice /counts
dom alice
assert ssr_parity alice
mutate alice SetStatus {"t":"$d.t_open","status":"Open"}
client viewer as $d.u2
connect viewer /all
dom viewer
assert ssr_parity viewer
mutate viewer RenameTask {"t":"$d.t_closed","title":"Gamma Renamed"}
derive_stats viewer OpenCount
mutate viewer SetStatus {"t":"$d.t_closed","status":"Open"}
derive_stats viewer OpenCount
dom viewer
assert ssr_parity viewer
mutate viewer SetStatus {"t":"$d.t_closed","status":"Closed"}
connect viewer /nulls
dom viewer
assert ssr_parity viewer
quit
"##,
    )
    .unwrap();

    let drv = run_noon_bundle([
        "drive",
        app_path.to_str().unwrap(),
        drive_path.to_str().unwrap(),
    ]);
    assert!(
        drv.status.success(),
        "drive failed:\nstdout:\n{}\nstderr:\n{}",
        String::from_utf8_lossy(&drv.stdout),
        String::from_utf8_lossy(&drv.stderr)
    );
    let out = String::from_utf8_lossy(&drv.stdout);
    // Initial scalar counts for alice: 1 Closed, 2 SecretNotes owned by alice
    assert!(out.contains("Closed=1 Notes=2"), "initial counts:\n{out}");
    // After toggling t_open -> Closed: Closed=2
    assert!(out.contains("Closed=2 Notes=2"), "updated count:\n{out}");
    // After SignOut: session_changed cleared aggregates and public sees Notes=0
    assert!(
        out.contains("Closed=2 Notes=0"),
        "post-logout count:\n{out}"
    );
    // O(delta) OpenCount on /all: 3 Open initially, 0 recomps on closed rename, 4 Open after toggle
    assert!(out.contains("Open=3"), "initial OpenCount:\n{out}");
    assert!(
        out.contains("derive_stats viewer OpenCount: recomputations=0 deltas=0"),
        "expected 0 recomps on non-matching row update:\n{out}"
    );
    assert!(
        out.contains("derive_stats viewer OpenCount: recomputations=1 deltas=1"),
        "expected 1 delta on status toggle:\n{out}"
    );
    assert!(out.contains("Open=4"), "incremented OpenCount:\n{out}");
    // 3-valued NULL pushdown & De Morgan on /nulls:
    // NotBobAndActive = {Alpha, Gamma Renamed} (2)
    // UnassignedTasks = {Alpha, Apricot} (2)
    // NotBobViaNeq    = {Alpha, Apricot, Gamma Renamed} (3 — NULL matches `!= Some("bob")`!)
    // PagedTasks(1,2) = [Alpha(30), Beta(20)] (2 — skipping Apricot(40))
    assert!(
        out.contains("not_bob_active=2|unassigned=2|neq_bob=3|paged=2"),
        "null pushdown / paged check:\n{out}"
    );
    assert!(out.contains("pg:Alpha") && out.contains("pg:Beta"), "{out}");

    // 3. Direct Node test of server-side SQL lowered queries + out-of-bounds offset + InvalidOffset trap.
    let node_check = format!(
        r#"
import assert from "node:assert/strict";
import {{ readFileSync }} from "node:fs";
import {{ createSqliteHost }} from {host_url:?};
import * as app from {srv_url:?};

const schemaSql = readFileSync({sql_path:?}, "utf8");
const host = createSqliteHost(":memory:", schemaSql, {{ stmts: app.__STMTS, seed: 7, startTimeMs: 1764500000000 }});
await app.executeSeed(host, "Demo", {{}});

const r1 = await app.executeServerAction(host, null, {{ action: "RunQueries", args: {{ skip: 1, take: 2 }}, schema_version: app.schemaVersion, path: null }});
assert.equal(r1.body.status, "ok", JSON.stringify(r1));
assert.equal(r1.body.value, "p1=2:Beta|p2=3|p3=1:Alpha|cn=2|cb=1|co=3");

const r2 = await app.executeServerAction(host, null, {{ action: "RunQueries", args: {{ skip: 99, take: 2 }}, schema_version: app.schemaVersion, path: null }});
assert.equal(r2.body.status, "ok", JSON.stringify(r2));
assert.equal(r2.body.value, "p1=0:empty|p2=0|p3=1:Alpha|cn=2|cb=1|co=3");

const r3 = await app.executeServerAction(host, null, {{ action: "RunQueries", args: {{ skip: -1, take: 2 }}, schema_version: app.schemaVersion, path: null }});
assert.ok(
  r3.body.status !== "ok" && JSON.stringify(r3).includes("InvalidOffset"),
  "expected InvalidOffset trap on negative offset, got: " + JSON.stringify(r3)
);
host.db.close();
"#,
        host_url = format!("file://{}", dist_dir.join("server_host.mjs").display()),
        srv_url = format!("file://{}", dist_dir.join("server.mjs").display()),
        sql_path = dist_dir.join("schema.sql").to_str().unwrap(),
    );
    let node_out = Command::new(node_bin())
        .args([
            "--disable-warning=ExperimentalWarning",
            "--input-type=module",
            "-e",
            &node_check,
        ])
        .output()
        .unwrap();
    assert!(
        node_out.status.success(),
        "node server query check failed:\nstdout:\n{}\nstderr:\n{}",
        String::from_utf8_lossy(&node_out.stdout),
        String::from_utf8_lossy(&node_out.stderr)
    );

    let _ = std::fs::remove_dir_all(&base);
}

#[test]
fn v06_slice3_map_group_by_sort_by_and_fk_id() {
    let base = std::env::temp_dir().join(format!("noon_v06_slice3_{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&base);
    std::fs::create_dir_all(&base).unwrap();

    let app_path = base.join("app.noon");
    std::fs::write(
        &app_path,
        r##"
enum Priority {
  Low
  High
}

synced entity User {
  name: String
  server secret_hash: String
}

policy User {
  allow [Action::Read] for Public
}

synced entity Parent {
  title: String
}

policy Parent {
  allow [Action::Read, Action::Update] for Public
}

synced entity Child {
  parent: Id<Parent>
  label: String
  rank: Option<Int> = None
}

policy Child {
  allow [Action::Read, Action::Update] for Public
}

client resource UiState {
  desc: Bool = false
  action_summary: String = ""
}

EMPTY_COUNTS: Map<String, Int> = Map.empty()

function test_cow_and_eq() -> String {
  m1: Map<String, Int> <- Map.empty()
  m1.set!("b", 2)
  m1.set!("a", 1)
  m2 <- m1
  m2.set!("c", 3)
  m1.set!("d", 4)
  m3 <- EMPTY_COUNTS
  m3.set!("z", 9)

  # Order-independent equality
  ma: Map<Int, Bool> <- Map.empty()
  ma.set!(10, true)
  ma.set!(2, false)
  mb: Map<Int, Bool> <- Map.empty()
  mb.set!(2, false)
  mb.set!(10, true)
  eq_ok = ma == mb
  int_keys = ma.keys()
  ma.remove!(10)
  has10 = ma.has?(10)

  # Bool key sorting (false < true)
  bm: Map<Bool, String> <- Map.empty()
  bm.set!(true, "T")
  bm.set!(false, "F")
  bvals = bm.values()

  # Enum key sorting
  em: Map<Priority, Int> <- Map.empty()
  em.set!(Priority::Low, 1)
  em.set!(Priority::High, 2)
  ekeys = em.keys()

  "m1=#{m1.length()}|m2=#{m2.length()}|m3=#{m3.length()}|const=#{EMPTY_COUNTS.length()}|eq=#{eq_ok}|ik=#{int_keys[0]},#{int_keys[1]}|has10=#{has10}|bv=#{bvals[0]},#{bvals[1]}|ek=#{ekeys[0]},#{ekeys[1]}"
}

query AllParents() {
  Parent.all().order { p => p.title }
}

query AllChildren() {
  Child.all().order { c => c.label }
}

derive ChildrenByParent() -> Map<Id<Parent>, [Child]> {
  AllChildren().group_by { c => c.parent }
}

derive SortedChildren() -> [Child] {
  AllChildren().sort_by(desc: UiState.desc, nulls: Nulls::Last) { c => c.rank }
}

server action InspectAndReturnMap(counts: Map<String, Int>) -> (users: Map<String, User>, total: Int) {
  total <- 0
  counts.entries().each { e =>
    total <- total + e.value
  }
  users_map: Map<String, User> <- Map.empty()
  User.all().each { u =>
    users_map.set!(u.name, u)
  }
  (users: users_map, total: total)
}

policy InspectAndReturnMap {
  allow [Action::Call] for Public
}

mutation ApplyMapArg(p: Parent, m: Map<String, Int>) {
  p.update!(title: "len=#{m.length()}")
}

seed Demo() -> (p1: Parent, p2: Parent, counts: Map<String, Int>) {
  _u = ensure User by [id] (id: Id.named("u1"), name: "Alice", secret_hash: "TOP_SECRET_HASH")
  p1 = ensure Parent by [id] (id: Id.named("p1"), title: "BoardA")
  p2 = ensure Parent by [id] (id: Id.named("p2"), title: "BoardB")
  _c1 = ensure Child by [id] (id: Id.named("c1"), parent: p1, label: "A-first", rank: Some(2))
  _c2 = ensure Child by [id] (id: Id.named("c2"), parent: p1, label: "B-tie", rank: Some(1))
  _c3 = ensure Child by [id] (id: Id.named("c3"), parent: p1, label: "C-tie", rank: Some(1))
  _c4 = ensure Child by [id] (id: Id.named("c4"), parent: p2, label: "D-null", rank: None)
  cm: Map<String, Int> <- Map.empty()
  cm.set!("x", 1)
  (p1: p1, p2: p2, counts: cm)
}

route "/" to Home {
  when Route::Loading {
    P("...")
  }
  when Route::NotFound {
    P("...")
  }
}

view Home {
  parents = AllParents()
  grouped = ChildrenByParent()
  sorted = SortedChildren()
  Main(layout: Layout::Column) {
    P("cow=#{test_cow_and_eq()}")
    parents.each { p =>
      kids = match grouped.get(p.id) {
        Some(ks) { ks }
        None { [] }
      }
      P("grp:#{p.title}=#{kids.length()}")
    }
    sorted.each { c =>
      P("sort:#{c.label}")
    }
    Button("ToggleDesc", on_click: {
      UiState.desc <- !UiState.desc
    })
    Button("CallMapAction", on_click: {
      req: Map<String, Int> <- Map.empty()
      req.set!("b", 10)
      req.set!("a", 5)
      res = call InspectAndReturnMap(counts: req)
      alice_name = match res.users.get("Alice") {
        Some(u) { u.name }
        None { "missing" }
      }
      UiState.action_summary <- "total=#{res.total}|alice=#{alice_name}|keys=#{res.users.length()}"
    })
    P("act=#{UiState.action_summary}")
  }
}
"##,
    )
    .unwrap();

    // 1. Drive UI: verify COW, equality, key ordering, FK `.id` + `group_by`, dynamic `sort_by` stability & nulls,
    //    and client <-> server Map round-trip hydration.
    let drive_path = base.join("slice3.drive");
    std::fs::write(
        &drive_path,
        r#"
seed 7
clock 1764500000000
run_seed Demo as d
client c as public
connect c /
dom c
assert ssr_parity c
click c button:nth-of-type(1)
dom c
click c button:nth-of-type(2)
dom c
quit
"#,
    )
    .unwrap();

    let drv = run_noon_bundle([
        "drive",
        app_path.to_str().unwrap(),
        drive_path.to_str().unwrap(),
    ]);
    assert!(
        drv.status.success(),
        "drive failed:\nstdout:\n{}\nstderr:\n{}",
        String::from_utf8_lossy(&drv.stdout),
        String::from_utf8_lossy(&drv.stderr)
    );
    let out = String::from_utf8_lossy(&drv.stdout);
    assert!(
        out.contains("cow=m1=3|m2=3|m3=1|const=0|eq=true|ik=2,10|has10=false|bv=F,T|ek=High,Low"),
        "COW / equality / canonical key ordering failed:\n{out}"
    );
    assert!(
        out.contains("grp:BoardA=3") && out.contains("grp:BoardB=1"),
        "group_by with child.parent.id failed:\n{out}"
    );
    // Initial ascending sort_by(desc: false, nulls: Nulls::Last):
    // rank 1 (stable tie: B-tie before C-tie), rank 2 (A-first), None (D-null last!)
    let doms: Vec<&str> = out.split("dom c:\n").skip(1).collect();
    assert_eq!(doms.len(), 3, "expected 3 dom snapshots:\n{out}");
    let dom1 = doms[0];
    let p_b = dom1.find("sort:B-tie").unwrap();
    let p_c = dom1.find("sort:C-tie").unwrap();
    let p_a = dom1.find("sort:A-first").unwrap();
    let p_d = dom1.find("sort:D-null").unwrap();
    assert!(
        p_b < p_c && p_c < p_a && p_a < p_d,
        "expected stable ASC NULLS LAST [B-tie, C-tie, A-first, D-null]:\n{dom1}"
    );
    // After ToggleDesc (desc: true, nulls: Nulls::Last):
    // rank 2 (A-first), rank 1 (stable tie: B-tie before C-tie), None (D-null STILL last!)
    let dom2 = doms[1];
    let p2_a = dom2.find("sort:A-first").unwrap();
    let p2_b = dom2.find("sort:B-tie").unwrap();
    let p2_c = dom2.find("sort:C-tie").unwrap();
    let p2_d = dom2.find("sort:D-null").unwrap();
    assert!(
        p2_a < p2_b && p2_b < p2_c && p2_c < p2_d,
        "expected stable DESC NULLS LAST [A-first, B-tie, C-tie, D-null]:\n{dom2}"
    );
    // Client <-> server Map action round-trip + hydration!
    assert!(
        doms[2].contains("act=total=15|alice=Alice|keys=1"),
        "expected hydrated Map return from server action:\n{}",
        doms[2]
    );

    // 2. Direct Node verification of server wire projection (stripping `secret_hash` inside Map<String, User>),
    //    wire validation rejecting duplicate keys, and mutation Map argument hydration.
    let dist_dir = base.join("dist");
    let build_out = Command::new(noon_bin())
        .args([
            "build",
            app_path.to_str().unwrap(),
            "-o",
            dist_dir.to_str().unwrap(),
        ])
        .output()
        .unwrap();
    assert!(build_out.status.success());

    let node_check = format!(
        r#"
import assert from "node:assert/strict";
import {{ readFileSync }} from "node:fs";
import {{ createSqliteHost }} from {host_url:?};
import * as app from {srv_url:?};

const schemaSql = readFileSync({sql_path:?}, "utf8");
const host = createSqliteHost(":memory:", schemaSql, {{ stmts: app.__STMTS, seed: 7, startTimeMs: 1764500000000 }});
const seedRes = await app.executeSeed(host, "Demo", {{}});
assert.deepEqual(seedRes.result.counts, [["x", 1]]);

// Valid wire Map argument -> returns projected Map<String, User> with server column stripped!
const okRes = await app.executeServerAction(host, null, {{
  action: "InspectAndReturnMap",
  args: {{ counts: [["z", 3], ["a", 4]] }},
  schema_version: app.schemaVersion,
  path: null,
}});
assert.equal(okRes.httpStatus, 200);
assert.equal(okRes.body.value.total, 7);
assert.equal(okRes.body.value.users.length, 1);
assert.equal(okRes.body.value.users[0][0], "Alice");
assert.equal(okRes.body.value.users[0][1].name, "Alice");
assert.equal(okRes.body.value.users[0][1].secret_hash, undefined, "server column MUST be stripped inside Map values!");
assert.ok(!JSON.stringify(okRes).includes("TOP_SECRET_HASH"));

// Duplicate keys on wire MUST be rejected (HTTP 400)!
const dupRes = await app.executeServerAction(host, null, {{
  action: "InspectAndReturnMap",
  args: {{ counts: [["a", 1], ["a", 2]] }},
  schema_version: app.schemaVersion,
  path: null,
}});
assert.equal(dupRes.httpStatus, 400);

// Mutation accepting Map<String, Int> hydrates wire pairs!
const mutRes = app.executeMutation(host, null, {{
  client_id: "c1",
  mutation_id: 1,
  schema_version: app.schemaVersion,
  path: null,
  mutation: "ApplyMapArg",
  args: {{ p: seedRes.result.p1, m: [["k1", 10], ["k2", 20]] }},
}});
assert.equal(mutRes.httpStatus, 200);
assert.equal(host.db.prepare("SELECT title FROM parent WHERE id = ?").get(seedRes.result.p1).title, "len=2");

// Mutation rejects duplicate wire Map keys!
const mutBad = app.executeMutation(host, null, {{
  client_id: "c1",
  mutation_id: 2,
  schema_version: app.schemaVersion,
  path: null,
  mutation: "ApplyMapArg",
  args: {{ p: seedRes.result.p1, m: [["k1", 10], ["k1", 20]] }},
}});
assert.equal(mutBad.httpStatus, 400);

host.db.close();
"#,
        host_url = format!("file://{}", dist_dir.join("server_host.mjs").display()),
        srv_url = format!("file://{}", dist_dir.join("server.mjs").display()),
        sql_path = dist_dir.join("schema.sql").to_str().unwrap(),
    );
    let node_out = Command::new(node_bin())
        .args([
            "--disable-warning=ExperimentalWarning",
            "--input-type=module",
            "-e",
            &node_check,
        ])
        .output()
        .unwrap();
    assert!(
        node_out.status.success(),
        "node map wire check failed:\nstdout:\n{}\nstderr:\n{}",
        String::from_utf8_lossy(&node_out.stdout),
        String::from_utf8_lossy(&node_out.stderr)
    );

    let _ = std::fs::remove_dir_all(&base);
}

#[test]
fn v06_slice4_stdlib_and_regex() {
    let base = std::env::temp_dir().join(format!("noon_v06_slice4_{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&base);
    std::fs::create_dir_all(&base).unwrap();

    let run_cmd = |args: &[&str]| -> String {
        let out = run_noon_bundle(args);
        assert!(
            out.status.success(),
            "noon {} failed:\nstdout:\n{}\nstderr:\n{}",
            args.join(" "),
            String::from_utf8_lossy(&out.stdout),
            String::from_utf8_lossy(&out.stderr)
        );
        String::from_utf8_lossy(&out.stdout).into_owned()
    };

    let app_src = r##"PRICE_RE = Regex.compile("\\$(\\d+(?:\\.\\d{2})?)")
KW_RE = Regex.compile("\\bclassic\\b", ignore_case: true)
NEG_ALPHA_CI = Regex.compile("[^a-z]", ignore_case: true)
STAR_A_RE = Regex.compile("a*")
ANCHOR_A_RE = Regex.compile("^a")
GREEDY_RE = Regex.compile("(a+)")
LAZY_RE = Regex.compile("(a+?)")
OPT_GROUP_RE = Regex.compile("(a)(b)?")
PATHO_1_RE = Regex.compile("(a+)+$")
PATHO_2_RE = Regex.compile("(a?){25}a{25}")
ZERO_LOOP_1 = Regex.compile("(a*)*")
ZERO_LOOP_2 = Regex.compile("(\\b)*")
EMOJI_RE = Regex.compile("🚀(\\w+)")

synced entity Item {
  title: String
  score: Int
}

policy Item {
  allow [Action::Read, Action::Insert] for Public
}

client resource UiState {
  fallback_hits: Int = 0
  last_unwrap: String = ""
}

query AllItems() {
  Item.all().order { i => i.score }
}

server action RecordFallback() -> String {
  spawn Item(id: Id.new(), title: "fallback-hit", score: 99)
  "from-server"
}

policy RecordFallback {
  allow [Action::Call] for Public
}

client function run_unwrap_check!(use_some: Bool) {
  opt: Option<String> = use_some ? Some("fast") : None
  val = opt.unwrap_or(call RecordFallback())
  UiState.last_unwrap <- val
}

function check_stdlib() -> String {
  # 1. String methods including non-BMP Unicode scalars
  s_emoji = "a🚀b🚀c"
  idx_b = s_emoji.index_of("b").unwrap_or(-1)
  idx_rocket = s_emoji.index_of("🚀").unwrap_or(-1)
  idx_empty = "".index_of("").unwrap_or(-1)
  idx_miss = "abc".index_of("z").unwrap_or(-1)
  split_chars = "a🚀b".split("")
  split_empty_chars = "".split("")
  split_empty_comma = "".split(",")
  split_trailing = "a,b,".split(",")
  rep_lit = "aaa".replace("aa", "$1$&")
  rep_empty_empty = "".replace("", "x")
  rep_emoji_empty = "a🚀".replace("", "-")
  up = "ab🚀cd".to_upper()
  has_sub = s_emoji.contains?("🚀b") && s_emoji.contains?("") && !s_emoji.contains?("z")
  sw_ew = s_emoji.starts_with?("a🚀") && s_emoji.ends_with?("🚀c")

  # 2. Strict BigInt parse_int and finite parse_float
  pi_max = "9007199254740991".parse_int().unwrap_or(-1)
  pi_over = "9007199254740992".parse_int().unwrap_or(-1)
  pi_min = "-9007199254740991".parse_int().unwrap_or(0)
  pi_under = "-9007199254740992".parse_int().unwrap_or(0)
  pi_neg0 = "-0".parse_int().unwrap_or(99)
  pi_bad = "+1".parse_int() == None && " 1".parse_int() == None && "".parse_int() == None
  pf_neg0 = "-0.0".parse_float().unwrap_or(1.0).to_s()
  pf_dot = ".5".parse_float().unwrap_or(0.0)
  pf_bad = "1e309".parse_float() == None && "NaN".parse_float() == None && "Infinity".parse_float() == None && " 1.0".parse_float() == None && "1.".parse_float() == None

  # 3. [T] methods, short-circuit, and expected-type inference
  nums = [1, 2, 3, 4]
  empty_nums: [Int] = []
  f1 = nums.first().unwrap_or(-1)
  l1 = nums.last().unwrap_or(-1)
  f0 = empty_nums.first().unwrap_or(-1)
  l0 = empty_nums.last().unwrap_or(-1)
  has_pair = [[1, 2], [3, 4]].contains?([3, 4]) && ![[1, 2]].contains?([3, 4])
  # Short-circuit: dividing by zero on second element must NOT execute!
  sc_any = [1, 0].any? { x => x == 1 || (10 / x) == 1 }
  sc_all = [0, 0].all? { x => x != 0 && (10 / x) == 1 }
  vac_all = empty_nums.all? { x => x > 100 }
  joined = nums.filter { x => x % 2 == 0 }.map { x => x.to_s() }.join("-")

  # 4. Int / Float abs, min, max & lazy Option.unwrap_or
  math_ok = (-7).abs() == 7 && 3.min(8) == 3 && 3.max(8) == 8 && (-2.5).abs() == 2.5 && (1.5).min(2.5) == 1.5 && (1.5).max(2.5) == 2.5
  lazy_ok = Some(42).unwrap_or(1 / 0) == 42
  opt_list: Option<[Int]> = None
  inf_list = opt_list.unwrap_or([])
  opt_map: Option<Map<String, Int>> = None
  inf_map = opt_map.unwrap_or(Map.empty())

  # 5. PikeVM Regex & RegexMatch
  price_str = match PRICE_RE.find("Cost: $19.95!") {
    Some(m) { "#{m.text}@#{m.start}..#{m.end}:#{m.group(1).unwrap_or("none")}" }
    None { "none" }
  }
  kw_ok = KW_RE.match?("A CLASSIC item") && !KW_RE.match?("classical")
  neg_ci = NEG_ALPHA_CI.find_all("aB1zY2").map { m => m.text }.join(",")
  star_a = STAR_A_RE.find_all("a").map { m => "#{m.text}@#{m.start}..#{m.end}" }.join("|")
  anc_a = ANCHOR_A_RE.find_all("aa").map { m => "#{m.text}@#{m.start}..#{m.end}" }.join("|")
  greedy_g = match GREEDY_RE.find("aaa") {
    Some(m) { m.group(1).unwrap_or("") }
    None { "" }
  }
  lazy_g = match LAZY_RE.find("aaa") {
    Some(m) { m.group(1).unwrap_or("") }
    None { "" }
  }
  opt_g_ok = match OPT_GROUP_RE.find("a") {
    Some(m) { m.group(1) == Some("a") && m.group(2) == None && m.group(0) == None && m.group(5) == None }
    None { false }
  }
  m_eq = PRICE_RE.find("$5") == PRICE_RE.find("$5") && PRICE_RE.find("$5") != PRICE_RE.find("$6")
  emoji_m = match EMOJI_RE.find("hi🚀ok!") {
    Some(m) {
      sliced = "hi🚀ok!".slice(m.start, m.end)
      "#{m.text}|#{m.start}..#{m.end}|#{sliced == m.text}|#{m.group(1).unwrap_or("")}"
    }
    None { "none" }
  }
  re_rep = PRICE_RE.replace("a $1 and $2.50", "$1$&")
  # Pathological linear-time & zero-width loop safety
  a30 = "aaaaaaaaaaaaaaaaaaaaaaaaaaaaaab"
  a25 = "aaaaaaaaaaaaaaaaaaaaaaaaa"
  patho_ok = !PATHO_1_RE.match?(a30) && PATHO_2_RE.match?(a25) && ZERO_LOOP_1.match?("aa") && ZERO_LOOP_2.match?("hi")

  "idx=#{idx_b},#{idx_rocket},#{idx_empty},#{idx_miss};split=#{split_chars.join("|")}/#{split_empty_chars.length()}/#{split_empty_comma.length()}/#{split_trailing.length()};rep=#{rep_lit}/#{rep_empty_empty}/#{rep_emoji_empty};up=#{up};sub=#{has_sub}/#{sw_ew};pi=#{pi_max}/#{pi_over}/#{pi_min}/#{pi_under}/#{pi_neg0}/#{pi_bad};pf=#{pf_neg0}/#{pf_dot}/#{pf_bad};list=#{f1},#{l1},#{f0},#{l0}/#{has_pair}/#{sc_any}/#{!sc_all}/#{vac_all}/#{joined};math=#{math_ok}/#{lazy_ok}/#{inf_list.length()}/#{inf_map.length()};re=#{price_str};kw=#{kw_ok};neg=#{neg_ci};star=#{star_a};anc=#{anc_a};gl=#{greedy_g}/#{lazy_g}/#{opt_g_ok}/#{m_eq};em=#{emoji_m};rrep=#{re_rep};patho=#{patho_ok}"
}

seed Demo() {
  spawn Item(id: Id.named("i1"), title: "Alpha", score: 10)
  spawn Item(id: Id.named("i2"), title: "Beta", score: 20)
}

route "/" to Home {
  when Route::Loading {
    P("Loading...")
  }
  when Route::NotFound {
    P("Not found")
  }
}

view Home {
  first_title = match AllItems().first() {
    Some(it) { it.title }
    None { "empty" }
  }
  has_high = AllItems().any? { it => it.score >= 20 }
  Main {
    P("summary:#{check_stdlib()}")
    P("view:first=#{first_title};high=#{has_high};count=#{AllItems().length()};unwrap=#{UiState.last_unwrap}")
    Button("Fast", on_click: { run_unwrap_check!(true) })
    Button("Slow", on_click: { run_unwrap_check!(false) })
  }
}
"##;

    let app_path = base.join("app.noon");
    std::fs::write(&app_path, app_src).unwrap();
    run_cmd(&["check", app_path.to_str().unwrap()]);

    // 1. Drive test verifying SSR parity, stdlib/regex exactness, DeriveName.first & any? in view,
    //    and short-circuiting of `await call RecordFallback` inside `Option.unwrap_or`!
    let drive_script = base.join("test.drive");
    std::fs::write(
        &drive_script,
        r#"seed 7
clock 1764500000000
run_seed Demo
client c as public
connect c /
dom c
assert ssr_parity c
click c button:nth-of-type(1)
dom c
click c button:nth-of-type(2)
dom c
quit
"#,
    )
    .unwrap();
    let t0 = std::time::Instant::now();
    let drv_out = run_cmd(&[
        "drive",
        app_path.to_str().unwrap(),
        drive_script.to_str().unwrap(),
    ]);
    let elapsed = t0.elapsed();
    assert!(
        elapsed.as_secs() < 15,
        "pathological regex + drive took too long: {elapsed:?}"
    );

    let expected_summary = "summary:idx=2,1,0,-1;split=a|🚀|b/0/1/3;rep=$1$&a/x/-a-🚀-;up=AB🚀CD;sub=true/true;pi=9007199254740991/-1/-9007199254740991/0/0/true;pf=0/0.5/true;list=1,4,-1,-1/true/true/true/true/2-4;math=true/true/0/0;re=$19.95@6..12:19.95;kw=true;neg=1,2;star=a@0..1|@1..1;anc=a@0..1;gl=aaa/a/true/true;em=🚀ok|2..5|true|ok;rrep=a $1$& and $1$&;patho=true";
    assert!(
        drv_out.contains(expected_summary),
        "expected exact stdlib+regex summary:\n  want: {expected_summary}\n  got:\n{drv_out}"
    );
    assert!(
        drv_out.contains("view:first=Alpha;high=true;count=2;unwrap="),
        "expected DeriveName.first and DeriveName.any? in view:\n{drv_out}"
    );
    // After clicking button 1 ("Fast" -> Some("fast").unwrap_or(await call RecordFallback)):
    // count MUST remain 2 (server action NOT called!) and unwrap=fast.
    assert!(
        drv_out.contains("view:first=Alpha;high=true;count=2;unwrap=fast"),
        "expected Some.unwrap_or to short-circuit without calling RecordFallback:\n{drv_out}"
    );
    // After clicking button 2 ("Slow" -> None.unwrap_or(await call RecordFallback)):
    // RecordFallback runs, spawns 3rd item (count=3), and unwrap=from-server!
    assert!(
        drv_out.contains("view:first=Alpha;high=true;count=3;unwrap=from-server"),
        "expected None.unwrap_or to evaluate await call RecordFallback:\n{drv_out}"
    );

    // 2. Multi-file split invariance with `Regex.compile` declared in different files & require orders!
    let split_a = base.join("split_a");
    let split_b = base.join("split_b");
    std::fs::create_dir_all(&split_a).unwrap();
    std::fs::create_dir_all(&split_b).unwrap();
    std::fs::write(
        split_a.join("re_z.noon"),
        "RE_Z = Regex.compile(\"z+\", ignore_case: true)\n",
    )
    .unwrap();
    std::fs::write(split_a.join("re_a.noon"), "RE_A = Regex.compile(\"a+\")\n").unwrap();
    std::fs::write(
        split_a.join("app.noon"),
        "require \"re_z\"\nrequire \"re_a\"\nfunction test_re?(s: String) -> Bool {\n  RE_A.match?(s) || RE_Z.match?(s)\n}\n",
    )
    .unwrap();

    std::fs::write(
        split_b.join("re_z.noon"),
        "RE_Z = Regex.compile(\"z+\", ignore_case: true)\n",
    )
    .unwrap();
    std::fs::write(split_b.join("re_a.noon"), "RE_A = Regex.compile(\"a+\")\n").unwrap();
    std::fs::write(
        split_b.join("app.noon"),
        "require \"re_a\"\nrequire \"re_z\"\nfunction test_re?(s: String) -> Bool {\n  RE_A.match?(s) || RE_Z.match?(s)\n}\n",
    )
    .unwrap();

    let dist_a = base.join("dist_a");
    let dist_b = base.join("dist_b");
    run_cmd(&[
        "build",
        split_a.join("app.noon").to_str().unwrap(),
        "-o",
        dist_a.to_str().unwrap(),
    ]);
    run_cmd(&[
        "build",
        split_b.join("app.noon").to_str().unwrap(),
        "-o",
        dist_b.to_str().unwrap(),
    ]);
    assert_eq!(
        std::fs::read_to_string(dist_a.join("server.mjs")).unwrap(),
        std::fs::read_to_string(dist_b.join("server.mjs")).unwrap(),
        "__NOON_REGEXES emission in server.mjs must be require-order invariant"
    );
    assert_eq!(
        std::fs::read_to_string(dist_a.join("client.mjs")).unwrap(),
        std::fs::read_to_string(dist_b.join("client.mjs")).unwrap(),
        "__NOON_REGEXES emission in client.mjs must be require-order invariant"
    );

    let _ = std::fs::remove_dir_all(&base);
}

/// Returns the text of top-level `function NAME(` in `src` up to its closing `}` line.
fn js_function_body<'a>(src: &'a str, name: &str) -> &'a str {
    let start = src
        .find(&format!("function {name}("))
        .unwrap_or_else(|| panic!("missing `function {name}(`"));
    let end = src[start..]
        .find("\n}\n")
        .map(|i| start + i + 3)
        .unwrap_or(src.len());
    &src[start..end]
}

#[test]
fn v07_slice1_derive_order_bundle() {
    let base = std::env::temp_dir().join(format!("noon_v07_order_{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&base);
    let out = Command::new(noon_bin())
        .args([
            "build",
            "examples/screenplay.noon",
            "-o",
            base.to_str().unwrap(),
        ])
        .output()
        .expect("run noon build");
    assert!(
        out.status.success(),
        "noon build failed: {}",
        String::from_utf8_lossy(&out.stderr)
    );
    let client = std::fs::read_to_string(base.join("client.mjs")).unwrap();
    let server = std::fs::read_to_string(base.join("server.mjs")).unwrap();
    for (file, src, name) in [
        ("client.mjs", &client, "derive_Scenes"),
        ("server.mjs", &server, "ssr_derive_Scenes"),
        ("server.mjs", &server, "srv_derive_Scenes"),
    ] {
        let body = js_function_body(src, name);
        assert!(
            !body.contains(".sort("),
            "`{name}` in `{file}` must keep the inherited `OrderedBlocks` order without sorting:\n{body}"
        );
        if name == "derive_Scenes" {
            assert!(
                body.contains("order_key"),
                "`{name}` in `{file}` must compare by the inherited `order_key`:\n{body}"
            );
        }
    }
    let _ = std::fs::remove_dir_all(&base);
}

/// Paths of a migration-guard project: `app_v1.noon` with only `0001` (in `mig_v1/`), and
/// `app.noon` with `0002_add_ratio` adding `Item.ratio` via `fill:` (in `migrations/`).
struct GuardProject {
    app_v1: PathBuf,
    app: PathBuf,
    mig_v1: PathBuf,
    mig: PathBuf,
    dir: PathBuf,
}

fn v07_guard_project(base: &Path, tag: &str, ratio_ty: &str, fill: &str) -> GuardProject {
    let dir = base.join(tag);
    let mig_v1 = dir.join("mig_v1");
    let mig = dir.join("migrations");
    std::fs::create_dir_all(&mig_v1).unwrap();
    std::fs::create_dir_all(&mig).unwrap();
    let app_src = |extra: &str| {
        format!(
            r#"synced entity Item {{
  a: Int
  b: Int
  x: Float
  y: Float
{extra}}}

policy Item {{
  allow [Action::Read] for Public
}}

route "/" to Home {{
  when Route::Loading {{
    P("loading")
  }}
  when Route::NotFound {{
    P("not found")
  }}
}}

view Home {{
  P("ok")
}}
"#
        )
    };
    let app_v1 = dir.join("app_v1.noon");
    let app = dir.join("app.noon");
    std::fs::write(&app_v1, app_src("")).unwrap();
    std::fs::write(&app, app_src(&format!("  ratio: {ratio_ty}\n"))).unwrap();
    let m1 = r#"migration 0001 "initial" {
  create synced entity Item {
    a: Int
    b: Int
    x: Float
    y: Float
  }
}
"#;
    std::fs::write(mig_v1.join("0001_initial.noon"), m1).unwrap();
    std::fs::write(mig.join("0001_initial.noon"), m1).unwrap();
    std::fs::write(
        mig.join("0002_add_ratio.noon"),
        format!(
            "migration 0002 \"add_ratio\" {{\n  add_column Item.ratio: {ratio_ty} fill {{ row => {fill} }}\n}}\n"
        ),
    )
    .unwrap();
    GuardProject {
        app_v1,
        app,
        mig_v1,
        mig,
        dir,
    }
}

fn v07_guard_drive(p: &GuardProject, script: &str) -> String {
    let script_path = p.dir.join("guard.drive");
    std::fs::write(&script_path, script).unwrap();
    let out = run_noon_bundle([
        "drive",
        p.app.to_str().unwrap(),
        script_path.to_str().unwrap(),
    ]);
    assert!(
        out.status.success(),
        "drive failed:\nstdout:\n{}\nstderr:\n{}",
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr)
    );
    String::from_utf8_lossy(&out.stdout).into_owned()
}

fn v07_guard_node(js: &str) -> String {
    let out = Command::new(node_bin())
        .args([
            "--disable-warning=ExperimentalWarning",
            "--input-type=module",
            "-e",
            js,
        ])
        .output()
        .unwrap();
    assert!(
        out.status.success(),
        "node failed: {}",
        String::from_utf8_lossy(&out.stderr)
    );
    String::from_utf8_lossy(&out.stdout).into_owned()
}

#[test]
fn v07_slice1_migration_guards() {
    let base = std::env::temp_dir().join(format!("noon_v07_guards_{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&base);
    std::fs::create_dir_all(&base).unwrap();
    let noon = |args: &[&str]| run_noon_bundle(args);

    // 1. `DivByZero` through `noon migrate up`: exit 1, exact error, version pending, table unchanged.
    let div = v07_guard_project(&base, "div", "Int", "row.a / row.b");
    let db = div.dir.join("app.db");
    let up_v1 = noon(&[
        "migrate",
        "up",
        div.app_v1.to_str().unwrap(),
        "--db",
        db.to_str().unwrap(),
        "--migrations",
        div.mig_v1.to_str().unwrap(),
    ]);
    assert!(
        up_v1.status.success(),
        "{}",
        String::from_utf8_lossy(&up_v1.stderr)
    );
    let dump_js = format!(
        r#"
import {{ DatabaseSync }} from "node:sqlite";
const db = new DatabaseSync({db:?});
if (process.argv.includes("--seed")) {{
  db.exec("INSERT INTO item(id, a, b, x, y) VALUES ('i1', 10, 2, 0.0, 1.0), ('i3', 5, 0, 0.0, 1.0), ('i2', 7, 0, 0.0, 1.0);");
}}
console.log(JSON.stringify(db.prepare("SELECT * FROM item ORDER BY id").all()));
db.close();
"#,
        db = db.to_str().unwrap()
    );
    let seed_out = Command::new(node_bin())
        .args([
            "--disable-warning=ExperimentalWarning",
            "--input-type=module",
            "-e",
            &dump_js,
            "--",
            "--seed",
        ])
        .output()
        .unwrap();
    assert!(
        seed_out.status.success(),
        "{}",
        String::from_utf8_lossy(&seed_out.stderr)
    );
    let before = String::from_utf8_lossy(&seed_out.stdout).into_owned();
    let up = noon(&[
        "migrate",
        "up",
        div.app.to_str().unwrap(),
        "--db",
        db.to_str().unwrap(),
        "--migrations",
        div.mig.to_str().unwrap(),
        "--no-backup",
    ]);
    assert_eq!(up.status.code(), Some(1));
    assert_eq!(
        String::from_utf8_lossy(&up.stderr),
        "error: migration `0002_add_ratio` aborted: `DivByZero` in `fill:` for `Item.ratio` (row `i2`)\n"
    );
    let status = noon(&[
        "migrate",
        "status",
        div.app.to_str().unwrap(),
        "--db",
        db.to_str().unwrap(),
        "--migrations",
        div.mig.to_str().unwrap(),
    ]);
    let status_out = String::from_utf8_lossy(&status.stdout);
    assert!(
        status_out.contains("applied (1): 0001_initial\npending (1): 0002_add_ratio\n"),
        "{status_out}"
    );
    assert_eq!(v07_guard_node(&dump_js), before, "table must be unchanged");

    // `noon migrate plan` prints the guard query before the statement it protects.
    let plan = noon(&[
        "migrate",
        "plan",
        div.app.to_str().unwrap(),
        "--migrations",
        div.mig.to_str().unwrap(),
    ]);
    let plan_out = String::from_utf8_lossy(&plan.stdout);
    assert!(
        plan_out.contains(
            "SELECT t.\"id\", CASE WHEN ((\"b\") = 0) THEN 'DivByZero' END AS trap FROM \"item\" AS t WHERE ((\"b\") = 0) ORDER BY t.\"id\" COLLATE BINARY ASC LIMIT 1;\nINSERT INTO \"__noon_new_item\" (\"id\", \"a\", \"b\", \"x\", \"y\", \"ratio\") SELECT \"id\", \"a\", \"b\", \"x\", \"y\", ((\"a\") / (\"b\")) FROM \"item\";\n"
        ),
        "{plan_out}"
    );

    // `noon drive`: `migrate_to 0002` aborts and the script continues.
    let drive = v07_guard_drive(
        &div,
        "migrate_to 0001\n\
         sql INSERT INTO item(id, a, b, x, y) VALUES ('i1', 10, 2, 0.0, 1.0), ('i2', 7, 0, 0.0, 1.0);\n\
         migrate_to 0002\n\
         sql UPDATE item SET b = 1 WHERE b = 0;\n\
         migrate_up\n",
    );
    assert_eq!(
        drive,
        "migrate_to 0001 -> ok (1 applied)\n\
         migrate_to 0002 -> aborted (DivByZero in fill: for Item.ratio)\n\
         migrate_up -> ok (1 applied: 0002)\n"
    );

    // 2. `IntOverflow`, `NonFiniteFloat`, and untaken branches.
    let cases = [
        (
            "mul_max",
            "Int",
            "row.a * row.a",
            "9007199254740991, 1, 0.0, 1.0",
            "migrate_up -> aborted (IntOverflow in fill: for Item.ratio)",
        ),
        (
            "mul_min64",
            "Int",
            "row.a * row.b",
            "4503599627370496, -2048, 0.0, 1.0",
            "migrate_up -> aborted (IntOverflow in fill: for Item.ratio)",
        ),
        (
            "float_mul",
            "Float",
            "row.x * row.y",
            "1, 1, 1e300, 1e10",
            "migrate_up -> aborted (NonFiniteFloat in fill: for Item.ratio)",
        ),
        (
            "float_div",
            "Float",
            "row.x / row.y",
            "1, 1, 1.0, 0.0",
            "migrate_up -> aborted (NonFiniteFloat in fill: for Item.ratio)",
        ),
        (
            "branch",
            "Int",
            "row.b == 0 ? 0 : row.a / row.b",
            "7, 0, 0.0, 1.0",
            "migrate_up -> ok (1 applied: 0002)",
        ),
    ];
    for (tag, ty, fill, values, expected) in cases {
        let p = v07_guard_project(&base, tag, ty, fill);
        let out = v07_guard_drive(
            &p,
            &format!(
                "migrate_to 0001\nsql INSERT INTO item(id, a, b, x, y) VALUES ('i1', {values});\nmigrate_up\n"
            ),
        );
        assert_eq!(
            out,
            format!("migrate_to 0001 -> ok (1 applied)\n{expected}\n"),
            "case `{tag}`"
        );
    }

    // 3. `Float` results store `0.0`, never `-0.0`.
    let negz = v07_guard_project(&base, "negz", "Float", "row.x * -1.0");
    let db = negz.dir.join("app.db");
    let up_v1 = noon(&[
        "migrate",
        "up",
        negz.app_v1.to_str().unwrap(),
        "--db",
        db.to_str().unwrap(),
        "--migrations",
        negz.mig_v1.to_str().unwrap(),
    ]);
    assert!(up_v1.status.success());
    v07_guard_node(&format!(
        r#"
import {{ DatabaseSync }} from "node:sqlite";
const db = new DatabaseSync({db:?});
db.exec("INSERT INTO item(id, a, b, x, y) VALUES ('i1', 1, 1, 0.0, 0.0);");
db.close();
"#,
        db = db.to_str().unwrap()
    ));
    let up = noon(&[
        "migrate",
        "up",
        negz.app.to_str().unwrap(),
        "--db",
        db.to_str().unwrap(),
        "--migrations",
        negz.mig.to_str().unwrap(),
        "--no-backup",
    ]);
    assert!(
        up.status.success(),
        "{}",
        String::from_utf8_lossy(&up.stderr)
    );
    let stored = v07_guard_node(&format!(
        r#"
import {{ DatabaseSync }} from "node:sqlite";
const db = new DatabaseSync({db:?}, {{ readOnly: true }});
const r = db.prepare("SELECT ratio FROM item WHERE id = 'i1'").get();
console.log(Object.is(r.ratio, -0) ? "negative zero" : String(r.ratio));
db.close();
"#,
        db = db.to_str().unwrap()
    ));
    assert_eq!(stored, "0\n");

    let _ = std::fs::remove_dir_all(&base);
}

/// Builds `examples/screenplay.noon` into a fresh temporary directory.
fn build_screenplay_bundle(tag: &str) -> PathBuf {
    let dir = std::env::temp_dir().join(format!("noon_{tag}_{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    let out = Command::new(noon_bin())
        .args([
            "build",
            "examples/screenplay.noon",
            "-o",
            dir.to_str().unwrap(),
        ])
        .output()
        .expect("run noon build");
    assert!(
        out.status.success(),
        "noon build failed: {}",
        String::from_utf8_lossy(&out.stderr)
    );
    dir
}

/// Runs an ESM script in Node; its last argument names a built bundle directory.
fn run_bundle_script(name: &str, bundle: &Path, script: &str) {
    let out = Command::new(node_bin())
        .args([
            "--input-type=module",
            "-e",
            script,
            bundle.to_str().unwrap(),
        ])
        .env_remove("LD_LIBRARY_PATH")
        .output()
        .unwrap_or_else(|_| panic!("run {name} in node"));
    assert!(
        out.status.success(),
        "{name} failed:\n{}\n{}",
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr)
    );
}

/// Shared setup for in-process screenplay requests: a deterministic in-memory host
/// whose clock advances 1 ms on every read (`clockReads` records each reading),
/// the `DemoScreenplay` seed as `demo`, a signed-in `aliceCookie`, and
/// `request(method, url, body, cookie)` through the server handler.
const SCREENPLAY_HOST_JS: &str = r#"
import path from "node:path";
import { pathToFileURL } from "node:url";
const bundle = process.argv.at(-1);
const load = (f) => import(pathToFileURL(path.join(bundle, f)).href);
const app = await load("server.mjs");
const { createSqliteHost, createServerHandler, startHttpServer, SESSION_IDLE_TTL_MS } = await load("server_host.mjs");
const { prepareRuntimeDb } = await load("migrator.mjs");

const host = createSqliteHost(":memory:", "", { stmts: app.__STMTS, initialTime: 1700000000000, seed: 12n, deterministicCrypto: true });
let clockNow = 1700000000000;
const clockReads = [];
host.clock = {
  now() { clockNow += 1; clockReads.push(clockNow); return clockNow; },
  set(ms) { clockNow = ms; },
  advance(ms) { clockNow += ms; },
};
await prepareRuntimeDb(host, app, { env: "dev" });
const demo = (await app.executeSeed(host, "DemoScreenplay", {})).result;

const aliceToken = "tok_alice";
host.sql.raw.run(
  "INSERT INTO noon_sessions(token_hash, user_id, created_at, expires_at) VALUES (?, ?, ?, ?)",
  [host.crypto.sha256Hex(aliceToken), demo.alice, clockNow, clockNow + SESSION_IDLE_TTL_MS]
);
const aliceCookie = `noon_session=${aliceToken}`;
const server = createServerHandler(app, host, { css: "", modules: {} });
async function request(method, url, body, cookie) {
  const headers = { "content-type": "application/json", "x-noon-request": "1" };
  if (cookie) headers.cookie = cookie;
  return server.handleRequest({ method, url, headers, body });
}
"#;

#[test]
fn v07_slice1_instants() {
    let bundle = build_screenplay_bundle("v07_instants");

    let script = format!(
        "{SCREENPLAY_HOST_JS}{}",
        r#"
import assert from "node:assert/strict";
import fs from "node:fs";

const uuidMs = (id) => parseInt(id.replaceAll("-", "").slice(0, 12), 16);
const blockRow = (id) => ({ ...host.sql.raw.get("SELECT text, updated_at FROM block WHERE id = ?", [id]) });
let mutationId = 0;
async function mutate(mutation, args) {
  mutationId += 1;
  clockReads.length = 0;
  const res = await request("POST", "/_noon/mutate", JSON.stringify({
    client_id: "c_instants", mutation_id: mutationId, schema_version: app.schemaVersion, path: null, mutation, args,
  }), aliceCookie);
  assert.equal(res.status, 200, res.body);
  assert.equal(JSON.parse(res.body).status, "ok", res.body);
  return [...clockReads];
}

// UpdateBlockText: one clock reading; the stored and policy-checked `updated_at` is it.
const updateReads = await mutate("UpdateBlockText", { block: demo.b2, text: "Thunder." });
assert.equal(updateReads.length, 1, `UpdateBlockText clock reads: ${updateReads}`);
assert.deepEqual(blockRow(demo.b2), { text: "Thunder.", updated_at: updateReads[0] });

// SplitBlock: one clock reading shared by the update and the insert.
const newId = "01890000-0000-7000-8000-000000000001";
const splitReads = await mutate("SplitBlock", { block: demo.b2, offset: 3, new_id: newId, new_order_key: "a0V" });
assert.equal(splitReads.length, 1, `SplitBlock clock reads: ${splitReads}`);
assert.deepEqual(blockRow(demo.b2), { text: "Thu", updated_at: splitReads[0] });
assert.deepEqual(blockRow(newId), { text: "nder.", updated_at: splitReads[0] });

// SignUp suspends for Password.hash: the second reading is the transaction instant.
clockReads.length = 0;
const signUp = await request("POST", "/_noon/action", JSON.stringify({
  schema_version: app.schemaVersion, path: null, action: "SignUp",
  args: { email: "carol@example.com", display_name: "Carol", password: "long-enough" },
}));
assert.equal(signUp.status, 200, signUp.body);
const signUpBody = JSON.parse(signUp.body);
assert.equal(signUpBody.value.__tag, "Ok", signUp.body);
assert.equal(clockReads.length, 2, `SignUp clock reads: ${clockReads}`);
const txInstant = clockReads[1];
const userId = signUpBody.value.value.id;
assert.equal(uuidMs(userId), txInstant);
const session = host.sql.raw.get("SELECT created_at FROM noon_sessions WHERE user_id = ?", [userId]);
assert.equal(session.created_at, txInstant);
const audit = host.sql.raw.get("SELECT id, created_at FROM audit_log WHERE actor = ? AND event = 'signup'", [userId]);
assert.equal(audit.created_at, txInstant);
assert.equal(uuidMs(audit.id), txInstant);

// `clock.now(` occurs only inside the request, transaction, handler, seed, and migration entry points.
const allowed = {
  "server_host.mjs": ["handleRequest"],
  "server.mjs": ["executeServerAction", "executeSeed"],
  "client.mjs": ["__runHandler"],
  "migrator.mjs": ["migrateUp", "migrateBaseline"],
};
function functionSpans(src, name) {
  const lines = src.split("\n");
  const spans = [];
  const declRe = new RegExp(`^(\\s*)(export )?(async )?function ${name}\\(`);
  for (let i = 0; i < lines.length; i++) {
    const m = declRe.exec(lines[i]);
    if (!m) continue;
    let j = i + 1;
    while (j < lines.length && lines[j] !== `${m[1]}}`) j++;
    spans.push([i, j]);
  }
  return spans;
}
let reads = 0;
for (const file of fs.readdirSync(bundle).filter((f) => f.endsWith(".mjs"))) {
  const src = fs.readFileSync(path.join(bundle, file), "utf8");
  const spans = (allowed[file] || []).flatMap((n) => functionSpans(src, n));
  src.split("\n").forEach((line, i) => {
    if (!line.includes("clock.now(")) return;
    reads += 1;
    assert.ok(
      spans.some(([a, b]) => i > a && i < b),
      `${file}:${i + 1} reads the clock outside an entry point: ${line.trim()}`
    );
  });
}
assert.ok(reads >= 5, `expected clock reads in the entry points, found ${reads}`);
"#
    );
    run_bundle_script("v07_slice1_instants", &bundle, &script);
    let _ = std::fs::remove_dir_all(&bundle);
}

#[test]
fn v07_slice1_boundary() {
    let bundle = build_screenplay_bundle("v07_boundary");

    let script = format!(
        "{SCREENPLAY_HOST_JS}{}",
        r#"
import assert from "node:assert/strict";

const httpServer = startHttpServer(app, host, { css: "", modules: {} }, 0);
await new Promise((resolve) => (httpServer.listening ? resolve() : httpServer.once("listening", resolve)));
const base = `http://127.0.0.1:${httpServer.address().port}`;

const lastMutationId = () => {
  const row = host.sql.raw.get("SELECT last_mutation_id FROM noon_clients WHERE client_id = 'c_boundary'");
  return row ? row.last_mutation_id : 0;
};
const b2Text = () => host.sql.raw.get("SELECT text FROM block WHERE id = ?", [demo.b2]).text;
const envelope = (mutationId, mutation, args, extra = {}) => JSON.stringify({
  client_id: "c_boundary", mutation_id: mutationId, schema_version: app.schemaVersion, path: null, mutation, args, ...extra,
});
async function post(url, body) {
  const res = await fetch(base + url, {
    method: "POST",
    headers: { "content-type": "application/json", "x-noon-request": "1", cookie: aliceCookie },
    body,
  });
  return { status: res.status, type: res.headers.get("content-type"), body: await res.text() };
}
async function expectBadRequest(label, url, body) {
  const res = await post(url, body);
  assert.equal(res.status, 400, `${label}: ${res.status} ${res.body}`);
  assert.equal(res.body, '{"status":"bad_request"}', label);
  assert.ok(res.type.startsWith("application/json"), `${label}: ${res.type}`);
}

// Raw bytes ED A0 80 (an encoded lone surrogate) inside a JSON string: rejected, nothing changes.
const textBefore = b2Text();
const [rawHead, rawTail] = envelope(1, "UpdateBlockText", { block: demo.b2, text: "@@" }).split("@@");
const rawBody = Buffer.concat([Buffer.from(rawHead), Buffer.from([0xed, 0xa0, 0x80]), Buffer.from(rawTail)]);
await expectBadRequest("raw ED A0 80", "/_noon/mutate", rawBody);
assert.equal(lastMutationId(), 0);
assert.equal(b2Text(), textBefore);

// Ill-typed, extra, and missing argument keys: rejected without running the body,
// and the mutation id still advances like a denied mutation.
await expectBadRequest("string offset", "/_noon/mutate", envelope(1, "SplitBlock",
  { block: demo.b2, offset: "3", new_id: "01890000-0000-7000-8000-000000000002", new_order_key: "a0V" }));
assert.equal(lastMutationId(), 1);
await expectBadRequest("extra key", "/_noon/mutate", envelope(2, "UpdateBlockText", { block: demo.b2, text: "x", extra: 1 }));
assert.equal(lastMutationId(), 2);
await expectBadRequest("missing key", "/_noon/mutate", envelope(3, "UpdateBlockText", { block: demo.b2 }));
assert.equal(lastMutationId(), 3);
assert.equal(b2Text(), textBefore);
assert.equal(host.sql.raw.get("SELECT COUNT(*) AS n FROM block").n, 2);

// A malformed `path` envelope field: rejected and nothing changes.
await expectBadRequest("path", "/_noon/mutate", envelope(4, "UpdateBlockText", { block: demo.b2, text: "x" }, { path: "scripts" }));
assert.equal(lastMutationId(), 3);
await expectBadRequest("action path", "/_noon/action", JSON.stringify({
  schema_version: app.schemaVersion, action: "Logout", args: {}, path: "scripts",
}));

// Invalid JSON gets the same body.
await expectBadRequest("invalid json", "/_noon/mutate", '{"client_id":');
await expectBadRequest("invalid json action", "/_noon/action", "not json");

// The next mutation id is accepted.
const ok = await post("/_noon/mutate", envelope(4, "UpdateBlockText", { block: demo.b2, text: "ok" }));
assert.equal(ok.status, 200, ok.body);
assert.equal(b2Text(), "ok");

// Snapshot and HTML route requests with undecodable parameters are 400 for signed-in viewers too.
for (const p of ["/scripts/%ED%A0%80", "/scripts/%zz"]) {
  const snap = await fetch(base + p, { headers: { accept: "application/vnd.noon+json", cookie: aliceCookie } });
  assert.equal(snap.status, 400, p);
  assert.equal(await snap.text(), '{"status":"bad_request"}');
  const html = await fetch(base + p, { headers: { cookie: aliceCookie }, redirect: "manual" });
  assert.equal(html.status, 400, p);
  assert.ok(html.headers.get("content-type").startsWith("text/plain"));
  assert.equal(await html.text(), "Bad Request");
}

httpServer.close();
"#
    );
    run_bundle_script("v07_slice1_boundary", &bundle, &script);
    let _ = std::fs::remove_dir_all(&bundle);
}

fn run_node_script(name: &str, script: &str) {
    let out = Command::new(node_bin())
        .args(["--input-type=module", "-e", script])
        .env_remove("LD_LIBRARY_PATH")
        .output()
        .unwrap_or_else(|e| panic!("run {name} in node: {e}"));
    assert!(
        out.status.success(),
        "{name} failed:\n{}{}",
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr)
    );
}

#[test]
fn v07_order_key() {
    let script = r#"
import assert from "node:assert/strict";
import { OrderKey, NoonTrap } from "./runtime/core.mjs";

const B62 = "0123456789ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz";
const isRange = (e) => e instanceof NoonTrap && e.code === "InvalidOrderKeyRange";
const isInvalid = (e) => e instanceof NoonTrap && e.code === "InvalidOrderKey";
const zeros = (n) => "0".repeat(n);
const zs = (n) => "z".repeat(n);

let k = OrderKey.first();
assert.equal(k, "a0");
for (let i = 1; i <= 61; i++) {
  k = OrderKey.after(k);
  assert.equal(k, "a" + B62[i]);
}
assert.equal(OrderKey.after(k), "b00");
k = OrderKey.first();
for (let i = 0; i < 2400; i++) {
  const next = OrderKey.after(k);
  assert.ok(k < next, `${k} < ${next}`);
  k = next;
}
assert.equal(k.length, 3);

assert.equal(OrderKey.after("Zz"), "a0");
assert.equal(OrderKey.after("Yzz"), "Z0");
assert.equal(OrderKey.after("9"), "A" + zeros(26));
assert.equal(OrderKey.after("az"), "b00");
assert.equal(OrderKey.before("a0"), "Zz");
assert.equal(OrderKey.before("Z0"), "Yzz");
assert.equal(OrderKey.before("A" + zeros(26)), "9");
assert.equal(OrderKey.before("b00"), "az");
assert.equal(OrderKey.before("a0V"), "a0");
assert.throws(() => OrderKey.before("0"), isRange);
assert.equal(OrderKey.after("z" + zs(26)), "z" + zs(26) + "V");
assert.equal(OrderKey.between("a0", "a1"), "a0V");
assert.equal(OrderKey.between("a0", "a2"), "a1");
assert.equal(OrderKey.between("a0V", "a1"), "a0k");
assert.throws(() => OrderKey.between("a1", "a0"), isRange);
assert.throws(() => OrderKey.between("a0", "a0"), isRange);
assert.throws(() => OrderKey.between("a0", "a000"), isRange);
assert.throws(() => OrderKey.after(""), isInvalid);
assert.throws(() => OrderKey.after("a-"), isInvalid);

// Seeded property test over existing-format and new-format keys.
let state = 0x9e3779b9;
function rnd(n) {
  state ^= state << 13;
  state >>>= 0;
  state ^= state >>> 17;
  state ^= state << 5;
  state >>>= 0;
  return state % n;
}
function digits(n) {
  let out = "";
  for (let i = 0; i < n; i++) out += B62[rnd(62)];
  return out;
}
function intLen(key) {
  const h = B62.indexOf(key[0]);
  return 1 + (h <= 9 ? 0 : h <= 35 ? 36 - h : h - 35);
}
// Any non-empty base-62 string, as earlier key formats produced and stored.
function existingKey() {
  return digits(1 + rnd(6));
}
function newKey() {
  let key = B62[rnd(62)];
  key += digits(intLen(key) - 1);
  if (rnd(3) === 0) {
    let f = digits(1 + rnd(4));
    while (f.endsWith("0")) f = f.slice(0, -1);
    key += f;
  }
  return key;
}
function near(a) {
  switch (rnd(6)) {
    case 0: return a + zeros(1 + rnd(3));
    case 1: return a + B62[rnd(62)];
    case 2: return OrderKey.after(a);
    case 3: return a === "0" ? "1" : OrderKey.before(a);
    case 4: return a.slice(0, -1) + B62[Math.min(61, B62.indexOf(a[a.length - 1]) + 1)];
    default: return a;
  }
}
let inside = 0;
for (let i = 0; i < 100000; i++) {
  const a = rnd(2) === 0 ? existingKey() : newKey();
  const b = rnd(2) === 0 ? (rnd(2) === 0 ? existingKey() : newKey()) : near(a);
  for (const key of [a, b]) {
    assert.ok(OrderKey.after(key) > key, `after(${key})`);
    if (key === "0") assert.throws(() => OrderKey.before(key), isRange);
    else assert.ok(OrderKey.before(key) < key, `before(${key})`);
  }
  for (const [x, y] of [[a, b], [b, a]]) {
    const noRoom = !(x < y) || (y.startsWith(x) && /^0+$/.test(y.slice(x.length)));
    if (noRoom) {
      assert.throws(() => OrderKey.between(x, y), isRange, `between(${x}, ${y}) must trap`);
      continue;
    }
    const m = OrderKey.between(x, y);
    assert.ok(/^[0-9A-Za-z]+$/.test(m), `between(${x}, ${y}) = ${m}`);
    assert.ok(x < m && m < y, `between(${x}, ${y}) = ${m}`);
    assert.ok(m.length <= intLen(m) || !m.endsWith("0"), `between(${x}, ${y}) = ${m} ends in 0`);
    inside++;
  }
}
assert.ok(inside > 50000, `only ${inside} pairs had room`);

// `n` appends from `first` stay within length 2 + ceil(log62(n / 62 + 1)).
k = OrderKey.first();
let pow = 62;
let m = 0;
for (let n = 1; n <= 250000; n++) {
  k = OrderKey.after(k);
  while (pow < n + 62) {
    pow *= 62;
    m++;
  }
  assert.ok(k.length <= 2 + m, `after #${n} = ${k}`);
}
"#;
    run_node_script("v07_order_key", script);
}

#[test]
fn v07_case_table_matches_node_on_every_scalar() {
    let script = r#"
import assert from "node:assert/strict";
import fs from "node:fs";
import { NoonCaseTable, strTrim } from "./runtime/core.mjs";

assert.equal(process.versions.unicode, "17.0", "the pinned Node must implement Unicode 17.0");
const source = fs.readFileSync("src/emit/case_table.js", "utf8");
const table = new Function("NoonCaseTable", `${source}\nreturn __NOON_CASE;`)(NoonCaseTable);

for (let cp = 0; cp <= 0x10ffff; cp++) {
  if (cp >= 0xd800 && cp <= 0xdfff) continue;
  const x = String.fromCodePoint(cp);
  assert.equal(table.lower(x), x.toLowerCase(), `lower U+${cp.toString(16)}`);
  assert.equal(table.upper(x), x.toUpperCase(), `upper U+${cp.toString(16)}`);
  for (const s of [x + "Σ", "AΣ" + x, "A" + x + "Σ", "AΣ" + x + "A", "Σ" + x]) {
    assert.equal(table.lower(s), s.toLowerCase(), `Final_Sigma context ${JSON.stringify(s)}`);
  }
}

assert.equal(table.lower("ǅ"), "ǆ");
assert.equal(table.upper("ß"), "SS");
assert.equal(table.lower("ΑΣ"), "ας");
assert.equal(table.lower("Σ"), "σ");
assert.equal(table.lower("ΑΣ."), "ας.");
assert.equal(table.lower("ΑΣΑ"), "ασα");
assert.equal(table.lower("\u{16EA0}"), "\u{16EBB}");

const ws = "\t\n\v\f\r                  　﻿";
assert.equal(strTrim(ws + "a b" + ws), "a b");
assert.equal(strTrim("\u0085a᠎"), "\u0085a᠎");
for (let cp = 0; cp <= 0xffff; cp++) {
  const c = String.fromCharCode(cp);
  assert.equal(strTrim(c + "x" + c) === "x", ws.includes(c), `trim U+${cp.toString(16)}`);
}
"#;
    run_node_script("v07_case_table_matches_node_on_every_scalar", script);
}

#[test]
fn v07_case_table_emission() {
    let base = std::env::temp_dir().join(format!("noon_case_{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&base);
    let build = |prog: &str, dir: &Path| {
        let out = Command::new(noon_bin())
            .args(["build", prog, "-o", dir.to_str().unwrap()])
            .output()
            .expect("run noon build");
        assert!(
            out.status.success(),
            "noon build `{prog}` failed: {}",
            String::from_utf8_lossy(&out.stderr)
        );
    };
    let read = |dir: &Path, file: &str| std::fs::read_to_string(dir.join(file)).unwrap();

    let screenplay = base.join("screenplay");
    build("examples/screenplay.noon", &screenplay);
    assert!(read(&screenplay, "server.mjs").contains("const __NOON_CASE = new NoonCaseTable("));
    assert!(!read(&screenplay, "client.mjs").contains("__NOON_CASE"));

    let plain = base.join("plain");
    build("tests/drive/v06_def_component_reads.noon", &plain);
    for file in ["server.mjs", "client.mjs"] {
        assert!(!read(&plain, file).contains("__NOON_CASE"), "{file}");
    }

    // `lowered` and `uppered` fold to string literals, so only the server's
    // `Relabel` mutation calls `.to_upper` at run time.
    let both = base.join("both");
    build("tests/drive/v07_case_and_trim.noon", &both);
    for (file, tables) in [("server.mjs", 1), ("client.mjs", 0)] {
        let text = read(&both, file);
        assert_eq!(
            text.matches("const __NOON_CASE = ").count(),
            tables,
            "{file}"
        );
        assert!(text.contains("return \"ǆ ας σ ας. ασα 𖺻\";"), "{file}");
        assert!(text.contains("return \"SS Ǆ\";"), "{file}");
    }

    for dir in [&screenplay, &plain, &both] {
        for entry in std::fs::read_dir(dir).unwrap() {
            let path = entry.unwrap().path();
            let text = std::fs::read_to_string(&path).unwrap();
            for needle in ["toLowerCase", "toUpperCase", ".trim()"] {
                assert!(
                    !text.contains(needle),
                    "`{}` contains `{needle}`",
                    path.display()
                );
            }
        }
    }
    let _ = std::fs::remove_dir_all(&base);
}

/// Compares each primitive fast path in `runtime/core.mjs` with its general
/// definition on 200,000 seeded random inputs, including trap names.
const PRIMITIVE_FAST_PATHS_JS: &str = r##"
import assert from "node:assert/strict";
import {
  MAX_SAFE_INT, MIN_SAFE_INT, NoonTrap,
  intAdd, intSub, intMul, intDiv, intRem,
  floatAdd, floatSub, floatMul, floatDiv, floatRem,
  floatAddNoNegZero, floatSubNoNegZero, floatMulNoNegZero, floatDivNoNegZero,
  strCmp, strLen, strSlice, strIndexOf, escapeHtml,
} from "./runtime/core.mjs";

const N = 200000;

// mulberry32 with a fixed seed.
let rngState = 0x0007c0de;
function rand32() {
  rngState = (rngState + 0x6d2b79f5) | 0;
  let t = rngState;
  t = Math.imul(t ^ (t >>> 15), t | 1);
  t ^= t + Math.imul(t ^ (t >>> 7), t | 61);
  return (t ^ (t >>> 14)) >>> 0;
}
const randInt = (lo, hi) => lo + Math.floor((rand32() / 4294967296) * (hi - lo + 1));
const pick = (xs) => xs[randInt(0, xs.length - 1)];

// Outcome of a call: a value or a trap name.
function run(f) {
  try {
    return { value: f() };
  } catch (e) {
    if (e instanceof NoonTrap) return { trap: e.code };
    throw e;
  }
}
function same(x, y) {
  if ("trap" in x || "trap" in y) return x.trap === y.trap;
  return Object.is(x.value, y.value);
}
function check(name, fast, general, args) {
  const a = run(() => fast(...args));
  const b = run(() => general(...args));
  if (!same(a, b)) {
    assert.fail(`${name}(${args.map((v) => JSON.stringify(typeof v === "number" && Object.is(v, -0) ? "-0" : v)).join(", ")}): fast ${JSON.stringify(a)} general ${JSON.stringify(b)}`);
  }
  return a;
}
const trapName = (f) => run(f).trap;

// General definitions.
const BIG_MIN = BigInt(MIN_SAFE_INT);
const BIG_MAX = BigInt(MAX_SAFE_INT);
function intExact(r) {
  if (r < BIG_MIN || r > BIG_MAX) throw new NoonTrap("IntOverflow");
  return Number(r);
}
const generalIntAdd = (a, b) => intExact(BigInt(a) + BigInt(b));
const generalIntSub = (a, b) => intExact(BigInt(a) - BigInt(b));
const generalIntMul = (a, b) => intExact(BigInt(a) * BigInt(b));
function generalIntDiv(a, b) {
  if (b === 0) throw new NoonTrap("DivByZero");
  return intExact(BigInt(a) / BigInt(b));
}
function generalIntRem(a, b) {
  if (b === 0) throw new NoonTrap("DivByZero");
  return intExact(BigInt(a) % BigInt(b));
}
function floatGeneral(x) {
  if (!Number.isFinite(x)) throw new NoonTrap("NonFiniteFloat");
  return Object.is(x, -0) ? 0 : x;
}
function floatRaw(x) {
  if (!Number.isFinite(x)) throw new NoonTrap("NonFiniteFloat");
  return x;
}
function generalStrCmp(a, b) {
  const ca = Array.from(a, (c) => c.codePointAt(0));
  const cb = Array.from(b, (c) => c.codePointAt(0));
  const n = Math.min(ca.length, cb.length);
  for (let i = 0; i < n; i++) {
    if (ca[i] !== cb[i]) return ca[i] < cb[i] ? -1 : 1;
  }
  return ca.length < cb.length ? -1 : ca.length > cb.length ? 1 : 0;
}
const generalStrLen = (s) => Array.from(s).length;
function generalStrSlice(s, start, end) {
  const chars = Array.from(s);
  if (!Number.isInteger(start) || !Number.isInteger(end) || start < 0 || start > end || end > chars.length) {
    throw new NoonTrap("OutOfBounds");
  }
  return chars.slice(start, end).join("");
}
function generalStrIndexOf(s, sub) {
  const cs = Array.from(s);
  const cu = Array.from(sub);
  for (let i = 0; i + cu.length <= cs.length; i++) {
    let j = 0;
    while (j < cu.length && cs[i + j] === cu[j]) j++;
    if (j === cu.length) return i;
  }
  return null;
}
function generalEscapeHtml(v) {
  let out = "";
  for (const c of String(v)) {
    out += c === "&" ? "&amp;" : c === "<" ? "&lt;" : c === ">" ? "&gt;" : c === '"' ? "&quot;" : c === "'" ? "&#39;" : c;
  }
  return out;
}

// Inputs.
const INT_EDGES = [
  0, 1, -1, 2, -2, 5, -5, MAX_SAFE_INT, MIN_SAFE_INT, MAX_SAFE_INT - 1, MIN_SAFE_INT + 1,
  2 ** 52, -(2 ** 52), 2 ** 26, -(2 ** 26), 2 ** 27, 94906265, 94906266, -94906266, 3, 7,
];
function randSafeInt() {
  switch (randInt(0, 4)) {
    case 0:
      return randInt(-1000, 1000);
    case 1: {
      const m = (rand32() % 2097152) * 4294967296 + rand32();
      return rand32() & 1 ? -m : m;
    }
    case 2:
      return randInt(-(2 ** 27), 2 ** 27);
    case 3:
      return pick(INT_EDGES);
    default: {
      // Uniform bit length, so products and sums straddle the range edge.
      const bits = randInt(0, 53);
      const m = Math.min(Math.floor((rand32() / 4294967296 + (rand32() / 4294967296) / 4294967296) * 2 ** bits), MAX_SAFE_INT);
      return rand32() & 1 ? -m : m;
    }
  }
}
const canonInt = (n) => (n === 0 ? 0 : n);

const F64 = new DataView(new ArrayBuffer(8));
const FLOAT_EDGES = [0, 1, -1, 0.5, -0.5, 0.1, 3, -3, Number.MAX_VALUE, -Number.MAX_VALUE, Number.MIN_VALUE, -Number.MIN_VALUE, 2 ** 53, 1e308, -1e308, 1e-308];
function randFloat() {
  switch (randInt(0, 3)) {
    case 0: {
      for (;;) {
        F64.setUint32(0, rand32());
        F64.setUint32(4, rand32());
        const x = F64.getFloat64(0);
        if (Number.isFinite(x)) return x;
      }
    }
    case 1:
      return (rand32() / 4294967296 - 0.5) * 2000;
    case 2:
      return randInt(-50, 50);
    default:
      return pick(FLOAT_EDGES);
  }
}

const CATEGORIES = [
  () => (randInt(0, 3) === 0 ? pick([0x26, 0x3c, 0x3e, 0x22, 0x27]) : randInt(0, 0x7f)), // ASCII
  () => { for (;;) { const c = randInt(0x80, 0xffff); if (c < 0xd800 || c > 0xdfff) return c; } }, // BMP
  () => randInt(0x10000, 0x10ffff), // astral
  () => pick([() => randInt(0xe000, 0xf8ff), () => randInt(0xf0000, 0xffffd), () => randInt(0x100000, 0x10fffd)])(), // private use
  () => randInt(0xd800, 0xdfff), // lone surrogate
];
function randString(allowLone, maxLen = 12) {
  const cats = CATEGORIES.slice(0, allowLone ? 5 : 4);
  const mix = cats.filter(() => rand32() & 1);
  const use = mix.length === 0 || randInt(0, 2) === 0 ? [cats[0]] : mix;
  const len = randInt(0, maxLen);
  let s = "";
  for (let i = 0; i < len; i++) s += String.fromCodePoint(pick(use)());
  return s;
}
function relatedString(a, allowLone) {
  const chars = Array.from(a);
  switch (randInt(0, 3)) {
    case 0:
      return a;
    case 1:
      return chars.slice(0, randInt(0, chars.length)).join("") + randString(allowLone, 3);
    case 2:
      return randString(allowLone);
    default:
      return chars.slice(0, randInt(0, chars.length)).join("");
  }
}

// Int.
assert.ok(Object.is(intMul(0, -5), 0), "0 * -5 is 0 under Object.is");
assert.ok(Object.is(intMul(-5, 0), 0), "-5 * 0 is 0 under Object.is");
assert.equal(trapName(() => intMul(94906266, 94906266)), "IntOverflow");
assert.equal(trapName(() => intAdd(MAX_SAFE_INT, 1)), "IntOverflow");
assert.equal(trapName(() => intSub(MIN_SAFE_INT, 1)), "IntOverflow");
assert.equal(trapName(() => intDiv(1, 0)), "DivByZero");
assert.equal(trapName(() => intRem(1, 0)), "DivByZero");
assert.ok(Object.is(intDiv(-1, 2), 0));
assert.ok(Object.is(intRem(-4, 2), 0));
for (const [name, fast, general] of [
  ["intAdd", intAdd, generalIntAdd],
  ["intSub", intSub, generalIntSub],
  ["intMul", intMul, generalIntMul],
  ["intDiv", intDiv, generalIntDiv],
  ["intRem", intRem, generalIntRem],
]) {
  check(name, fast, general, [0, -5]);
  check(name, fast, general, [-5, 0]);
  const traps = new Set();
  for (let i = 0; i < N; i++) {
    const r = check(name, fast, general, [canonInt(randSafeInt()), canonInt(randSafeInt())]);
    if (r.trap) traps.add(r.trap);
  }
  if (name === "intDiv" || name === "intRem") assert.ok(traps.has("DivByZero"), `${name} exercised DivByZero`);
  else assert.ok(traps.has("IntOverflow"), `${name} exercised IntOverflow`);
}

// Float.
assert.equal(trapName(() => floatAdd(Number.MAX_VALUE, Number.MAX_VALUE)), "NonFiniteFloat");
assert.equal(trapName(() => floatDiv(1, 0)), "NonFiniteFloat");
assert.equal(trapName(() => floatDiv(0, 0)), "NonFiniteFloat");
assert.equal(trapName(() => floatRem(1, 0)), "NonFiniteFloat");
assert.ok(Object.is(floatMul(-3, 0), 0));
assert.ok(Object.is(floatMulNoNegZero(-3, 0), -0));
const FLOAT_OPS = [
  ["floatAdd", floatAdd, floatAddNoNegZero, (a, b) => a + b],
  ["floatSub", floatSub, floatSubNoNegZero, (a, b) => a - b],
  ["floatMul", floatMul, floatMulNoNegZero, (a, b) => a * b],
  ["floatDiv", floatDiv, floatDivNoNegZero, (a, b) => a / b],
  ["floatRem", floatRem, null, (a, b) => a % b],
];
for (const [name, fast, noNegZero, op] of FLOAT_OPS) {
  const traps = new Set();
  for (let i = 0; i < N; i++) {
    const args = [randFloat(), randFloat()];
    const r = check(name, fast, (a, b) => floatGeneral(op(a, b)), args);
    if (r.trap) traps.add(r.trap);
    if (noNegZero) {
      const raw = check(`${name}NoNegZero`, noNegZero, (a, b) => floatRaw(op(a, b)), args);
      if (!("value" in raw) || !Object.is(raw.value, -0)) assert.ok(same(raw, r), `${name}NoNegZero agrees off -0.0`);
    }
  }
  if (name !== "floatSub") assert.ok(traps.has("NonFiniteFloat"), `${name} exercised NonFiniteFloat`);
}

// Strings.
assert.ok(strCmp("￿", "\u{1f600}") < 0 && "￿" > "\u{1f600}");
assert.ok(strCmp("\u{10000}", "") > 0);
assert.equal(strCmp("", ""), 0);
for (let i = 0; i < N; i++) {
  const a = randString(false);
  const b = relatedString(a, false);
  check("strCmp", strCmp, generalStrCmp, [a, b]);
  check("strCmp", strCmp, generalStrCmp, [b, a]);
}
let surrogatePaths = 0;
for (let i = 0; i < N; i++) {
  const s = randString(true);
  if (/[\ud800-\udfff]/.test(s)) surrogatePaths++;
  check("strLen", strLen, generalStrLen, [s]);
  const n = Array.from(s).length;
  const start = randInt(-1, n + 1);
  const end = randInt(0, 3) === 0 ? randInt(-1, n + 1) : randInt(Math.max(start, 0), n);
  check("strSlice", strSlice, generalStrSlice, [s, start, end]);
  let sub;
  switch (randInt(0, 4)) {
    case 0: {
      const chars = Array.from(s);
      const from = randInt(0, chars.length);
      sub = chars.slice(from, randInt(from, chars.length)).join("");
      break;
    }
    case 1: {
      const from = randInt(0, s.length);
      sub = s.slice(from, randInt(from, Math.min(s.length, from + 3)));
      break;
    }
    case 2:
      sub = "";
      break;
    default:
      sub = randString(true, 3);
  }
  check("strIndexOf", strIndexOf, generalStrIndexOf, [s, sub]);
  check("escapeHtml", escapeHtml, generalEscapeHtml, [randInt(0, 9) === 0 ? pick([randSafeInt(), randFloat(), true, false]) : s]);
}
assert.ok(surrogatePaths > N / 4 && surrogatePaths < N - N / 4, `both string paths exercised (${surrogatePaths})`);
assert.equal(strIndexOf("\u{1f600}", "\ude00"), null);
assert.equal(strIndexOf("\u{1f600}\ude00", "\ude00"), 1);
assert.equal(strIndexOf("a\ud83d", "\ud83d"), 1);
assert.equal(strIndexOf("\ud83d\u{1f600}", "\ud83d"), 0);
assert.equal(escapeHtml(`<a href="x">&'</a>`), "&lt;a href=&quot;x&quot;&gt;&amp;&#39;&lt;/a&gt;");
assert.equal(escapeHtml(42), "42");
"##;

#[test]
fn v07_primitive_fast_paths() {
    run_node_script("v07_primitive_fast_paths", PRIMITIVE_FAST_PATHS_JS);

    let bundle = build_screenplay_bundle("v07_primitive_fast_paths");
    let core = std::fs::read_to_string(bundle.join("core.mjs")).expect("read built core.mjs");
    let _ = std::fs::remove_dir_all(&bundle);
    for name in ["intAdd", "intSub", "intMul", "intDiv", "intRem"] {
        let body = js_function_body(&core, name);
        assert!(!body.contains("BigInt"), "`{name}` uses BigInt:\n{body}");
    }
    let str_cmp = js_function_body(&core, "strCmp");
    assert!(
        !str_cmp.contains("Array.from"),
        "`strCmp` allocates:\n{str_cmp}"
    );
    let escape = js_function_body(&core, "escapeHtml");
    assert_eq!(
        escape.matches("replace").count(),
        1,
        "`escapeHtml` must make exactly one `replace` call:\n{escape}"
    );
    for name in ["strLen", "strSlice", "strIndexOf"] {
        let body = js_function_body(&core, name);
        assert_eq!(
            body.matches("SURROGATE_RE.test(").count(),
            1,
            "`{name}` must test for surrogates once:\n{body}"
        );
    }
}

#[test]
fn v07_noonmap_btree() {
    let script = r#"
import assert from "node:assert/strict";
import { NoonMap, groupBy, deepEq, strCmp } from "./runtime/core.mjs";

let state = 0x2545f491;
function rnd(n) {
  state ^= state << 13;
  state >>>= 0;
  state ^= state >>> 17;
  state ^= state << 5;
  state >>>= 0;
  return state % n;
}
function shuffle(xs) {
  for (let i = xs.length - 1; i > 0; i--) {
    const j = rnd(i + 1);
    [xs[i], xs[j]] = [xs[j], xs[i]];
  }
  return xs;
}

const CMP = {
  num: (a, b) => (a < b ? -1 : a > b ? 1 : 0),
  bool: (a, b) => (a === b ? 0 : a ? 1 : -1),
  str: strCmp,
};

// Checks the B+ tree shape of `m` and returns its height.
function checkTree(m) {
  const cmp = CMP[m._keyKind];
  let leafDepth = -1;
  let count = 0;
  let prev;
  let hasPrev = false;
  function walk(node, depth, lo, hasLo, hi, hasHi) {
    if (node !== m._root) {
      assert.ok(node.keys.length >= 15, `underfull node: ${node.keys.length}`);
    }
    assert.ok(node.keys.length <= 31, `overfull node: ${node.keys.length}`);
    for (const k of node.keys) {
      if (hasLo) assert.ok(cmp(lo, k) <= 0, "key below its separator");
      if (hasHi) assert.ok(cmp(k, hi) < 0, "key at or above its separator");
    }
    for (let i = 1; i < node.keys.length; i++) {
      assert.ok(cmp(node.keys[i - 1], node.keys[i]) < 0, "keys not strictly increasing");
    }
    if (node.leaf) {
      assert.equal(node.vals.length, node.keys.length);
      if (leafDepth < 0) leafDepth = depth;
      assert.equal(depth, leafDepth, "leaves at different depths");
      for (const k of node.keys) {
        if (hasPrev) assert.ok(cmp(prev, k) < 0, "leaf walk out of order");
        prev = k;
        hasPrev = true;
        count++;
      }
      return;
    }
    assert.equal(node.kids.length, node.keys.length + 1);
    for (let i = 0; i < node.kids.length; i++) {
      walk(
        node.kids[i],
        depth + 1,
        i > 0 ? node.keys[i - 1] : lo,
        i > 0 || hasLo,
        i < node.keys.length ? node.keys[i] : hi,
        i < node.keys.length || hasHi,
      );
    }
  }
  walk(m._root, 0, undefined, false, undefined, false);
  assert.equal(count, m.length, "size does not match the leaves");
  return leafDepth + 1;
}

// Sorted-array reference model.
class Model {
  constructor(kind, keys = [], vals = []) {
    this.kind = kind;
    this.cmp = CMP[kind];
    this.keys = keys;
    this.vals = vals;
  }
  find(k) {
    let lo = 0;
    let hi = this.keys.length;
    while (lo < hi) {
      const mid = (lo + hi) >>> 1;
      const c = this.cmp(k, this.keys[mid]);
      if (c === 0) return mid;
      if (c < 0) hi = mid;
      else lo = mid + 1;
    }
    return -lo - 1;
  }
  set(k, v) {
    const i = this.find(k);
    if (i >= 0) this.vals[i] = v;
    else {
      this.keys.splice(-i - 1, 0, k);
      this.vals.splice(-i - 1, 0, v);
    }
  }
  remove(k) {
    const i = this.find(k);
    if (i >= 0) {
      this.keys.splice(i, 1);
      this.vals.splice(i, 1);
    }
  }
  get(k) {
    const i = this.find(k);
    return i >= 0 ? this.vals[i] : null;
  }
  copy() {
    return new Model(this.kind, this.keys.slice(), this.vals.slice());
  }
}

function sameAsModel(m, model) {
  assert.equal(m.length, model.keys.length);
  assert.deepEqual(m.keys(), model.keys);
  assert.deepEqual(m.values(), model.vals);
  const entries = m.entries();
  for (let i = 0; i < entries.length; i++) {
    assert.equal(entries[i].key, model.keys[i]);
    assert.equal(entries[i].value, model.vals[i]);
  }
  assert.ok(deepEq(m, NoonMap.fromEntries(model.kind, model.keys.map((k, i) => [k, model.vals[i]]))));
}

// 100,000 keys inserted in seeded random order.
const N = 100000;
const BOUND = N * 2 * Math.ceil(Math.log2(N));
for (const [kind, mk] of [
  ["num", (i) => i * 7 - 300000],
  ["str", (i) => `key-${i.toString(36)}-\u{1F600}`],
]) {
  const order = shuffle(Array.from({ length: N }, (_, i) => mk(i)));
  NoonMap.resetCounters();
  let m = NoonMap.empty(kind);
  for (const k of order) m.setOwned(k, k);
  assert.ok(NoonMap.comparisons <= BOUND, `${kind}: ${NoonMap.comparisons} comparisons > ${BOUND}`);
  assert.equal(NoonMap.copies, 0);
  assert.equal(m.length, N);
  const height = checkTree(m);
  assert.ok(height >= 4, `${kind}: height ${height}`);
  const expected = order.slice().sort(CMP[kind]);
  NoonMap.resetCounters();
  const keys = m.keys();
  const values = m.values();
  const entries = m.entries();
  const wire = JSON.stringify(m);
  const projected = m.toWire((v) => v);
  let walked = 0;
  m.forEach(() => walked++);
  assert.equal(NoonMap.comparisons, 0, `${kind}: iteration compared keys`);
  assert.deepEqual(keys, expected);
  assert.deepEqual(values, expected);
  assert.equal(entries.length, N);
  assert.deepEqual(JSON.parse(wire), expected.map((k) => [k, k]));
  assert.equal(projected.length, N);
  assert.equal(walked, N);
  const other = NoonMap.fromEntries(kind, JSON.parse(wire));
  assert.ok(NoonMap.comparisons <= N - 1, `${kind}: sorted build compared ${NoonMap.comparisons} times`);
  checkTree(other);
  NoonMap.resetCounters();
  assert.ok(deepEq(m, other));
  assert.equal(NoonMap.comparisons, 0, `${kind}: == compared keys`);
  NoonMap.resetCounters();
  const c = m.copy();
  assert.equal(NoonMap.copies, 1);
  assert.equal(NoonMap.comparisons, 0);
  c.removeOwned(expected[0]);
  assert.equal(m.length, N);
  assert.equal(c.length, N - 1);
}

// Randomized model test: 200,000 operations over several maps per key kind.
const KEYGEN = {
  num: () => [0, -1, 1, 9007199254740991, -9007199254740991, 1700000000000][rnd(6)] + (rnd(4) === 0 ? 0 : rnd(160) - 80),
  bool: () => rnd(2) === 0,
  str: () => {
    const parts = ["", "a", "b", "é", "￿", "\u{10000}", "\u{1F600}", "z", "0"];
    let s = "";
    const n = rnd(4);
    for (let i = 0; i < n; i++) s += parts[rnd(parts.length)];
    if (rnd(3) === 0) s += String(rnd(20));
    return s;
  },
};
const OPS = 200000;
let op = 0;
for (const kind of ["num", "str", "bool"]) {
  const slots = [{ m: NoonMap.empty(kind), model: new Model(kind) }];
  const count = kind === "bool" ? 20000 : 90000;
  for (let n = 0; n < count; n++, op++) {
    const s = slots[rnd(slots.length)];
    const k = KEYGEN[kind]();
    const r = rnd(100);
    if (r < 40) {
      const v = rnd(1000);
      s.m.setOwned(k, v);
      s.model.set(k, v);
    } else if (r < 60) {
      s.m.removeOwned(k);
      s.model.remove(k);
    } else if (r < 72) {
      assert.equal(s.m.get(k), s.model.get(k));
    } else if (r < 82) {
      assert.equal(s.m.has(k), s.model.find(k) >= 0);
    } else if (r < 88) {
      // A copy updated in place leaves its original unchanged.
      const before = NoonMap.copies;
      const next = s.m.copy();
      const v = rnd(1000);
      const nextModel = s.model.copy();
      if (r < 85) {
        next.setOwned(k, v);
        nextModel.set(k, v);
      } else {
        next.removeOwned(k);
        nextModel.remove(k);
      }
      assert.equal(NoonMap.copies - before, 1);
      sameAsModel(next, nextModel);
      sameAsModel(s.m, s.model);
      assert.equal(deepEq(next, s.m), deepEq(nextModel.keys, s.model.keys) && deepEq(nextModel.vals, s.model.vals));
      if (slots.length < 6) slots.push({ m: next, model: nextModel });
      else slots[rnd(slots.length)] = { m: next, model: nextModel };
    } else {
      const before = NoonMap.copies;
      const c = s.m.copy();
      assert.equal(NoonMap.copies - before, 1);
      const entry = { m: c, model: s.model.copy() };
      if (slots.length < 6) slots.push(entry);
      else slots[rnd(slots.length)] = entry;
    }
    sameAsModel(s.m, s.model);
    if (op % 500 === 0) for (const t of slots) checkTree(t.m);
  }
  for (const t of slots) {
    checkTree(t.m);
    sameAsModel(t.m, t.model);
  }
}
assert.equal(op, OPS);

// Deletion rebalancing: fill and drain several levels in different orders.
const SIZES = [0, 1, 15, 16, 31, 32, 33, 47, 48, 63, 496, 497, 512, 513, 993, 15872, 15873, 16400, 40000];
const ORDERS = ["asc", "desc", "random", "middle", "alternate"];
function arrange(keys, how) {
  const xs = keys.slice();
  switch (how) {
    case "asc": return xs;
    case "desc": return xs.reverse();
    case "random": return shuffle(xs);
    case "middle": {
      const out = [];
      let lo = (xs.length >> 1) - 1;
      let hi = xs.length >> 1;
      while (lo >= 0 || hi < xs.length) {
        if (hi < xs.length) out.push(xs[hi++]);
        if (lo >= 0) out.push(xs[lo--]);
      }
      return out;
    }
    default: {
      const out = [];
      for (let i = 0, j = xs.length - 1; i <= j; i++, j--) {
        out.push(xs[i]);
        if (i !== j) out.push(xs[j]);
      }
      return out;
    }
  }
}
let maxHeight = 0;
for (const size of SIZES) {
  const keys = Array.from({ length: size }, (_, i) => i * 3);
  for (const fill of ORDERS) {
    for (const drain of ORDERS) {
      if (size > 20000 && !(fill === drain || fill === "random")) continue;
      const m = NoonMap.empty("num");
      for (const k of arrange(keys, fill)) m.setOwned(k, -k);
      const height = checkTree(m);
      maxHeight = Math.max(maxHeight, height);
      assert.deepEqual(m.keys(), keys);
      const fresh = NoonMap.fromEntries("num", keys.map((k) => [k, -k]));
      checkTree(fresh);
      assert.ok(deepEq(m, fresh));
      const step = size <= 1000 ? 1 : 97;
      let left = size;
      for (const k of arrange(keys, drain)) {
        assert.equal(m.has(k), true);
        m.removeOwned(k);
        m.removeOwned(k + 1);
        left--;
        assert.equal(m.length, left);
        assert.equal(m.has(k), false);
        if (left % step === 0 || left < 40) checkTree(m);
      }
      assert.equal(m.length, 0);
      assert.equal(m._root.leaf, true);
      assert.deepEqual(m.keys(), []);
    }
  }
}
assert.ok(maxHeight >= 4, `max height ${maxHeight}`);

// Direct construction at every size up to two levels, and out-of-order entries.
for (let n = 0; n <= 1100; n++) {
  const entries = Array.from({ length: n }, (_, i) => [i, i]);
  const m = NoonMap.fromEntries("num", entries);
  checkTree(m);
  assert.equal(m.length, n);
}
const dup = NoonMap.fromEntries("str", [["b", 1], ["a", 2], ["b", 3]]);
assert.deepEqual(JSON.parse(JSON.stringify(dup)), [["a", 2], ["b", 3]]);

// `group_by` buckets in key order.
const g = groupBy([5, 3, 8, 3, 5, 1], "num", (x) => x % 4);
assert.deepEqual(g.toWire((v) => v), [[0, [8]], [1, [5, 5, 1]], [3, [3, 3]]]);

// A nested map read out of a map is the stored map; a copy of it is independent.
const inner = NoonMap.empty("str");
inner.setOwned("x", 1);
const outer = NoonMap.empty("num");
outer.setOwned(1, inner);
assert.equal(outer.get(1), inner);
const changed = outer.get(1).copy();
changed.setOwned("y", 2);
assert.equal(inner.length, 1);
assert.equal(changed.length, 2);
"#;
    run_node_script("v07_noonmap_btree", script);
}

#[test]
fn v07_number_text_literals() {
    let dir = std::env::temp_dir().join(format!("noon_numtext_{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    let out = Command::new(noon_bin())
        .args([
            "build",
            "tests/drive/v07_number_text.noon",
            "-o",
            dir.to_str().unwrap(),
        ])
        .output()
        .expect("run noon build");
    assert!(
        out.status.success(),
        "{}",
        String::from_utf8_lossy(&out.stderr)
    );
    for file in ["server.mjs", "client.mjs"] {
        let text = std::fs::read_to_string(dir.join(file)).unwrap();
        for line in [
            "export const BIG = \"n=1e+21\";",
            "export const TINY = \"1e-7\";",
            "export const SMALL = \"1.5e-7\";",
            "export const MICRO = \"0.000001\";",
            "export const SUM = 0.30000000000000004;",
        ] {
            assert!(text.contains(line), "{file} lacks `{line}`");
        }
    }
    let _ = std::fs::remove_dir_all(&dir);
}

#[test]
fn v07_no_emit_harness_command() {
    let out = Command::new(noon_bin())
        .args(["emit-harness", "examples/screenplay.noon"])
        .output()
        .expect("run noon");
    assert_eq!(out.status.code(), Some(2));
    let stderr = String::from_utf8_lossy(&out.stderr);
    assert!(
        stderr.contains("unknown command `emit-harness`"),
        "stderr: {stderr}"
    );
}

/// One seeded row of `v07_migration_case_mapping`: its id and `name`, whether `nick`
/// starts equal to `name` (otherwise `None`), and the expected `.to_lower`,
/// `.to_upper`, and `.trim` of `name` and `nick` after `using:` (`v.trim.to_lower`).
struct CaseRow {
    id: &'static str,
    name: &'static str,
    has_nick: bool,
    lower: &'static str,
    upper: &'static str,
    trim: &'static str,
    nick: &'static str,
}

const CASE_ROWS: [CaseRow; 7] = [
    CaseRow {
        id: "r1",
        name: "ǅ",
        has_nick: true,
        lower: "ǆ",
        upper: "Ǆ",
        trim: "ǅ",
        nick: "ǆ",
    },
    CaseRow {
        id: "r2",
        name: "ß",
        has_nick: true,
        lower: "ß",
        upper: "SS",
        trim: "ß",
        nick: "ß",
    },
    CaseRow {
        id: "r3",
        name: "ΑΣ",
        has_nick: true,
        lower: "ας",
        upper: "ΑΣ",
        trim: "ΑΣ",
        nick: "ας",
    },
    CaseRow {
        id: "r4",
        name: "ΑΣ.",
        has_nick: true,
        lower: "ας.",
        upper: "ΑΣ.",
        trim: "ΑΣ.",
        nick: "ας.",
    },
    CaseRow {
        id: "r5",
        name: "İ",
        has_nick: true,
        lower: "i\u{307}",
        upper: "İ",
        trim: "İ",
        nick: "i\u{307}",
    },
    CaseRow {
        id: "r6",
        name: "\u{feff}\u{3000}\u{2028}Ab\u{85}",
        has_nick: true,
        lower: "\u{feff}\u{3000}\u{2028}ab\u{85}",
        upper: "\u{feff}\u{3000}\u{2028}AB\u{85}",
        trim: "Ab\u{85}",
        nick: "ab\u{85}",
    },
    CaseRow {
        id: "r7",
        name: "\u{2028}\u{3000} y \u{3000}\u{feff}",
        has_nick: false,
        lower: "\u{2028}\u{3000} y \u{3000}\u{feff}",
        upper: "\u{2028}\u{3000} Y \u{3000}\u{feff}",
        trim: "y",
        nick: "none",
    },
];

/// `char(...)` of the code points of `s`, so a drive script line holds any string.
fn sql_char_literal(s: &str) -> String {
    let cps: Vec<String> = s.chars().map(|c| (c as u32).to_string()).collect();
    format!("char({})", cps.join(", "))
}

#[test]
fn v07_migration_case_mapping() {
    let base = std::env::temp_dir().join(format!("noon_v07_mcase_{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&base);
    let mig_v1 = base.join("mig_v1");
    let mig = base.join("migrations");
    let mig_trim = base.join("mig_trim");
    for d in [&mig_v1, &mig, &mig_trim] {
        std::fs::create_dir_all(d).unwrap();
    }
    let app_src = |cols: &str, body: &str| {
        format!(
            r#"synced entity Item {{
  name: String
{cols}}}

policy Item {{
  allow [Action::Read] for Public
}}

query AllItems() {{
  Item.all()
}}

route "/" to Home {{
  when Route::Loading {{
    P("loading")
  }}
  when Route::NotFound {{
    P("not found")
  }}
}}

view Home {{
  Main {{
{body}  }}
}}
"#
        )
    };
    // No program calls `.to_lower()` or `.to_upper()`, so any case table comes from the migrations.
    let app_v1 = base.join("app_v1.noon");
    let app = base.join("app.noon");
    let app_trim = base.join("app_trim.noon");
    std::fs::write(
        &app_v1,
        app_src("  nick: Option<String>\n", "    P(\"ok\")\n"),
    )
    .unwrap();
    let cols = "  nick: String\n  lo: String\n  up: String\n  tr: String\n";
    std::fs::write(
        &app,
        app_src(
            cols,
            "    AllItems().each { i =>\n      P(\"[#{i.lo}] [#{i.up}] [#{i.tr}] [#{i.nick}] #{i.tr.length()}\")\n    }\n",
        ),
    )
    .unwrap();
    std::fs::write(&app_trim, app_src(cols, "    P(\"ok\")\n")).unwrap();
    let m1 = r#"migration 0001 "initial" {
  create synced entity Item {
    name: String
    nick: Option<String>
  }
}
"#;
    for d in [&mig_v1, &mig, &mig_trim] {
        std::fs::write(d.join("0001_initial.noon"), m1).unwrap();
    }
    let m2 = |lo: &str, up: &str, tr: &str, nick: &str| {
        format!(
            "migration 0002 \"case\" {{\n  add_column Item.lo: String fill {{ row => {lo} }}\n  add_column Item.up: String fill {{ row => {up} }}\n  add_column Item.tr: String fill {{ row => {tr} }}\n  alter_column Item.nick: String using {{ r => match r.nick {{ Some(v) {{ {nick} }} None {{ \"none\" }} }} }}\n}}\n"
        )
    };
    std::fs::write(
        mig.join("0002_case.noon"),
        m2(
            "row.name.to_lower()",
            "row.name.to_upper()",
            "row.name.trim()",
            "v.trim().to_lower()",
        ),
    )
    .unwrap();
    std::fs::write(
        mig_trim.join("0002_case.noon"),
        m2("row.name", "row.name", "row.name.trim()", "v.trim()"),
    )
    .unwrap();

    let values: Vec<String> = CASE_ROWS
        .iter()
        .map(|r| {
            let name = sql_char_literal(r.name);
            let nick = if r.has_nick {
                name.clone()
            } else {
                "NULL".into()
            };
            format!("('{}', {name}, {nick})", r.id)
        })
        .collect();
    let insert = format!(
        "INSERT INTO item(id, name, nick) VALUES {};",
        values.join(", ")
    );
    let noon = |args: &[&str]| run_noon_bundle(args);

    // 1. `noon migrate up` over seeded rows equals `runtime/core.mjs` on the same strings.
    let db = base.join("app.db");
    let up_v1 = noon(&[
        "migrate",
        "up",
        app_v1.to_str().unwrap(),
        "--db",
        db.to_str().unwrap(),
        "--migrations",
        mig_v1.to_str().unwrap(),
    ]);
    assert!(
        up_v1.status.success(),
        "{}",
        String::from_utf8_lossy(&up_v1.stderr)
    );
    v07_guard_node(&format!(
        r#"
import {{ DatabaseSync }} from "node:sqlite";
const db = new DatabaseSync({db:?});
db.exec({insert:?});
db.close();
"#,
        db = db.to_str().unwrap()
    ));
    let up = noon(&[
        "migrate",
        "up",
        app.to_str().unwrap(),
        "--db",
        db.to_str().unwrap(),
        "--migrations",
        mig.to_str().unwrap(),
        "--no-backup",
    ]);
    assert!(
        up.status.success(),
        "{}",
        String::from_utf8_lossy(&up.stderr)
    );
    let expected_rows: Vec<String> = CASE_ROWS
        .iter()
        .map(|r| {
            format!(
                "{{ id: {:?}, name: {:?}, nick: {:?}, lo: {:?}, up: {:?}, tr: {:?} }}",
                r.id, r.name, r.nick, r.lower, r.upper, r.trim
            )
        })
        .collect();
    run_node_script(
        "v07_migration_case_mapping",
        &format!(
            r#"
import assert from "node:assert/strict";
import fs from "node:fs";
import {{ DatabaseSync }} from "node:sqlite";
import {{ NoonCaseTable, strTrim }} from "./runtime/core.mjs";

const source = fs.readFileSync("src/emit/case_table.js", "utf8");
const table = new Function("NoonCaseTable", `${{source}}\nreturn __NOON_CASE;`)(NoonCaseTable);
const db = new DatabaseSync({db:?}, {{ readOnly: true }});
const rows = db.prepare("SELECT id, name, nick, lo, up, tr FROM item ORDER BY id").all().map((r) => ({{ ...r }}));
db.close();
assert.deepEqual(rows, [{expected}]);
for (const r of rows) {{
  assert.equal(r.lo, table.lower(r.name), r.id);
  assert.equal(r.up, table.upper(r.name), r.id);
  assert.equal(r.tr, strTrim(r.name), r.id);
  if (r.nick !== "none") assert.equal(r.nick, table.lower(strTrim(r.name)), r.id);
}}
"#,
            db = db.to_str().unwrap(),
            expected = expected_rows.join(", ")
        ),
    );

    // 2. `noon migrate plan` shows the functions as they appear in the SQL.
    let plan = noon(&[
        "migrate",
        "plan",
        app.to_str().unwrap(),
        "--migrations",
        mig.to_str().unwrap(),
    ]);
    let plan_out = String::from_utf8_lossy(&plan.stdout);
    for needle in [
        "noon_lower(\"name\") FROM \"item\";",
        "noon_upper(\"name\") FROM \"item\";",
        "noon_trim(\"name\") FROM \"item\";",
        "noon_lower(noon_trim(",
    ] {
        assert!(plan_out.contains(needle), "missing `{needle}`:\n{plan_out}");
    }

    // 3. `noon drive`'s `migrate_to` stores the same strings, rendered by the view.
    let script = base.join("case.drive");
    std::fs::write(
        &script,
        format!(
            "migrate_to 0001\nsql {insert}\nmigrate_to 0002\nclient a as public\nconnect a /\ndom a\n"
        ),
    )
    .unwrap();
    let drive = noon(&["drive", app.to_str().unwrap(), script.to_str().unwrap()]);
    assert!(
        drive.status.success(),
        "{}",
        String::from_utf8_lossy(&drive.stderr)
    );
    let drive_out = String::from_utf8_lossy(&drive.stdout);
    let paragraphs: String = CASE_ROWS
        .iter()
        .map(|r| {
            format!(
                "    <p>[{}] [{}] [{}] [{}] {}</p>\n",
                r.lower,
                r.upper,
                r.trim,
                r.nick,
                r.trim.chars().count()
            )
        })
        .collect();
    assert!(
        drive_out.starts_with(
            "migrate_to 0001 -> ok (1 applied)\nmigrate_to 0002 -> ok (1 applied)\nconnect a / -> ok\n"
        ),
        "{drive_out}"
    );
    assert!(drive_out.contains(&paragraphs), "{drive_out}");

    // 4. The case table ships with the migrations only when one calls `.to_lower` or
    //    `.to_upper`; `noon_trim` needs none.
    let trim_drive = base.join("trim.drive");
    std::fs::write(
        &trim_drive,
        format!("migrate_to 0001\nsql {insert}\nmigrate_up\n"),
    )
    .unwrap();
    let out = noon(&[
        "drive",
        app_trim.to_str().unwrap(),
        trim_drive.to_str().unwrap(),
        "--migrations",
        mig_trim.to_str().unwrap(),
    ]);
    assert_eq!(
        String::from_utf8_lossy(&out.stdout),
        "migrate_to 0001 -> ok (1 applied)\nmigrate_up -> ok (1 applied: 0002)\n",
        "{}",
        String::from_utf8_lossy(&out.stderr)
    );
    for (prog, migs, tables, export) in [
        (
            &app,
            &mig,
            1,
            "export const migrationCaseTable = __NOON_CASE;",
        ),
        (
            &app_trim,
            &mig_trim,
            0,
            "export const migrationCaseTable = null;",
        ),
    ] {
        let dir = base.join(format!("build_{tables}"));
        let b = noon(&[
            "build",
            prog.to_str().unwrap(),
            "-o",
            dir.to_str().unwrap(),
            "--migrations",
            migs.to_str().unwrap(),
        ]);
        assert!(b.status.success(), "{}", String::from_utf8_lossy(&b.stderr));
        let server = std::fs::read_to_string(dir.join("server.mjs")).unwrap();
        assert_eq!(server.matches("const __NOON_CASE = ").count(), tables);
        assert!(server.contains(export), "{}", prog.display());
        let client = std::fs::read_to_string(dir.join("client.mjs")).unwrap();
        assert!(!client.contains("__NOON_CASE"));
        for entry in std::fs::read_dir(&dir).unwrap() {
            let path = entry.unwrap().path();
            let text = std::fs::read_to_string(&path).unwrap();
            for needle in ["toLowerCase", "toUpperCase", ".trim()"] {
                assert!(
                    !text.contains(needle),
                    "`{}` contains `{needle}`",
                    path.display()
                );
            }
        }
    }
    let _ = std::fs::remove_dir_all(&base);
}

#[test]
fn v07_modules_use_typed_equality() {
    let bundle = build_screenplay_bundle("v07_modules_use_typed_equality");
    for file in ["server.mjs", "client.mjs"] {
        let text = std::fs::read_to_string(bundle.join(file)).expect("read module");
        assert!(!text.contains("deepEq("), "{file} calls `deepEq`");
        assert!(!text.contains("toS("), "{file} calls `toS`");
        // `client.mjs` carries the runtime's `strCmp`; neither module emits its own.
        let copies = usize::from(file == "client.mjs");
        assert_eq!(
            text.matches("function strCmp(").count(),
            copies,
            "{file} defines its own `strCmp`"
        );
    }
    let core = std::fs::read_to_string(bundle.join("core.mjs")).expect("read core.mjs");
    let client = std::fs::read_to_string(bundle.join("client.mjs")).expect("read client.mjs");
    let start = core.find("export function strCmp(").unwrap() + "export ".len();
    let end = start + core[start..].find("\n}\n").unwrap() + 3;
    assert!(client.contains(&core[start..end]));
    assert!(!core[start..end].contains("Array.from"));
    let _ = std::fs::remove_dir_all(&bundle);
}

const OWNERSHIP_PROGRAM: &str = r#"function count_keys(m: Map<Int, Int>) -> Int {
  m.length()
}

function build_map() -> Int {
  m: Map<Int, Int> <- Map.empty()
  i <- 0
  total <- 0
  while i < 1000 {
    m.set!(i, i * 2)
    total <- total + count_keys(m)
    i <- i + 1
  }
  total
}

function alias_set() -> String {
  m1: Map<String, Int> <- Map.empty()
  m1.set!("a", 1)
  m2 <- m1
  m2.set!("b", 2)
  "m1=#{m1.length()}|m2=#{m2.length()}|a=#{m1.has?("b")}"
}

function same_map(m: Map<String, Int>) -> Map<String, Int> {
  m
}

function alias_through_def() -> String {
  m1: Map<String, Int> <- Map.empty()
  m1.set!("a", 1)
  m2 <- same_map(m1)
  m2.remove!("a")
  "m1=#{m1.length()}|m2=#{m2.length()}"
}

function list_alias() -> String {
  xs = [1, 2]
  ys <- xs
  ys.push!(3)
  "xs=#{xs.length()}|ys=#{ys.length()}"
}

function push_param(xs: [Int]) -> Int {
  ys <- xs
  ys.push!(9)
  ys.length()
}

function list_param() -> String {
  xs = [1]
  n = push_param(xs)
  "xs=#{xs.length()}|n=#{n}"
}

function push_while_iterating() -> String {
  xs <- [1, 2]
  xs.each { x =>
    xs.push!(x * 10)
  }
  "xs=#{xs.length()}|last=#{xs[3]}"
}

ALIAS = alias_set()
ALIAS_DEF = alias_through_def()
LIST_ALIAS = list_alias()
LIST_PARAM = list_param()
LIST_ITER = push_while_iterating()
"#;

#[test]
fn v07_ownership_copies() {
    let dir = std::env::temp_dir().join(format!("noon_v07_ownership_{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).unwrap();
    let src = dir.join("ownership.noon");
    std::fs::write(&src, OWNERSHIP_PROGRAM).unwrap();
    let bundle = dir.join("dist");
    let out = Command::new(noon_bin())
        .args([
            "build",
            src.to_str().unwrap(),
            "-o",
            bundle.to_str().unwrap(),
        ])
        .output()
        .expect("run noon build");
    assert!(
        out.status.success(),
        "noon build failed: {}",
        String::from_utf8_lossy(&out.stderr)
    );
    // The interpreter folds the constants: value semantics for aliased maps and lists.
    let server = std::fs::read_to_string(bundle.join("server.mjs")).unwrap();
    for line in [
        "export const ALIAS = \"m1=1|m2=2|a=false\";",
        "export const ALIAS_DEF = \"m1=1|m2=0\";",
        "export const LIST_ALIAS = \"xs=2|ys=3\";",
        "export const LIST_PARAM = \"xs=1|n=2\";",
        "export const LIST_ITER = \"xs=4|last=20\";",
    ] {
        assert!(server.contains(line), "server.mjs lacks `{line}`");
    }
    // The emitted JS agrees and copies exactly where values are shared.
    let mut exported = server;
    exported.push_str(
        "export { fn_build_map, fn_alias_set, fn_alias_through_def, fn_list_alias, fn_list_param, fn_push_while_iterating };\n",
    );
    std::fs::write(bundle.join("server.mjs"), exported).unwrap();
    let script = format!(
        r#"
import assert from "node:assert/strict";
import {{ NoonMap }} from {core:?};
import * as s from {server:?};

NoonMap.resetCounters();
assert.equal(s.fn_build_map(), 500500);
assert.equal(NoonMap.copies, 0, "a map passed to a read-only def is not copied");

NoonMap.resetCounters();
assert.equal(s.fn_alias_set(), "m1=1|m2=2|a=false");
assert.equal(NoonMap.copies, 1, "m2 = m1; m2.set(...) copies once");

NoonMap.resetCounters();
assert.equal(s.fn_alias_through_def(), "m1=1|m2=0");
assert.equal(NoonMap.copies, 1, "a def returning its parameter shares it");

assert.equal(s.fn_list_alias(), "xs=2|ys=3");
assert.equal(s.fn_list_param(), "xs=1|n=2");
assert.equal(s.fn_push_while_iterating(), "xs=4|last=20");
"#,
        core = bundle.join("core.mjs").to_str().unwrap(),
        server = bundle.join("server.mjs").to_str().unwrap(),
    );
    run_node_script("v07_ownership_copies", &script);
    let _ = std::fs::remove_dir_all(&dir);
}

const SORT_ELISION_PROGRAM: &str = r#"synced entity Item {
  label: String
  rank: Int
}

policy Item {
  allow [Action::Read] for Public
}

function keep?(s: String) -> Bool {
  s.length() > 2
}

query Kept() {
  Item.all().where { i => keep?(i.label) }.order { i => i.rank }
}

query KeptDesc() {
  Item.all().where { i => keep?(i.label) }.order(desc: true) { i => i.label }.limit(3)
}

query KeptLength() {
  Item.all().where { i => keep?(i.label) }.order { i => i.label.length() }
}
"#;

/// The text of `function NAME(...) { ... }` in `module`.
/// A function of `server.mjs` with each statement id replaced by its text.
fn js_function_with_stmts(module: &str, name: &str) -> String {
    let head = "export const __STMTS = [\n";
    let start = module.find(head).expect("statement table") + head.len();
    let end = module[start..].find("];").unwrap() + start;
    let stmts: Vec<String> = module[start..end]
        .lines()
        .map(|l| l.trim().trim_end_matches(',').to_string())
        .collect();
    let mut text = js_function_text(module, name).to_string();
    for m in ["all", "get", "run"] {
        for (i, s) in stmts.iter().enumerate().rev() {
            text = text.replace(&format!("sql.{m}({i}, "), &format!("sql.{m}({s}, "));
        }
    }
    text
}

fn js_function_text<'a>(module: &'a str, name: &str) -> &'a str {
    let start = module
        .find(&format!("function {name}("))
        .unwrap_or_else(|| panic!("no function `{name}`"));
    let end = module[start..].find("\n}\n").expect("function end") + start;
    &module[start..end]
}

#[test]
fn v07_sort_elision() {
    let dir = std::env::temp_dir().join(format!("noon_v07_sort_elision_{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).unwrap();
    let src = dir.join("elision.noon");
    std::fs::write(&src, SORT_ELISION_PROGRAM).unwrap();
    let bundle = dir.join("dist");
    let out = Command::new(noon_bin())
        .args([
            "build",
            src.to_str().unwrap(),
            "-o",
            bundle.to_str().unwrap(),
        ])
        .output()
        .expect("run noon build");
    assert!(
        out.status.success(),
        "noon build failed: {}",
        String::from_utf8_lossy(&out.stderr)
    );
    let server = std::fs::read_to_string(bundle.join("server.mjs")).unwrap();
    // The statement's ORDER BY equals the chain's keys and tie-breaker: no sort.
    let kept = js_function_with_stmts(&server, "srv_derive_Kept");
    assert!(
        kept.contains("ORDER BY t.\\\"rank\\\" ASC, t.\\\"id\\\" COLLATE BINARY ASC"),
        "{kept}"
    );
    assert!(!kept.contains("sort"), "{kept}");
    let desc = js_function_with_stmts(&server, "srv_derive_KeptDesc");
    assert!(
        desc.contains(
            "ORDER BY t.\\\"label\\\" COLLATE BINARY DESC, t.\\\"id\\\" COLLATE BINARY ASC"
        ),
        "{desc}"
    );
    assert!(!desc.contains("sort"), "{desc}");
    // A key SQL cannot order by is sorted by the evaluator.
    let length = js_function_with_stmts(&server, "srv_derive_KeptLength");
    assert!(!length.contains("ORDER BY"), "{length}");
    assert!(length.contains("__sortMulti("), "{length}");
    let _ = std::fs::remove_dir_all(&dir);
}

#[test]
fn v07_ssr_templates() {
    let bundle = build_screenplay_bundle("v07_ssr_templates");
    let server = std::fs::read_to_string(bundle.join("server.mjs")).unwrap();
    // SSR reads the route load's slice rows; it builds no client store.
    assert!(!server.contains("ClientStore"));
    assert!(!server.contains("evalRelationalDerive"));
    let render = js_function_body(&server, "renderRouteSSR");
    assert!(
        render.contains("new SliceReader(snap, INITIAL_RESOURCES, __WIRE, __wireViewer)"),
        "{render}"
    );
    // Slice rows already arrive in the derive's order: the evaluators do not sort.
    for name in ["ssr_derive_OrderedBlocks", "ssr_derive_AllScreenplays"] {
        let body = js_function_body(&server, name);
        assert!(!body.contains("sort"), "{body}");
    }

    let views = [
        "BlockRow",
        "LoginPage",
        "SceneOutline",
        "ScriptEditor",
        "ScriptStats",
        "ScriptWorkspace",
        "SignUpPage",
        "WorkspaceHome",
    ];
    for v in views {
        let body = js_function_body(&server, &format!("ssr_{v}"));
        // Runs of static markup are one string literal: never two literals in
        // one concatenation, nor two all-static appends in a row.
        assert!(!body.contains("\" + \""), "{body}");
        let lines: Vec<&str> = body.lines().map(str::trim).collect();
        let all_static =
            |l: &str| l.starts_with("__out += \"") && l.ends_with("\";") && !l.contains("\" + ");
        for w in lines.windows(2) {
            assert!(!(all_static(w[0]) && all_static(w[1])), "{body}");
        }
        // Non-string holes and class lookups are never escaped.
        for needle in [
            "escapeHtml(String(",
            "escapeHtml(__style_",
            "escapeHtml((stats)",
        ] {
            assert!(!body.contains(needle), "{body}");
        }
    }

    let stats = js_function_body(&server, "ssr_ScriptStats");
    assert!(!stats.contains("escapeHtml"), "{stats}");
    assert!(
        stats.contains(
            "\"<span class=\\\"n26 n18\\\">\" + (stats).scenes + \" scenes, \" + (stats).blocks + \" blocks</span>\""
        ),
        "{stats}"
    );
    let row = js_function_body(&server, "ssr_BlockRow");
    assert!(row.contains("escapeTextarea((block).text)"), "{row}");
    assert!(
        row.contains("__style_ScriptBlock[(__ENUM_INDEX_BlockKind["),
        "{row}"
    );
    // Regions and lists end with an empty comment.
    assert!(row.contains("<!----></article>"), "{row}");
    let editor = js_function_body(&server, "ssr_ScriptEditor");
    assert!(editor.contains("<!----></div></section>"), "{editor}");
    let _ = std::fs::remove_dir_all(&bundle);
}

#[test]
fn v07_node_version_check() {
    let core = Path::new(env!("CARGO_MANIFEST_DIR")).join("runtime/core.mjs");
    let script = format!(
        r#"
import assert from "node:assert/strict";
import {{ nodeVersionError }} from {core:?};
assert.equal(
  nodeVersionError("v22.12.0"),
  "error: Node 22.16 or newer is required (found `v22.12.0`); set `NOON_NODE` to a newer `node`"
);
assert.equal(nodeVersionError("v22.16.0"), null);
assert.equal(nodeVersionError("22.16.0"), null);
assert.equal(nodeVersionError("v24.1.0"), null);
assert.equal(nodeVersionError("v20.18.1"), "error: Node 22.16 or newer is required (found `v20.18.1`); set `NOON_NODE` to a newer `node`");
"#,
        core = core.to_str().unwrap()
    );
    let out = Command::new(node_bin())
        .args(["--input-type=module", "-e", &script])
        .env_remove("LD_LIBRARY_PATH")
        .output()
        .unwrap();
    assert!(
        out.status.success(),
        "{}",
        String::from_utf8_lossy(&out.stderr)
    );
    // Each entry module checks the version before it loads anything else.
    let bundle = build_screenplay_bundle("v07_node_check");
    for entry in [
        "run.mjs",
        "drive_entry.mjs",
        "seed_entry.mjs",
        "migrate_entry.mjs",
    ] {
        let text = std::fs::read_to_string(bundle.join(entry)).unwrap();
        assert!(
            text.starts_with(
                "import { nodeVersionError } from \"./core.mjs\";\n\nconst __nodeError = nodeVersionError(process.versions.node);\nif (__nodeError !== null) {"
            ),
            "{entry}: {text}"
        );
        let static_imports = text.lines().filter(|l| l.starts_with("import ")).count();
        assert_eq!(static_imports, 1, "{entry}");
    }
    let _ = std::fs::remove_dir_all(&bundle);
}

#[test]
fn v07_statement_table_and_prepared_host() {
    let bundle = build_screenplay_bundle("v07_prepared");
    let server = std::fs::read_to_string(bundle.join("server.mjs")).unwrap();
    assert!(server.contains("export const __STMTS = [\n"));
    assert!(!server.contains("sql.raw"));
    let script = r#"
import assert from "node:assert/strict";
import path from "node:path";
import { pathToFileURL } from "node:url";
import { DatabaseSync } from "node:sqlite";
const bundle = process.argv.at(-1);
const load = (f) => import(pathToFileURL(path.join(bundle, f)).href);
const prepared = new Map();
const prepare = DatabaseSync.prototype.prepare;
DatabaseSync.prototype.prepare = function (text) {
  prepared.set(text, (prepared.get(text) ?? 0) + 1);
  return prepare.call(this, text);
};
const app = await load("server.mjs");
const { createSqliteHost, createServerHandler, SESSION_IDLE_TTL_MS } = await load("server_host.mjs");
const { prepareRuntimeDb } = await load("migrator.mjs");
const program = new Set(app.__STMTS);
const host = createSqliteHost(":memory:", "", { stmts: app.__STMTS, initialTime: 1700000000000, seed: 3n, deterministicCrypto: true });
await prepareRuntimeDb(host, app, { env: "dev" });
const demo = (await app.executeSeed(host, "DemoScreenplay", {})).result;
host.sql.raw.run(
  "INSERT INTO noon_sessions(token_hash, user_id, created_at, expires_at) VALUES (?, ?, ?, ?)",
  [host.crypto.sha256Hex("tok"), demo.alice, 1700000000000, 1700000000000 + SESSION_IDLE_TTL_MS]
);
const log = [];
for (const m of ["get", "all", "run", "exec"]) {
  const inner = host.sql[m];
  host.sql[m] = (id, ...rest) => { log.push(app.__STMTS[id]); return inner(id, ...rest); };
}
const server = createServerHandler(app, host, { css: "", modules: {} });
const headers = { "content-type": "application/json", "x-noon-request": "1", cookie: "noon_session=tok" };
const mutate = (id, text) => server.handleRequest({ method: "POST", url: "/_noon/mutate", headers, body: JSON.stringify({
  client_id: "c1", mutation_id: id, schema_version: app.schemaVersion, path: null, mutation: "UpdateBlockText", args: { block: demo.b2, text },
}) });

// One UpdateBlockText request: BEGIN IMMEDIATE, then the viewer statement under the write lock.
log.length = 0;
const res = await mutate(1, "Sunlight hits the counter.");
assert.equal(JSON.parse(res.body).status, "ok", res.body);
assert.equal(log[0], "BEGIN IMMEDIATE");
assert.ok(log[1].startsWith('SELECT u."id", u."email", u."display_name"'), log[1]);
assert.ok(log[1].includes('FROM noon_sessions AS s JOIN "user" AS u'), log[1]);
assert.equal(log.length, 9, log.join("\n"));
assert.equal(log.at(-1), "COMMIT");

// Each statement is prepared once, on its first use, however often it runs.
await mutate(2, "Again.");
for (let i = 0; i < 2; i++) {
  await server.handleRequest({ method: "GET", url: `/scripts/${demo.script}`, headers: { cookie: "noon_session=tok" } });
  await server.handleRequest({ method: "GET", url: "/", headers: { cookie: "noon_session=tok" } });
}
for (const [text, n] of prepared) {
  if (program.has(text)) assert.equal(n, 1, `prepared ${n} times: ${text}`);
}
for (const text of new Set(log)) assert.equal(prepared.get(text), 1, `not prepared once: ${text}`);
host.sql.close();
"#;
    run_bundle_script("v07_statement_table_and_prepared_host", &bundle, script);
    let _ = std::fs::remove_dir_all(&bundle);
}

/// A policy-filtered slice is one statement-table entry: the public and the
/// signed-in load of `/` run the same `StmtId`.
#[test]
fn v07_policy_join_one_statement() {
    let bundle = std::env::temp_dir().join(format!("noon_v07_policy_join_{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&bundle);
    let out = Command::new(noon_bin())
        .args([
            "build",
            "tests/drive/v07_policy_join.noon",
            "-o",
            bundle.to_str().unwrap(),
        ])
        .output()
        .unwrap();
    assert!(
        out.status.success(),
        "{}",
        String::from_utf8_lossy(&out.stderr)
    );
    let script = r#"
import assert from "node:assert/strict";
import path from "node:path";
import { pathToFileURL } from "node:url";
const bundle = process.argv.at(-1);
const load = (f) => import(pathToFileURL(path.join(bundle, f)).href);
const app = await load("server.mjs");
const { createSqliteHost, createServerHandler, SESSION_IDLE_TTL_MS } = await load("server_host.mjs");
const { prepareRuntimeDb } = await load("migrator.mjs");
const slice = 'SELECT t."id", t."title" FROM "member" AS p1 JOIN "project" AS t ON t."id" = p1."project" WHERE p1."user" = ? ORDER BY t."id" COLLATE BINARY ASC';
const ids = app.__STMTS.flatMap((text, id) => (text === slice ? [id] : []));
assert.equal(ids.length, 1, `slice statement entries: ${ids}`);
assert.equal(app.__STMTS.filter((t) => t.includes('FROM "member" AS p1 JOIN "project" AS t')).length, 1);
const host = createSqliteHost(":memory:", "", { stmts: app.__STMTS, initialTime: 1700000000000, seed: 3n, deterministicCrypto: true });
await prepareRuntimeDb(host, app, { env: "dev" });
const demo = (await app.executeSeed(host, "Demo", {})).result;
host.sql.raw.run(
  "INSERT INTO noon_sessions(token_hash, user_id, created_at, expires_at) VALUES (?, ?, ?, ?)",
  [host.crypto.sha256Hex("tok"), demo.alice, 1700000000000, 1700000000000 + SESSION_IDLE_TTL_MS]
);
const log = [];
for (const m of ["get", "all", "run", "exec"]) {
  const inner = host.sql[m];
  host.sql[m] = (id, ...rest) => { log.push(id); return inner(id, ...rest); };
}
const server = createServerHandler(app, host, { css: "", modules: {} });
const load_ = async (cookie) => {
  log.length = 0;
  const res = await server.handleRequest({ method: "GET", url: "/", headers: cookie ? { cookie } : {} });
  assert.equal(res.status, 200, res.body);
  return { body: res.body, ids: [...log] };
};
const signedIn = await load_("noon_session=tok");
const pub = await load_(null);
assert.ok(signedIn.body.includes("Alpha") && signedIn.body.includes("Beta"), signedIn.body);
assert.ok(!pub.body.includes("Alpha"), pub.body);
assert.ok(signedIn.ids.includes(ids[0]), signedIn.ids.join(","));
assert.ok(pub.ids.includes(ids[0]), pub.ids.join(","));
// The two loads differ only in the viewer statement.
assert.deepEqual(signedIn.ids.slice(1), pub.ids, `${signedIn.ids} vs ${pub.ids}`);
host.sql.close();
"#;
    run_bundle_script("v07_policy_join_one_statement", &bundle, script);
    let _ = std::fs::remove_dir_all(&bundle);
}

const PREPARED_MIGRATIONS_PROGRAM: &str = r##"synced entity Note {
  title: String
  tag: String
}

policy Note {
  allow [Action::Read] for Public
}

query AllNotes() {
  Note.all()
}

route "/" to Home {
  when Route::Loading {
    P("Loading")
  }
  when Route::NotFound {
    P("Missing")
  }
}

view Home {
  Main {
    AllNotes().each { n =>
      P("#{n.title} #{n.tag}")
    }
  }
}
"##;

#[test]
fn v07_prepared_after_intermediate_migration() {
    let dir = std::env::temp_dir().join(format!("noon_v07_prepared_mig_{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    let mig = dir.join("migrations");
    std::fs::create_dir_all(&mig).unwrap();
    let src = dir.join("app.noon");
    std::fs::write(&src, PREPARED_MIGRATIONS_PROGRAM).unwrap();
    std::fs::write(
        mig.join("0001_initial.noon"),
        "migration 0001 \"initial\" {\n  create synced entity Note {\n    title: String\n  }\n}\n",
    )
    .unwrap();
    std::fs::write(
        mig.join("0002_add_tag.noon"),
        "migration 0002 \"add_tag\" {\n  add_column Note.tag: String fill { row => \"new\" }\n}\n",
    )
    .unwrap();
    let bundle = dir.join("dist");
    let out = Command::new(noon_bin())
        .args([
            "build",
            src.to_str().unwrap(),
            "-o",
            bundle.to_str().unwrap(),
            "--migrations",
            mig.to_str().unwrap(),
        ])
        .output()
        .unwrap();
    assert!(
        out.status.success(),
        "{}",
        String::from_utf8_lossy(&out.stderr)
    );
    let script = r#"
import assert from "node:assert/strict";
import path from "node:path";
import { pathToFileURL } from "node:url";
import { DatabaseSync } from "node:sqlite";
const bundle = process.argv.at(-1);
const load = (f) => import(pathToFileURL(path.join(bundle, f)).href);
const prepared = new Map();
const prepare = DatabaseSync.prototype.prepare;
DatabaseSync.prototype.prepare = function (text) {
  prepared.set(text, (prepared.get(text) ?? 0) + 1);
  return prepare.call(this, text);
};
const app = await load("server.mjs");
const { createSqliteHost, createServerHandler } = await load("server_host.mjs");
const { migrateUp } = await load("migrator.mjs");
const program = new Set(app.__STMTS);
const host = createSqliteHost(":memory:", "", { stmts: app.__STMTS, initialTime: 1700000000000 });
await migrateUp(host, app, ":memory:", { toVersion: "0001", allowDestructive: true, noBackup: true });
host.sql.raw.exec("INSERT INTO note(id, title) VALUES ('n1', 'First')");
// The intermediate schema has no `tag`: no program statement is prepared yet.
assert.equal([...prepared.keys()].filter((t) => program.has(t)).length, 0);
await migrateUp(host, app, ":memory:", { allowDestructive: true, noBackup: true });
const server = createServerHandler(app, host, { css: "", modules: {} });
for (let i = 0; i < 3; i++) {
  const res = await server.handleRequest({ method: "GET", url: "/", headers: {} });
  assert.equal(res.status, 200, res.body);
  assert.ok(res.body.includes("First new"), res.body);
}
const mine = [...prepared].filter(([t]) => program.has(t));
assert.ok(mine.length > 0);
for (const [text, n] of mine) assert.equal(n, 1, `prepared ${n} times: ${text}`);
host.sql.close();
"#;
    run_bundle_script("v07_prepared_after_intermediate_migration", &bundle, script);
    let _ = std::fs::remove_dir_all(&dir);
}

#[test]
fn v07_no_oracle_in_cli() {
    let out = run_noon_bundle([
        "drive",
        "examples/screenplay.noon",
        "examples/screenplay.drive",
        "--oracle",
    ]);
    assert_eq!(out.status.code(), Some(2));
    assert!(
        String::from_utf8_lossy(&out.stderr)
            .starts_with("noon: unknown option `--oracle` for `drive`"),
        "{}",
        String::from_utf8_lossy(&out.stderr)
    );
    // The CLI binary has no oracle emission path.
    let bin = std::fs::read(noon_bin()).unwrap();
    for needle in [&b"oracle.mjs"[..], b"__ORACLE", b"disagrees for row"] {
        assert!(
            !bin.windows(needle.len()).any(|w| w == needle),
            "noon binary contains {}",
            String::from_utf8_lossy(needle)
        );
    }
}

/// `noon plan` lists a despawn's cascade `SELECT` among the mutation's body
/// statements, and its server action statement bounds hold for driven
/// requests.
#[test]
fn v07_plan_statements() {
    let out = Command::new(noon_bin())
        .args(["plan", "tests/drive/v07_cascade.noon"])
        .output()
        .unwrap();
    assert!(out.status.success());
    let plan = String::from_utf8_lossy(&out.stdout);
    for needle in [
        "  mutation DeleteBoard(board: Board)\n    statements: 9 (envelope 6, body 3)\n",
        "      2. SELECT t.\"id\", t.\"board\", t.\"text\" FROM \"card\" AS t WHERE t.\"board\" = ?\n      3. DELETE FROM \"board\" WHERE \"id\" = ?\n    args wire: [board: Id<Board>]\n    writes: Board (delete), Card (cascade delete)\n    routes:\n      /cards slice 1 Card: keyed, policy point check\n        frame wire: [id, text]\n",
    ] {
        assert!(plan.contains(needle), "missing {needle:?} in:\n{plan}");
    }

    let out = Command::new(noon_bin())
        .args(["plan", "examples/screenplay.noon"])
        .output()
        .unwrap();
    assert!(out.status.success());
    let plan = String::from_utf8_lossy(&out.stdout).to_string();
    let bound = |action: &str| -> usize {
        let at = plan
            .find(&format!("  - {action}"))
            .unwrap_or_else(|| panic!("no action {action}"));
        let line = plan[at..]
            .lines()
            .find_map(|l| l.trim().strip_prefix("statements: "))
            .unwrap();
        let n = line.trim_start_matches("at most ");
        n[..n.find(' ').unwrap_or(n.len())].parse().unwrap()
    };
    let script = "seed 12\nclock 1700000000000\nrun_seed DemoScreenplay as demo\nclient alice as $demo.alice\n\
action alice SignUp {\"email\":\"new@x.com\",\"display_name\":\"New\",\"password\":\"long-enough\"}\nstats alice\n\
action alice Login {\"email\":\"alice@example.com\",\"password\":\"alice-dev-pass\"}\nstats alice\n\
action alice Login {\"email\":\"alice@example.com\",\"password\":\"wrong-pass\"}\nstats alice\n\
action alice CreateScreenplay {\"title\":\"T\"}\nstats alice\n\
action alice ChangePassword {\"current_password\":\"alice-dev-pass\",\"new_password\":\"another-pass\"}\nstats alice\n\
action alice Logout {}\nstats alice\n";
    let dir = std::env::temp_dir().join(format!("noon_v07_plan_statements_{}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    let script_path = dir.join("actions.drive");
    std::fs::write(&script_path, script).unwrap();
    let out = run_noon_bundle([
        "drive",
        "examples/screenplay.noon",
        script_path.to_str().unwrap(),
    ]);
    let _ = std::fs::remove_file(&script_path);
    let _ = std::fs::remove_dir(&dir);
    assert!(
        out.status.success(),
        "{}",
        String::from_utf8_lossy(&out.stderr)
    );
    let text = String::from_utf8_lossy(&out.stdout);
    let mut action = String::new();
    let mut checked = 0;
    for line in text.lines() {
        if let Some(rest) = line.strip_prefix("action alice ") {
            action = rest.split(' ').next().unwrap().to_string();
        } else if let Some(rest) = line.strip_prefix("stats alice: statements=") {
            let n: usize = rest.split(' ').next().unwrap().parse().unwrap();
            assert!(
                n <= bound(&action),
                "{action} ran {n} statements, plan bound {}",
                bound(&action)
            );
            checked += 1;
        }
    }
    assert_eq!(checked, 6, "{text}");
}

/// `Accept-Encoding` selection: `br`, then `gzip`, each listed or covered by
/// `*` with a qvalue above 0, else identity; and the one-pass escape of the
/// init payload.
#[test]
fn v07_accept_encoding_selection() {
    let script = r#"
import assert from "node:assert/strict";
import { selectEncoding } from "./runtime/server_host.mjs";
import { escapeInitJson } from "./runtime/core.mjs";

const cases = [
  [undefined, null],
  ["", null],
  ["br", "br"],
  ["gzip", "gzip"],
  ["gzip, deflate, br", "br"],
  ["BR", "br"],
  [" gzip ;q=0.8 , br;q=0", "gzip"],
  ["*", "br"],
  ["*;q=0", null],
  ["*;q=0.001", "br"],
  ["br;q=0, *", "gzip"],
  ["br;q=0, gzip;q=0, *", null],
  ["gzip;q=0, *;q=0.5", "br"],
  ["br;q=0", null],
  ["gzip;q=0.000", null],
  ["gzip;q=0.5, br;q=0.1", "br"],
  ["br;q=1.0", "br"],
  ["br; q=0.5", "br"],
  ["br;q=2", null],
  ["br;q=abc, gzip", "gzip"],
  ["deflate", null],
  ["x-gzip", null],
  ["identity", null],
  ["identity;q=0", null],
  ["identity;q=0, gzip;q=0.5", "gzip"],
  ["identity;q=0, *;q=0", null],
];
for (const [header, want] of cases) {
  assert.equal(selectEncoding(header), want, JSON.stringify(header));
}

assert.equal(
  escapeInitJson('{"t":"</script><!-- a&b \u2028\u2029 é"}'),
  '{"t":"\\u003c/script\\u003e\\u003c!-- a\\u0026b \\u2028\\u2029 é"}'
);
"#;
    run_node_script("v07_accept_encoding_selection", script);
}

#[test]
fn v07_wire_snapshots() {
    let bundle = build_screenplay_bundle("v07_wire");
    let script = format!(
        "{SCREENPLAY_HOST_JS}{}",
        r#"
import assert from "node:assert/strict";

const clientMod = await load("client.mjs");
async function get(url, accept) {
  const headers = { cookie: aliceCookie };
  if (accept) headers.accept = accept;
  return server.handleRequest({ method: "GET", url, headers, body: Buffer.alloc(0) });
}
const initOf = (html) => /<script id="__noon_init" type="application\/json">([\s\S]*?)<\/script>/.exec(html)[1];

// Snapshot body: schema-addressed columns, no table tags, each row id once.
const scriptPath = `/scripts/${demo.script}`;
const snap = await get(scriptPath, "application/vnd.noon+json");
assert.equal(snap.status, 200);
assert.ok(!snap.body.includes("__noon_table"), snap.body);
const parsed = JSON.parse(snap.body);
assert.deepEqual(Object.keys(parsed), ["status", "schema_version", "route", "path", "params", "viewer", "slices"]);
const slicesText = JSON.stringify(parsed.slices);
for (const id of [demo.script, demo.b1, demo.b2]) {
  assert.equal(slicesText.split(JSON.stringify(id)).length - 1, 1, `${id} in ${slicesText}`);
}

// The SSR init payload of the same route is the same object.
const page = await get(scriptPath, null);
assert.equal(page.status, 200);
assert.equal(initOf(page.body), snap.body);

// The client store builds its rows from the columns by slice number.
const store = clientMod.createStore();
store.applyWireSnapshot(parsed);
const b2 = host.sql.raw.get("SELECT id, order_key, kind, text FROM block WHERE id = ?", [demo.b2]);
assert.deepEqual(store.getRow("Block", demo.b2), { ...b2 });
assert.equal(store.getRow("Screenplay", demo.script).has_Archived, false);
assert.deepEqual(store.getViewer(), { id: demo.alice, email: "alice@example.com", display_name: "Alice" });

// An SSR page whose route load is not found carries route, path, and params only.
const missingPath = "/scripts/00000000-0000-0000-0000-000000000000";
const missing = await get(missingPath, null);
assert.equal(missing.status, 404);
const notFound = initOf(missing.body);
const missingSnap = await get(missingPath, "application/vnd.noon+json");
assert.equal(missingSnap.body, '{"status":"not_found"}');

// Strings: only `"`, `\`, and U+0000-U+001F are escaped, with the short forms where JSON has them.
const short = { 0x22: '\\"', 0x5c: "\\\\", 0x08: "\\b", 0x09: "\\t", 0x0a: "\\n", 0x0c: "\\f", 0x0d: "\\r" };
const expectEscape = (cu) =>
  short[cu] ?? (cu < 0x20 ? "\\u00" + cu.toString(16).padStart(2, "0") : String.fromCharCode(cu));
for (let cu = 0; cu <= 0xffff; cu++) {
  if (cu >= 0xd800 && cu <= 0xdfff) continue;
  assert.equal(JSON.stringify(String.fromCharCode(cu)), `"${expectEscape(cu)}"`, `U+${cu.toString(16)}`);
}
assert.equal(JSON.stringify("\u{1F3AC}"), '"\u{1F3AC}"');
const { snapshotJson } = await load("core.mjs");
const oddSnap = structuredClone(app.loadRouteSnapshot(host, app.resolveViewer(host, { tokenHash: host.crypto.sha256Hex(aliceToken) }), app.matchRoute(scriptPath)));
oddSnap.slices[1][3][1] = "\u0000\b\u001f\"\\/é";
const odd = snapshotJson(app.schemaVersion, scriptPath, oddSnap);
assert.ok(odd.includes(',"\\u0000\\b\\u001f\\"\\\\/é"]]]}'), odd);

process.stdout.write(snap.body + "\n" + notFound + "\n");
"#
    );
    let out = Command::new(node_bin())
        .args([
            "--input-type=module",
            "-e",
            &script,
            bundle.to_str().unwrap(),
        ])
        .env_remove("LD_LIBRARY_PATH")
        .output()
        .expect("run v07_wire_snapshots in node");
    let _ = std::fs::remove_dir_all(&bundle);
    assert!(
        out.status.success(),
        "v07_wire_snapshots failed:\n{}\n{}",
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr)
    );
    let text = String::from_utf8(out.stdout).unwrap();
    let mut lines = text.lines();
    let snapshot = lines.next().unwrap();
    let not_found = lines.next().unwrap();
    assert_golden(
        Path::new("tests/wire/screenplay_script.json"),
        &format!("{snapshot}\n"),
    );
    assert_golden(
        Path::new("tests/wire/screenplay_not_found.json"),
        &format!("{not_found}\n"),
    );
}

/// Frame application per slice instance: `u`, `r`, `all`, `n`, and `viewer`;
/// a table keeps a row while any slice instance holds it.
#[test]
fn v07_client_store_frames() {
    let script = r#"
import assert from "node:assert/strict";
import { ClientStore } from "./runtime/client_store.mjs";

const row = (c, i) => ({ id: c[0][i], text: c[1][i] });
const wire = {
  R: [
    { table: "Block", cols: ["id", "text"], row },
    { table: "Block", cols: ["id", "text"], row },
    { table: "Block", cols: [], count: (params) => ["Blocks", params.x].join(":") },
  ],
};
const store = new ClientStore({}, wire, (v) => (v === null ? null : { id: v[0], name: v[1] }));
let flushes = 0;
store.onFlush = () => (flushes += 1);
store.applyWireSnapshot({
  status: "ok",
  route: "R",
  params: { x: "p" },
  viewer: ["u1", "Ann"],
  slices: [[["b1"], ["one"]], [["b1", "b2"], ["one", "two"]], 2],
});
assert.equal(flushes, 1);
assert.deepEqual(store.getRows("Block").map((r) => r.id), ["b1", "b2"]);
assert.equal(store.getAggregate("Blocks:p"), 2);
assert.deepEqual(store.getViewer(), { id: "u1", name: "Ann" });

// Two slice instances hold b1; removing it from one keeps it in the table and the other.
store.applyBatch([{ frames: [{ s: 1, k: null, r: ["b1"] }] }]);
assert.equal(store.instances.get(1).rows.has("b1"), false);
assert.equal(store.instances.get(2).rows.has("b1"), true);
assert.deepEqual(store.getRow("Block", "b1"), { id: "b1", text: "one" });
store.applyBatch([{ frames: [{ s: 2, k: "p", r: ["b1"] }] }]);
assert.equal(store.getRow("Block", "b1"), null);
assert.deepEqual(store.getRows("Block").map((r) => r.id), ["b2"]);

// `u` upserts by id, `n` sets a count, `viewer` replaces the viewer, and one
// batch of several frame sets flushes once.
flushes = 0;
store.applyBatch([
  { frames: [{ s: 2, k: "p", u: [["b2", "b3"], ["TWO", "three"]] }] },
  { frames: [{ s: 3, k: "p", n: 3 }], viewer: ["u1", "Annie"] },
]);
assert.equal(flushes, 1);
assert.deepEqual(store.getRow("Block", "b2"), { id: "b2", text: "TWO" });
assert.deepEqual(store.getRow("Block", "b3"), { id: "b3", text: "three" });
assert.equal(store.getAggregate("Blocks:p"), 3);
assert.deepEqual(store.getViewer(), { id: "u1", name: "Annie" });

// `all` replaces the instance's rows.
store.applyBatch([{ frames: [{ s: 2, k: "p", all: [["b9"], ["nine"]] }] }]);
assert.deepEqual(store.getRows("Block").map((r) => r.id), ["b9"]);

// Table changes reach relational derives as row deltas.
const node = store.evalRelationalDerive("All", JSON.stringify(["All"]), {
  sourceTable: "Block",
  matches: () => true,
  compare: (a, b) => (a.id < b.id ? -1 : a.id > b.id ? 1 : 0),
  computeFull: (s) => s.getRows("Block"),
});
assert.deepEqual(node.map((r) => r.id), ["b9"]);
store.resetStepStats();
store.applyBatch([{ frames: [{ s: 1, k: null, u: [["b0"], ["zero"]] }] }]);
assert.deepEqual(store.evalRelationalDerive("All", JSON.stringify(["All"]), {}).map((r) => r.id), ["b0", "b9"]);
assert.deepEqual(store.getDeriveStats("All"), { recomputations: 1, deltas: 1 });

// `route: "not_found"` is reported to the caller.
assert.equal(store.applyBatch([{ route: "not_found" }]).notFound, true);
"#;
    run_node_script("v07_client_store_frames", script);
}

/// The client request queue: issue order with one request in flight, `run`
/// returning at once, held frame sets applied in one batch when the queue
/// drains, `call` resolution, `navigate` discarding held frames, and the
/// snapshot loads that follow `resync` and `session_changed`.
#[test]
fn v07_client_request_queue() {
    let script = r#"
import assert from "node:assert/strict";
import { ClientStore, ClientSession } from "./runtime/client_store.mjs";

const CANCEL = Symbol("cancel");
const row = (c, i) => ({ id: c[0][i], text: c[1][i] });
const wire = { R: [{ table: "Block", cols: ["id", "text"], row }] };
const snap = (rows) => ({
  status: "ok",
  route: "R",
  params: {},
  viewer: null,
  slices: [[rows.map((r) => r[0]), rows.map((r) => r[1])]],
});
const frame = (id, text) => ({ status: "ok", frames: [{ s: 1, k: null, u: [[id], [text]] }] });
const tick = () => new Promise((r) => setImmediate(r));

function setup() {
  const store = new ClientStore({}, wire, (v) => v);
  store.applyWireSnapshot(snap([["b1", "one"]]));
  const log = [];
  const replies = [];
  const reply = () => new Promise((resolve) => replies.push(resolve));
  const transport = {
    mutate: (m) => (log.push(["mutate", m.mutation, m.mutation_id, m.path]), reply()),
    action: (a) => (log.push(["action", a.action, a.path]), reply()),
    snapshot: (path) => (log.push(["snapshot", path]), reply()),
    navigate: async (path) => (log.push(["navigate", path]), { status: "ok", redirects: [] }),
    notFound: () => log.push(["notFound"]),
  };
  let ids = 0;
  const session = new ClientSession(store, transport, {
    cancel: CANCEL,
    schemaVersion: "v",
    path: null,
    newClientId: () => `c${++ids}`,
  });
  let flushes = 0;
  store.onFlush = () => (flushes += 1);
  // Serves the next request and answers it with `data`.
  async function answer(data) {
    const serving = session.serveNext();
    await tick();
    assert.equal(replies.length, 1, "one request in flight");
    assert.equal(await session.serveNext(), false, "nothing else is sent while a request is in flight");
    replies.shift()(data);
    assert.equal(await serving, true);
    await tick();
  }
  return { store, session, log, answer, flushes: () => flushes };
}

{
  // `run` returns at once; requests go out in issue order with the current path.
  const { store, session, log, answer, flushes } = setup();
  assert.equal(session.run("A", {}), undefined);
  session.path = "/r";
  session.run("B", {});
  assert.deepEqual(log, []);
  await answer(frame("b1", "A"));
  // B is still queued, so A's frames are held.
  assert.equal(store.getRow("Block", "b1").text, "one");
  assert.equal(flushes(), 0);
  await answer(frame("b2", "B"));
  // The queue drained: both frame sets apply, in arrival order, in one batch.
  assert.equal(flushes(), 1);
  assert.equal(store.getRow("Block", "b1").text, "A");
  assert.equal(store.getRow("Block", "b2").text, "B");
  assert.deepEqual(log, [["mutate", "A", 1, "/r"], ["mutate", "B", 2, "/r"]]);
  assert.equal(await session.serveNext(), false);
}

{
  // `call` resolves at once when nothing else is queued.
  const { store, session, answer } = setup();
  let value = null;
  const p = session.call("X", {}).then((v) => (value = v));
  assert.equal(store.isActionPending("X"), true);
  await answer({ status: "ok", value: 7, frames: [{ s: 1, k: null, u: [["b1"], ["X"]] }] });
  await p;
  assert.equal(value, 7);
  assert.equal(store.isActionPending("X"), false);
  assert.equal(store.getRow("Block", "b1").text, "X");
}

{
  // A `call` with a request queued behind it resolves when the queue drains,
  // and code after it sees the action's writes.
  const { store, session, answer } = setup();
  let seen = null;
  const p = session.call("X", {}).then(() => (seen = store.getRow("Block", "b1").text));
  session.run("B", {});
  await answer({ status: "ok", value: null, frames: [{ s: 1, k: null, u: [["b1"], ["X"]] }] });
  assert.equal(seen, null);
  assert.equal(store.isActionPending("X"), true);
  assert.equal(store.getRow("Block", "b1").text, "one");
  await answer(frame("b2", "B"));
  await p;
  assert.equal(seen, "X");
  assert.equal(store.isActionPending("X"), false);
}

{
  // A failed action rejects its call with the cancel value.
  const { store, session, answer } = setup();
  const p = session.call("X", {});
  p.catch(() => {});
  await answer({ status: "denied" });
  await assert.rejects(p, (e) => e === CANCEL);
  assert.equal(store.isActionPending("X"), false);
}

{
  // `navigate` runs after earlier replies and discards held frames; a call
  // waiting on them is canceled.
  const { store, session, log, answer } = setup();
  session.run("A", {});
  const p = session.call("X", {});
  p.catch(() => {});
  session.navigate("/next");
  session.run("C", {});
  await answer(frame("b1", "A"));
  await answer({ status: "ok", value: 1, frames: [{ s: 1, k: null, u: [["b1"], ["X"]] }] });
  assert.equal(await session.serveNext(), true);
  await assert.rejects(p, (e) => e === CANCEL);
  assert.equal(store.isActionPending("X"), false);
  assert.equal(store.getRow("Block", "b1").text, "one");
  // Requests queued after the navigation still go out, in order.
  await answer(frame("b3", "C"));
  assert.deepEqual(
    log.map((e) => e[0] + ":" + e[1]),
    ["mutate:A", "action:X", "navigate:/next", "mutate:C"]
  );
}

{
  // `resync` queues a snapshot load of the current route.
  const { store, session, log, answer } = setup();
  session.path = "/r";
  session.run("A", {});
  await answer({ status: "ok", idempotent: true, resync: true });
  assert.equal(session.queue.length, 1);
  await answer(snap([["b1", "fresh"]]));
  assert.equal(store.getRow("Block", "b1").text, "fresh");
  assert.deepEqual(log.map((e) => e[0]), ["mutate", "snapshot"]);
}

{
  // `session_changed` resets the store, rotates the client id, and queues a
  // snapshot load, which a navigation queued behind it makes unnecessary.
  const { store, session, log, answer } = setup();
  session.path = "/r";
  store.addLocalTag("T", "b1");
  const p = session.call("Login", {}).then(() => session.navigate("/home"));
  await answer({ status: "ok", value: null, session_changed: true });
  await p;
  assert.equal(store.getRow("Block", "b1"), null);
  assert.equal(store.hasLocalTag("T", "b1"), false);
  assert.equal(session.clientId, "c2");
  assert.equal(session.nextMutationId, 1);
  assert.deepEqual(session.queue.map((i) => i.kind), ["snapshot", "navigate"]);
  assert.equal(await session.serveNext(), true);
  assert.equal(await session.serveNext(), true);
  assert.deepEqual(log.map((e) => e[0]), ["action", "navigate"]);
}

{
  // A snapshot load that finds no route mounts the `not_found` block.
  const { session, log, answer } = setup();
  session.path = "/r";
  session.loadSnapshot();
  await answer({ status: "not_found" });
  assert.deepEqual(log.map((e) => e[0]), ["snapshot", "notFound"]);
}
"#;
    run_node_script("v07_client_request_queue", script);
}

/// Mutation and server action replies carry row deltas for the writer's
/// route: the `UpdateBlockText` keystroke reply is the exact 173 bytes of
/// the wire format, `SplitBlock` at the end of a block sends only the new
/// block, and `CreateScreenplay` on `/` re-runs the policy-joined slice.
#[test]
fn v07_reply_frames() {
    let script = r#"seed 12
clock 1700000000000
run_seed DemoScreenplay as demo
client alice as $demo.alice
client home as $demo.alice
connect alice /scripts/$demo.script
input alice textarea[aria-label="Block $demo.b2"] "Sunlight hits the counter."
reply alice
mutate alice SplitBlock {"block": "$demo.b1", "offset": 15, "new_id": "0190f000-0000-7000-8000-0000000000a1", "new_order_key": "a0V"}
reply alice
mutate alice ArchiveScreenplay {"script": "$demo.script"}
reply alice
connect home /
action home CreateScreenplay {"title": "Second"}
assert requests home == 1
reply home
"#;
    let (mut child, drive_tmp) = spawn_noon_bundle(
        ["drive", "examples/screenplay.noon", "-"],
        Stdio::piped(),
        Stdio::piped(),
        Stdio::piped(),
    );
    {
        use std::io::Write;
        child
            .stdin
            .take()
            .unwrap()
            .write_all(script.as_bytes())
            .unwrap();
    }
    let out = child.wait_with_output().unwrap();
    drive_tmp.assert_empty("v07_delta_reply_frames noon drive -");
    let stdout = String::from_utf8_lossy(&out.stdout);
    assert!(
        out.status.success(),
        "drive failed:\n{stdout}\n{}",
        String::from_utf8_lossy(&out.stderr)
    );
    let replies: Vec<&str> = stdout
        .lines()
        .filter_map(|l| l.split_once(": ").filter(|(h, _)| h.starts_with("reply ")))
        .map(|(_, body)| body)
        .collect();
    assert_eq!(replies.len(), 4, "{stdout}");
    let keystroke = r#"{"status":"ok","frames":[{"s":2,"k":"ac5252e2-d818-5f84-9a77-c21b5d0513e4","u":[["59fa3ea6-12ed-54ee-964f-e113731ca7fe"],["a1"],["Action"],["Sunlight hits the counter."]]}]}"#;
    assert_eq!(replies[0], keystroke);
    assert_eq!(replies[0].len(), 173);
    // The split block's text is unchanged on the wire, so only the new block is upserted.
    assert_eq!(
        replies[1],
        r#"{"status":"ok","frames":[{"s":2,"k":"ac5252e2-d818-5f84-9a77-c21b5d0513e4","u":[["0190f000-0000-7000-8000-0000000000a1"],["a0V"],["Action"],[""]]}]}"#
    );
    // The tag write is the screenplay row's change with its presence flag.
    assert_eq!(
        replies[2],
        r#"{"status":"ok","frames":[{"s":1,"k":"ac5252e2-d818-5f84-9a77-c21b5d0513e4","u":[["ac5252e2-d818-5f84-9a77-c21b5d0513e4"],["High Noon"],[1700000000000],[true]]}]}"#
    );
    // The Membership write re-runs the policy-joined `Screenplay` slice of `/`.
    let create = replies[3];
    assert!(
        create.starts_with(r#"{"status":"ok","value":{"__tag":"Ok","value":{"id":""#),
        "{create}"
    );
    let (_, frames) = create.split_once(r#","frames":"#).expect("frames");
    assert!(
        frames.starts_with(r#"[{"s":1,"k":null,"all":[["#),
        "{frames}"
    );
    assert!(
        frames.contains(r#"["Second","High Noon"]"#)
            || frames.contains(r#"["High Noon","Second"]"#),
        "{frames}"
    );
}

/// `SimDOM` events: bubbling innermost first with `currentTarget` per node,
/// `focus` at the target only, `focusin` bubbling, `submit` default
/// prevention, and `insertBefore` of a connected node as one counted move.
#[test]
fn v07_sim_dom_events() {
    let script = r#"
import assert from "node:assert/strict";
import {
  createSimDocument,
  parseHtmlFragment,
  AT_TARGET,
  BUBBLING_PHASE,
} from "./runtime/sim_dom.mjs";

const doc = createSimDocument();
doc.body.appendChild(
  parseHtmlFragment(
    '<main><form><div><button type="submit">Go</button><textarea></textarea></div></form><p>x</p></main>',
    doc
  )
);
const main = doc.body.childNodes[0];
const form = main.childNodes[0];
const div = form.childNodes[0];
const button = div.childNodes[0];
const textarea = div.childNodes[1];
const p = main.childNodes[1];
const name = (n) => n.tagName;

// Bubbling types visit the target, then each ancestor up to `body`,
// innermost first, with `currentTarget` per node and `target` the inner element.
const seen = [];
const record = (label) => (ev) => {
  seen.push([label, ev.type, name(ev.target), name(ev.currentTarget), ev.eventPhase]);
};
for (const node of [doc.body, main, form, div, textarea]) {
  for (const type of ["input", "focus", "focusin", "click"]) {
    node.addEventListener(type, record(name(node)));
  }
}
const inputRes = await textarea.dispatchEvent("input");
await inputRes.handlersSettled;
assert.equal(inputRes.defaultPrevented, false);
assert.deepEqual(seen, [
  ["TEXTAREA", "input", "TEXTAREA", "TEXTAREA", AT_TARGET],
  ["DIV", "input", "TEXTAREA", "DIV", BUBBLING_PHASE],
  ["FORM", "input", "TEXTAREA", "FORM", BUBBLING_PHASE],
  ["MAIN", "input", "TEXTAREA", "MAIN", BUBBLING_PHASE],
  ["BODY", "input", "TEXTAREA", "BODY", BUBBLING_PHASE],
]);

// `focus` runs at the target only; `focusin` bubbles.
seen.length = 0;
const focusRes = await textarea.dispatchEvent("focus");
await focusRes.handlersSettled;
assert.deepEqual(seen, [["TEXTAREA", "focus", "TEXTAREA", "TEXTAREA", AT_TARGET]]);
seen.length = 0;
const focusinRes = await textarea.dispatchEvent("focusin");
await focusinRes.handlersSettled;
assert.deepEqual(
  seen.map((s) => s[0]),
  ["TEXTAREA", "DIV", "FORM", "MAIN", "BODY"]
);
assert.ok(seen.every((s) => s[1] === "focusin" && s[2] === "TEXTAREA"));

// Focusing as the user dispatches `focus` and then `focusin`.
seen.length = 0;
const userFocus = await textarea.focusAsUser();
await userFocus.handlersSettled;
assert.deepEqual(
  seen.map((s) => `${s[0]}:${s[1]}`),
  [
    "TEXTAREA:focus",
    "TEXTAREA:focusin",
    "DIV:focusin",
    "FORM:focusin",
    "MAIN:focusin",
    "BODY:focusin",
  ]
);

// A listener on an ancestor sees `target` as the inner element, and
// `currentTarget` is null after dispatch.
seen.length = 0;
let afterDispatch;
main.addEventListener("click", (ev) => {
  afterDispatch = ev;
});
const clickRes = await button.dispatchEvent("click");
await clickRes.handlersSettled;
assert.equal(afterDispatch.target, button);
assert.equal(afterDispatch.currentTarget, null);
assert.equal(clickRes.event, afterDispatch);
assert.equal(clickRes.defaultPrevented, false);
assert.deepEqual(
  seen.map((s) => `${s[0]}:${s[2]}`),
  ["DIV:BUTTON", "FORM:BUTTON", "MAIN:BUTTON", "BODY:BUTTON"]
);

// `submit` bubbles, `preventDefault()` marks `defaultPrevented`, and dispatch
// returns `{ event, defaultPrevented, handlersSettled }` without waiting for
// suspended async listeners.
const order = [];
let release;
const gate = new Promise((r) => (release = r));
form.addEventListener("submit", async (ev) => {
  ev.preventDefault();
  order.push("form start");
  await gate;
  order.push("form end");
});
main.addEventListener("submit", (ev) => {
  order.push(`main ${ev.defaultPrevented} ${name(ev.target)}`);
});
const subRes = await form.dispatchEvent("submit");
assert.equal(subRes.defaultPrevented, true);
assert.deepEqual(order, ["form start", "main true FORM"]);
release();
await subRes.handlersSettled;
assert.deepEqual(order, ["form start", "main true FORM", "form end"]);

// A click on a `submit` button submits its form (and since `gate` is already
// resolved, the inter-listener microtask checkpoint flushes `form end` before
// `main`'s listener starts); preventing the click's default skips submit.
order.length = 0;
const submitClick = await button.dispatchEvent("click");
await submitClick.handlersSettled;
assert.equal(submitClick.defaultPrevented, false);
assert.deepEqual(order, ["form start", "form end", "main true FORM"]);
order.length = 0;
button.addEventListener("click", (ev) => ev.preventDefault());
const preventedClick = await button.dispatchEvent("click");
await preventedClick.handlersSettled;
assert.equal(preventedClick.defaultPrevented, true);
assert.deepEqual(order, []);

// A disabled button dispatches no `click`.
seen.length = 0;
button.disabled = true;
const disabledClick = await button.dispatchEvent("click");
await disabledClick.handlersSettled;
assert.deepEqual(seen, []);

// A listener that throws does not stop the walk; the rejection surfaces on `handlersSettled`.
const other = doc.createElement("span");
p.appendChild(other);
const hits = [];
other.addEventListener("click", () => {
  throw new Error("boom");
});
p.addEventListener("click", () => hits.push("P"));
const errRes = await other.dispatchEvent("click");
assert.deepEqual(hits, ["P"]);
await assert.rejects(errRes.handlersSettled, /boom/);

// Nodes keep their identity: `insertBefore` of a connected node moves it
// and counts one operation; inserting a node before itself leaves it in
// place; a reference node that is not a child is an error.
const list = doc.createElement("ul");
const items = ["a", "b", "c"].map((t) => {
  const li = doc.createElement("li");
  li.appendChild(doc.createTextNode(t));
  list.appendChild(li);
  return li;
});
doc.body.appendChild(list);
const [a, b, c] = items;
let before = doc.domOps;
list.insertBefore(c, a);
assert.equal(doc.domOps - before, 1);
assert.deepEqual(list.childNodes, [c, a, b]);
assert.equal(c.parentNode, list);
list.insertBefore(a, a);
assert.deepEqual(list.childNodes, [c, a, b]);
before = doc.domOps;
p.insertBefore(b, null);
assert.equal(doc.domOps - before, 1);
assert.deepEqual(list.childNodes, [c, a]);
assert.equal(b.parentNode, p);
assert.throws(() => list.insertBefore(a, b), /reference node is not a child/);

// Events bubble from a moved node through its new ancestors.
const path = [];
for (const node of [list, p, main, doc.body]) {
  node.addEventListener("input", (ev) => path.push(name(ev.currentTarget)));
}
const movedRes = await b.dispatchEvent("input");
await movedRes.handlersSettled;
assert.deepEqual(path, ["P", "MAIN", "BODY"]);
"#;
    run_node_script("v07_sim_dom_events", script);
}

/// Spec 0009 `SimDOM` WHATWG event dispatch, focus model, DOM helpers, and
/// bracket/quote-aware `click ... with <Mods>` / `focus` drive checks.
#[test]
fn v10_sim_dom_events() {
    let script = r#"
import assert from "node:assert/strict";
import {
  createSimDocument,
  parseHtmlFragment,
  serializeSimDOM,
  AT_TARGET,
  BUBBLING_PHASE,
} from "./runtime/sim_dom.mjs";

// 1. Propagation path includes `document`; `addEventListener`/`removeEventListener` on both.
{
  const doc = createSimDocument();
  doc.body.appendChild(parseHtmlFragment('<section><div><button>Go</button></div></section>', doc));
  const section = doc.body.childNodes[0];
  const div = section.childNodes[0];
  const btn = div.childNodes[0];

  const log = [];
  const label = (n) => (n.nodeType === 9 ? "DOCUMENT" : n.tagName);
  const onBtn = (ev) => log.push([label(ev.currentTarget), ev.eventPhase]);
  const onDiv = (ev) => log.push([label(ev.currentTarget), ev.eventPhase]);
  const onSec = (ev) => log.push([label(ev.currentTarget), ev.eventPhase]);
  const onBody = (ev) => log.push([label(ev.currentTarget), ev.eventPhase]);
  const onDoc = (ev) => log.push([label(ev.currentTarget), ev.eventPhase]);

  btn.addEventListener("click", onBtn);
  div.addEventListener("click", onDiv);
  section.addEventListener("click", onSec);
  doc.body.addEventListener("click", onBody);
  doc.addEventListener("click", onDoc);

  const res1 = await btn.dispatchEvent("click");
  await res1.handlersSettled;
  assert.deepEqual(log, [
    ["BUTTON", AT_TARGET],
    ["DIV", BUBBLING_PHASE],
    ["SECTION", BUBBLING_PHASE],
    ["BODY", BUBBLING_PHASE],
    ["DOCUMENT", BUBBLING_PHASE],
  ]);

  // removeEventListener on both SimElement and SimDocument.
  div.removeEventListener("click", onDiv);
  doc.removeEventListener("click", onDoc);
  log.length = 0;
  const res2 = await btn.dispatchEvent("click");
  await res2.handlersSettled;
  assert.deepEqual(log, [
    ["BUTTON", AT_TARGET],
    ["SECTION", BUBBLING_PHASE],
    ["BODY", BUBBLING_PHASE],
  ]);
}

// 2. `cancelable` flag and `preventDefault()` no-op on non-cancelable events.
{
  const doc = createSimDocument();
  const input = doc.createElement("input");
  doc.body.appendChild(input);

  for (const type of ["input", "change", "focus", "focusin", "close"]) {
    let sawCancelable = null;
    const fn = (ev) => {
      sawCancelable = ev.cancelable;
      ev.preventDefault();
    };
    input.addEventListener(type, fn);
    const res = await input.dispatchEvent(type);
    await res.handlersSettled;
    input.removeEventListener(type, fn);
    assert.equal(sawCancelable, false, `${type} must not be cancelable`);
    assert.equal(res.defaultPrevented, false, `preventDefault on ${type} must be a no-op`);
    assert.equal(res.event.defaultPrevented, false);
  }

  for (const type of ["click", "keydown", "submit"]) {
    let sawCancelable = null;
    const fn = (ev) => {
      sawCancelable = ev.cancelable;
      ev.preventDefault();
    };
    input.addEventListener(type, fn);
    const res = await input.dispatchEvent(type);
    await res.handlersSettled;
    input.removeEventListener(type, fn);
    assert.equal(sawCancelable, true, `${type} must be cancelable`);
    assert.equal(res.defaultPrevented, true, `preventDefault on ${type} must cancel default`);
  }

  // `cancel` respects init.cancelable.
  const onCancel = (ev) => ev.preventDefault();
  input.addEventListener("cancel", onCancel);
  const nonCancelable = await input.dispatchEvent("cancel", { cancelable: false });
  assert.equal(nonCancelable.event.cancelable, false);
  assert.equal(nonCancelable.defaultPrevented, false);
  const cancelable = await input.dispatchEvent("cancel", { cancelable: true });
  assert.equal(cancelable.event.cancelable, true);
  assert.equal(cancelable.defaultPrevented, true);
}

// 3. `stopPropagation()` at target, ancestor, and body stops later nodes while
//    running remaining listeners on the current node.
for (const stopAt of ["target", "ancestor", "body"]) {
  const doc = createSimDocument();
  doc.body.appendChild(parseHtmlFragment("<div><button>Hit</button></div>", doc));
  const div = doc.body.childNodes[0];
  const btn = div.childNodes[0];
  const log = [];

  btn.addEventListener("click", (ev) => {
    log.push("btn-1");
    if (stopAt === "target") ev.stopPropagation();
  });
  btn.addEventListener("click", () => log.push("btn-2"));
  div.addEventListener("click", (ev) => {
    log.push("div-1");
    if (stopAt === "ancestor") ev.stopPropagation();
  });
  div.addEventListener("click", () => log.push("div-2"));
  doc.body.addEventListener("click", (ev) => {
    log.push("body-1");
    if (stopAt === "body") ev.stopPropagation();
  });
  doc.body.addEventListener("click", () => log.push("body-2"));
  doc.addEventListener("click", () => log.push("doc-1"));

  const res = await btn.dispatchEvent("click");
  await res.handlersSettled;

  if (stopAt === "target") {
    assert.deepEqual(log, ["btn-1", "btn-2"]);
  } else if (stopAt === "ancestor") {
    assert.deepEqual(log, ["btn-1", "btn-2", "div-1", "div-2"]);
  } else {
    assert.deepEqual(log, ["btn-1", "btn-2", "div-1", "div-2", "body-1", "body-2"]);
  }
}

// 4. Snapshotted path when a listener removes an ancestor node mid-dispatch.
{
  const doc = createSimDocument();
  doc.body.appendChild(parseHtmlFragment("<section><div><button>X</button></div></section>", doc));
  const section = doc.body.childNodes[0];
  const div = section.childNodes[0];
  const btn = div.childNodes[0];
  const visited = [];

  btn.addEventListener("click", () => {
    visited.push("BUTTON");
    section.remove();
    assert.equal(btn.isConnected, false);
  });
  div.addEventListener("click", () => visited.push("DIV"));
  section.addEventListener("click", () => visited.push("SECTION"));
  doc.body.addEventListener("click", () => visited.push("BODY"));
  doc.addEventListener("click", () => visited.push("DOCUMENT"));

  const res = await btn.dispatchEvent("click");
  await res.handlersSettled;
  assert.deepEqual(visited, ["BUTTON", "DIV", "SECTION", "BODY", "DOCUMENT"]);
}

// 5. Inter-listener microtask checkpoint order: two async listeners that each
//    `await Promise.resolve()` once flush their post-await continuation before
//    the next listener starts.
{
  const doc = createSimDocument();
  const btn = doc.createElement("button");
  doc.body.appendChild(btn);
  const steps = [];

  btn.addEventListener("click", async () => {
    steps.push("L1-before");
    await Promise.resolve();
    steps.push("L1-after");
  });
  doc.body.addEventListener("click", async () => {
    steps.push("L2-before");
    await Promise.resolve();
    steps.push("L2-after");
  });

  const res = await btn.dispatchEvent("click");
  await res.handlersSettled;
  assert.deepEqual(steps, ["L1-before", "L1-after", "L2-before", "L2-after"]);
}

// 6. `{ event, defaultPrevented, handlersSettled }` returns immediately after
//    propagation + default action even when an async listener awaits an external
//    unresolved promise, and `handlersSettled` resolves/rejects when that settles.
{
  const doc = createSimDocument();
  const btn = doc.createElement("button");
  doc.body.appendChild(btn);

  let releaseOk;
  const gateOk = new Promise((r) => (releaseOk = r));
  let doneOk = false;
  const okListener = async () => {
    await gateOk;
    doneOk = true;
  };
  btn.addEventListener("click", okListener);

  const resOk = await btn.dispatchEvent("click");
  assert.equal(doneOk, false, "dispatchEvent must not block on external promise");
  assert.equal(resOk.defaultPrevented, false);
  releaseOk();
  await resOk.handlersSettled;
  assert.equal(doneOk, true);
  btn.removeEventListener("click", okListener);

  let rejectErr;
  const gateErr = new Promise((_, rej) => (rejectErr = rej));
  btn.addEventListener("click", async () => {
    await gateErr;
  });
  const resErr = await btn.dispatchEvent("click");
  rejectErr(new Error("async boom"));
  await assert.rejects(resErr.handlersSettled, /async boom/);
}

// 7. Uppercase `tagName`, lowercase serialization, `contains()`, `querySelectorAll(tag)`,
//    `isConnected`, and `input`/`textarea` selection APIs.
{
  const doc = createSimDocument();
  doc.body.appendChild(
    parseHtmlFragment('<section><p>one</p><div><p>two</p></div><input value="hello" /><textarea>world</textarea></section>', doc)
  );
  const section = doc.body.childNodes[0];
  const ps = section.querySelectorAll("p");
  assert.equal(section.tagName, "SECTION");
  assert.equal(ps.length, 2);
  assert.equal(ps[0].tagName, "P");
  assert.equal(ps[0].textContent, "one");
  assert.equal(ps[1].textContent, "two");
  assert.equal(doc.querySelectorAll("p").length, 2);

  const snap = serializeSimDOM(doc.body);
  assert.ok(snap.includes("<section>") && snap.includes("<p>one</p>"), snap);

  assert.equal(doc.contains(doc), true);
  assert.equal(doc.contains(ps[1]), true);
  assert.equal(section.contains(ps[1]), true);
  assert.equal(ps[1].contains(section), false);
  assert.equal(ps[1].isConnected, true);

  const detached = doc.createElement("div");
  assert.equal(detached.tagName, "DIV");
  assert.equal(detached.isConnected, false);
  assert.equal(doc.contains(detached), false);

  const inp = doc.querySelector("input");
  const ta = doc.querySelector("textarea");
  assert.equal(inp.selectionStart, 5);
  assert.equal(inp.selectionEnd, 5);
  assert.equal(inp.selectionDirection, "none");
  inp.setSelectionRange(1, 4, "forward");
  assert.equal(inp.selectionStart, 1);
  assert.equal(inp.selectionEnd, 4);
  assert.equal(inp.selectionDirection, "forward");
  inp.setSelectionRange(4, 2, "backward");
  assert.equal(inp.selectionStart, 2);
  assert.equal(inp.selectionEnd, 2);
  assert.equal(inp.selectionDirection, "backward");

  ta.value = "abc";
  assert.equal(ta.selectionStart, 3);
  assert.equal(ta.selectionEnd, 3);
  ta.setSelectionRange(0, 2, "forward");
  assert.equal(ta.selectionStart, 0);
  assert.equal(ta.selectionEnd, 2);
  assert.equal(ta.selectionDirection, "forward");

  assert.equal(ps[0].selectionStart, undefined);
  assert.equal(ps[0].selectionEnd, undefined);
  assert.equal(ps[0].selectionDirection, undefined);
}

// 8. `focus()` already-focused no-op, `focus` then `focusin`, and `activeElement`
//    fallback to `body` when removed, disabled, inert, or when `<a>` loses `href`.
{
  const doc = createSimDocument();
  doc.body.appendChild(
    parseHtmlFragment('<div><button>Btn</button><a href="/ok">Link</a><p>Plain</p></div>', doc)
  );
  const div = doc.body.childNodes[0];
  const btn = div.childNodes[0];
  const link = div.childNodes[1];
  const p = div.childNodes[2];

  assert.equal(doc.activeElement, doc.body);

  const events = [];
  btn.addEventListener("focus", () => events.push("btn:focus"));
  btn.addEventListener("focusin", () => events.push("btn:focusin"));
  div.addEventListener("focus", () => events.push("div:focus"));
  div.addEventListener("focusin", () => events.push("div:focusin"));
  doc.addEventListener("focusin", () => events.push("doc:focusin"));

  const f1 = await btn.focus();
  await f1.handlersSettled;
  assert.equal(f1.focused, true);
  assert.equal(doc.activeElement, btn);
  assert.deepEqual(events, ["btn:focus", "btn:focusin", "div:focusin", "doc:focusin"]);

  // Focusing the already-focused element is a no-op (no events re-fired).
  events.length = 0;
  const f2 = await btn.focus();
  await f2.handlersSettled;
  assert.equal(f2.focused, false);
  assert.deepEqual(events, []);

  // Non-focusable `<p>` does not take focus.
  const fp = await p.focus();
  assert.equal(fp.focused, false);
  assert.equal(doc.activeElement, btn);

  // Disabling the focused button falls back to `body`.
  btn.disabled = true;
  assert.equal(doc.activeElement, doc.body);
  btn.disabled = false;

  // Inert behind a modal dialog falls back to `body` and blocks focus.
  await btn.focus();
  assert.equal(doc.activeElement, btn);
  const dlg = doc.createElement("dialog");
  doc.body.appendChild(dlg);
  doc._modalDialogs.push(dlg);
  assert.equal(doc.activeElement, doc.body);
  assert.equal((await btn.focus()).focused, false);
  doc._modalDialogs.pop();

  // Removing a focused element falls back to `body`.
  await btn.focus();
  assert.equal(doc.activeElement, btn);
  btn.remove();
  assert.equal(doc.activeElement, doc.body);

  // `<a>` with `href` is focusable; removing `href` falls back to `body`.
  assert.equal((await link.focus()).focused, true);
  assert.equal(doc.activeElement, link);
  link.removeAttribute("href");
  assert.equal(doc.activeElement, doc.body);
  assert.equal((await link.focus()).focused, false);
}
"#;
    run_node_script("v10_sim_dom_events", script);

    // Drive checks: `focus` on non-focusable `<p>`, bracket/quote-aware
    // `click ... with <Mods>` parsing, and unknown modifier rejection.
    let base = std::env::temp_dir().join(format!("noon_v10_sim_dom_drive_{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&base);
    std::fs::create_dir_all(&base).unwrap();
    let app_path = base.join("app.noon");
    std::fs::write(
        &app_path,
        r#"
client resource Ui {
  focused: Int = 0
  text: String = ""
  clicks: Int = 0
}

route "/" to Home {
  when Route::Loading { P("loading") }
  when Route::NotFound { P("not found") }
}

route "/other" to Other {
  when Route::Loading { P("loading") }
  when Route::NotFound { P("not found") }
}

view Home {
  Main {
    P("plain")
    Input(
      aria_label: "Open with Ctrl",
      value: Ui.text,
      on_input: { v => Ui.text <- v },
      on_focus: { Ui.focused <- Ui.focused + 1 }
    )
    Button(on_click: { Ui.clicks <- Ui.clicks + 1 }) { "Go" }
    Link(to: Routes::Other) { "Other" }
    P("focused=#{Ui.focused} clicks=#{Ui.clicks}")
  }
}

view Other {
  Main { P("on other") }
}
"#,
    )
    .unwrap();

    // `focus` on `<p>` fails with ``element `p` is not focusable``.
    let focus_fail = base.join("focus_fail.drive");
    std::fs::write(
        &focus_fail,
        "client a1 as public\nconnect a1 /\nfocus a1 p\n",
    )
    .unwrap();
    let out_focus = run_noon_bundle([
        "drive",
        app_path.to_str().unwrap(),
        focus_fail.to_str().unwrap(),
    ]);
    assert!(
        !out_focus.status.success(),
        "focus on `<p>` must fail:\nstdout:\n{}",
        String::from_utf8_lossy(&out_focus.stdout)
    );
    let focus_err = String::from_utf8_lossy(&out_focus.stderr);
    assert!(
        focus_err.contains("element `p` is not focusable"),
        "expected non-focusable error, got:\n{focus_err}"
    );

    // Bracket/quote-aware `click`: `input[aria-label="Open with Ctrl"]` stays
    // intact (does NOT split on `with Ctrl`), and `click ... with Ctrl` on an
    // internal link prints `browser default` without navigating.
    let mod_ok = base.join("mod_ok.drive");
    std::fs::write(
        &mod_ok,
        concat!(
            "client a1 as public\n",
            "connect a1 /\n",
            "click a1 input[aria-label=\"Open with Ctrl\"]\n",
            "click a1 a[href=\"/other\"] with Ctrl\n",
            "click a1 button with Ctrl+Shift\n",
            "dom a1\n",
        ),
    )
    .unwrap();
    let out_ok = run_noon_bundle([
        "drive",
        app_path.to_str().unwrap(),
        mod_ok.to_str().unwrap(),
    ]);
    assert!(
        out_ok.status.success(),
        "bracket-aware click drive failed:\nstdout:\n{}\nstderr:\n{}",
        String::from_utf8_lossy(&out_ok.stdout),
        String::from_utf8_lossy(&out_ok.stderr)
    );
    let ok_stdout = String::from_utf8_lossy(&out_ok.stdout);
    assert!(
        ok_stdout.contains("click a1 a[href=\"/other\"] -> browser default /other"),
        "{ok_stdout}"
    );
    assert!(
        ok_stdout.contains("focused=1 clicks=1"),
        "expected focus on quoted `with Ctrl` selector and button click:\n{ok_stdout}"
    );

    // Unknown modifier fails with an error.
    let mod_bad = base.join("mod_bad.drive");
    std::fs::write(
        &mod_bad,
        "client a1 as public\nconnect a1 /\nclick a1 button with Bogus\n",
    )
    .unwrap();
    let out_bad = run_noon_bundle([
        "drive",
        app_path.to_str().unwrap(),
        mod_bad.to_str().unwrap(),
    ]);
    assert!(
        !out_bad.status.success(),
        "unknown modifier `Bogus` must fail:\nstdout:\n{}",
        String::from_utf8_lossy(&out_bad.stdout)
    );
    let bad_err = String::from_utf8_lossy(&out_bad.stderr);
    assert!(
        bad_err.contains("unknown modifier `Bogus`"),
        "expected unknown modifier error, got:\n{bad_err}"
    );

    let _ = std::fs::remove_dir_all(&base);
}

/// The surgical client: the built module never moves focus, reads
/// `activeElement`, or re-renders a route, and listens on the route root
/// only; the stylesheet has no containment properties; adoption of server-rendered markup that does not match its template
/// fails with the selector path of the mismatched node under a strict host
/// and recreates the route otherwise.
#[test]
fn v07_surgical_client() {
    let bundle = build_screenplay_bundle("v07_surgical_client");
    let client = std::fs::read_to_string(bundle.join("client.mjs")).unwrap();
    for banned in [".focus(", "activeElement", "__render", "rerender"] {
        assert!(!client.contains(banned), "client.mjs contains `{banned}`");
    }
    assert_eq!(client.matches("addEventListener(").count(), 1);
    let css = std::fs::read_to_string(bundle.join("app.css")).unwrap();
    for banned in ["content-visibility", "contain:", "contain-intrinsic"] {
        assert!(!css.contains(banned), "app.css contains `{banned}`");
    }

    let script = format!(
        "{SCREENPLAY_HOST_JS}{}",
        r#"
import assert from "node:assert/strict";
const clientMod = await load("client.mjs");
const { createSimDocument, loadSsrBody, parseFullSsrBody, serializeSimDOM } = await load("sim_dom.mjs");

const res = await request("GET", `/scripts/${demo.script}`, undefined, aliceCookie);
const html = res.body;
const init = JSON.parse(/<script id="__noon_init" type="application\/json">([\s\S]*?)<\/script>/.exec(html)[1]);

function mount(markup, strict) {
  const doc = createSimDocument();
  loadSsrBody(doc, markup);
  const store = clientMod.createStore();
  store.applyWireSnapshot(init);
  let renders = 0;
  const host = { clock: host_clock, doc, countRender: () => (renders += 1), strictAdopt: strict };
  clientMod.mountRoute(doc.body, store, host, init);
  return { doc, renders: () => renders };
}
const host_clock = { now: () => 1700000000000 };

// Matching markup is adopted as is.
const ok = mount(html, true);
assert.equal(ok.doc.domOps, 0);
assert.equal(ok.renders(), 6);

// The outline's `aside` arrives as a `nav`.
const bad = html.replace("<aside", "<nav").replace("</aside>", "</nav>");
assert.throws(() => mount(bad, true), (err) => {
  assert.equal(err.adoptMismatch, true);
  assert.equal(err.message, "adopt mismatch in `SceneOutline` at body > main > div > nav");
  return true;
});

// Without a strict host the route's nodes are discarded and created: three
// instances were adopted before the mismatch, then all six are created.
const fixed = mount(bad, false);
assert.equal(serializeSimDOM(fixed.doc.body), serializeSimDOM(parseFullSsrBody(html)));
assert.equal(fixed.renders(), 3 + 6);
assert.ok(fixed.doc.domOps > 0);
"#
    );
    run_bundle_script("v07_surgical_client", &bundle, &script);
}

/// Sending `SIGTERM` or `SIGKILL` directly to the `exec`'d `noon run` PID stops
/// the listening server, closes its port, and leaves its per-test `TMPDIR`
/// completely empty (both immediately after startup and after exit).
#[cfg(unix)]
#[test]
fn v07_noon_run_leaves_no_orphan_server() {
    use std::io::{Read, Write};
    use std::net::TcpStream;

    for sig in ["SIGTERM", "SIGKILL"] {
        let (mut child, tmp) = spawn_noon_bundle(
            ["run", "examples/screenplay.noon", "--port", "0"],
            Stdio::null(),
            Stdio::piped(),
            Stdio::piped(),
        );
        let mut reader = BufReader::new(child.stdout.take().unwrap());
        let mut line = String::new();
        reader.read_line(&mut line).expect("read start-up line");
        assert!(line.starts_with("schema_version "), "{sig}: {line}");
        line.clear();
        reader.read_line(&mut line).expect("read listening line");
        let base_url = line
            .trim()
            .strip_prefix("listening ")
            .unwrap_or_else(|| panic!("{sig}: unexpected listening line `{line}`"))
            .to_string();
        let addr = base_url
            .strip_prefix("http://")
            .unwrap_or_else(|| panic!("{sig}: unexpected base URL `{base_url}`"))
            .to_string();

        // `run.mjs` cleans up the temp bundle immediately after reading assets
        // into memory, so `TMPDIR` is already empty while the server runs.
        tmp.assert_empty(&format!("noon run startup ({sig})"));

        // Verify the server accepts HTTP requests before signaling.
        {
            let mut stream =
                TcpStream::connect(&addr).unwrap_or_else(|e| panic!("{sig}: connect {addr}: {e}"));
            stream
                .write_all(b"GET /login HTTP/1.1\r\nHost: 127.0.0.1\r\nConnection: close\r\n\r\n")
                .expect("write HTTP request");
            let mut resp = String::new();
            stream
                .read_to_string(&mut resp)
                .expect("read HTTP response");
            assert!(
                resp.starts_with("HTTP/1.1 200 "),
                "{sig}: expected HTTP 200 before signal, got:\n{resp}"
            );
        }

        let pid = child.id();
        if sig == "SIGKILL" {
            child.kill().expect("SIGKILL noon run");
        } else {
            let sig_out = Command::new(node_bin())
                .args([
                    "-e",
                    "process.kill(Number(process.argv[1]), process.argv[2])",
                    &pid.to_string(),
                    sig,
                ])
                .env_remove("LD_LIBRARY_PATH")
                .output()
                .expect("send SIGTERM to noon run");
            assert!(
                sig_out.status.success(),
                "sending {sig} failed: {}",
                String::from_utf8_lossy(&sig_out.stderr)
            );
        }

        let status = child.wait().expect("reap noon run");
        assert!(
            !status.success(),
            "{sig}: expected non-zero exit after signal, got {status}"
        );

        // The listening port must be closed immediately (no orphan server).
        assert!(
            TcpStream::connect(&addr).is_err(),
            "{sig}: port {addr} remained open after noon run exited"
        );
        tmp.assert_empty(&format!("noon run exit ({sig})"));
    }
}

/// Process lifetime & temp-bundle cleanup: `drive`, `seed`, and `migrate status`
/// leave their per-test `TMPDIR` empty; an old-Node failure in `NODE_CHECK_JS`
/// cleans up its temp bundle before exiting; and running a `noon build -o dist`
/// bundle via `node dist/run.mjs` preserves all built files intact.
#[test]
fn v10_process_lifetime() {
    use std::io::{Read, Write};
    use std::net::TcpStream;

    let work = std::env::temp_dir().join(format!("noon_v10_lifetime_{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&work);
    std::fs::create_dir_all(&work).unwrap();

    // 1. `noon drive`, `noon seed`, and `noon migrate status` each leave their
    //    isolated `TMPDIR` empty (checked inside `run_noon_bundle`).
    let drv = run_noon_bundle([
        "drive",
        "examples/screenplay.noon",
        "examples/screenplay.drive",
    ]);
    assert!(
        drv.status.success(),
        "noon drive failed:\n{}",
        String::from_utf8_lossy(&drv.stderr)
    );

    let db_path = work.join("seed.db");
    let seed = run_noon_bundle([
        "seed",
        "examples/screenplay.noon",
        "DemoScreenplay",
        "--db",
        db_path.to_str().unwrap(),
    ]);
    assert!(
        seed.status.success(),
        "noon seed failed:\n{}",
        String::from_utf8_lossy(&seed.stderr)
    );

    let status = run_noon_bundle([
        "migrate",
        "status",
        "examples/screenplay.noon",
        "--db",
        db_path.to_str().unwrap(),
    ]);
    assert!(
        status.status.success(),
        "noon migrate status failed:\n{}",
        String::from_utf8_lossy(&status.stderr)
    );

    // 2. `NODE_CHECK_JS` old-Node early-exit cleanup leaves `TMPDIR` empty.
    #[cfg(unix)]
    {
        use std::os::unix::fs::PermissionsExt;

        let old_node = work.join("old_node");
        std::fs::write(
            &old_node,
            "#!/bin/sh\nshift\nentry=\"$1\"\nshift\nexec \"$NOON_TEST_REAL_NODE\" --input-type=module -e 'import { pathToFileURL } from \"node:url\"; Object.defineProperty(process, \"versions\", { value: { ...process.versions, node: \"20.0.0\" } }); await import(pathToFileURL(process.argv[1]).href);' \"$entry\" \"$@\"\n",
        )
        .unwrap();
        std::fs::set_permissions(&old_node, std::fs::Permissions::from_mode(0o755)).unwrap();

        let old_tmp = IsolatedTmpDir::new("old_node_check");
        let out = Command::new(noon_bin())
            .args([
                "drive",
                "examples/screenplay.noon",
                "examples/screenplay.drive",
            ])
            .env("TMPDIR", old_tmp.path())
            .env("NOON_NODE", &old_node)
            .env("NOON_TEST_REAL_NODE", node_bin())
            .output()
            .expect("run noon drive with simulated old node");
        assert_eq!(
            out.status.code(),
            Some(1),
            "expected exit 1 for old Node:\nstdout:\n{}\nstderr:\n{}",
            String::from_utf8_lossy(&out.stdout),
            String::from_utf8_lossy(&out.stderr)
        );
        let stderr = String::from_utf8_lossy(&out.stderr);
        assert!(
            stderr.contains("Node 22.16 or newer is required (found `v20.0.0`)"),
            "expected Node version diagnostic, got:\n{stderr}"
        );
        old_tmp.assert_empty("NODE_CHECK_JS old-Node early exit");
    }

    // 3. `noon build -o dist` preservation: running `node dist/run.mjs` without
    //    `NOON_CLEANUP_BUNDLE` serves requests and leaves `dist/` intact.
    let dist = work.join("dist");
    let built = Command::new(noon_bin())
        .args(["build", "examples/screenplay.noon", "-o"])
        .arg(&dist)
        .output()
        .expect("noon build -o dist");
    assert!(
        built.status.success(),
        "noon build failed:\n{}",
        String::from_utf8_lossy(&built.stderr)
    );

    let dist_db = work.join("dist.db");
    let mut srv = Command::new(node_bin())
        .arg("--disable-warning=ExperimentalWarning")
        .arg(dist.join("run.mjs"))
        .arg("0")
        .arg(&dist_db)
        .env_remove("NOON_CLEANUP_BUNDLE")
        .env_remove("LD_LIBRARY_PATH")
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .expect("spawn node dist/run.mjs");
    let mut reader = BufReader::new(srv.stdout.take().unwrap());
    let mut line = String::new();
    reader
        .read_line(&mut line)
        .expect("read dist start-up line");
    assert!(line.starts_with("schema_version "), "{line}");
    line.clear();
    reader
        .read_line(&mut line)
        .expect("read dist listening line");
    let addr = line
        .trim()
        .strip_prefix("listening http://")
        .unwrap_or_else(|| panic!("unexpected dist listening line `{line}`"))
        .to_string();

    {
        let mut stream = TcpStream::connect(&addr).expect("connect to dist server");
        stream
            .write_all(b"GET /login HTTP/1.1\r\nHost: 127.0.0.1\r\nConnection: close\r\n\r\n")
            .expect("write HTTP request to dist server");
        let mut resp = String::new();
        stream
            .read_to_string(&mut resp)
            .expect("read HTTP response from dist server");
        assert!(
            resp.starts_with("HTTP/1.1 200 "),
            "expected HTTP 200 from dist server, got:\n{resp}"
        );
    }

    let _ = srv.kill();
    let _ = srv.wait();

    for file in ["run.mjs", "server.mjs", "client.mjs", "app.css"] {
        assert!(
            dist.join(file).is_file(),
            "built bundle file `dist/{file}` must remain intact after running node dist/run.mjs"
        );
    }

    let _ = std::fs::remove_dir_all(&work);
}

/// `require "rel/path"` resolves to `rel/path.noon`, a path written with `.noon`
/// is rejected with the loader's hint, and no other extension is tried.
#[test]
fn v08_require_resolves_noon() {
    let base = std::env::temp_dir().join(format!("noon_v08_require_{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&base);
    std::fs::create_dir_all(base.join("lib")).unwrap();
    std::fs::write(base.join("lib/auth.noon"), "AUTH_LIMIT = 3\n").unwrap();
    std::fs::write(base.join("lib/old.txt"), "OLD_LIMIT = 4\n").unwrap();

    let check = |file: &str| {
        Command::new(noon_bin())
            .args(["check", file])
            .current_dir(&base)
            .output()
            .expect("run noon check")
    };

    std::fs::write(
        base.join("app.noon"),
        "require \"lib/auth\"\nAPP_LIMIT = AUTH_LIMIT + 1\n",
    )
    .unwrap();
    let ok = check("app.noon");
    assert!(
        ok.status.success(),
        "expected `require \"lib/auth\"` to resolve to lib/auth.noon:\n{}",
        String::from_utf8_lossy(&ok.stderr)
    );

    std::fs::write(
        base.join("ext.noon"),
        "require \"lib/auth.noon\"\nAPP_LIMIT = 1\n",
    )
    .unwrap();
    let ext = check("ext.noon");
    assert!(!ext.status.success());
    assert_eq!(
        String::from_utf8_lossy(&ext.stderr),
        concat!(
            "error: omit `.noon` from `require` path\n",
            " --> ext.noon:1:9\n",
            "  |\n",
            "1 | require \"lib/auth.noon\"\n",
            "  |         ^^^^^^^^^^^^^^^ write `require \"lib/auth\"`\n",
        )
    );

    std::fs::write(
        base.join("old.noon"),
        "require \"lib/old\"\nAPP_LIMIT = 1\n",
    )
    .unwrap();
    let old = check("old.noon");
    assert!(!old.status.success());
    let old_err = String::from_utf8_lossy(&old.stderr);
    assert!(
        old_err.starts_with("error: cannot find required file `lib/old.noon`\n"),
        "expected only `lib/old.noon` to be looked up:\n{old_err}"
    );

    let _ = std::fs::remove_dir_all(&base);
}

/// `noon migrate create` writes `migrations/0001_<name>.noon`, and `noon check`
/// folds it from the migrations directory.
#[test]
fn v08_migrate_create_writes_noon() {
    let base = std::env::temp_dir().join(format!("noon_v08_migrate_{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&base);
    std::fs::create_dir_all(&base).unwrap();
    std::fs::write(
        base.join("app.noon"),
        "synced entity Item {\n  title: String\n}\n\npolicy Item {\n  allow [Action::Read] for Public\n}\n",
    )
    .unwrap();

    let out = Command::new(noon_bin())
        .args(["migrate", "create", "app.noon", "--name", "initial"])
        .current_dir(&base)
        .output()
        .expect("run noon migrate create");
    let stdout = String::from_utf8_lossy(&out.stdout);
    assert!(
        out.status.success(),
        "noon migrate create failed:\n{stdout}{}",
        String::from_utf8_lossy(&out.stderr)
    );
    assert!(
        stdout.contains("migrations/0001_initial.noon"),
        "expected the new file name in:\n{stdout}"
    );

    let mut names: Vec<String> = std::fs::read_dir(base.join("migrations"))
        .unwrap()
        .map(|e| e.unwrap().file_name().to_string_lossy().into_owned())
        .collect();
    names.sort();
    assert_eq!(names, ["0001_initial.noon"]);
    let migration = std::fs::read_to_string(base.join("migrations/0001_initial.noon")).unwrap();
    assert!(
        migration.starts_with("migration 0001 \"initial\" {\n"),
        "unexpected migration text:\n{migration}"
    );

    let check = Command::new(noon_bin())
        .args(["check", "app.noon"])
        .current_dir(&base)
        .output()
        .expect("run noon check");
    assert!(
        check.status.success(),
        "noon check with the created migration failed:\n{}",
        String::from_utf8_lossy(&check.stderr)
    );

    let _ = std::fs::remove_dir_all(&base);
}

/// Every program with a certificate golden: `examples/NAME.noon` (golden
/// `examples/NAME.lean`), and every program under `tests/drive/` and
/// `tests/plan/` (golden `tests/lean/NAME.lean`).
fn certificate_programs() -> Vec<(PathBuf, PathBuf)> {
    let mut out = Vec::new();
    for dir in ["examples", "tests/drive", "tests/plan"] {
        let mut entries: Vec<PathBuf> = std::fs::read_dir(dir)
            .expect("read program dir")
            .filter_map(|e| e.ok().map(|e| e.path()))
            .filter(|p| p.extension().and_then(|s| s.to_str()) == Some("noon"))
            .collect();
        entries.sort();
        for p in entries {
            let golden = if dir == "examples" {
                p.with_extension("lean")
            } else {
                PathBuf::from("tests/lean")
                    .join(p.file_stem().unwrap())
                    .with_extension("lean")
            };
            out.push((p, golden));
        }
    }
    out
}

#[test]
fn v08_certificate_goldens() {
    let programs = certificate_programs();
    assert!(programs.len() > 30, "expected every golden program");
    for (path, golden) in programs {
        let out = Command::new(noon_bin())
            .args(["emit-lean", path.to_str().unwrap()])
            .output()
            .expect("run noon emit-lean");
        assert!(
            out.status.success(),
            "noon emit-lean `{}` failed: {}",
            path.display(),
            String::from_utf8_lossy(&out.stderr)
        );
        let stdout = String::from_utf8_lossy(&out.stdout);
        assert!(
            stdout.starts_with(&format!(
                "-- noon {} certificate for {}\n",
                env!("CARGO_PKG_VERSION"),
                path.file_name().unwrap().to_string_lossy()
            )),
            "header of `{}`",
            path.display()
        );
        assert!(stdout.ends_with(
            "theorem certified : certify cert = true := by decide +kernel\ntheorem guarantees : Guarantees cert := certify_sound certified\n"
        ));
        assert_golden(&golden, &stdout);
    }
}

#[test]
fn v08_certificate_is_source_only() {
    let src = std::fs::read_to_string("examples/screenplay.noon").expect("read screenplay");
    let base = std::env::temp_dir().join(format!("noon_v08_source_only_{}", std::process::id()));
    let mut outs = Vec::new();
    let mut paths = Vec::new();
    for (i, user) in ["noon-user-a7f3", "noon-user-b9c1"].iter().enumerate() {
        let dir = base.join(format!("work{i}")).join("nested");
        let home = base.join(format!("home{i}"));
        let tmp = base.join(format!("tmp{i}"));
        for d in [&dir, &home, &tmp] {
            std::fs::create_dir_all(d).unwrap();
        }
        std::fs::write(dir.join("screenplay.noon"), &src).unwrap();
        let out = Command::new(noon_bin())
            .args(["emit-lean", "screenplay.noon"])
            .current_dir(&dir)
            .env("HOME", &home)
            .env("USER", user)
            .env("TMPDIR", &tmp)
            .output()
            .expect("run noon emit-lean");
        assert!(out.status.success());
        outs.push(String::from_utf8(out.stdout).unwrap());
        paths.push(dir.canonicalize().unwrap());
        paths.push(home.canonicalize().unwrap());
    }
    assert_eq!(outs[0], outs[1], "certificates differ across environments");
    for out in &outs {
        for p in &paths {
            assert!(
                !out.contains(&p.display().to_string()),
                "the certificate names `{}`",
                p.display()
            );
        }
        assert!(!out.contains("noon-user-a7f3") && !out.contains("noon-user-b9c1"));
        assert!(!out.contains(&base.display().to_string()));
    }
    let golden = std::fs::read_to_string("examples/screenplay.lean").unwrap_or_default();
    if !update_expect() {
        assert_eq!(outs[0], golden, "the certificate differs from its golden");
    }
    let _ = std::fs::remove_dir_all(&base);
}

/// Writes an executable shell script.
fn write_script(path: &Path, body: &str) {
    std::fs::write(path, format!("#!/bin/sh\n{body}")).unwrap();
    #[cfg(unix)]
    {
        use std::os::unix::fs::PermissionsExt;
        std::fs::set_permissions(path, std::fs::Permissions::from_mode(0o755)).unwrap();
    }
}

/// A fake toolchain directory: `lean` and `lake` report `version`; `lake
/// build` fails with a Lean error and `lake env lean Explain.lean` prints an
/// explain line.
fn fake_toolchain(dir: &Path, version: &str) {
    std::fs::create_dir_all(dir).unwrap();
    write_script(
        &dir.join("lean"),
        &format!("echo \"Lean (version {version}, Release)\"\n"),
    );
    write_script(
        &dir.join("lake"),
        &format!(
            "case \"$1\" in\n  --version) echo \"Lake version 5.0.0-src (Lean version {version})\" ;;\n  build) echo \"error: Cert.lean:12:4: the fake kernel rejects this\"; echo \"Some required targets logged failures:\"; exit 1 ;;\n  env) if [ \"$3\" = Explain.lean ]; then echo \"item 3: statement 7: question read on \\`doc\\`: fake\"; else exit 1; fi ;;\nesac\n"
        ),
    );
    write_script(&dir.join("leanchecker"), "exit 0\n");
}

#[test]
fn v08_prove_toolchain_and_failures() {
    let base = std::env::temp_dir().join(format!("noon_v08_prove_{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&base);
    let empty = base.join("empty");
    std::fs::create_dir_all(&empty).unwrap();
    let message = "noon: `noon prove` needs Lean 4.35.0: run `nix run .#prove -- FILE` or use `nix develop .#proofs`\n";
    let prove = |lean_dir: &Path, tmp: &Path| {
        std::fs::create_dir_all(tmp).unwrap();
        Command::new(noon_bin())
            .args(["prove", "examples/screenplay.noon"])
            .env("NOON_LEAN", lean_dir)
            .env("TMPDIR", tmp)
            .env_remove("NOON_LEAN_PRELUDE")
            .output()
            .expect("run noon prove")
    };

    // Missing toolchain: exit 2 with the version message.
    let out = prove(&empty, &base.join("tmp1"));
    assert_eq!(out.status.code(), Some(2));
    assert_eq!(String::from_utf8_lossy(&out.stderr), message);
    assert!(out.stdout.is_empty());

    // Another Lean version: exit 2 with the same message.
    let old = base.join("old");
    fake_toolchain(&old, "4.30.0");
    let out = prove(&old, &base.join("tmp2"));
    assert_eq!(out.status.code(), Some(2));
    assert_eq!(String::from_utf8_lossy(&out.stderr), message);

    // A certificate that does not check: exit 1 with the explain line and
    // Lean's first error, paths relative to the project, and no temporary
    // directory left behind.
    let fake = base.join("fake");
    fake_toolchain(&fake, "4.35.0");
    let tmp = base.join("tmp3");
    let out = prove(&fake, &tmp);
    assert_eq!(out.status.code(), Some(1));
    let stderr = String::from_utf8_lossy(&out.stderr);
    assert_eq!(
        stderr,
        "noon: the certificate does not check: item 3: statement 7: question read on `doc`: fake\nerror: Cert.lean:12:4: the fake kernel rejects this\n"
    );
    assert!(out.stdout.is_empty());
    assert_eq!(std::fs::read_dir(&tmp).unwrap().count(), 0);

    // A usage error: exit 2.
    let out = Command::new(noon_bin()).args(["prove"]).output().unwrap();
    assert_eq!(out.status.code(), Some(2));
    let _ = std::fs::remove_dir_all(&base);
}

/// Regression lock: updating an `Option<Entity>` column unwraps to a string ID
/// in both the in-memory row image (for post-update policy checks) and the wire
/// reply frame (never leaking an entity object or its `server` columns).
#[test]
fn v08_option_entity_update_wire_and_policy() {
    let base = std::env::temp_dir().join(format!("noon_v08_opt_ent_{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&base);
    std::fs::create_dir_all(&base).unwrap();
    let app = base.join("app.noon");
    let bundle = base.join("dist");
    std::fs::write(
        &app,
        r##"synced entity User {
  email: String
  server password_hash: String
}

policy User {
  allow [Action::Read] for Public
}

synced entity Task {
  title: String
  owner: Id<User>
  assignee: Option<Id<User>>
}

policy Task {
  allow [Action::Read, Action::Insert, Action::Delete] for Public
  allow [Action::Update] for Public { t =>
    t.assignee == None || t.assignee == Some(t.owner)
  }
}

query AllTasks() {
  Task.all()
}

mutation AssignTask(task: Task, user: User) {
  task.update!(assignee: Some(user))
}

seed Demo() -> (alice: User, task: Task) {
  alice = ensure User by [id] (id: Id.named("u1"), email: "a@example.com", password_hash: "TOP_SECRET_HASH")
  task = ensure Task by [id] (id: Id.named("t1"), title: "Ship", owner: alice, assignee: None)
  (alice: alice, task: task)
}

view TasksView {
  tasks = AllTasks()
  Main {
    tasks.each { t =>
      P("#{t.title}:#{t.assignee != None}")
    }
  }
}

route "/tasks" to TasksView {
  when Route::Loading {
    P("Loading")
  }
  when Route::NotFound {
    P("Missing")
  }
}
"##,
    )
    .unwrap();
    let build = Command::new(noon_bin())
        .args([
            "build",
            app.to_str().unwrap(),
            "-o",
            bundle.to_str().unwrap(),
        ])
        .output()
        .unwrap();
    assert!(
        build.status.success(),
        "build failed: {}",
        String::from_utf8_lossy(&build.stderr)
    );
    let script = r#"
import assert from "node:assert/strict";
import path from "node:path";
import { pathToFileURL } from "node:url";
const bundle = process.argv.at(-1);
const load = (f) => import(pathToFileURL(path.join(bundle, f)).href);
const app = await load("server.mjs");
const { createSqliteHost, createServerHandler } = await load("server_host.mjs");
const { prepareRuntimeDb } = await load("migrator.mjs");
const host = createSqliteHost(":memory:", "", { stmts: app.__STMTS, initialTime: 1700000000000, seed: 1n, deterministicCrypto: true });
await prepareRuntimeDb(host, app, { env: "dev" });
const demo = (await app.executeSeed(host, "Demo", {})).result;
const server = createServerHandler(app, host, { css: "", modules: {} });
const res = await server.handleRequest({
  method: "POST",
  url: "/_noon/mutate",
  headers: { "content-type": "application/json", "x-noon-request": "1" },
  body: JSON.stringify({
    client_id: "c1",
    mutation_id: 1,
    schema_version: app.schemaVersion,
    path: "/tasks",
    mutation: "AssignTask",
    args: { task: demo.task, user: demo.alice },
  }),
});
assert.equal(res.status, 200, res.body);
assert.ok(!res.body.includes("TOP_SECRET_HASH"), "server column leaked in reply frame: " + res.body);
const parsed = JSON.parse(res.body);
assert.equal(parsed.status, "ok", res.body);
// The Task wire row in the reply frame must hold the string user ID, never an object.
const taskFrame = parsed.frames.find((f) => Array.isArray(f.u));
assert.ok(taskFrame, "expected reply frame: " + res.body);
const assigneeVal = taskFrame.u[2][0];
assert.equal(typeof assigneeVal, "string", "expected string id for Option<User>, got: " + JSON.stringify(assigneeVal));
assert.equal(assigneeVal, demo.alice);
host.sql.close();
"#;
    run_bundle_script("v08_option_entity_update_wire_and_policy", &bundle, script);
    let _ = std::fs::remove_dir_all(&base);
}

/// Regression locks for HTTP DoS caps, scrypt saturation (`503`), generic `500`
/// errors, security headers, malformed URLs (`400`), cookie first-match,
/// envelope validation before DB access, and post-`await` viewer/`call` policy
/// revocation inside `ensureTx()`.
#[test]
fn v08_http_security_and_runtime_hardening() {
    let base = std::env::temp_dir().join(format!("noon_v08_http_sec_{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&base);
    std::fs::create_dir_all(&base).unwrap();
    let app = base.join("app.noon");
    let bundle = base.join("dist");
    std::fs::write(
        &app,
        r#"synced entity User {
  email: String
  active: Bool
  server password_hash: String

  unique index [email]
}

policy User {
  allow [Action::Read] for Viewer { v, u =>
    v.id == u.id
  }
}

auth User

synced entity Log {
  note: String
}

policy Log {
  allow [Action::Read, Action::Insert] for Public
}

server action SensitiveWrite(secret: String, note: String) -> Bool {
  _h = Password.hash(secret)
  spawn Log(id: Id.new(), note: note)
  true
}

policy SensitiveWrite {
  allow [Action::Call] for Viewer { v =>
    v.active
  }
}

server action HashOnly(secret: String) -> Bool {
  _h = Password.hash(secret)
  true
}

policy HashOnly {
  allow [Action::Call] for Public
}

seed Demo() -> User {
  alice = ensure User by [email] (email: "alice@example.com", active: true, password_hash: "x")
  alice
}

view Home {
  Main {
    P("hello")
  }
}

route "/" to Home {
  when Route::Loading {
    P("Loading")
  }
  when Route::NotFound {
    P("Missing")
  }
}
"#,
    )
    .unwrap();
    let build = Command::new(noon_bin())
        .args([
            "build",
            app.to_str().unwrap(),
            "-o",
            bundle.to_str().unwrap(),
        ])
        .output()
        .unwrap();
    assert!(
        build.status.success(),
        "build failed: {}",
        String::from_utf8_lossy(&build.stderr)
    );
    let script = r#"
import assert from "node:assert/strict";
import path from "node:path";
import { pathToFileURL } from "node:url";
const bundle = process.argv.at(-1);
const load = (f) => import(pathToFileURL(path.join(bundle, f)).href);
const app = await load("server.mjs");
const { createSqliteHost, createServerHandler, SESSION_IDLE_TTL_MS, pruneExpiredSessions, pruneStaleClients } = await load("server_host.mjs");
const { prepareRuntimeDb } = await load("migrator.mjs");

const host = createSqliteHost(":memory:", "", {
  stmts: app.__STMTS,
  initialTime: 1700000000000,
  seed: 1n,
  deterministicCrypto: true,
});
await prepareRuntimeDb(host, app, { env: "dev" });
const demo = { alice: (await app.executeSeed(host, "Demo", {})).result };
const tok = "tok_alice_sec";
host.sql.raw.run(
  "INSERT INTO noon_sessions(token_hash, user_id, created_at, expires_at) VALUES (?, ?, ?, ?)",
  [host.crypto.sha256Hex(tok), demo.alice, 1700000000000, 1700000000000 + SESSION_IDLE_TTL_MS]
);
const server = createServerHandler(app, host, { css: "body{}", client: "export{};" }, { clientPruneEvery: 1, maxClients: 2 });

// 1. Security headers on HTML SSR and static assets.
const htmlRes = await server.handleRequest({ method: "GET", url: "/", headers: {} });
assert.equal(htmlRes.status, 200);
assert.equal(htmlRes.headers["x-content-type-options"], "nosniff");
assert.equal(htmlRes.headers["x-frame-options"], "DENY");
assert.equal(htmlRes.headers["referrer-policy"], "same-origin");
assert.ok(htmlRes.headers["content-security-policy"]?.includes("script-src 'self'"));
assert.ok(htmlRes.headers["content-security-policy"]?.includes("img-src 'self' https: http:"));

const cssRes = await server.handleRequest({ method: "GET", url: app.assetPaths.css, headers: {} });
assert.equal(cssRes.status, 200);
assert.equal(cssRes.headers["x-content-type-options"], "nosniff");

// 2. Malformed URL returns 400 (does not throw).
const badUrlRes = await server.handleRequest({ method: "GET", url: "http://[invalid", headers: {} });
assert.equal(badUrlRes.status, 400);

// 3. Duplicate cookie first-match + prototype pollution guard.
const cookieRes = await server.handleRequest({
  method: "GET",
  url: "/",
  headers: { cookie: `__proto__=polluted; noon_session=${tok}; noon_session=attacker_bad` },
});
assert.equal(cookieRes.status, 200);
assert.equal(({}).polluted, undefined);
const viewerCheck = app.resolveViewer(
  Object.create(host, { instant: { value: 1700000000000 } }),
  { tokenHash: host.crypto.sha256Hex(tok) }
);
assert.equal(viewerCheck.id, demo.alice);

// 4. `/_noon/action` validates envelope & schema_version BEFORE touching DB.
let sqlTouched = 0;
const origGet = host.sql.get;
host.sql.get = (...args) => { sqlTouched += 1; return origGet(...args); };
const badEnv = await server.handleRequest({
  method: "POST",
  url: "/_noon/action",
  headers: { "content-type": "application/json", "x-noon-request": "1", cookie: `noon_session=${tok}` },
  body: JSON.stringify({ bogus: true }),
});
assert.equal(badEnv.status, 400);
assert.equal(sqlTouched, 0, "malformed action envelope must not touch DB");
const badSchema = await server.handleRequest({
  method: "POST",
  url: "/_noon/action",
  headers: { "content-type": "application/json", "x-noon-request": "1", cookie: `noon_session=${tok}` },
  body: JSON.stringify({ schema_version: "wrong", path: null, action: "HashOnly", args: {} }),
});
assert.equal(badSchema.status, 409);
assert.equal(sqlTouched, 0, "wrong schema_version must not touch DB");
host.sql.get = origGet;

// 5. Generic 500 error in executeServerAction (never leaks raw err.message).
const brokenHost = Object.create(host, {
  instant: { value: 1700000000000 },
  crypto: {
    value: {
      ...host.crypto,
      async hashPassword() { throw new Error("SENSITIVE_INTERNAL_PATH_/etc/secret"); },
    },
  },
});
const errRes = await app.executeServerAction(brokenHost, null, {
  schema_version: app.schemaVersion,
  path: null,
  action: "HashOnly",
  args: { secret: "pw" },
});
assert.equal(errRes.httpStatus, 500);
assert.equal(errRes.body.message, "internal error");

// 6. Q4: Post-await viewer column revocation inside ensureTx() denies write.
const revokingHost = Object.create(host, {
  crypto: {
    value: {
      ...host.crypto,
      async hashPassword(p) {
        const h = await host.crypto.hashPassword(p);
        // Simulate concurrent revocation of viewer's `active` flag while awaiting scrypt.
        host.sql.raw.run('UPDATE "user" SET "active" = 0 WHERE "id" = ?', [demo.alice]);
        return h;
      },
    },
  },
});
const revokingServer = createServerHandler(app, revokingHost, { css: "", client: "" });
const revokedRes = await revokingServer.handleRequest({
  method: "POST",
  url: "/_noon/action",
  headers: { "content-type": "application/json", "x-noon-request": "1", cookie: `noon_session=${tok}` },
  body: JSON.stringify({
    schema_version: app.schemaVersion,
    path: null,
    action: "SensitiveWrite",
    args: { secret: "long-enough", note: "should-not-commit" },
  }),
});
assert.equal(revokedRes.status, 403, revokedRes.body);
const logs = host.sql.raw.all('SELECT * FROM "log"');
assert.equal(logs.length, 0, "revoked post-await action must roll back without writing");

// 7. Scrypt queue cap returns 503 + Retry-After when saturated.
const tightHost = createSqliteHost(":memory:", "", {
  stmts: app.__STMTS,
  initialTime: 1700000000000,
  seed: 1n,
  deterministicCrypto: false, // N=65536 so concurrent call overlaps
  maxScryptConcurrency: 1,
  maxScryptQueue: 0,
});
await prepareRuntimeDb(tightHost, app, { env: "dev" });
const tightServer = createServerHandler(app, tightHost, { css: "", client: "" });
const reqBody = JSON.stringify({
  schema_version: app.schemaVersion,
  path: null,
  action: "HashOnly",
  args: { secret: "password123" },
});
const reqHeaders = { "content-type": "application/json", "x-noon-request": "1" };
const [p1, p2] = await Promise.all([
  tightServer.handleRequest({ method: "POST", url: "/_noon/action", headers: reqHeaders, body: reqBody }),
  tightServer.handleRequest({ method: "POST", url: "/_noon/action", headers: reqHeaders, body: reqBody }),
]);
const statuses = [p1.status, p2.status].sort((a, b) => a - b);
assert.deepEqual(statuses, [200, 503], `expected [200, 503], got ${JSON.stringify([p1, p2])}`);
const busy = p1.status === 503 ? p1 : p2;
assert.equal(busy.headers["retry-after"], "1");
tightHost.sql.close();

// 8. Bounded expired session pruning & stale noon_clients pruning.
host.sql.raw.run(
  "INSERT INTO noon_sessions(token_hash, user_id, created_at, expires_at) VALUES (?, ?, ?, ?), (?, ?, ?, ?)",
  ["exp1", demo.alice, 100, 200, "exp2", demo.alice, 100, 300]
);
const prunedSess = pruneExpiredSessions(host.sql.raw, 500, 1);
assert.equal(prunedSess, 1, "pruneExpiredSessions must honor limit");
const prunedSess2 = pruneExpiredSessions(host.sql.raw, 500, 64);
assert.equal(prunedSess2, 1, "second prune deletes remaining expired session");
const remSess = host.sql.raw.all("SELECT token_hash FROM noon_sessions");
assert.equal(remSess.length, 1, "valid session must remain");

for (let i = 1; i <= 5; i++) {
  host.sql.raw.run(
    "INSERT INTO noon_clients(client_id, last_mutation_id, last_response_json) VALUES (?, 1, '{}')",
    [`c_${i}`]
  );
}
const prunedClients = pruneStaleClients(host.sql.raw, 2, 64);
assert.equal(prunedClients, 3);
assert.equal(host.sql.raw.all("SELECT client_id FROM noon_clients").length, 2);

host.sql.close();
"#;
    run_bundle_script("v08_http_security_and_runtime_hardening", &bundle, script);

    // 9. Live HTTP 413 oversized body cap via real `startHttpServer`.
    let http_413_script = r#"
import assert from "node:assert/strict";
import path from "node:path";
import { pathToFileURL } from "node:url";
const bundle = process.argv.at(-1);
const load = (f) => import(pathToFileURL(path.join(bundle, f)).href);
const app = await load("server.mjs");
const { createSqliteHost, startHttpServer } = await load("server_host.mjs");
const { prepareRuntimeDb } = await load("migrator.mjs");
const host = createSqliteHost(":memory:", "", { stmts: app.__STMTS, initialTime: 1700000000000, seed: 1n, deterministicCrypto: true });
await prepareRuntimeDb(host, app, { env: "dev" });
const srv = startHttpServer(app, host, { css: "", client: "" }, 0, { maxBodyBytes: 32 });
await new Promise((r) => srv.once("listening", r));
const { port } = srv.address();
try {
  const res = await fetch(`http://127.0.0.1:${port}/_noon/action`, {
    method: "POST",
    headers: { "content-type": "application/json", "x-noon-request": "1" },
    body: "x".repeat(256),
  });
  assert.equal(res.status, 413);
  const json = await res.json();
  assert.equal(json.status, "payload_too_large");
} finally {
  await new Promise((r) => srv.close(r));
  host.sql.close();
}
"#;
    run_bundle_script("v08_http_413_cap", &bundle, http_413_script);
    let _ = std::fs::remove_dir_all(&base);
}

/// Regression locks for controlled `InputKind::Password` (SSR-omitted `value`,
/// client-side clear), duplicate-key list reconciliation, `Routes.<View>`
/// segment assembly & `//` guard, `SimDOM` property/disabled behavior,
/// `migrator.mjs` `CHECK`/inline-`UNIQUE` drift detection, UUID `client_id`,
/// and `ClientStore` parameterized derive eviction.
#[test]
fn v08_client_password_dupkey_routes_simdom_and_scaling() {
    let base = std::env::temp_dir().join(format!("noon_v08_client_lock_{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&base);
    std::fs::create_dir_all(&base).unwrap();
    let app = base.join("app.noon");
    let bundle = base.join("dist");
    std::fs::write(
        &app,
        r#"synced entity Item {
  title: String
  flag: Bool
  rank: Int
}

policy Item {
  allow [Action::Read, Action::Insert, Action::Update] for Public
}

client resource FormState {
  pw: String = "initial_secret"
  items: [String] = ["dup", "dup", "uniq"]
}

query ByPrefix(p: String) {
  Item.all().where { i => i.title == p }
}

view Page(a: String, b: String) {
  Main {
    Input(aria_label: "Password", kind: InputKind::Password, value: FormState.pw, on_input: { v => FormState.pw <- v })
    Button("Clear", on_click: { FormState.pw <- "" })
    Button("Shrink", on_click: { FormState.items <- ["dup"] })
    Section {
      FormState.items.each(key: { x => x }) { x =>
        P(x)
      }
    }
  }
}

route "/:a/:b" to Page(a: String, b: String) {
  when Route::Loading {
    P("Loading")
  }
  when Route::NotFound {
    P("Missing")
  }
}
"#,
    )
    .unwrap();
    let build = Command::new(noon_bin())
        .args([
            "build",
            app.to_str().unwrap(),
            "-o",
            bundle.to_str().unwrap(),
        ])
        .output()
        .unwrap();
    assert!(
        build.status.success(),
        "build failed: {}",
        String::from_utf8_lossy(&build.stderr)
    );
    let script = r#"
import assert from "node:assert/strict";
import path from "node:path";
import { pathToFileURL } from "node:url";
const bundle = process.argv.at(-1);
const load = (f) => import(pathToFileURL(path.join(bundle, f)).href);
const app = await load("server.mjs");
const client = await load("client.mjs");
const { createSqliteHost, createServerHandler } = await load("server_host.mjs");
const { createSimDocument, loadSsrBody, querySelector } = await load("sim_dom.mjs");
const { prepareRuntimeDb, verifyCatalogDrift } = await load("migrator.mjs");

// 1. Routes.<View> segment assembly preserves `$$` and traps empty segment (`//evil.com`).
assert.equal(app.Routes.Page("a$$b", "c"), "/a%24%24b/c");
assert.equal(client.Routes.Page("a$$b", "c"), "/a%24%24b/c");
assert.throws(() => app.Routes.Page("", "evil.com"), (e) => e.name === "NoonTrap" && e.code === "InvalidRoute");
assert.throws(() => client.Routes.Page("", "evil.com"), (e) => e.name === "NoonTrap" && e.code === "InvalidRoute");

// 2. Controlled InputKind::Password: SSR omits value, client clears el.value.
// 3. Duplicate-key list reconciliation: shrinking ["dup", "dup", "uniq"] -> ["dup"] leaves 1 <p>, no orphans.
const host = createSqliteHost(":memory:", "", { stmts: app.__STMTS, initialTime: 1700000000000, seed: 1n, deterministicCrypto: true });
await prepareRuntimeDb(host, app, { env: "dev" });
const server = createServerHandler(app, host, { css: "", client: "" });
const res = await server.handleRequest({ method: "GET", url: "/x/y", headers: {} });
assert.equal(res.status, 200);
assert.ok(!res.body.includes("initial_secret"), "SSR must never echo password value: " + res.body);

const doc = createSimDocument();
loadSsrBody(doc, res.body);
const store = client.createStore();
const initJson = res.body.match(/<script id="__noon_init" type="application\/json">([\s\S]*?)<\/script>/)[1];
const init = JSON.parse(initJson);
store.applyWireSnapshot(init);
client.mountRoute(doc.body, store, { clock: { now: () => 1700000000000 }, doc, strictAdopt: true }, init, true);

const pwInput = querySelector(doc.body, 'input[type="password"]');
assert.ok(pwInput);
pwInput.setValueAsUser("typed_pw");
assert.equal(pwInput.value, "typed_pw");
assert.equal(pwInput.getAttribute("value"), null, "setValueAsUser must not mutate HTML value attr");

// Disabled input ignores input/click events.
let fired = false;
pwInput.addEventListener("input", () => { fired = true; });
pwInput.disabled = true;
await pwInput.dispatchEvent("input");
assert.equal(fired, false, "disabled input must ignore input events");
pwInput.disabled = false;

// Clicking Clear sets FormState.pw = "" -> controlled password el.value clears to "".
const clearBtn = querySelector(doc.body, "button:nth-of-type(1)");
await clearBtn.dispatchEvent("click");
assert.equal(pwInput.value, "", "controlled password input must clear when state resets");

// Duplicate keys: initially 3 <p> inside <section>, after Shrink must be exactly 1 <p> (zero orphaned DOM nodes).
const sec = querySelector(doc.body, "section");
const countPs = () => sec.childNodes.filter((n) => n.nodeType === 1 && n.tagName === "P").length;
assert.equal(countPs(), 3);
const shrinkBtn = querySelector(doc.body, "button:nth-of-type(2)");
await shrinkBtn.dispatchEvent("click");
assert.equal(countPs(), 1, "duplicate-key shrink must not orphan DOM nodes");

// 4. ClientStore evicts unreferenced parameterized derives beyond maxDerives.
store.maxDerives = 16;
for (let i = 0; i < 60; i++) {
  store.evalRelationalDerive("ByPrefix", JSON.stringify(["ByPrefix", `p_${i}`]), {
    sourceTable: "Item",
    computeFull: () => [],
    matches: () => false,
  });
}
assert.ok(store.derives.size <= 16, `expected <= 16 derives, got ${store.derives.size}`);

// 5. Migrator drift detection catches dropped Bool CHECK, dropped Int CHECK, and inline UNIQUE.
const mkDb = (ddl) => {
  const h = createSqliteHost(":memory:", ddl);
  return h;
};
const hBool = mkDb(`
  CREATE TABLE "item" ("id" TEXT PRIMARY KEY, "title" TEXT NOT NULL, "flag" INTEGER NOT NULL, "rank" INTEGER NOT NULL CHECK("rank" >= -9007199254740991 AND "rank" <= 9007199254740991)) STRICT;
  CREATE TABLE noon_clients (client_id TEXT PRIMARY KEY, last_mutation_id INTEGER NOT NULL, last_response_json TEXT NOT NULL) STRICT;
`);
assert.throws(() => verifyCatalogDrift(hBool.sql.raw, app.expectedDirectCatalog), /CHECK constraint mismatch/);
hBool.sql.close();

const hInt = mkDb(`
  CREATE TABLE "item" ("id" TEXT PRIMARY KEY, "title" TEXT NOT NULL, "flag" INTEGER NOT NULL CHECK("flag" IN (0, 1)), "rank" INTEGER NOT NULL) STRICT;
  CREATE TABLE noon_clients (client_id TEXT PRIMARY KEY, last_mutation_id INTEGER NOT NULL, last_response_json TEXT NOT NULL) STRICT;
`);
assert.throws(() => verifyCatalogDrift(hInt.sql.raw, app.expectedDirectCatalog), /CHECK constraint mismatch/);
hInt.sql.close();

const hUniq = mkDb(`
  CREATE TABLE "item" ("id" TEXT PRIMARY KEY, "title" TEXT NOT NULL UNIQUE, "flag" INTEGER NOT NULL CHECK("flag" IN (0, 1)), "rank" INTEGER NOT NULL CHECK("rank" >= -9007199254740991 AND "rank" <= 9007199254740991)) STRICT;
  CREATE TABLE noon_clients (client_id TEXT PRIMARY KEY, last_mutation_id INTEGER NOT NULL, last_response_json TEXT NOT NULL) STRICT;
`);
assert.throws(() => verifyCatalogDrift(hUniq.sql.raw, app.expectedDirectCatalog), /inline UNIQUE/);
hUniq.sql.close();

// 6. UUID client_id in client.mjs.
const fs = await import("node:fs");
const clientSrc = fs.readFileSync(path.join(bundle, "client.mjs"), "utf8");
assert.ok(clientSrc.includes("crypto.randomUUID"), "client.mjs should use crypto.randomUUID for client_id");

host.sql.close();
"#;
    run_bundle_script(
        "v08_client_password_dupkey_routes_simdom_and_scaling",
        &bundle,
        script,
    );
    let _ = std::fs::remove_dir_all(&base);
}

#[test]
fn v10_select_and_dialog_errors() {
    let dir = IsolatedTmpDir::new("v10_select_dialog_err");
    let app_path = dir.path().join("app.noon");
    std::fs::write(
        &app_path,
        r#"client resource Ui {
  choice: String = "a"
  text: String = ""
  open_earlier: Bool = false
  open_later: Bool = false
  earlier_clicks: Int = 0
  later_clicks: Int = 0
  submits: Int = 0
}

route "/" to Home {
  when Route::Loading { P("loading") }
  when Route::NotFound { P("not found") }
}

view Home {
  Main {
    P("choice=#{Ui.choice} earlier=#{Ui.earlier_clicks} later=#{Ui.later_clicks} submits=#{Ui.submits}")
    Select(
      aria_label: "Choice",
      value: Ui.choice,
      on_change: { v => Ui.choice <- v }
    ) {
      SelectOption("A", value: "a")
      SelectOption("B", value: "b")
      SelectOption("Disabled Opt", value: "disabled_opt", disabled: true)
    }
    Select(
      aria_label: "Disabled",
      value: "a",
      disabled: true,
      on_change: { _ => }
    ) {
      SelectOption("A", value: "a")
    }
    Form(on_submit: { Ui.submits <- Ui.submits + 1 }) {
      Input(
        aria_label: "Note",
        value: Ui.text,
        on_input: { v => Ui.text <- v }
      )
      Button("Submit", submit: true)
    }
    Button("Open Later", on_click: { Ui.open_later <- true })
    if Ui.open_earlier {
      Dialog(aria_label: "DialogEarlier", on_close: { Ui.open_earlier <- false }) {
        P("earlier dialog")
        Button("Earlier Action", on_click: { Ui.earlier_clicks <- Ui.earlier_clicks + 1 })
      }
    }
    if Ui.open_later {
      Dialog(aria_label: "DialogLater", on_close: { Ui.open_later <- false }) {
        P("later dialog")
        Button("Open Earlier", on_click: { Ui.open_earlier <- true })
        Button("Later Action", on_click: { Ui.later_clicks <- Ui.later_clicks + 1 })
      }
    }
  }
}
"#,
    )
    .expect("write app.noon");

    let run_drive_err = |name: &str, script: &str, expected_err: &str| {
        let drive_path = dir.path().join(format!("{name}.drive"));
        std::fs::write(&drive_path, script).expect("write drive script");
        let out = run_noon_bundle([
            "drive",
            app_path.to_str().unwrap(),
            drive_path.to_str().unwrap(),
        ]);
        assert!(
            !out.status.success(),
            "case `{name}` must fail:\nstdout:\n{}",
            String::from_utf8_lossy(&out.stdout)
        );
        let stderr = String::from_utf8_lossy(&out.stderr);
        assert!(
            stderr.contains(expected_err),
            "case `{name}`: expected stderr containing `{expected_err}`, got:\n{stderr}"
        );
    };

    // 1. Missing option value.
    run_drive_err(
        "select_missing_option",
        "client a1 as public\nconnect a1 /\nselect a1 select \"missing\"\n",
        "no <option> with value \"missing\"",
    );

    // 2. Disabled option.
    run_drive_err(
        "select_disabled_option",
        "client a1 as public\nconnect a1 /\nselect a1 select \"disabled_opt\"\n",
        "<option> \"disabled_opt\" is disabled",
    );

    // 3. Disabled `<select>`.
    run_drive_err(
        "select_disabled_element",
        "client a1 as public\nconnect a1 /\nselect a1 select[aria-label=\"Disabled\"] \"a\"\n",
        "<select> `select[aria-label=\"Disabled\"]` is disabled",
    );

    // 4. Non-`<select>` target.
    run_drive_err(
        "select_non_select_target",
        "client a1 as public\nconnect a1 /\nselect a1 p \"a\"\n",
        "element `p` is not a <select>",
    );

    // 5. While a `Dialog` is open, `select`, `click`, `input`, `focus`, and
    // `submit` targeting elements outside the topmost open dialog each fail
    // with `is inert behind an open dialog`.
    let open_one = "client a1 as public\nconnect a1 /\nclick a1 main > button\n";
    for (case, cmd) in [
        ("inert_select", "select a1 select \"b\"\n"),
        ("inert_click", "click a1 main > button\n"),
        ("inert_input", "input a1 input \"hi\"\n"),
        ("inert_focus", "focus a1 input\n"),
        ("inert_submit", "submit a1 form\n"),
    ] {
        run_drive_err(
            case,
            &format!("{open_one}{cmd}"),
            "is inert behind an open dialog",
        );
    }

    // 6. Two open dialogs (`DialogLater` opened first, `DialogEarlier` opened
    // second — appearing earlier in DOM order): clicking inside the older
    // `DialogLater` fails as inert, while clicking inside the newly opened
    // `DialogEarlier` succeeds.
    let open_both = concat!(
        "client a1 as public\n",
        "connect a1 /\n",
        "click a1 main > button\n",
        "click a1 dialog[aria-label=\"DialogLater\"] button:nth-of-type(1)\n",
    );
    run_drive_err(
        "older_dialog_inert",
        &format!("{open_both}click a1 dialog[aria-label=\"DialogLater\"] button:nth-of-type(2)\n"),
        "is inert behind an open dialog",
    );

    let ok_path = dir.path().join("newer_dialog_ok.drive");
    std::fs::write(
        &ok_path,
        format!("{open_both}click a1 dialog[aria-label=\"DialogEarlier\"] button\ndom a1\n"),
    )
    .expect("write newer_dialog_ok.drive");
    let out_ok = run_noon_bundle([
        "drive",
        app_path.to_str().unwrap(),
        ok_path.to_str().unwrap(),
    ]);
    assert!(
        out_ok.status.success(),
        "clicking inside newly opened DialogEarlier must succeed:\nstdout:\n{}\nstderr:\n{}",
        String::from_utf8_lossy(&out_ok.stdout),
        String::from_utf8_lossy(&out_ok.stderr)
    );
    let stdout = String::from_utf8_lossy(&out_ok.stdout);
    assert!(
        stdout.contains("earlier=1 later=0"),
        "expected DialogEarlier click to increment earlier_clicks:\n{stdout}"
    );
}

#[test]
fn v10_on_key_listener_lifecycle() {
    let base =
        std::env::temp_dir().join(format!("noon_v10_on_key_lifecycle_{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&base);
    std::fs::create_dir_all(&base).unwrap();
    let app = base.join("app.noon");
    let bundle = base.join("dist");
    std::fs::write(
        &app,
        r#"client resource Ui {
  count: Int = 0
}

route "/" to Home {
  when Route::Loading { P("Loading") }
  when Route::NotFound { P("Missing") }
}

view Home {
  Main {
    on_key Key::Char("j") {
      Ui.count <- Ui.count + 1
    }
    if Ui.count % 2 == 0 {
      on_key Key::Char("k") {
        Ui.count <- Ui.count + 10
      }
    }
    P("count=#{Ui.count}")
    Button("Bump", on_click: { Ui.count <- Ui.count + 1 })
  }
}
"#,
    )
    .unwrap();
    let build = Command::new(noon_bin())
        .args([
            "build",
            app.to_str().unwrap(),
            "-o",
            bundle.to_str().unwrap(),
        ])
        .output()
        .unwrap();
    assert!(
        build.status.success(),
        "build failed: {}",
        String::from_utf8_lossy(&build.stderr)
    );
    let script = r#"
import assert from "node:assert/strict";
import path from "node:path";
import { pathToFileURL } from "node:url";
const bundle = process.argv.at(-1);
const load = (f) => import(pathToFileURL(path.join(bundle, f)).href);
const app = await load("server.mjs");
const client = await load("client.mjs");
const { createSqliteHost, createServerHandler } = await load("server_host.mjs");
const { createSimDocument, loadSsrBody, querySelector } = await load("sim_dom.mjs");
const { prepareRuntimeDb } = await load("migrator.mjs");

const host = createSqliteHost(":memory:", "", {
  stmts: app.__STMTS,
  initialTime: 1700000000000,
  seed: 1n,
  deterministicCrypto: true,
});
await prepareRuntimeDb(host, app, { env: "dev" });
const server = createServerHandler(app, host, { css: "", client: "" });
const res = await server.handleRequest({ method: "GET", url: "/", headers: {} });
assert.equal(res.status, 200);

const doc = createSimDocument();
loadSsrBody(doc, res.body);
const store = client.createStore();
const initJson = res.body.match(/<script id="__noon_init" type="application\/json">([\s\S]*?)<\/script>/)[1];
const init = JSON.parse(initJson);
store.applyWireSnapshot(init);

const keydownCount = () => (doc.listeners.get("keydown") ?? []).length;
assert.equal(keydownCount(), 0, "no keydown listener before mount");

const mounted = client.mountRoute(
  doc.body,
  store,
  { clock: { now: () => 1700000000000 }, doc, strictAdopt: true },
  init,
  true,
);
assert.equal(keydownCount(), 1, "exactly one keydown listener while mounted");

const p = querySelector(doc.body, "p");
assert.equal(p.textContent, "count=0");

// Trigger 100 surgical reactive updates (toggling the conditional `on_key` branch too).
for (let i = 1; i <= 100; i++) {
  store.setResourceField("Ui", "count", i);
  store.flush();
  assert.equal(keydownCount(), 1, `keydown listener count drifted on update ${i}`);
}
assert.equal(p.textContent, "count=100");

// Keydown dispatch works while mounted.
const resMounted = await doc.body.dispatchEvent("keydown", { key: "j" });
await resMounted.handlersSettled;
store.flush();
assert.equal(resMounted.defaultPrevented, true);
assert.equal(p.textContent, "count=101");
assert.equal(keydownCount(), 1);

// Unmount removes the listener cleanly.
mounted.unmount();
assert.equal(keydownCount(), 0, "keydown listener count must be 0 after unmount");

// Subsequent keydown does not fire the detached listener.
const resUnmounted = await doc.body.dispatchEvent("keydown", { key: "j" });
await resUnmounted.handlersSettled;
assert.equal(resUnmounted.defaultPrevented, false);

host.sql.close();
"#;
    run_bundle_script("v10_on_key_listener_lifecycle", &bundle, script);
    let _ = std::fs::remove_dir_all(&base);
}

#[test]
fn v10_build_determinism_all_elements() {
    let base =
        std::env::temp_dir().join(format!("noon_v10_det_all_elements_{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&base);
    std::fs::create_dir_all(&base).unwrap();
    let app = base.join("all_elements.noon");
    std::fs::write(
        &app,
        r##"theme T {
  color {
    accent: Color.hex("#2266cc")
    border: Color.hex("#cccccc")
    ink: Color.hex("#111111")
  }
  space {
    xs: 4px
    sm: 8px
    md: 16px
  }
}

synced entity Item {
  title: String
  photo: String
}

policy Item {
  allow [Action::Read, Action::Insert, Action::Update, Action::Delete] for Public
}

client resource Ui {
  active: Bool = false
  choice: String = "a"
  modal_open: Bool = false
  hits: Int = 0
}

query AllItems() {
  Item.all()
}

style PhotoCover {
  width: Size::Fill
  aspect_ratio: (width: 16, height: 9)
  object_fit: ObjectFit::Cover
  overflow: Overflow::Hidden
}

style NoWrapCell {
  white_space: WhiteSpace::NoWrap
  overflow: Overflow::Auto
}

style ToggleCard(active: Bool) {
  border: (width: active ? 2px : 1px, line: Line::Solid, color: active ? Theme.color.accent : Theme.color.border)
  pad: (x: active ? Theme.space.xs : Theme.space.md, y: Theme.space.sm)
}

route "/" to Home {
  when Route::Loading { P("Loading") }
  when Route::NotFound { P("Missing") }
}

route "/about" to About {
  when Route::Loading { P("Loading") }
  when Route::NotFound { P("Missing") }
}

view About {
  Main {
    H1("About")
    Link("Back", to: Routes::Home)
  }
}

view Home {
  items = AllItems()
  Main(style: ToggleCard(active: Ui.active)) {
    on_key Key::Char("f") with [KeyMod::Ctrl] {
      Ui.hits <- Ui.hits + 1
    }
    on_key Key::ArrowDown {
      Ui.active <- !Ui.active
    }
    H1("All Elements")
    Nav {
      Link("About", to: Routes::About)
      Link("Docs", href: "https://example.com/docs", new_tab: true)
    }
    P {
      "Press "
      Kbd("Ctrl+F")
      " for "
      Strong("search")
      " or inspect "
      Code("on_key")
    }
    Pre("line 1\nline 2")
    Img(
      src: "https://cdn.example/banner.png",
      alt: "Banner",
      loading: ImgLoading::Lazy,
      style: PhotoCover,
    )
    Select(
      aria_label: "Filter",
      value: Ui.choice,
      on_change: { v => Ui.choice <- v },
    ) {
      SelectOption("Alpha", value: "a")
      SelectOption("Beta", value: "b")
    }
    Table {
      Thead {
        Tr {
          Th("Title")
          Th("Photo")
        }
      }
      Tbody {
        items.each { item =>
          Tr {
            Td(style: NoWrapCell) {
              Span(item.title)
            }
            Td {
              Img(src: item.photo, alt: item.title)
            }
          }
        }
      }
    }
    Ul {
      Li("Unordered one")
      Li("Unordered two")
    }
    Ol {
      Li("Ordered one")
      Li("Ordered two")
    }
    Button("Open Dialog", on_click: { Ui.modal_open <- true })
    if Ui.modal_open {
      Dialog(aria_label: "Details", on_close: { Ui.modal_open <- false }) {
        on_key Key::Enter with [KeyMod::Ctrl] {
          Ui.modal_open <- false
        }
        P("Dialog content (#{Ui.hits})")
        Button("Close", on_click: { Ui.modal_open <- false })
      }
    }
  }
}
"##,
    )
    .unwrap();

    let d1 = base.join("dist_a");
    let d2 = base.join("dist_b");
    for d in [&d1, &d2] {
        let out = Command::new(noon_bin())
            .args(["build", app.to_str().unwrap(), "-o", d.to_str().unwrap()])
            .output()
            .expect("run noon build");
        assert!(
            out.status.success(),
            "noon build failed: {}",
            String::from_utf8_lossy(&out.stderr)
        );
    }

    let files1 = bundle_files(&d1);
    let files2 = bundle_files(&d2);
    assert_eq!(files1, files2, "builds wrote different file sets");
    for file in ["server.mjs", "client.mjs", "schema.sql", "app.css"] {
        assert!(files1.iter().any(|f| f == file), "build missing `{file}`");
    }
    for file in &files1 {
        let a = std::fs::read(d1.join(file)).unwrap();
        let b = std::fs::read(d2.join(file)).unwrap();
        assert_eq!(a, b, "non-deterministic build output in `{file}`");
    }

    let _ = std::fs::remove_dir_all(&base);
}

/// Builds `src` into a bundle under a fresh temporary directory and returns
/// the directory and the bundle path.
fn build_v11_bundle(tag: &str, src: &str) -> (IsolatedTmpDir, PathBuf) {
    let dir = IsolatedTmpDir::new(tag);
    let app = dir.path().join("app.noon");
    let bundle = dir.path().join("dist");
    std::fs::write(&app, src).unwrap();
    let build = Command::new(noon_bin())
        .args([
            "build",
            app.to_str().unwrap(),
            "-o",
            bundle.to_str().unwrap(),
        ])
        .output()
        .unwrap();
    assert!(
        build.status.success(),
        "build failed: {}",
        String::from_utf8_lossy(&build.stderr)
    );
    (dir, bundle)
}

/// `matchRoute` is the one request-target check: page requests, mutation and
/// server-action envelopes, and reply frames all go through it, `//` targets
/// and dot segments answer `400` before any write, `/_noon/` targets reach no
/// route, and `Routes.<View>` traps `InvalidRoute` for a segment the matcher
/// would reject.
#[test]
fn v11_request_targets() {
    let (_dir, bundle) = build_v11_bundle(
        "v11_request_targets",
        r#"synced entity Item {
  title: String
}

policy Item {
  allow [Action::Read, Action::Update] for Public
}

query AllItems() {
  Item.all()
}

mutation Rename(item: Item, title: String) {
  item.update!(title: title)
}

server action RenameViaAction(item: Item, title: String) {
  item.update!(title: title)
}

policy RenameViaAction {
  allow [Action::Call] for Public
}

route "/tag/:tag?page" to TagPage(tag: String, page: Int = 1) {}
route "/:s" to Single(s: String) {}

view TagPage(tag: String, page: Int) {
  AllItems().each(key: { i => i.id }) { i =>
    P(i.title)
  }
}

view Single(s: String) {
  P(s)
}
"#,
    );
    let script = r#"
import assert from "node:assert/strict";
import path from "node:path";
import { pathToFileURL } from "node:url";
const bundle = process.argv.at(-1);
const load = (f) => import(pathToFileURL(path.join(bundle, f)).href);
const app = await load("server.mjs");
const client = await load("client.mjs");
const { createSqliteHost, createServerHandler } = await load("server_host.mjs");
const { prepareRuntimeDb } = await load("migrator.mjs");

const host = createSqliteHost(":memory:", "", { stmts: app.__STMTS, initialTime: 1700000000000, seed: 1n, deterministicCrypto: true });
await prepareRuntimeDb(host, app, { env: "dev" });
host.sql.raw.run("INSERT INTO item(id, title) VALUES ('i1', 'one')");
const server = createServerHandler(app, host, { css: "", client: "" });
const headers = { "content-type": "application/json", "x-noon-request": "1" };
const title = () => host.sql.raw.get("SELECT title FROM item WHERE id = 'i1'").title;
let mutationId = 0;
const mutate = (p, t) => server.handleRequest({ method: "POST", url: "/_noon/mutate", headers, body: JSON.stringify({
  client_id: `c${++mutationId}`, mutation_id: 1, schema_version: app.schemaVersion, path: p, mutation: "Rename", args: { item: "i1", title: t },
}) });
const action = (p, t) => server.handleRequest({ method: "POST", url: "/_noon/action", headers, body: JSON.stringify({
  schema_version: app.schemaVersion, path: p, action: "RenameViaAction", args: { item: "i1", title: t },
}) });

// Envelopes whose path is not a path answer 400 before the write runs.
for (const p of ["//x/y", "/tag/%2e%2e", "/tag/..", "/tag/%FF", "x", "/a#b", "/a\u0001"]) {
  for (const [kind, send] of [["mutate", mutate], ["action", action]]) {
    const res = await send(p, "bad");
    assert.equal(res.status, 400, `${kind} ${p}: ${res.body}`);
    assert.equal(title(), "one", `${kind} ${p}`);
  }
}

// A canonical query string is a valid envelope path, and its route gets frames.
const tagged = await mutate("/tag/x?page=2", "two");
assert.equal(tagged.status, 200, tagged.body);
assert.equal(title(), "two");
assert.ok(tagged.body.includes("\"two\""), `route frames for /tag/x?page=2: ${tagged.body}`);

// A `/_noon/` path commits and carries no route frames.
for (const [kind, send] of [["mutate", mutate], ["action", action]]) {
  const res = await send("/_noon/x", "three");
  assert.equal(res.status, 200, `${kind}: ${res.body}`);
  assert.equal(title(), "three", kind);
  assert.ok(!res.body.includes("\"three\""), `no route frames for ${kind} /_noon/x: ${res.body}`);
  host.sql.raw.run("UPDATE item SET title = 'two' WHERE id = 'i1'");
}

// Page requests.
const get = (url) => server.handleRequest({ method: "GET", url, headers: {} });
for (const [url, status] of [
  ["/%FF/x/y", 400], ["//x/y", 400], ["/tag/..", 400], ["/tag/%2E%2e", 400], ["http://[invalid", 400],
  ["/_noon", 404], ["/_noon/x", 404], ["/%5fnoon/x", 404], ["/_noon/client.x.mjs", 404], ["/a/b/c", 404],
  ["/tag/x?page=abc", 200], ["/x", 200],
]) {
  const res = await get(url);
  assert.equal(res.status, status, `GET ${url}`);
}
const page = await get("/tag//x/?utm=1&page=02&page=3");
const init = JSON.parse(/<script id="__noon_init" type="application\/json">([\s\S]*?)<\/script>/.exec(page.body)[1]);
assert.equal(init.path, "/tag/x");
assert.deepEqual(init.params, { tag: "x", page: 1 });

// The matcher itself.
assert.deepEqual(app.matchRoute("/tag/a+b?page=7"), { name: "TagPage", params: { tag: "a+b", page: 7 }, canonicalPath: "/tag/a%2Bb?page=7" });
assert.equal(app.matchRoute("/_noon"), null);
assert.deepEqual(app.matchRoute("/tag/."), { badRequest: true });
assert.deepEqual(app.matchRoute("/" + "a".repeat(2048)), { badRequest: true });
assert.deepEqual(app.matchRoute(42), { badRequest: true });

// `Routes.<View>` traps for segments the matcher would reject.
const isTrap = (e) => e.name === "NoonTrap" && e.code === "InvalidRoute";
for (const mod of [app, client]) {
  assert.throws(() => mod.Routes.TagPage("..", 1), isTrap);
  assert.throws(() => mod.Routes.TagPage(".", 1), isTrap);
  assert.throws(() => mod.Routes.TagPage("", 1), isTrap);
  assert.throws(() => mod.Routes.Single("_noon"), isTrap);
  assert.equal(mod.Routes.TagPage("_noon", 1), "/tag/_noon");
  assert.equal(mod.Routes.TagPage("a b!'()*", 2), "/tag/a%20b%21%27%28%29%2A?page=2");
  assert.equal(mod.Routes.Single("..."), "/...");
}
host.sql.close();
"#;
    run_bundle_script("v11_request_targets", &bundle, script);
}

/// A conditional route gate redirects before any route statement runs, and
/// a request it lets through loads the route; `createServerHandler` refuses an
/// app without `checkRouteAuthGate`.
#[test]
fn v11_conditional_gate_http() {
    let (_dir, bundle) = build_v11_bundle(
        "v11_conditional_gate_http",
        r#"enum FeedTab {
  Global
  Following
}

synced entity User {
  email: String
}

auth User

policy User {
  allow [Action::Read] for Viewer { user, u => u.id == user.id }
}

synced entity Article {
  title: String
}

policy Article {
  allow [Action::Read] for Public
}

synced entity Follow {
  follower: Id<User>
  followed: Id<User>
}

policy Follow {
  allow [Action::Read] for Viewer { user, f => f.follower == user.id }
}

synced entity Post {
  title: String
  author: Id<User>
}

policy Post {
  allow [Action::Read] for Public
}

query GlobalArticles(n: Int) -> [Article] {
  Article.all()
    .order { a => a.title }
    .limit(n)
}

query GlobalCount() -> Int {
  Article.all().count()
}

query FollowingPosts(me: Id<User>) -> [Post] {
  Post.all()
    .where { p => Follow.all().where { f => f.follower == me && f.followed == p.author }.any?() }
}

route "/login" to Login {}

route "/?feed&page" to HomePage(feed: FeedTab = FeedTab::Global, page: Int = 1) {
  when Route::Unauthenticated if feed == FeedTab::Following {
    goto Routes::Login
  }
}

view Login {
  P("login")
}

view HomePage(feed: FeedTab, page: Int) {
  match feed {
    FeedTab::Global {
      P("total #{GlobalCount()}")
      GlobalArticles(n: page * 10).each(key: { a => a.id }) { a =>
        P(a.title)
      }
    }
    FeedTab::Following {
      if Some(me) = Viewer.current() {
        FollowingPosts(me: me.id).each(key: { p => p.id }) { p =>
          P(p.title)
        }
      }
    }
  }
}
"#,
    );
    let script = r#"
import assert from "node:assert/strict";
import path from "node:path";
import { pathToFileURL } from "node:url";
const bundle = process.argv.at(-1);
const load = (f) => import(pathToFileURL(path.join(bundle, f)).href);
const app = await load("server.mjs");
const { createSqliteHost, createServerHandler, SESSION_IDLE_TTL_MS } = await load("server_host.mjs");
const { prepareRuntimeDb } = await load("migrator.mjs");

const host = createSqliteHost(":memory:", "", { stmts: app.__STMTS, initialTime: 1700000000000, seed: 1n, deterministicCrypto: true });
await prepareRuntimeDb(host, app, { env: "dev" });
host.sql.raw.run(`INSERT INTO "user"(id, email) VALUES ('u1', 'a@example.com')`);
host.sql.raw.run("INSERT INTO article(id, title) VALUES ('a1', 'first')");
host.sql.raw.run(`INSERT INTO "user"(id, email) VALUES ('u2', 'b@example.com')`);
host.sql.raw.run("INSERT INTO follow(id, follower, followed) VALUES ('f1', 'u1', 'u2')");
host.sql.raw.run("INSERT INTO post(id, title, author) VALUES ('p1', 'followed', 'u2')");
host.sql.raw.run(
  "INSERT INTO noon_sessions(token_hash, user_id, created_at, expires_at) VALUES (?, ?, ?, ?)",
  [host.crypto.sha256Hex("tok"), "u1", 1700000000000, 1700000000000 + SESSION_IDLE_TTL_MS]
);
const server = createServerHandler(app, host, { css: "", client: "" });

// Count the statement-table calls a request makes.
let calls = [];
for (const m of ["all", "get", "run", "exec"]) {
  const f = host.sql[m];
  host.sql[m] = (id, ...rest) => {
    calls.push(app.__STMTS[id]);
    return f(id, ...rest);
  };
}
const get = async (url, cookie) => {
  calls = [];
  const headers = cookie ? { cookie } : {};
  return server.handleRequest({ method: "GET", url, headers });
};

// The gate fires before any route statement.
const blocked = await get("/?feed=following");
assert.equal(blocked.status, 302);
assert.equal(blocked.headers.location, "/login");
assert.deepEqual(calls, [], "a redirected request runs no statement");
const blockedJson = await server.handleRequest({ method: "GET", url: "/?page=2&feed=following", headers: { accept: "application/vnd.noon+json" } });
assert.deepEqual(JSON.parse(blockedJson.body), { status: "redirect", location: "/login" });

// The statements of each feed's slices.
const globalSlice = (s) => s.includes('FROM "article"');
const followingSlice = (s) => s.includes('FROM "post"');

// The public Global feed loads its slices and no Following slice.
const open = await get("/");
assert.equal(open.status, 200);
assert.ok(open.body.includes("first"));
assert.equal(calls.filter(globalSlice).length, 2, calls.join("\n"));
assert.equal(calls.filter(followingSlice).length, 0, calls.join("\n"));

// A signed-in viewer passes the gate: the viewer statement, then the
// Following slices only (`0` Global slice statements).
const mine = await get("/?feed=following", "noon_session=tok");
assert.equal(mine.status, 200, mine.body);
assert.ok(mine.body.includes("followed"));
assert.ok(!mine.body.includes("first"));
assert.ok(calls[0].includes("noon_sessions") || calls[0].includes("\"user\""), calls[0]);
assert.equal(calls.filter(globalSlice).length, 0, calls.join("\n"));
assert.equal(calls.filter(followingSlice).length, 1, calls.join("\n"));

// No route is served ungated.
const { checkRouteAuthGate, ...ungated } = app;
assert.throws(() => createServerHandler(ungated, host, { css: "", client: "" }), /checkRouteAuthGate/);
host.sql.close();
"#;
    run_bundle_script("v11_conditional_gate_http", &bundle, script);
}

/// A paginated route query loads only the requested page: the snapshot of
/// `/` carries one 10-row `Query` slice and no slice with more `Article`
/// rows, and a route that multiplies an unclamped `page` answers `500` on
/// overflow.
#[test]
fn v11_paginated_snapshot() {
    let (_dir, bundle) = build_v11_bundle(
        "v11_paginated_snapshot",
        r#"PAGE_SIZE = 10
MAX_PAGE = 1000

synced entity Article {
  title: String
  created_at: Int
}

policy Article {
  allow [Action::Read] for Public
}

route "/?page" to HomePage(page: Int = 1) {}
route "/raw?page" to RawPage(page: Int = 1) {}

query GlobalArticles(offset: Int, limit: Int) -> [Article] {
  Article.all()
    .order(desc: true) { a => a.created_at }
    .offset(offset)
    .limit(limit)
}

query GlobalArticlesCount() -> Int {
  Article.all().count()
}

view HomePage(page: Int) {
  safe_page = if page < 1 { 1 } else if page > MAX_PAGE { MAX_PAGE } else { page }
  Main {
    P("total #{GlobalArticlesCount()}")
    GlobalArticles(offset: (safe_page - 1) * PAGE_SIZE, limit: PAGE_SIZE).each(key: { a => a.id }) { a =>
      P(a.title)
    }
  }
}

view RawPage(page: Int) {
  GlobalArticles(offset: page * PAGE_SIZE, limit: PAGE_SIZE).each(key: { a => a.id }) { a =>
    P(a.title)
  }
}
"#,
    );
    let script = r#"
import assert from "node:assert/strict";
import path from "node:path";
import { pathToFileURL } from "node:url";
const bundle = process.argv.at(-1);
const load = (f) => import(pathToFileURL(path.join(bundle, f)).href);
const app = await load("server.mjs");
const { createSqliteHost, createServerHandler, startHttpServer } = await load("server_host.mjs");
const { prepareRuntimeDb } = await load("migrator.mjs");

const host = createSqliteHost(":memory:", "", { stmts: app.__STMTS, initialTime: 1700000000000, seed: 1n, deterministicCrypto: true });
await prepareRuntimeDb(host, app, { env: "dev" });
for (let i = 1; i <= 25; i++) {
  host.sql.raw.run("INSERT INTO article(id, title, created_at) VALUES (?, ?, ?)", [`a${String(i).padStart(2, "0")}`, `article ${i}`, i]);
}
const server = createServerHandler(app, host, { css: "", client: "" });
const json = { accept: "application/vnd.noon+json" };

const snap = JSON.parse((await server.handleRequest({ method: "GET", url: "/", headers: json })).body);
assert.equal(snap.status, "ok");
// Row slices are column arrays: the page is one slice of 10 rows, the
// newest first, and no slice carries more `Article` rows.
const rowSlices = snap.slices.filter((s) => Array.isArray(s));
const sizes = rowSlices.map((s) => s[0].length);
assert.deepEqual(sizes, [10], JSON.stringify(snap.slices));
assert.deepEqual(rowSlices[0][0], ["a25", "a24", "a23", "a22", "a21", "a20", "a19", "a18", "a17", "a16"]);
assert.ok(snap.slices.includes(25), JSON.stringify(snap.slices));

const page3 = JSON.parse((await server.handleRequest({ method: "GET", url: "/?page=3", headers: json })).body);
assert.deepEqual(page3.slices.filter((s) => Array.isArray(s)).map((s) => s[0]), [["a05", "a04", "a03", "a02", "a01"]]);

// An unclamped `page * PAGE_SIZE` overflows: the load traps `IntOverflow`
// before any slice statement, and the HTTP server answers `500`.
await assert.rejects(
  server.handleRequest({ method: "GET", url: "/raw?page=9007199254740991", headers: {} }),
  (e) => e.code === "IntOverflow"
);
const fine = await server.handleRequest({ method: "GET", url: "/raw?page=1", headers: {} });
assert.equal(fine.status, 200);
assert.ok(fine.body.includes("article 15") && !fine.body.includes("article 16"), fine.body);
const srv = startHttpServer(app, host, { css: "", client: "" }, 0);
await new Promise((r) => srv.once("listening", r));
try {
  const res = await fetch(`http://127.0.0.1:${srv.address().port}/raw?page=9007199254740991`);
  assert.equal(res.status, 500);
  const ok = await fetch(`http://127.0.0.1:${srv.address().port}/?page=9007199254740991`);
  assert.equal(ok.status, 200);
} finally {
  await new Promise((r) => srv.close(r));
  host.sql.close();
}
"#;
    run_bundle_script("v11_paginated_snapshot", &bundle, script);
}

/// Derive keys are the JSON text of the name and arguments: a `String`
/// argument containing `:` and `None` vs. `Some("")` load and render as
/// distinct calls, and the client store evicts parameterized derives under
/// JSON keys once it exceeds `maxDerives`, keeping derives without
/// parameters.
#[test]
fn v11_derive_keys_and_eviction() {
    let (_dir, bundle) = build_v11_bundle(
        "v11_derive_keys_and_eviction",
        r#"synced entity Item {
  a: String
  b: String
  note: Option<String>
}

policy Item {
  allow [Action::Read] for Public
}

route "/" to Home {}
route "/opt" to Opt {}

query Pair(a: String, b: String) -> Int {
  Item.all().where { i => i.a == a && i.b == b }.count()
}

query Noted(n: Option<String>) -> Int {
  Item.all().where { i => i.note == n }.count()
}

view Home {
  Main {
    P("pq-r #{Pair(a: "p:q", b: "r")}")
    P("p-qr #{Pair(a: "p", b: "q:r")}")
  }
}

view Opt {
  Main {
    P("none #{Noted(n: None)}")
    P("empty #{Noted(n: Some(""))}")
  }
}
"#,
    );
    let script = r#"
import assert from "node:assert/strict";
import path from "node:path";
import { pathToFileURL } from "node:url";
const bundle = process.argv.at(-1);
const load = (f) => import(pathToFileURL(path.join(bundle, f)).href);
const app = await load("server.mjs");
const clientMod = await load("client.mjs");
const { createSqliteHost, createServerHandler } = await load("server_host.mjs");
const { prepareRuntimeDb } = await load("migrator.mjs");

const host = createSqliteHost(":memory:", "", { stmts: app.__STMTS, initialTime: 1700000000000, seed: 1n, deterministicCrypto: true });
await prepareRuntimeDb(host, app, { env: "dev" });
host.sql.raw.run("INSERT INTO item(id, a, b, note) VALUES ('i1', 'p:q', 'r', NULL)");
host.sql.raw.run("INSERT INTO item(id, a, b, note) VALUES ('i2', 'p', 'q:r', '')");
host.sql.raw.run("INSERT INTO item(id, a, b, note) VALUES ('i3', 'p', 'q:r', '')");
const server = createServerHandler(app, host, { css: "", client: "" });

// Server rendering keeps the four calls apart.
const page = await server.handleRequest({ method: "GET", url: "/", headers: {} });
assert.equal(page.status, 200);
const opt = await server.handleRequest({ method: "GET", url: "/opt", headers: {} });
assert.equal(opt.status, 200);
for (const text of ["pq-r 1", "p-qr 2"]) assert.ok(page.body.includes(text), `${text} in ${page.body}`);
for (const text of ["none 1", "empty 2"]) assert.ok(opt.body.includes(text), `${text} in ${opt.body}`);

// The client store keys each count slice by the JSON text of its call.
const snap = JSON.parse((await server.handleRequest({ method: "GET", url: "/", headers: { accept: "application/vnd.noon+json" } })).body);
const store = clientMod.createStore();
store.applyWireSnapshot(snap);
assert.equal(store.getAggregate(JSON.stringify(["Pair", "p:q", "r"])), 1);
assert.equal(store.getAggregate(JSON.stringify(["Pair", "p", "q:r"])), 2);
assert.equal(store.aggregates.size, 2);

// The client's own derives of `None` and `Some("")` are two nodes.
const { createSimDocument, loadSsrBody } = await load("sim_dom.mjs");
const init = JSON.parse(/<script id="__noon_init" type="application\/json">([\s\S]*?)<\/script>/.exec(opt.body)[1]);
const doc = createSimDocument();
loadSsrBody(doc, opt.body);
const optStore = clientMod.createStore();
optStore.applyWireSnapshot(init);
clientMod.mountRoute(doc.body, optStore, { clock: { now: () => 1700000000000 }, doc, countRender: () => {}, strictAdopt: true }, init);
assert.equal(optStore.derives.get(JSON.stringify(["Noted", null])).count, 1);
assert.equal(optStore.derives.get(JSON.stringify(["Noted", ""])).count, 2);
assert.equal(optStore.derives.get(JSON.stringify(["Noted", null])).params, 1);

// Eviction: parameterized derives are victims under JSON keys; a derive
// with no parameters stays.
store.maxDerives = 8;
store.evalAggregateDerive("Zero", JSON.stringify(["Zero"]));
for (let i = 0; i < 40; i++) {
  store.evalAggregateDerive("Pair", JSON.stringify(["Pair", `x:${i}`, "y"]));
}
assert.ok(store.derives.size <= 8, `expected <= 8 derives, got ${store.derives.size}`);
assert.ok(store.derives.has(JSON.stringify(["Zero"])));
assert.equal(store.derives.get(JSON.stringify(["Zero"])).params, 0);
assert.equal(store.derives.get(JSON.stringify(["Pair", "x:39", "y"])).params, 2);
assert.ok(!store.derives.has(JSON.stringify(["Pair", "x:0", "y"])));
host.sql.close();
"#;
    run_bundle_script("v11_derive_keys_and_eviction", &bundle, script);
}
