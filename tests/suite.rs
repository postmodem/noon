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
    assert!(stdout.starts_with("noon 0.4.0"));
}

#[test]
fn fail_programs() {
    let fail_dir = PathBuf::from("tests/fail");
    let mut entries: Vec<PathBuf> = std::fs::read_dir(&fail_dir)
        .expect("read tests/fail")
        .filter_map(|e| e.ok().map(|e| e.path()))
        .filter(|p| p.extension().and_then(|s| s.to_str()) == Some("12pm"))
        .collect();
    entries.sort();
    assert!(!entries.is_empty(), "tests/fail must contain .12pm tests");

    for path in entries {
        let out = Command::new(noon_bin())
            .args(["check", path.to_str().unwrap()])
            .output()
            .expect("run noon check");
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
    let mut dirs = vec![PathBuf::from("tests/plan")];
    if PathBuf::from("examples").is_dir() {
        dirs.push(PathBuf::from("examples"));
    }
    let mut count = 0usize;
    for dir in dirs {
        let mut entries: Vec<PathBuf> = std::fs::read_dir(&dir)
            .expect("read plan dir")
            .filter_map(|e| e.ok().map(|e| e.path()))
            .filter(|p| p.extension().and_then(|s| s.to_str()) == Some("12pm"))
            .collect();
        entries.sort();
        for path in entries {
            let plan_path = path.with_extension("plan");
            if dir.as_os_str() == "examples" && !plan_path.exists() && !update_expect() {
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
            .filter(|p| p.extension().and_then(|s| s.to_str()) == Some("12pm"))
            .collect();
        entries.sort();

        for path in entries {
            let drive_path = path.with_extension("drive");
            if !drive_path.exists() {
                continue;
            }
            count += 1;
            let out = Command::new(noon_bin())
                .args([
                    "drive",
                    path.to_str().unwrap(),
                    drive_path.to_str().unwrap(),
                ])
                .output()
                .expect("run noon drive");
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
            let out2 = Command::new(noon_bin())
                .args([
                    "drive",
                    path.to_str().unwrap(),
                    drive_path.to_str().unwrap(),
                ])
                .output()
                .expect("run noon drive twice");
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
        "tests/drive/reactivity_and_ssr.12pm",
        "examples/screenplay.12pm",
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

        for file in [
            "schema.sql",
            "app.css",
            "server.mjs",
            "client.mjs",
            "seed_entry.mjs",
        ] {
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

#[test]
fn live_http_server_smoke() {
    let base = std::env::temp_dir().join(format!("noon_http_{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&base);
    std::fs::create_dir_all(&base).unwrap();
    let db_path = base.join("app.db");

    // Pick examples/screenplay.12pm once it exists, otherwise tests/drive/auth_and_policies.12pm.
    let prog = if Path::new("examples/screenplay.12pm").exists() {
        "examples/screenplay.12pm"
    } else {
        "tests/drive/auth_and_policies.12pm"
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

    // Start `noon run --port 0 --db <tmp>` first so DDL initializes, or seed right after server prints listening.
    let mut child = Command::new(noon_bin())
        .args([
            "run",
            prog,
            "--port",
            "0",
            "--db",
            db_path.to_str().unwrap(),
        ])
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .expect("spawn noon run");

    let stdout = child.stdout.take().unwrap();
    let mut reader = BufReader::new(stdout);
    let mut line = String::new();
    reader.read_line(&mut line).expect("read listening line");
    let base_url = line
        .trim()
        .strip_prefix("listening ")
        .unwrap_or_else(|| panic!("expected `listening http://...`, got `{line}`"))
        .to_string();

    // Run Node HTTP + SQLite verification script against the live server.
    let verify_js = format!(
        r#"
import assert from "node:assert/strict";
import {{ DatabaseSync }} from "node:sqlite";
import {{ createHash }} from "node:crypto";

const db = new DatabaseSync({db:?});
const token = "smoke_session_token";
const hash = createHash("sha256").update(token).digest("hex");
db.exec(`
  INSERT INTO user(id, email, display_name, password_hash) VALUES ('u1', 'a@example.com', 'Alice', 'super_secret');
  INSERT INTO screenplay(id, title, updated_at) VALUES ('s1', 'Pilot', 1700000000000);
  INSERT INTO membership(id, screenplay, user, role) VALUES ('m1', 's1', 'u1', 'Owner');
  INSERT INTO block(id, _scope, order_key, kind, text, updated_at) VALUES ('b1', 's1', 'V', 'SceneHeading', 'INT. LAB </script> - DAY', 1700000000000);
`);
db.prepare("INSERT INTO noon_sessions(token_hash, user_id, created_at, expires_at) VALUES (?, ?, ?, ?)").run(hash, "u1", Date.now(), Date.now() + 3600_000);
db.close();

const base = {base_url:?};
const cookie = `noon_session=${{token}}`;

// 1. SSR HTML 200 + XSS-safe __noon_init escaping + no raw password_hash
const r1 = await fetch(`${{base}}/scripts/s1`, {{ headers: {{ cookie }} }});
assert.equal(r1.status, 200);
const html1 = await r1.text();
assert.ok(html1.includes("\\u003c/script\\u003e"), "expected escaped </script> in __noon_init");
assert.ok(!html1.includes("super_secret"), "server column must never appear in HTML");

// 2. JSON snapshot 200
const r2 = await fetch(`${{base}}/scripts/s1`, {{ headers: {{ cookie, accept: "application/vnd.noon+json" }} }});
assert.equal(r2.status, 200);
const j2 = await r2.json();
assert.equal(j2.status, "ok");

// 3. CSS 200
const r3 = await fetch(`${{base}}/_noon/app.css`);
assert.equal(r3.status, 200);
assert.ok((await r3.text()).includes("@layer reset"));

// 4. CSRF rejection without X-Noon-Request: 1
const r4 = await fetch(`${{base}}/_noon/mutate`, {{
  method: "POST",
  headers: {{ cookie, "content-type": "application/json" }},
  body: JSON.stringify({{ client_id: "c_smoke", mutation_id: 1, schema_version: {schema_ver:?}, mutation: "UpdateBlockText", args: {{ block: "b1", text: "nope" }} }}),
}});
assert.equal(r4.status, 403);

// 5. Valid mutation + SQLite persistence
const r5 = await fetch(`${{base}}/_noon/mutate`, {{
  method: "POST",
  headers: {{ cookie, "content-type": "application/json", "x-noon-request": "1" }},
  body: JSON.stringify({{ client_id: "c_smoke", mutation_id: 1, schema_version: {schema_ver:?}, mutation: "UpdateBlockText", args: {{ block: "b1", text: "EXT. ROOFTOP - NIGHT" }} }}),
}});
assert.equal(r5.status, 200);
const j5 = await r5.json();
assert.equal(j5.status, "ok");

// 6. Subsequent SSR reflects updated text + auth cache headers
const r6 = await fetch(`${{base}}/scripts/s1`, {{ headers: {{ cookie }} }});
assert.equal(r6.status, 200);
assert.equal(r6.headers.get("cache-control"), "private, no-store");
assert.ok((r6.headers.get("vary") ?? "").toLowerCase().includes("cookie"));
const html6 = await r6.text();
assert.ok(html6.includes("EXT. ROOFTOP - NIGHT"));

// 7. Anonymous GET on protected route returns 302 -> /login (HTML) and JSON redirect
const r7a = await fetch(`${{base}}/scripts/s1`, {{ redirect: "manual" }});
assert.equal(r7a.status, 302);
assert.equal(r7a.headers.get("location"), "/login");
assert.equal(r7a.headers.get("cache-control"), "private, no-store");
assert.ok((r7a.headers.get("vary") ?? "").toLowerCase().includes("cookie"));

const r7b = await fetch(`${{base}}/scripts/s1`, {{ headers: {{ accept: "application/vnd.noon+json" }} }});
assert.equal(r7b.status, 200);
const j7b = await r7b.json();
assert.equal(j7b.status, "redirect");
assert.equal(j7b.location, "/login");

// 8. CSRF rejection on /_noon/action (missing X-Noon-Request & cross-site Sec-Fetch-Site)
const r8a = await fetch(`${{base}}/_noon/action`, {{
  method: "POST",
  headers: {{ "content-type": "application/json" }},
  body: JSON.stringify({{ schema_version: {schema_ver:?}, action: "SignUp", args: {{ email: "x@example.com", display_name: "X", password: "password123" }} }}),
}});
assert.equal(r8a.status, 403);

const r8b = await fetch(`${{base}}/_noon/action`, {{
  method: "POST",
  headers: {{ "content-type": "application/json", "x-noon-request": "1", "sec-fetch-site": "cross-site" }},
  body: JSON.stringify({{ schema_version: {schema_ver:?}, action: "SignUp", args: {{ email: "x@example.com", display_name: "X", password: "password123" }} }}),
}});
assert.equal(r8b.status, 403);

// 9. Live SignUp via POST /_noon/action -> real scrypt hash + Set-Cookie + zero password_hash in payload
const r9 = await fetch(`${{base}}/_noon/action`, {{
  method: "POST",
  headers: {{ "content-type": "application/json", "x-noon-request": "1" }},
  body: JSON.stringify({{ schema_version: {schema_ver:?}, action: "SignUp", args: {{ email: "Live@Example.com", display_name: "Live User", password: "live-password-1" }} }}),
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
  body: JSON.stringify({{ schema_version: {schema_ver:?}, action: "CreateScreenplay", args: {{ title: "Live Script" }} }}),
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
  body: JSON.stringify({{ schema_version: {schema_ver:?}, action: "ChangePassword", args: {{ current_password: "live-password-1", new_password: "live-password-2" }} }}),
}});
assert.equal(r11a.status, 200);
const rotatedCookie = (r11a.headers.get("set-cookie") ?? "").split(";")[0];
assert.ok(rotatedCookie.startsWith("noon_session=") && rotatedCookie !== liveCookie);

const r11b = await fetch(`${{base}}/_noon/action`, {{
  method: "POST",
  headers: {{ cookie: rotatedCookie, "content-type": "application/json", "x-noon-request": "1" }},
  body: JSON.stringify({{ schema_version: {schema_ver:?}, action: "Logout", args: {{}} }}),
}});
assert.equal(r11b.status, 200);
assert.ok((r11b.headers.get("set-cookie") ?? "").includes("Max-Age=0"));

// Old cookie after Logout redirects to /login
const r11c = await fetch(`${{base}}/scripts/${{newScriptId}}`, {{ headers: {{ cookie: rotatedCookie }}, redirect: "manual" }});
assert.equal(r11c.status, 302);
assert.equal(r11c.headers.get("location"), "/login");

// Login with wrong password returns Err; Login with new password returns Ok + fresh cookie
const r11d = await fetch(`${{base}}/_noon/action`, {{
  method: "POST",
  headers: {{ "content-type": "application/json", "x-noon-request": "1" }},
  body: JSON.stringify({{ schema_version: {schema_ver:?}, action: "Login", args: {{ email: "live@example.com", password: "live-password-1" }} }}),
}});
assert.equal(r11d.status, 200);
const j11d = await r11d.json();
assert.equal(j11d.value.__tag, "Err");

const r11e = await fetch(`${{base}}/_noon/action`, {{
  method: "POST",
  headers: {{ "content-type": "application/json", "x-noon-request": "1" }},
  body: JSON.stringify({{ schema_version: {schema_ver:?}, action: "Login", args: {{ email: "live@example.com", password: "live-password-2" }} }}),
}});
assert.equal(r11e.status, 200);
const j11e = await r11e.json();
assert.equal(j11e.value.__tag, "Ok");
assert.ok((r11e.headers.get("set-cookie") ?? "").startsWith("noon_session="));
"#,
        db = db_path.to_str().unwrap(),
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
theme Studio
  color
    bg: Color(246, 244, 239, 255)
    ink: Color.hex("#1c1917ff")
  end
end

theme Studio, when: Media::Dark
  color
    bg: Color.hex("#141312")
  end
end

style BoxA
  bg: Color(28, 25, 23, 128)
end

style BoxA, when: State::Hover
  ink: color.ink
end

style BoxA, when: Media::Print
  bg: Color.hex("#1c191780")
end

style BoxB
  bg: Color.hex("#1c191780")
end

route "/" -> Home
  loading
    P("...")
  end
  not_found
    P("...")
  end
end

view Home
  Main(style: BoxA) do
    P("hi", style: BoxB)
  end
end
"##;

    // Reverse theme overlay and style overlay declaration order; output must be byte-identical.
    let prog_b = r##"
theme Studio, when: Media::Dark
  color
    bg: Color.hex("#141312")
  end
end

theme Studio
  color
    bg: Color.hex("#f6f4ef")
    ink: Color(28, 25, 23)
  end
end

style BoxA, when: Media::Print
  bg: Color(28, 25, 23, 128)
end

style BoxA, when: State::Hover
  ink: color.ink
end

style BoxA
  bg: Color.hex("#1c191780")
end

style BoxB
  bg: Color(28, 25, 23, 128)
end

route "/" -> Home
  loading
    P("...")
  end
  not_found
    P("...")
  end
end

view Home
  Main(style: BoxA) do
    P("hi", style: BoxB)
  end
end
"##;

    let path_a = base.join("a.12pm");
    let path_b = base.join("b.12pm");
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

    let _ = std::fs::remove_dir_all(&base);
}

#[test]
fn v03_query_and_css_checks() {
    let base = std::env::temp_dir().join(format!("noon_v03_check_{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&base);
    std::fs::create_dir_all(&base).unwrap();

    // Zero-parameter `query` declaration and bare call check cleanly under `noon check`.
    let query_prog = r#"
synced entity Post
  title: String
  published: Bool
end

policy Post
  allow Action::Read, for: Public
end

query PublicPosts
  Post.all.where do |p| p.published end
end

view Feed
  posts = PublicPosts
  Main do
    posts.each(key: |p| p.id) do |p|
      P(p.title)
    end
  end
end
"#;
    let qpath = base.join("zero_arg_query.12pm");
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
        .args(["emit-css", "tests/drive/v03_cleanup.12pm"])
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
enum Role
  Reader
  Owner
  Editor
end

scope Project
  name: String
  stamped updated_at: Instant
end

policy Project
  allow Action::Read, for: Public
end

synced entity Member, in: Project
  email: String
  role: Role
  server secret_note: String = ""
  index by_role(role)
  unique index by_email(email)
end

policy Member
  allow Action::Read, for: Public
end

derive MembersByRole(p: Project)
  Member.in(p).order do |m| m.role end
end

def discard_demo -> Int
  _ = 42
  _ = "different type"
  _ = Role::Owner
  7
end

route "/p/:p" -> Page(p: Project)
  loading
    P("Loading...")
  end
  not_found
    P("Not found")
  end
end
view Page(p: Project)
  rows = MembersByRole(p)
  Main do
    rows.each(key: |m| m.id) do |m|
      P("#{m.email}:#{m.role}")
    end
  end
end
"##;

    // Reorder enum variants, columns, indexes, and table declarations.
    let prog_b = r##"
enum Role
  Owner
  Editor
  Reader
end

synced entity Member, in: Project
  server secret_note: String = ""
  role: Role
  email: String
  unique index by_email(email)
  index by_role(role)
end

policy Member
  allow Action::Read, for: Public
end

scope Project
  stamped updated_at: Instant
  name: String
end

policy Project
  allow Action::Read, for: Public
end

derive MembersByRole(p: Project)
  Member.in(p).order do |m| m.role end
end

route "/p/:p" -> Page(p: Project)
  loading
    P("Loading...")
  end
  not_found
    P("Not found")
  end
end
view Page(p: Project)
  rows = MembersByRole(p)
  Main do
    rows.each(key: |m| m.id) do |m|
      P("#{m.email}:#{m.role}")
    end
  end
end
"##;

    // Toggling `server` column -> `synced` must change schema_version.
    let prog_c = prog_a.replace(
        "server secret_note: String = \"\"",
        "secret_note: String = \"\"",
    );

    // Toggling `stamped` must change schema_version.
    let prog_d = prog_a.replace("stamped updated_at: Instant", "updated_at: Instant");

    let pa = base.join("a.12pm");
    let pb = base.join("b.12pm");
    let pc = base.join("c.12pm");
    let pd = base.join("d.12pm");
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
        sql.contains("role TEXT NOT NULL CHECK(role IN ('Editor', 'Owner', 'Reader'))"),
        "expected sorted TEXT CHECK for unit enum:\n{sql}"
    );
    assert!(
        sql.contains("ORDER BY t.role COLLATE BINARY ASC"),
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
bootstrapSystemTables(host.sql);
assert.equal(Number(host.sql.get("PRAGMA foreign_keys;").foreign_keys), 1);
assert.equal(Number(host.sql.get("PRAGMA busy_timeout;").timeout), 5000);
assert.equal(String(host.sql.get("PRAGMA journal_mode;").journal_mode).toLowerCase(), "wal");
assert.equal(Number(host.sql.get("PRAGMA synchronous;").synchronous), 1);
const tables = host.sql.all("SELECT name FROM sqlite_schema WHERE type = 'table' AND name NOT LIKE 'sqlite_%' ORDER BY name;").map((r) => r.name);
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

    let prog = "tests/drive/v05_seeding.12pm";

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
    let run1 = Command::new(noon_bin())
        .args([
            "seed",
            prog,
            "DemoApp",
            "--db",
            dev_db.to_str().unwrap(),
            "--json",
        ])
        .output()
        .expect("noon seed DemoApp 1");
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

    let run2 = Command::new(noon_bin())
        .args([
            "seed",
            prog,
            "DemoApp",
            "--db",
            dev_db.to_str().unwrap(),
            "--json",
        ])
        .output()
        .expect("noon seed DemoApp 2");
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
    let refuse1 = Command::new(noon_bin())
        .args([
            "seed",
            prog,
            "DemoApp",
            "--db",
            prod_db.to_str().unwrap(),
            "--env",
            "prod",
        ])
        .output()
        .expect("refuse dev seed on --env prod");
    assert!(
        !refuse1.status.success(),
        "dev seed must fail with --env prod"
    );
    let err1 = String::from_utf8_lossy(&refuse1.stderr);
    assert!(
        err1.contains("cannot run dev/test seed `DemoApp` against a production database"),
        "expected prod refusal diagnostic:\n{err1}"
    );

    let boot_ok = Command::new(noon_bin())
        .args([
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
        ])
        .output()
        .expect("bootstrap seed on prod DB");
    assert!(
        boot_ok.status.success(),
        "bootstrap seed must succeed on prod DB:\n{}",
        String::from_utf8_lossy(&boot_ok.stderr)
    );

    let refuse2 = Command::new(noon_bin())
        .args(["seed", prog, "DemoApp", "--db", prod_db.to_str().unwrap()])
        .output()
        .expect("refuse dev seed on prod-tagged DB");
    assert!(
        !refuse2.status.success(),
        "dev seed must fail on prod-tagged DB even without --env prod"
    );

    // 4. `noon run --seed` validates unknown seed name before opening DB / binding port.
    let bad_run = Command::new(noon_bin())
        .args(["run", prog, "--seed", "NoSuchSeed"])
        .output()
        .expect("noon run --seed unknown");
    assert!(!bad_run.status.success());
    assert!(String::from_utf8_lossy(&bad_run.stderr).contains("unknown seed `NoSuchSeed`"));

    let _ = std::fs::remove_dir_all(&base);
}

#[test]
fn v05_slice3_migration_fold_and_create() {
    let base = std::env::temp_dir().join(format!("noon_v05_slice3_{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&base);
    std::fs::create_dir_all(&base).unwrap();

    let app_path = base.join("app.12pm");
    let mig_dir = base.join("migrations");

    let v1 = r#"
enum Role
  Owner
  Reader
  Guest
end

enum UiTone
  Info
  Warn
end

synced entity User
  email: String
  server password_hash: String
  unique index by_email(email)
end

policy User
  allow Action::Read, for: Public
end

auth User

scope Screenplay
  title: String
  subtitle: Option<String>
  stamped updated_at: Instant
end

policy Screenplay
  allow Action::Read, for: Public
end

synced entity Block, in: Screenplay
  text: String
  role: Role
  server internal_flag: Bool = false
end

policy Block
  allow Action::Read, for: Public
end

def clean_label(s: String) -> String
  s.trim.to_lower
end

def read_user_email(u: User) -> String
  u.email
end
"#;
    std::fs::write(&app_path, v1).unwrap();

    // 1. `noon migrate create` scaffolds `0001_initial.12pm` cleanly and passes `noon check`.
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
    let m1_src = std::fs::read_to_string(mig_dir.join("0001_initial.12pm")).unwrap();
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
    assert!(!mig_dir.join("0002_v2_evolve.12pm").exists());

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
    //    and succeeds with explicit `alter_column ..., using: |r| case r.subtitle ...` + `backfill` calling schema-independent `clean_label`.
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
    assert!(String::from_utf8_lossy(&narrow_refuse.stderr).contains("using: |r|"));

    let m3_path = mig_dir.join("0003_narrow_sub.12pm");
    std::fs::write(
        &m3_path,
        r##"migration 0003, name: "narrow_sub"
  alter_column Screenplay.subtitle: String, using: |r| case r.subtitle when Some(v) then v.trim.to_lower when None then "default-#{r.title}" end
  backfill
    rows = Screenplay.all
    rows.each do |s|
      s.update(subtitle: clean_label(s.subtitle))
    end
  end
end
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

    // 5. Negative static checks: schema-dependent def in backfill, `.despawn` in rebuild migration,
    //    `Password.hash` with DDL, and bad header `migration 1`.
    let bad_dir = base.join("bad_migs");
    std::fs::create_dir_all(&bad_dir).unwrap();
    std::fs::copy(
        mig_dir.join("0001_initial.12pm"),
        bad_dir.join("0001_initial.12pm"),
    )
    .unwrap();
    std::fs::copy(
        mig_dir.join("0002_v2_evolve.12pm"),
        bad_dir.join("0002_v2_evolve.12pm"),
    )
    .unwrap();
    std::fs::write(
        bad_dir.join("0003_bad_backfill.12pm"),
        r#"migration 0003, name: "bad_backfill"
  alter_column Screenplay.subtitle: String, using: |r| case r.subtitle when Some(v) then v when None then "" end
  backfill
    _ = Password.hash("secret")
    users = User.all
    users.each do |u|
      _ = read_user_email(u)
      u.despawn
    end
  end
end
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
        bad_err.contains("cannot call schema-dependent `def` `read_user_email` inside `backfill`"),
        "{bad_err}"
    );
    assert!(
        bad_err.contains(
            "cannot call `.despawn` inside `backfill` in a migration that rebuilds tables"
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
        bad_hdr_dir.join("0001_bad.12pm"),
        "migration 1, name: \"bad\"\nend\n",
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
