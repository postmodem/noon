//! `noon prove`: checks a program's certificate with the pinned Lean
//! toolchain in a temporary Lake project holding the embedded prelude, re-checks
//! it with `leanchecker`, audits the axioms of `guarantees`, and prints the
//! guarantees report (Spec 0008 §3.2, §4).

use std::collections::BTreeSet;
use std::path::{Path, PathBuf};
use std::process::Command;

use crate::emit::lean;
use crate::nir::ServerPlan;
use crate::nir_interp::json_string;
use crate::rir::{RirProgram, sql_table_name};
use crate::sqlterm::{Label, Question};
use crate::tir::{TirProgram, Ty};

include!(concat!(env!("OUT_DIR"), "/prelude.rs"));

/// The Lean version `noon prove` needs.
pub const LEAN_VERSION: &str = "4.35.0";

/// The axioms a certificate's `guarantees` may depend on.
const ALLOWED_AXIOMS: [&str; 3] = ["propext", "Classical.choice", "Quot.sound"];

/// The file in a prebuilt prelude holding its source hash.
pub const PRELUDE_HASH_FILE: &str = "noon-prelude.sha256";

const FAILURE: u8 = 1;
const USAGE: u8 = 2;

/// The prelude's source hash: the SHA-256 of, for each embedded file in path
/// order, its path, a NUL byte, its length in decimal, a NUL byte, and its
/// bytes.
pub fn prelude_hash() -> String {
    let mut all = Vec::new();
    for (path, bytes) in PRELUDE {
        all.extend_from_slice(path.as_bytes());
        all.push(0);
        all.extend_from_slice(bytes.len().to_string().as_bytes());
        all.push(0);
        all.extend_from_slice(bytes);
    }
    crate::sha256::sha256_hex_prefix(&all, 64)
}

fn version_message() -> String {
    format!(
        "noon: `noon prove` needs Lean {LEAN_VERSION}: run `nix run .#prove -- FILE` or use `nix develop .#proofs`"
    )
}

/// Whether `p` is an existing executable file.
fn is_executable(p: &Path) -> bool {
    if !p.is_file() {
        return false;
    }
    #[cfg(unix)]
    {
        use std::os::unix::fs::PermissionsExt;
        std::fs::metadata(p).is_ok_and(|m| m.permissions().mode() & 0o111 != 0)
    }
    #[cfg(not(unix))]
    {
        true
    }
}

/// The directory holding `tool`: non-empty `NOON_LEAN`, else the first `PATH`
/// entry that has it.
fn find_tool(tool: &str) -> Option<PathBuf> {
    if let Some(dir) = std::env::var_os("NOON_LEAN").filter(|d| !d.is_empty()) {
        let p = PathBuf::from(dir).join(tool);
        return is_executable(&p).then_some(p);
    }
    std::env::split_paths(&std::env::var_os("PATH")?)
        .map(|d| d.join(tool))
        .find(|p| is_executable(p))
}

fn output(cmd: &mut Command) -> Option<String> {
    let out = cmd.output().ok()?;
    out.status
        .success()
        .then(|| String::from_utf8_lossy(&out.stdout).into_owned())
}

/// The pinned toolchain: `lean`, `lake`, and `leanchecker` (whose version is
/// that of the `lean` beside it), or `None` when one is missing or another
/// version.
struct Toolchain {
    lake: PathBuf,
    path_env: std::ffi::OsString,
}

fn toolchain() -> Option<Toolchain> {
    let lean = find_tool("lean")?;
    let lake = find_tool("lake")?;
    let checker = find_tool("leanchecker")?;
    let lean_v = output(Command::new(&lean).arg("--version"))?;
    if !lean_v.starts_with(&format!("Lean (version {LEAN_VERSION},")) {
        return None;
    }
    let lake_v = output(Command::new(&lake).arg("--version"))?;
    if !lake_v.contains(&format!("(Lean version {LEAN_VERSION})")) {
        return None;
    }
    let beside = checker.parent()?.join("lean");
    let checker_v = output(Command::new(&beside).arg("--version"))?;
    if !checker_v.starts_with(&format!("Lean (version {LEAN_VERSION},")) {
        return None;
    }
    let mut dirs = vec![
        lean.parent()?.to_path_buf(),
        lake.parent()?.to_path_buf(),
        checker.parent()?.to_path_buf(),
    ];
    if let Some(p) = std::env::var_os("PATH") {
        dirs.extend(std::env::split_paths(&p));
    }
    Some(Toolchain {
        lake,
        path_env: std::env::join_paths(dirs).ok()?,
    })
}

/// The SQLite version of `node:sqlite`.
fn sqlite_version() -> Option<String> {
    let node = std::env::var("NOON_NODE").unwrap_or_else(|_| "node".into());
    let v = output(
        Command::new(node)
            .arg("--disable-warning=ExperimentalWarning")
            .arg("-e")
            .arg("const { DatabaseSync } = require('node:sqlite'); process.stdout.write(new DatabaseSync(':memory:').prepare('SELECT sqlite_version() AS v').get().v);")
            .env_remove("LD_LIBRARY_PATH"),
    )?;
    Some(v.trim().to_string())
}

/// An owned temporary directory removed automatically on drop.
struct TempDir(PathBuf);

impl TempDir {
    fn new() -> std::io::Result<Self> {
        let base = std::env::temp_dir();
        for i in 0..1000u32 {
            let nanos = std::time::SystemTime::now()
                .duration_since(std::time::UNIX_EPOCH)
                .map(|d| d.subsec_nanos())
                .unwrap_or(0);
            let p = base.join(format!("noon-prove-{}-{nanos}-{i}", std::process::id()));
            let mut builder = std::fs::DirBuilder::new();
            #[cfg(unix)]
            {
                use std::os::unix::fs::DirBuilderExt;
                builder.mode(0o700);
            }
            if builder.create(&p).is_ok() {
                return Ok(TempDir(p));
            }
        }
        Err(std::io::Error::other("cannot create a temporary directory"))
    }

    fn path(&self) -> &Path {
        &self.0
    }
}

impl Drop for TempDir {
    fn drop(&mut self) {
        let _ = std::fs::remove_dir_all(&self.0);
    }
}

fn copy_tree(from: &Path, to: &Path) -> std::io::Result<()> {
    std::fs::create_dir_all(to)?;
    for e in std::fs::read_dir(from)? {
        let e = e?;
        let ft = e.file_type()?;
        if ft.is_symlink() {
            return Err(std::io::Error::other(format!(
                "refusing symlink in prebuilt prelude: {}",
                e.path().display()
            )));
        }
        let p = e.path();
        let q = to.join(e.file_name());
        if ft.is_dir() {
            copy_tree(&p, &q)?;
        } else if ft.is_file() {
            std::fs::copy(&p, &q)?;
            let mut perm = std::fs::metadata(&q)?.permissions();
            #[allow(clippy::permissions_set_readonly_false)]
            perm.set_readonly(false);
            std::fs::set_permissions(&q, perm)?;
        }
    }
    let mut perm = std::fs::metadata(to)?.permissions();
    #[allow(clippy::permissions_set_readonly_false)]
    perm.set_readonly(false);
    std::fs::set_permissions(to, perm)
}

/// Writes the Lake project: the embedded prelude, a `Cert` library, the
/// certificate, and, when `NOON_LEAN_PRELUDE` names a prebuilt prelude with
/// the embedded source hash, its build.
fn write_project(dir: &Path, cert: &str) -> std::io::Result<()> {
    for (path, bytes) in PRELUDE {
        let p = dir.join(path);
        if let Some(parent) = p.parent() {
            std::fs::create_dir_all(parent)?;
        }
        std::fs::write(&p, bytes)?;
    }
    let lakefile = dir.join("lakefile.toml");
    let mut config = std::fs::read_to_string(&lakefile)?;
    config.push_str("\n[[lean_lib]]\nname = \"Cert\"\n");
    std::fs::write(&lakefile, config)?;
    std::fs::write(dir.join("Cert.lean"), cert)?;
    if let Some(prebuilt) = std::env::var_os("NOON_LEAN_PRELUDE").filter(|d| !d.is_empty()) {
        let prebuilt = PathBuf::from(prebuilt);
        let recorded =
            std::fs::read_to_string(prebuilt.join(PRELUDE_HASH_FILE)).unwrap_or_default();
        if recorded.trim() == prelude_hash() && prebuilt.join(".lake").is_dir() {
            copy_tree(&prebuilt.join(".lake"), &dir.join(".lake"))?;
        } else {
            eprintln!(
                "noon: the prebuilt prelude in NOON_LEAN_PRELUDE does not match this compiler; building the embedded prelude"
            );
        }
    }
    Ok(())
}

struct Run {
    ok: bool,
    text: String,
}

fn lake(tc: &Toolchain, dir: &Path, args: &[&str]) -> Run {
    let out = Command::new(&tc.lake)
        .args(args)
        .current_dir(dir)
        .env("PATH", &tc.path_env)
        .env_remove("LD_LIBRARY_PATH")
        .env_remove("LEAN_PATH")
        .env_remove("LEAN_SRC_PATH")
        .env_remove("LEAN_SYSROOT")
        .env_remove("ELAN_TOOLCHAIN")
        .output();
    match out {
        Ok(o) => {
            let mut text = String::from_utf8_lossy(&o.stdout).into_owned();
            text.push_str(&String::from_utf8_lossy(&o.stderr));
            let prefix = format!("{}/", dir.display());
            Run {
                ok: o.status.success(),
                text: text.replace(&prefix, ""),
            }
        }
        Err(e) => Run {
            ok: false,
            text: format!("cannot run lake: {e}\n"),
        },
    }
}

/// The first error of Lean's output.
fn first_error(text: &str) -> String {
    let lines: Vec<&str> = text.lines().collect();
    match lines.iter().position(|l| l.contains("error")) {
        Some(i) => lines[i..]
            .iter()
            .enumerate()
            .take_while(|(k, l)| {
                *k == 0
                    || !(l.starts_with("Some required")
                        || l.starts_with("info:")
                        || l.starts_with("error:")
                        || l.starts_with("✖"))
            })
            .take(6)
            .map(|(_, l)| *l)
            .collect::<Vec<_>>()
            .join("\n"),
        None => lines
            .iter()
            .rev()
            .take(6)
            .rev()
            .cloned()
            .collect::<Vec<_>>()
            .join("\n"),
    }
}

/// Checks the certificate: build, `leanchecker`, axiom audit. `Err` holds
/// the failure's report.
fn check(tc: &Toolchain, dir: &Path, cert: &str) -> Result<(), String> {
    let build = lake(tc, dir, &["build", "Noon", "Cert"]);
    if !build.ok {
        let mut body: String = cert
            .lines()
            .filter(|l| !l.starts_with("theorem "))
            .map(|l| format!("{l}\n"))
            .collect();
        body.push_str("#eval IO.println (Noon.explainLine cert)\n");
        let explain = match std::fs::write(dir.join("Explain.lean"), body) {
            Ok(()) => lake(tc, dir, &["env", "lean", "Explain.lean"]),
            Err(e) => Run {
                ok: false,
                text: e.to_string(),
            },
        };
        let line = if explain.ok {
            explain.text.trim().to_string()
        } else {
            "explain did not run".to_string()
        };
        return Err(format!(
            "noon: the certificate does not check: {line}\n{}\n",
            first_error(&build.text)
        ));
    }
    let checker = lake(tc, dir, &["env", "leanchecker", "Cert"]);
    if !checker.ok {
        return Err(format!(
            "noon: leanchecker rejects the certificate\n{}\n",
            first_error(&checker.text)
        ));
    }
    if let Err(e) = std::fs::write(
        dir.join("Axioms.lean"),
        "import Cert\n#print axioms guarantees\n",
    ) {
        return Err(format!("noon: {e}\n"));
    }
    let audit = lake(tc, dir, &["env", "lean", "Axioms.lean"]);
    let axioms = audit
        .text
        .trim()
        .strip_prefix("'guarantees' depends on axioms: [")
        .and_then(|s| s.strip_suffix(']'));
    let ok = audit.ok
        && match axioms {
            Some(list) => list
                .split(',')
                .map(str::trim)
                .all(|a| ALLOWED_AXIOMS.contains(&a)),
            None => audit.text.trim() == "'guarantees' does not depend on any axioms",
        };
    if !ok {
        return Err(format!(
            "noon: the axiom audit of `guarantees` fails\n{}\n",
            audit.text.trim()
        ));
    }
    Ok(())
}

/// `noon prove`.
pub fn run(tir: &TirProgram, rir: &RirProgram, server: &ServerPlan, file: &Path, json: bool) -> u8 {
    let Some(tc) = toolchain() else {
        eprintln!("{}", version_message());
        return USAGE;
    };
    let Some(sqlite) = sqlite_version() else {
        eprintln!(
            "noon: `noon prove` cannot read the SQLite version of `node:sqlite` (set NOON_NODE)"
        );
        return USAGE;
    };
    let base: String = file
        .file_name()
        .map(|n| n.to_string_lossy().into_owned())
        .unwrap_or_default()
        .chars()
        .map(|c| if c.is_control() { ' ' } else { c })
        .collect();
    let cert = lean::emit_lean(tir, rir, server, &base);
    let dir = match TempDir::new() {
        Ok(d) => d,
        Err(e) => {
            eprintln!("noon: {e}");
            return FAILURE;
        }
    };
    let result = match write_project(dir.path(), &cert) {
        Ok(()) => check(&tc, dir.path(), &cert),
        Err(e) => Err(format!("noon: {e}\n")),
    };
    drop(dir);
    if let Err(msg) = result {
        eprint!("{msg}");
        return FAILURE;
    }
    let r = report(tir, rir, server, &base, &sqlite);
    print!("{}", if json { r.json() } else { r.text() });
    0
}

// ---------------------------------------------------------------------------
// The guarantees report.

/// The report's content.
pub struct Report {
    header: Vec<(&'static str, String)>,
    proved: Vec<String>,
    tested: Vec<String>,
    assumed: Vec<String>,
    not_claimed: Vec<String>,
    reveal_points: Vec<String>,
}

fn table_display(tir: &TirProgram, sql: &str) -> String {
    let names = tir
        .scopes
        .iter()
        .map(|s| &s.name)
        .chain(tir.entities.iter().map(|s| &s.name))
        .chain(tir.components.iter().map(|s| &s.name))
        .chain(tir.tags.iter().map(|s| &s.name));
    for n in names {
        if sql_table_name(n) == sql {
            return n.clone();
        }
    }
    sql.to_string()
}

fn question_display(tir: &TirProgram, q: &Question) -> String {
    format!(
        "{}.{}{}",
        table_display(tir, &q.table),
        crate::policy_sql::action_name(q.action),
        if q.own { " (own rules)" } else { "" }
    )
}

fn thousands(n: u64) -> String {
    let s = n.to_string();
    let mut out = String::new();
    for (i, c) in s.chars().enumerate() {
        if i > 0 && (s.len() - i).is_multiple_of(3) {
            out.push(',');
        }
        out.push(c);
    }
    out
}

fn uses_order_key(tir: &TirProgram) -> bool {
    let cols = tir
        .scopes
        .iter()
        .flat_map(|s| &s.columns)
        .chain(tir.entities.iter().flat_map(|s| &s.columns))
        .chain(tir.components.iter().flat_map(|s| &s.columns));
    cols.into_iter().any(|c| {
        matches!(&c.ty, Ty::OrderKey) || matches!(&c.ty, Ty::Option(i) if **i == Ty::OrderKey)
    })
}

/// The report of a program whose certificate checks.
pub fn report(
    tir: &TirProgram,
    rir: &RirProgram,
    server: &ServerPlan,
    base: &str,
    sqlite: &str,
) -> Report {
    let rbr = lean::row_by_row(tir, server);
    let mut sql_questions: BTreeSet<String> = BTreeSet::new();
    let mut positions = 0;
    for e in &server.entries {
        for l in e.stmt.labels() {
            if let Label::Question(q) | Label::ById(q, _) = l {
                sql_questions.insert(question_display(tir, q));
                positions += 1;
            }
        }
        if let Some(j) = &e.join {
            sql_questions.insert(question_display(tir, &j.q));
            positions += 1;
        }
    }
    let mut js_questions: BTreeSet<String> = BTreeSet::new();
    let mut sites = 0;
    for d in &server.decisions {
        if let Label::Question(q) = &d.label {
            js_questions.insert(question_display(tir, q));
            sites += 1;
        }
    }
    let routes = rir.routes.len();
    let mut proved = vec![
        format!(
            "policy SQL equals the policy rules: {} questions at {positions} statement positions",
            sql_questions.len()
        ),
        format!(
            "JavaScript policy checks equal the policy rules: {} questions at {sites} sites",
            js_questions.len()
        ),
        format!(
            "every policy position is checked: {} decided row by row",
            rbr.questions.len()
        ),
        format!(
            "route loads send server data only through reveal points: {routes} of {routes} routes"
        ),
        format!(
            "statement texts and DDL are the printed forms of the proved terms: {} statements",
            server.stmts.len()
        ),
    ];
    let order_key = uses_order_key(tir);
    if order_key {
        proved.push(
            "OrderKey model: results are valid and ordered; traps exactly as documented".into(),
        );
    }
    proved.push(
        "SafeUrl model: accepted URLs match the exact grammar; no control chars, spaces, userinfo, or dangerous schemes"
            .into(),
    );
    proved.push(
        "KeyBind model: dispatch isolates dialog/page scopes, IME composition, Escape, text fields, and focused controls"
            .into(),
    );
    proved.push(
        "QueryCodec model: query strings round-trip, format canonically, parse missing or malformed values to defaults, and carry no injection"
            .into(),
    );
    proved.push(
        "SQL model: a policy-checked EXISTS checks the inner table's read policy; LIMIT/OFFSET pages are bounded, ordered prefixes of rows that pass the read policy"
            .into(),
    );
    let gates: usize = tir
        .routes
        .iter()
        .map(|r| usize::from(r.unauth_gate.is_some()) + usize::from(r.auth_gate.is_some()))
        .sum();
    if gates > 0 {
        proved.push(format!(
            "route auth gates reveal nothing beyond the unguarded load, and each prints to its guard text: {gates} gates"
        ));
    }
    let mut tested = vec![format!(
        "server actions send server data only through reveal points: {} actions (tests/fail/v08_*, v08_confinement_*)",
        tir.server_actions.len()
    )];
    if order_key {
        tested.push(format!(
            "the Rust and JavaScript OrderKey agree with the model: {} key pairs (OrderKey differential)",
            thousands(1_485_300)
        ));
    }
    tested.push(format!(
        "the Rust and JavaScript SafeUrl agree with the model: {} URLs (SafeUrl differential)",
        thousands(50_247)
    ));
    tested.push(format!(
        "the JavaScript KeyBind matcher agrees with the model: {} cases (KeyBind differential)",
        thousands(5_780)
    ));
    tested.push(format!(
        "the Rust and JavaScript QueryCodec agree with the model: {} inputs (QueryCodec differential)",
        thousands(60_643)
    ));
    let named: Vec<String> = rbr
        .questions
        .iter()
        .map(|q| question_display(tir, q))
        .collect();
    tested.push(if named.is_empty() {
        "questions decided row by row agree with the general definition: none".to_string()
    } else {
        format!(
            "questions decided row by row agree with the general definition: {} ({}) (oracle drive run)",
            named.len(),
            named.join(", ")
        )
    });
    for t in [
        "the certificate's statement texts and DDL are the bundle's, and each JavaScript decision text is at its site (v08_certificate_matches_bundle)",
        "the Lean model of the printed JavaScript fragment agrees with Node (JavaScript differential)",
        "every statement has a certificate term (v08_statement_shapes)",
        "the Lean SQL model agrees with SQLite on the modeled fragment (SQLite differential)",
        "the Lean meaning agrees with the general definition the oracle runs (meaning differential)",
        "every policy decision comes from a labeled statement position, a labeled JavaScript site, or a listed row-by-row question (v08_question_coverage, oracle drive run)",
        "each statement's binds are passed in the order and with the meaning of its term (oracle drive run)",
        "route loads run the statements their certificate entry lists, skipping only slices of untaken branches, snapshot only wire-projected columns, and bind only route parameters, the viewer id, constants, observed columns, or route bind expressions (v08_route_statements_match_plan)",
        "every route request and reply runs its auth gate before any route statement, and page requests, envelopes, and replies share one request-target check (v08_route_statements_match_plan, v11_conditional_gate_http, v11_request_targets)",
        "the reveal points noon plan prints are those the certificate computes (v08_reveal_points_match_certificate)",
        "atoms of mixed questions agree with the general definition (oracle drive run)",
        "emitted JavaScript runs the statements the plan prints, checks policies before writes, and matches NIR (Spec 0007 oracle and drive suites)",
        "runtime-owned tables are read only by fixed runtime statements (v08_runtime_tables_fixed)",
        "the certificate holds no path beyond the entry file's base name, no clock value, environment variable, seed, or database content (v08_certificate_is_source_only)",
    ] {
        tested.push(t.to_string());
    }
    let assumed = [
        "SQLite enforces STRICT, NOT NULL, UNIQUE, primary keys, and foreign keys, and parses statement text as printed (noon run checks STRICT tables, columns, indexes, foreign keys, and PRAGMA foreign_keys = ON at start-up)",
        "node:sqlite binds Int, Bool, and Instant arguments as REAL values equal to the integer (exercised by the SQLite differential)",
        "the Lean 4.35.0 kernel is sound (leanchecker runs the same kernel)",
        "a prebuilt prelude, when used, was built from the embedded sources (its recorded source hash is checked)",
        "one SQLite database file on a local filesystem, serializable transactions, policy checks and their writes in one transaction, one instant per transaction, synchronous Host.sql, no I/O inside a transaction",
        "network filesystems, disk durability, and processes writing the database outside Noon are outside the model",
        "Node, V8, the operating system, and hardware",
        "Node's HTTP server passes the request target as received (req.url)",
    ]
    .map(String::from)
    .to_vec();
    let not_claimed = [
        "timing, statement counts, and traps as channels for server data",
        "confinement of mutations and server actions as a theorem, and the transaction model of server actions",
        "server data published by a migration that changes a tier, or by a backfill or seed writing synced columns",
        "deployments other than one local SQLite file (LiteFS, Turso, D1, remote libSQL, rqlite, dqlite, cr-sqlite)",
        "signed provenance from certificate to bundle, and attestation of a running server",
        "pages loaded by separate requests partitioning a table that changes between them",
    ]
    .map(String::from)
    .to_vec();

    // Reveal points: the server actions', then each policy question that a
    // route load actually asks (including inherited parent questions) and
    // whose reads appear in that route's certificate reveals.
    let mut reveal_points = crate::plan::action_reveal_points(tir);
    let entries: Vec<crate::sqlterm::Entry> = server
        .entries
        .iter()
        .zip(&rbr.policy_of)
        .map(|(e, p)| crate::sqlterm::Entry {
            policy_of: p.clone(),
            ..e.clone()
        })
        .collect();
    let mut asked_questions: BTreeSet<String> = BTreeSet::new();
    let mut revealed: BTreeSet<String> = BTreeSet::new();
    let record_q = |q: &Question, out: &mut BTreeSet<String>| {
        let act = crate::policy_sql::action_name(q.action);
        out.insert(format!("{}.{act}", table_display(tir, &q.table)));
        if !q.own {
            let parent_act = if q.action == crate::ast::PolicyAction::Read {
                "read"
            } else {
                "update"
            };
            // Include inherited parent targets (scope of scoped entity, or
            // target + its scope for tag/component).
            if let Some(e) = tir
                .entities
                .iter()
                .find(|e| sql_table_name(&e.name) == q.table)
                && let Some(sc) = e.scope
            {
                out.insert(format!("{}.{parent_act}", tir.scopes[sc].name));
            } else if let Some(t) = tir.tags.iter().find(|t| sql_table_name(&t.name) == q.table) {
                out.insert(format!("{}.{parent_act}", tir.table_name(t.target)));
                if let crate::tir::TableRef::Entity(ei) = t.target
                    && let Some(sc) = tir.entities[ei].scope
                {
                    out.insert(format!("{}.{parent_act}", tir.scopes[sc].name));
                }
            } else if let Some(c) = tir
                .components
                .iter()
                .find(|c| sql_table_name(&c.name) == q.table)
            {
                out.insert(format!("{}.{parent_act}", tir.table_name(c.target)));
                if let crate::tir::TableRef::Entity(ei) = c.target
                    && let Some(sc) = tir.entities[ei].scope
                {
                    out.insert(format!("{}.{parent_act}", tir.scopes[sc].name));
                }
            }
        }
    };
    for r in &rir.routes {
        let stmts = lean::route_statements(server, &r.path);
        for &sid in &stmts {
            let e = &entries[sid];
            for l in e.stmt.labels() {
                if let Label::Question(q) | Label::ById(q, _) | Label::Atom(q, _) = l {
                    record_q(q, &mut asked_questions);
                }
            }
            if let Some(j) = &e.join {
                record_q(&j.q, &mut asked_questions);
            }
            for q in &e.policy_of {
                record_q(q, &mut asked_questions);
            }
        }
        let (cols, tables) = lean::route_reveals(tir, &entries, &stmts);
        for (t, c) in cols {
            revealed.insert(format!("{}.{c}", table_display(tir, &t)));
        }
        for t in tables {
            revealed.insert(table_display(tir, &t));
        }
    }
    for (question, reads) in crate::check::confine::policy_reveal_points(tir) {
        if asked_questions.contains(&question)
            && reads.iter().any(|r| {
                revealed.contains(r) || revealed.iter().any(|x| x.starts_with(&format!("{r}.")))
            })
        {
            reveal_points.push(format!("policy {question}: reads {}", reads.join(", ")));
        }
    }

    Report {
        header: vec![
            ("file", base.to_string()),
            ("noon", env!("CARGO_PKG_VERSION").to_string()),
            ("lean", LEAN_VERSION.to_string()),
            ("sqlite", sqlite.to_string()),
            ("schema_version", rir.schema_version.clone()),
            ("statements", server.stmts.len().to_string()),
            ("stmt_table_sha256", lean::stmt_table_sha256(&server.stmts)),
        ],
        proved,
        tested,
        assumed,
        not_claimed,
        reveal_points,
    }
}

impl Report {
    fn get(&self, k: &str) -> &str {
        &self.header.iter().find(|(n, _)| *n == k).unwrap().1
    }

    pub fn text(&self) -> String {
        let mut out = format!(
            "certificate {}\n  noon {}, Lean {}, SQLite {}\n  schema_version {}, statements {}, stmt_table_sha256 {}\n",
            self.get("file"),
            self.get("noon"),
            self.get("lean"),
            self.get("sqlite"),
            self.get("schema_version"),
            self.get("statements"),
            self.get("stmt_table_sha256")
        );
        let section = |out: &mut String, title: &str, lines: &[String]| {
            out.push_str(title);
            out.push('\n');
            for l in lines {
                out.push_str(&format!("  {l}\n"));
            }
        };
        section(
            &mut out,
            "proved (kernel-checked; re-checked in a separate process):",
            &self.proved,
        );
        section(&mut out, "tested:", &self.tested);
        section(&mut out, "assumed:", &self.assumed);
        section(&mut out, "not claimed:", &self.not_claimed);
        if self.reveal_points.is_empty() {
            out.push_str("reveal points: none\n");
        } else {
            out.push_str(&format!("reveal points ({}):\n", self.reveal_points.len()));
            for l in &self.reveal_points {
                out.push_str(&format!("  - {l}\n"));
            }
        }
        out
    }

    pub fn json(&self) -> String {
        let list = |xs: &[String]| {
            let items: Vec<String> = xs.iter().map(|x| json_string(x)).collect();
            format!("[{}]", items.join(","))
        };
        let header: Vec<String> = self
            .header
            .iter()
            .map(|(k, v)| {
                if *k == "statements" {
                    format!("{}:{v}", json_string(k))
                } else {
                    format!("{}:{}", json_string(k), json_string(v))
                }
            })
            .collect();
        format!(
            "{{\"certificate\":{{{}}},\"proved\":{},\"tested\":{},\"assumed\":{},\"not_claimed\":{},\"reveal_points\":{}}}\n",
            header.join(","),
            list(&self.proved),
            list(&self.tested),
            list(&self.assumed),
            list(&self.not_claimed),
            list(&self.reveal_points)
        )
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// The embedded prelude is exactly `proofs/lakefile.toml`,
    /// `proofs/Noon.lean`, and every file under `proofs/Noon/`, byte for byte.
    #[test]
    fn v08_embedded_prelude_matches_disk() {
        let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("proofs");
        fn walk(dir: &Path, root: &Path, out: &mut Vec<String>) {
            for e in std::fs::read_dir(dir).unwrap() {
                let p = e.unwrap().path();
                if p.is_dir() {
                    walk(&p, root, out);
                } else {
                    out.push(
                        p.strip_prefix(root)
                            .unwrap()
                            .to_string_lossy()
                            .replace('\\', "/"),
                    );
                }
            }
        }
        let mut disk = vec!["lakefile.toml".to_string(), "Noon.lean".to_string()];
        walk(&root.join("Noon"), &root, &mut disk);
        disk.sort();
        let embedded: Vec<String> = PRELUDE.iter().map(|(p, _)| p.to_string()).collect();
        assert_eq!(embedded, disk);
        for (p, bytes) in PRELUDE {
            assert_eq!(
                std::fs::read(root.join(p)).unwrap(),
                *bytes,
                "`{p}` differs"
            );
        }
        assert_eq!(prelude_hash().len(), 64);
    }

    #[test]
    fn v08_thousands() {
        assert_eq!(thousands(1_485_300), "1,485,300");
        assert_eq!(thousands(48), "48");
    }

    #[test]
    fn v08_temp_dir_mode_and_drop() {
        let p = {
            let dir = TempDir::new().expect("create TempDir");
            let p = dir.path().to_path_buf();
            assert!(p.is_dir());
            #[cfg(unix)]
            {
                use std::os::unix::fs::PermissionsExt;
                let mode = std::fs::metadata(&p).unwrap().permissions().mode() & 0o777;
                assert_eq!(mode, 0o700, "TempDir must be owner-only (0700)");
            }
            p
        };
        assert!(!p.exists(), "TempDir must be removed on Drop");
    }

    #[cfg(unix)]
    #[test]
    fn v08_copy_tree_refuses_symlinks() {
        let src = TempDir::new().unwrap();
        let dst = TempDir::new().unwrap();
        std::os::unix::fs::symlink("/etc/passwd", src.path().join("link")).unwrap();
        let err = copy_tree(src.path(), dst.path()).unwrap_err();
        assert!(
            err.to_string().contains("refusing symlink"),
            "unexpected error: {err}"
        );
    }

    #[test]
    fn v08_report_reveal_points_exclude_unasked_actions() {
        let src = r#"
scope S {
  title: String
}

synced entity E in S {
  title: String
  server secret: String = ""
}

policy S {
  allow [Action::Read] for Public
}

policy E {
  allow [Action::Read] for Public
  allow [Action::Delete] for Public { e =>
    e.secret == "x"
  }
}

query AllE(s: S) {
  E.in(s)
}

mutation Del(e: E) {
  e.despawn!()
}

route "/s/:s" to Home(s: S) {
  when Route::Loading {
    P("Loading")
  }
  when Route::NotFound {
    P("Missing")
  }
}

view Home(s: S) {
  es = AllE(s: s)
  Main {
    es.each { e =>
      P(e.title)
    }
  }
}
"#;
        let dir = TempDir::new().unwrap();
        let entry = dir.path().join("test.noon");
        std::fs::write(&entry, src).unwrap();
        let mut sources = crate::source::SourceMap::new();
        let (program, _) =
            crate::loader::load_program(&mut sources, &entry, None).unwrap_or_else(|e| match e {
                crate::loader::LoadError::Diagnostics(ds) => panic!("load test.noon: {ds:?}"),
                _ => panic!("load test.noon io error"),
            });
        let tir = crate::check::check(program).unwrap_or_else(|e| panic!("check test.noon: {e:?}"));
        let vir = crate::vir::build(&tir);
        let nir = crate::nir_lower::lower(&tir, &vir).unwrap_or_else(|_| panic!("lower test.noon"));
        let rir = crate::rir::build(&tir);
        let plan = crate::emit::server_plan(&tir, &rir, &nir);
        let cert = lean::emit_lean(&tir, &rir, &plan, "test.noon\nimport Evil\r");
        assert!(
            !cert.contains("\nimport Evil"),
            "newline in entry filename must not break out of header comment"
        );
        assert!(
            !cert.contains('\r'),
            "carriage return in entry filename must be sanitized"
        );
        let rep = report(&tir, &rir, &plan, "test.noon", &cert);
        assert!(
            !rep.reveal_points.iter().any(|r| r.contains("E.delete")),
            "unasked E.delete policy must not appear in route reveal points: {:?}",
            rep.reveal_points
        );
    }

    #[test]
    fn v10_screenplay_report_matches_golden() {
        let root = Path::new(env!("CARGO_MANIFEST_DIR"));
        let entry = root.join("examples/screenplay.noon");
        let golden = std::fs::read_to_string(root.join("examples/screenplay.prove"))
            .expect("read examples/screenplay.prove");
        let sqlite = golden
            .lines()
            .nth(1)
            .and_then(|l| l.rsplit_once("SQLite "))
            .map(|(_, v)| v.trim())
            .expect("parse SQLite version from screenplay.prove");
        let mut sources = crate::source::SourceMap::new();
        let (program, _) =
            crate::loader::load_program(&mut sources, &entry, None).unwrap_or_else(|e| match e {
                crate::loader::LoadError::Diagnostics(ds) => {
                    panic!("load screenplay.noon: {ds:?}")
                }
                _ => panic!("load screenplay.noon io error"),
            });
        let tir =
            crate::check::check(program).unwrap_or_else(|e| panic!("check screenplay.noon: {e:?}"));
        let vir = crate::vir::build(&tir);
        let nir =
            crate::nir_lower::lower(&tir, &vir).unwrap_or_else(|_| panic!("lower screenplay.noon"));
        let rir = crate::rir::build(&tir);
        let plan = crate::emit::server_plan(&tir, &rir, &nir);
        let actual = report(&tir, &rir, &plan, "screenplay.noon", sqlite).text();
        assert_eq!(actual, golden);
    }
}
