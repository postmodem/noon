use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::atomic::{AtomicUsize, Ordering};

static NEXT_TMP_ID: AtomicUsize = AtomicUsize::new(0);

struct TempDir {
    path: PathBuf,
}

impl TempDir {
    fn new(tag: &str) -> Self {
        let id = NEXT_TMP_ID.fetch_add(1, Ordering::Relaxed);
        let path = std::env::temp_dir().join(format!("noon_v09_{tag}_{}_{id}", std::process::id()));
        let _ = std::fs::remove_dir_all(&path);
        std::fs::create_dir_all(&path).expect("create temp dir");
        Self { path }
    }

    fn path(&self) -> &Path {
        &self.path
    }
}

impl Drop for TempDir {
    fn drop(&mut self) {
        let _ = std::fs::remove_dir_all(&self.path);
    }
}

fn noon_bin() -> PathBuf {
    if let Ok(path) = std::env::var("NOON_BIN") {
        return PathBuf::from(path);
    }
    PathBuf::from(env!("CARGO_BIN_EXE_noon"))
}

fn node_bin() -> String {
    std::env::var("NOON_NODE").unwrap_or_else(|_| "node".into())
}

fn check_ok(tag: &str, src: &str) {
    let dir = TempDir::new(tag);
    let app = dir.path().join("app.noon");
    std::fs::write(&app, src).expect("write .noon fixture");
    let out = Command::new(noon_bin())
        .args(["check", app.to_str().unwrap()])
        .output()
        .expect("run noon check");
    assert!(
        out.status.success(),
        "`{tag}` failed `noon check`:\n{}",
        String::from_utf8_lossy(&out.stderr)
    );
}

fn check_err(tag: &str, src: &str) -> String {
    let dir = TempDir::new(tag);
    let app = dir.path().join("app.noon");
    std::fs::write(&app, src).expect("write .noon fixture");
    let out = Command::new(noon_bin())
        .args(["check", app.to_str().unwrap()])
        .output()
        .expect("run noon check");
    assert!(
        !out.status.success(),
        "expected `{tag}` to fail `noon check`, but it succeeded"
    );
    String::from_utf8_lossy(&out.stderr).into_owned()
}

fn plan_ok(tag: &str, src: &str) -> String {
    let dir = TempDir::new(tag);
    let app = dir.path().join("app.noon");
    std::fs::write(&app, src).expect("write .noon fixture");
    let out = Command::new(noon_bin())
        .args(["plan", app.to_str().unwrap()])
        .output()
        .expect("run noon plan");
    assert!(
        out.status.success(),
        "`{tag}` failed `noon plan`:\n{}",
        String::from_utf8_lossy(&out.stderr)
    );
    String::from_utf8_lossy(&out.stdout).into_owned()
}

fn emit_css_ok(tag: &str, src: &str) -> String {
    let dir = TempDir::new(tag);
    let app = dir.path().join("app.noon");
    std::fs::write(&app, src).expect("write .noon fixture");
    let out = Command::new(noon_bin())
        .args(["emit-css", app.to_str().unwrap()])
        .output()
        .expect("run noon emit-css");
    assert!(
        out.status.success(),
        "`{tag}` failed `noon emit-css`:\n{}",
        String::from_utf8_lossy(&out.stderr)
    );
    String::from_utf8_lossy(&out.stdout).into_owned()
}

fn build_ok(dir: &TempDir, src: &str) -> PathBuf {
    let app = dir.path().join("app.noon");
    let bundle = dir.path().join("dist");
    std::fs::write(&app, src).expect("write .noon fixture");
    let out = Command::new(noon_bin())
        .args([
            "build",
            app.to_str().unwrap(),
            "-o",
            bundle.to_str().unwrap(),
        ])
        .output()
        .expect("run noon build");
    assert!(
        out.status.success(),
        "noon build failed:\n{}",
        String::from_utf8_lossy(&out.stderr)
    );
    bundle
}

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
        "{name} failed:\nstdout:\n{}\nstderr:\n{}",
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr)
    );
}

#[test]
fn v09_lexer_parser_edge_cases() {
    let src = r##"
# Leading comment: exercises brace blocks, directional arrows, newlines, % fusion, and safe local names.
enum Status {
  Active
  Done
}

synced entity User {
  email: String
}

policy User {
  allow [Action::Read] for Viewer { _, _ => true }
}

auth User

synced entity Item {
  title: String
  rank: Int
}

policy Item {
  allow [Action::Read] for Public { _ => has_any_item?() }
}

predicate has_any_item?() {
  if Item.all().any?() {
    true
  } else {
    false
  }
}

query AllItems() {
  Item.all()
}

style BoxStyle(wide: Bool) {
  width: wide ? 100% : 50%
  max_width: 1_000px
  min_height: 10vw
  font_size: 1.5em
  pad: 2ch
}

function foo() -> Int {
  42
}

function goto(x: Int) -> Int {
  x
}

LIMIT = 10

function edge_cases?(ok: Bool, n: Int, items: [Int]) -> Bool {
  # Hard keywords never absorb trailing ! or ?
  if!ok { return!ok }
  a = true? 1 : 2
  # foo() and foo () both invoke zero-arg function; goto(1) stays a function call
  b = foo() + foo () + goto(1)
  # Foreign-idiom words and theme section names remain valid locals
  not = true
  case = 3
  def = 4
  fn = 5
  continue = 6
  color = 7
  space = 8
  radius = 9
  font = 10
  # Modulo (never fused into % dimension in logic expressions)
  m1 = 10% 3
  m2 = 10% -3
  m3 = n % 2
  # Parser-level newline continuation after binary operators and before .
  sum = a +
    b +
    case + def + fn + continue + color + space + radius + font + m1 + m2 + m3
  norm = "  Hello  "
    .trim()
    .to_lower()
  # Generic > and comparison < do not desync parser newlines
  opt: Option<Int> = Some(1)
  cmp = LIMIT < 20
  # RegexMatch.end inside nested blocks + if Pat = expr { ... }
  re = Regex.compile("abc")
  acc <- 0
  if Some(m) = re.find("xxabcyy") {
    if m.end > 0 {
      acc <- acc + m.end
    }
  }
  # Trailing block without () inside an if header
  xs = [1, 2, 3]
  if xs.any? { x => x > 0 } {
    acc <- acc + 1
  }
  # Match with :: and single-line arms + Option.map
  status = Status::Active
  status_val = match status { Status::Active { 1 } Status::Done { 0 } }
  mapped = opt.map { v => v + status_val }
  # return if ...
  if not && cmp && sum > 0 && acc > 0 && norm == "hello" && mapped != None {
    return if items.any? { _ => true } { true } else { false }
  }
  false
}

view Home {
  items = AllItems()
  n = 4
  wide = true
  Main(style: BoxStyle(wide: wide)) {
    Box(width: 100%, max_width: 1_000px) {
      Button("Go", disabled: n%2 == 0, on_click: { _ = items.length() })
    }
  }
}

route "/" to Home {}
"##;

    check_ok("lexer_parser_pos", src);

    let css = emit_css_ok("lexer_parser_css", src);
    assert!(
        css.contains("1000px") && !css.contains("1_000px"),
        "expected underscore-stripped 1000px in CSS:\n{css}"
    );
    assert!(
        css.contains("10vw") && css.contains("1.5em") && css.contains("2ch"),
        "expected vw/em/ch units in CSS:\n{css}"
    );
    assert!(
        css.contains("100%") && css.contains("50%"),
        "expected % dimension values in CSS:\n{css}"
    );

    // Legacy 0.8 migration hints
    let legacy_cases: &[(&str, &str, &str)] = &[
        (
            "legacy_do_end",
            "function f(xs: [Int]) {\n  xs.each do { x => _ = x }\n}\n",
            "`do ... end`",
        ),
        (
            "legacy_elsif",
            "function f(x: Int) -> Int {\n  if x > 0 { 1 } elsif x < 0 { 2 } else { 3 }\n}\n",
            "else if",
        ),
        (
            "legacy_unless",
            "function f(ok: Bool) -> Int {\n  unless ok { return 0 }\n  1\n}\n",
            "unless",
        ),
        ("legacy_def", "def f() -> Int { 1 }\n", "function"),
        (
            "legacy_case",
            "function f(x: Int) -> Int {\n  case x\n  when 1\n    1\n  else\n    2\n  end\n}\n",
            "match",
        ),
        (
            "legacy_every",
            "synced entity E { x: Int }\npolicy E { allow [Action::Read] for Public }\nmutation M() {\n  every E { e => _ = e.x }\n}\n",
            "every",
        ),
        (
            "legacy_pipe_params",
            "function f(xs: [Int]) -> [Int] {\n  xs.map { |x| x + 1 }\n}\n",
            "=>",
        ),
        (
            "legacy_navigate",
            "view Home { Main { Button(\"x\", on_click: { navigate(Routes::Home) }) } }\nroute \"/\" to Home {}\n",
            "goto",
        ),
    ];

    for (tag, bad_src, expected_substr) in legacy_cases {
        let err = check_err(tag, bad_src);
        assert!(
            err.contains(expected_substr),
            "expected `{tag}` diagnostic to mention `{expected_substr}`, got:\n{err}"
        );
    }
}

#[test]
fn v09_call_conventions() {
    let dir = TempDir::new("call_conventions");
    let src = r##"
enum Tone {
  Info
  Warn
  Tagged(code: Int, label: String)
}

struct Pair {
  first: String
  second: Int
}

struct Defaulted {
  x: Int = 7
}

synced entity Item {
  title: String
  rank: Int
  stamped updated_at: Instant
}

synced tag Flagged on Item

policy Item {
  allow [Action::Read, Action::Insert, Action::Update] for Public
}

predicate matches_rank?(i: Item, want: Int) {
  i.rank == want
}

function add_two(a: Int, b: Int) -> Int {
  a + b
}

function is_even?(n: Int) -> Bool {
  n % 2 == 0
}

function local_mut_pure(a: Int, b: Int) -> Int {
  xs <- [a]
  xs.push!(b)
  m: Map<String, Int> <- Map.empty()
  m.set!("first", a)
  m.set!("second", b)
  m.remove!("first")
  m.get("second").unwrap_or(0) + xs.length()
}

server function spawn_and_check!(title: String, rank: Int) -> Bool {
  it = spawn Item(rank: rank, id: Id.new(), title: title)
  it.update!(rank: rank + 1, title: title)
  it.rank >= 0
}

query OrderedItems() {
  Item.all(without: [Flagged]).order(desc: true, nulls: Nulls::Last) { i => i.rank }
}

query ByRankAndTitle(title: String, min_rank: Int) {
  Item.all().where { i => i.title == title && i.rank >= min_rank }
}

derive ReorderedQueries(title: String, min_rank: Int) {
  a = ByRankAndTitle(title: title, min_rank: min_rank)
  b = ByRankAndTitle(min_rank: min_rank, title: title)
  a.length() == b.length()
}

seed MakePair(a: String, b: Int) -> Pair {
  Pair(second: b, first: a)
}

seed CheckSeeds() -> Bool {
  p1 = run MakePair(a: "seed", b: 3)
  p2 = run MakePair(b: 3, a: "seed")
  p1 == p2
}

server action CheckConventions(a: String, b: Int) -> (
  pair_eq: Bool,
  variant_eq: Bool,
  order_ok: Bool,
  map_val: Int,
  str_slice: String,
  list_slice: [Int],
  regex_ci: Bool,
  defaulted: Int,
  local_pure: Int,
  mut_bool: Bool,
  query_eq: Bool,
  echo: String
) {
  p1 = Pair(first: "hello", second: 42)
  p2 = Pair(second: 42, first: "hello")
  v1 = Tone::Tagged(code: 9, label: "ok")
  v2 = Tone::Tagged(label: "ok", code: 9)

  k1 = OrderKey.first()
  k2 = OrderKey.after(k1)
  mid = OrderKey.between(k1, k2)
  order_ok = k1 < mid && mid < k2

  m: Map<String, Int> <- Map.empty()
  m.set!("alpha", 10)
  m.set!("beta", 20)
  map_val = m.get("beta").unwrap_or(-1)

  s = "abcdef".slice(1, 4)
  ls = [10, 20, 30, 40].slice(1, 3)

  re = Regex.compile("hello", ignore_case: true)
  regex_ci = re.match?("HeLLo") && re.find("HeLLo") != None

  d = Defaulted()
  lp = local_mut_pure(3, 5)
  mb = spawn_and_check!("item-a", 1)

  q1 = ByRankAndTitle(title: "item-a", min_rank: 0)
  q2 = ByRankAndTitle(min_rank: 0, title: "item-a")

  opt = Some(1)
  ok_res: Result<Int, String> = Ok(add_two(opt.unwrap_or(0), 2))
  err_res: Result<Int, String> = Error("nope")
  _ = match ok_res { Ok(v) { is_even?(v) } Error(_) { false } }
  _ = match err_res {
    Ok(_) { false }
    Error(e) { e.starts_with?("no") && e.contains?("op") && e.ends_with?("pe") }
  }

  (
    pair_eq: p1 == p2,
    variant_eq: v1 == v2,
    order_ok: order_ok,
    map_val: map_val,
    str_slice: s,
    list_slice: ls,
    regex_ci: regex_ci,
    defaulted: d.x,
    local_pure: lp,
    mut_bool: mb,
    query_eq: q1.length() == q2.length(),
    echo: "#{a}:#{b}"
  )
}

policy CheckConventions {
  allow [Action::Call] for Public
}

view Child(a: String, b: Int) {
  P("#{a}:#{b}")
}

view Home {
  items = OrderedItems()
  eq = ReorderedQueries(min_rank: 0, title: "item-a")
  Main {
    H1("Title")
    P("Body")
    Span("Note")
    Button("Click", on_click: { _ = eq })
    Link("Home", to: Routes::Home)
    Child(b: 2, a: "reordered")
    Child(a: "reordered", b: 2)
    items.each { it =>
      if Stamped::Confirmed(ts) = it.updated_at {
        P("#{it.title}:#{ts.to_ms()}")
      }
    }
    Spacer
  }
}

route "/" to Home {}
"##;

    let bundle = build_ok(&dir, src);
    let script = r#"
import assert from "node:assert/strict";
import path from "node:path";
import { pathToFileURL } from "node:url";

const bundle = process.argv.at(-1);
const load = (f) => import(pathToFileURL(path.join(bundle, f)).href);
const app = await load("server.mjs");
const { createSqliteHost, createServerHandler } = await load("server_host.mjs");
const { prepareRuntimeDb } = await load("migrator.mjs");

const host = createSqliteHost(":memory:", "", {
  stmts: app.__STMTS,
  initialTime: 1700000000000,
  seed: 1n,
  deterministicCrypto: true,
});
await prepareRuntimeDb(host, app, { env: "dev" });

const seedOut = await app.executeSeed(host, "CheckSeeds", {});
assert.equal(seedOut.result, true);

const server = createServerHandler(app, host, { css: "", client: "" });
const invoke = (args) =>
  server.handleRequest({
    method: "POST",
    url: "/_noon/action",
    headers: { "content-type": "application/json", "x-noon-request": "1" },
    body: JSON.stringify({
      schema_version: app.schemaVersion,
      path: null,
      action: "CheckConventions",
      args,
    }),
  });

const resA = await invoke({ a: "hi", b: 7 });
assert.equal(resA.status, 200, resA.body);
const valA = JSON.parse(resA.body).value;
assert.deepEqual(valA, {
  pair_eq: true,
  variant_eq: true,
  order_ok: true,
  map_val: 20,
  str_slice: "bcd",
  list_slice: [20, 30],
  regex_ci: true,
  defaulted: 7,
  local_pure: 7,
  mut_bool: true,
  query_eq: true,
  echo: "hi:7",
});

// Reordered named arguments on server action produce identical output.
const resB = await invoke({ b: 7, a: "hi" });
assert.equal(resB.status, 200, resB.body);
assert.deepEqual(JSON.parse(resB.body).value, valA);

// SSR renders both Child(b: 2, a: "reordered") and Child(a: "reordered", b: 2) identically.
const ssr = await server.handleRequest({ method: "GET", url: "/", headers: {} });
assert.equal(ssr.status, 200);
const matches = ssr.body.match(/<p>reordered:2<\/p>/g) || [];
assert.equal(matches.length, 2, "expected two identical reordered Child renders: " + ssr.body);

host.sql.close();
"#;
    run_bundle_script("v09_call_conventions", &bundle, script);

    // Compile-time rejections for calling conventions, bare vs (), and ?/! effect suffixes
    let bad_cases: &[(&str, &str)] = &[
        (
            "snake_named_arg",
            "function add(a: Int, b: Int) -> Int { a + b }\nfunction use() -> Int { add(a: 1, b: 2) }\n",
        ),
        (
            "pascal_pos_arg",
            "struct Pair {\n  a: Int\n  b: Int\n}\nfunction use() -> Pair { Pair(1, 2) }\n",
        ),
        (
            "bare_zero_arg_call",
            "function foo() -> Int { 1 }\nfunction use() -> Int { foo }\n",
        ),
        (
            "parens_on_bare_view",
            "view Home() { Main { P(\"hi\") } }\nroute \"/\" to Home {}\n",
        ),
        (
            "parens_on_trailing_block",
            "function use(xs: [Int]) -> [Int] { xs.map() { x => x + 1 } }\n",
        ),
        (
            "parens_on_unit_variant",
            "enum E { A }\nfunction use() -> E { E::A() }\n",
        ),
        (
            "parens_on_spacer",
            "view Home { Main { Spacer() } }\nroute \"/\" to Home {}\n",
        ),
        (
            "missing_qmark_bool_fn",
            "function is_ok(x: Int) -> Bool { x > 0 }\n",
        ),
        (
            "qmark_non_bool_fn",
            "function get_num?(x: Int) -> Int { x }\n",
        ),
        (
            "missing_bang_mut_srvfn",
            "synced entity E { x: Int }\npolicy E { allow [Action::Read] for Public }\nserver function make_e(x: Int) { spawn E(id: Id.new(), x: x) }\n",
        ),
        (
            "bang_on_readonly_fn",
            "function pure!(x: Int) -> Int { x + 1 }\n",
        ),
        (
            "double_suffix_qb",
            "function bad?!(x: Int) -> Bool { x > 0 }\n",
        ),
        (
            "qmark_on_local",
            "function f() -> Bool {\n  ok? = true\n  ok?\n}\n",
        ),
        (
            "table_get_bang",
            "synced entity E { x: Int }\npolicy E { allow [Action::Read] for Public }\nserver action A(id: Id<E>) -> E { E.get!(id) }\npolicy A { allow [Action::Call] for Public }\n",
        ),
    ];

    for (tag, bad_src) in bad_cases {
        let _ = check_err(tag, bad_src);
    }
}

#[test]
fn v09_action_tx_rollback_and_commit() {
    let dir = TempDir::new("action_tx_rollback_and_commit");
    let src = r#"
enum ActionErr {
  RolledBack
  CommittedErr
}

synced entity User {
  email: String
  server password_hash: String
  unique index [email]
}

policy User {
  allow [Action::Read] for Viewer { v, u => v.id == u.id }
}

auth User

synced entity Note {
  text: String
}

policy Note {
  allow [Action::Read] for Public
}

query AllNotes() {
  Note.all()
}

seed Demo() -> User {
  ensure User by [email] (email: "alice@example.com", password_hash: "h")
}

server action FailRollback(email: String, with_session: Bool) -> Result<Note, ActionErr> {
  n = spawn Note(id: Id.new(), text: "should_rollback")
  if with_session {
    if Some(u) = User.all().where { x => x.email == email }.first() {
      Session.create!(u)
    }
  }
  _ = n.text
  Error(ActionErr::RolledBack)
}

policy FailRollback {
  allow [Action::Call] for Public
}

server action FailCommit(email: String, with_session: Bool) -> Result<Note, ActionErr> {
  n = spawn Note(id: Id.new(), text: "should_commit")
  if with_session {
    if Some(u) = User.all().where { x => x.email == email }.first() {
      Session.create!(u)
    }
  }
  _ = n.text
  return commit Error(ActionErr::CommittedErr)
}

policy FailCommit {
  allow [Action::Call] for Public
}

server action CreateOk(text: String) -> Result<Note, ActionErr> {
  created = spawn Note(id: Id.new(), text: text)
  Ok(created)
}

policy CreateOk {
  allow [Action::Call] for Public
}

view Home {
  notes = AllNotes()
  Main {
    notes.each { n => P(n.text) }
  }
}

route "/" to Home {}
"#;

    // Verify `spawn` returns the created row handle with ZERO extra SELECT in `noon plan`.
    let plan = plan_ok("action_tx_plan", src);
    let create_ok_start = plan
        .find("- CreateOk(")
        .expect("CreateOk must appear in noon plan");
    let create_ok_rest = &plan[create_ok_start..];
    let create_ok_end = create_ok_rest
        .find("\n  - ")
        .or_else(|| create_ok_rest.find("\n\n"))
        .unwrap_or(create_ok_rest.len());
    let create_ok_block = &create_ok_rest[..create_ok_end];
    assert!(
        create_ok_block.contains("statements: 4 (viewer 1, transaction 2, body 1)"),
        "expected exactly 1 body statement for spawn in CreateOk:\n{create_ok_block}"
    );
    assert!(
        create_ok_block.contains("INSERT INTO \"note\"") && !create_ok_block.contains("SELECT"),
        "spawn must return row handle with zero extra SELECT:\n{create_ok_block}"
    );

    let bundle = build_ok(&dir, src);
    let script = r#"
import assert from "node:assert/strict";
import path from "node:path";
import { pathToFileURL } from "node:url";

const bundle = process.argv.at(-1);
const load = (f) => import(pathToFileURL(path.join(bundle, f)).href);
const app = await load("server.mjs");
const { createSqliteHost, createServerHandler } = await load("server_host.mjs");
const { prepareRuntimeDb } = await load("migrator.mjs");

const host = createSqliteHost(":memory:", "", {
  stmts: app.__STMTS,
  initialTime: 1700000000000,
  seed: 1n,
  deterministicCrypto: true,
});
await prepareRuntimeDb(host, app, { env: "dev" });
await app.executeSeed(host, "Demo", {});
const server = createServerHandler(app, host, { css: "", client: "" });

const post = (action, args) =>
  server.handleRequest({
    method: "POST",
    url: "/_noon/action",
    headers: { "content-type": "application/json", "x-noon-request": "1" },
    body: JSON.stringify({
      schema_version: app.schemaVersion,
      path: "/",
      action,
      args,
    }),
  });

// 1. Returning Error(...) with DB write + Session.create! rolls back everything.
const rbSess = await post("FailRollback", { email: "alice@example.com", with_session: true });
assert.equal(rbSess.status, 200, rbSess.body);
const rbSessBody = JSON.parse(rbSess.body);
assert.equal(rbSessBody.status, "ok");
assert.deepEqual(rbSessBody.value, { __tag: "Error", value: "RolledBack" });
assert.equal(rbSessBody.frames, undefined, "rolled-back Error must not emit reply frames");
assert.equal(rbSessBody.session_changed, undefined, "rolled-back Error must not emit session_changed");
assert.equal(rbSess.headers["set-cookie"], undefined, "rolled-back Error must not emit Set-Cookie");
assert.equal(host.sql.raw.all('SELECT id FROM "note"').length, 0);
assert.equal(host.sql.raw.all("SELECT token_hash FROM noon_sessions").length, 0);

// 2. Returning Error(...) with DB write (no session) still rolls back and emits no reply frames.
const rbNoSess = await post("FailRollback", { email: "alice@example.com", with_session: false });
assert.equal(rbNoSess.status, 200);
const rbNoSessBody = JSON.parse(rbNoSess.body);
assert.deepEqual(rbNoSessBody.value, { __tag: "Error", value: "RolledBack" });
assert.equal(rbNoSessBody.frames, undefined);
assert.equal(host.sql.raw.all('SELECT id FROM "note"').length, 0);

// 3. `return commit Error(...)` (without session) commits DB writes AND emits reply frames.
const cmFrames = await post("FailCommit", { email: "alice@example.com", with_session: false });
assert.equal(cmFrames.status, 200, cmFrames.body);
const cmFramesBody = JSON.parse(cmFrames.body);
assert.equal(cmFramesBody.status, "ok");
assert.deepEqual(cmFramesBody.value, { __tag: "Error", value: "CommittedErr" });
assert.ok(
  Array.isArray(cmFramesBody.frames) && cmFramesBody.frames.length > 0,
  "commit Error must emit reply frames: " + cmFrames.body
);
assert.equal(host.sql.raw.all('SELECT id FROM "note"').length, 1);

// 4. `return commit Error(...)` with Session.create! commits DB writes AND emits session_changed + Set-Cookie.
const cmSess = await post("FailCommit", { email: "alice@example.com", with_session: true });
assert.equal(cmSess.status, 200, cmSess.body);
const cmSessBody = JSON.parse(cmSess.body);
assert.equal(cmSessBody.status, "ok");
assert.deepEqual(cmSessBody.value, { __tag: "Error", value: "CommittedErr" });
assert.equal(cmSessBody.session_changed, true);
assert.ok(
  typeof cmSess.headers["set-cookie"] === "string" &&
    cmSess.headers["set-cookie"].includes("noon_session="),
  "commit Error with Session.create! must emit Set-Cookie"
);
assert.equal(host.sql.raw.all('SELECT id FROM "note"').length, 2);
assert.equal(host.sql.raw.all("SELECT token_hash FROM noon_sessions").length, 1);

// 5. Ok(...) commits normally and returns the created row handle.
const okRes = await post("CreateOk", { text: "hello-ok" });
assert.equal(okRes.status, 200, okRes.body);
const okBody = JSON.parse(okRes.body);
assert.equal(okBody.status, "ok");
assert.equal(okBody.value.__tag, "Ok");
assert.equal(okBody.value.value.text, "hello-ok");
assert.ok(Array.isArray(okBody.frames) && okBody.frames.length > 0);
assert.equal(host.sql.raw.all('SELECT id FROM "note"').length, 3);

host.sql.close();
"#;
    run_bundle_script("v09_action_tx_rollback_and_commit", &bundle, script);
}

#[test]
fn v09_viewer_required() {
    let dir = TempDir::new("viewer_required");
    let src = r#"
synced entity User {
  email: String
  display_name: String
  unique index [email]
}

policy User {
  allow [Action::Read] for Viewer { v, u => v.id == u.id }
}

auth User

server action WhoAmI() -> String {
  me = Viewer.required()
  me.display_name
}

policy WhoAmI {
  allow [Action::Call] for Viewer
}

seed Demo() -> User {
  ensure User by [email] (email: "alice@example.com", display_name: "Alice")
}

view Home {
  Main {
    P("hi")
  }
}

route "/" to Home {}
"#;

    let plan = plan_ok("viewer_required_plan", src);
    let who_start = plan
        .find("- WhoAmI -> String (policy: Viewer)")
        .expect("WhoAmI must appear in noon plan");
    let who_section = &plan[who_start..];
    let who_end = who_section.find("\n\n").unwrap_or(who_section.len());
    let who_block = &who_section[..who_end];
    assert!(
        who_block.contains("statements: 1 (viewer 1)") && who_block.contains("body: none"),
        "Viewer.required() must add zero extra SQL statements:\n{who_block}"
    );

    let bundle = build_ok(&dir, src);
    let script = r#"
import assert from "node:assert/strict";
import path from "node:path";
import { pathToFileURL } from "node:url";

const bundle = process.argv.at(-1);
const load = (f) => import(pathToFileURL(path.join(bundle, f)).href);
const app = await load("server.mjs");
const { createSqliteHost, createServerHandler, SESSION_IDLE_TTL_MS } = await load("server_host.mjs");
const { prepareRuntimeDb } = await load("migrator.mjs");

const host = createSqliteHost(":memory:", "", {
  stmts: app.__STMTS,
  initialTime: 1700000000000,
  seed: 1n,
  deterministicCrypto: true,
});
await prepareRuntimeDb(host, app, { env: "dev" });
const alice = (await app.executeSeed(host, "Demo", {})).result;
const tok = "tok_viewer_required";
host.sql.raw.run(
  "INSERT INTO noon_sessions(token_hash, user_id, created_at, expires_at) VALUES (?, ?, ?, ?)",
  [host.crypto.sha256Hex(tok), alice, 1700000000000, 1700000000000 + SESSION_IDLE_TTL_MS]
);
const server = createServerHandler(app, host, { css: "", client: "" });

// Authenticated caller receives User.display_name.
const ok = await server.handleRequest({
  method: "POST",
  url: "/_noon/action",
  headers: {
    "content-type": "application/json",
    "x-noon-request": "1",
    cookie: `noon_session=${tok}`,
  },
  body: JSON.stringify({
    schema_version: app.schemaVersion,
    path: null,
    action: "WhoAmI",
    args: {},
  }),
});
assert.equal(ok.status, 200, ok.body);
assert.deepEqual(JSON.parse(ok.body), { status: "ok", value: "Alice" });

// Unauthenticated caller is denied by policy before body runs.
const denied = await server.handleRequest({
  method: "POST",
  url: "/_noon/action",
  headers: { "content-type": "application/json", "x-noon-request": "1" },
  body: JSON.stringify({
    schema_version: app.schemaVersion,
    path: null,
    action: "WhoAmI",
    args: {},
  }),
});
assert.equal(denied.status, 403, denied.body);

host.sql.close();
"#;
    run_bundle_script("v09_viewer_required", &bundle, script);

    let auth_base = r#"
synced entity User { email: String }
policy User { allow [Action::Read] for Viewer { v, u => v.id == u.id } }
auth User
"#;

    let rejected: &[(&str, &str)] = &[
        (
            "vr_public",
            "server action A() -> String { Viewer.required().email }\npolicy A { allow [Action::Call] for Public }\n",
        ),
        (
            "vr_mixed_public_viewer",
            "server action A() -> String { Viewer.required().email }\npolicy A {\n  allow [Action::Call] for Public\n  allow [Action::Call] for Viewer\n}\n",
        ),
        (
            "vr_for_any",
            "server action A() -> String { Viewer.required().email }\npolicy A { allow [Action::Call] for Any }\n",
        ),
        (
            "vr_in_server_fn",
            "server function h() -> String { Viewer.required().email }\n",
        ),
        (
            "vr_in_view",
            "view Home { Main { P(Viewer.required().email) } }\nroute \"/\" to Home {}\n",
        ),
        (
            "vr_in_query",
            "query Q() { User.all().where { u => u.id == Viewer.required().id } }\n",
        ),
        (
            "vr_in_mutation",
            "mutation M() { _ = Viewer.required().email }\n",
        ),
        ("vr_in_seed", "seed S() { _ = Viewer.required().email }\n"),
    ];

    for (tag, snippet) in rejected {
        let full = format!("{auth_base}\n{snippet}");
        let _ = check_err(tag, &full);
    }
}

#[test]
fn v09_server_function_confinement() {
    let dir = TempDir::new("server_function_confinement");
    let src = r#"
enum AuthErr {
  Bad
}

synced entity User {
  email: String
  login_count: Int
  server banned: Bool
  server password_hash: String
  unique index [email]
}

policy User {
  allow [Action::Read] for Viewer { v, u => v.id == u.id }
}

auth User

server entity Audit {
  actor: Id<User>
  event: String
}

server function verify_and_login!(email: String, password: String) -> Result<User, AuthErr> {
  found = User.all().where { u => u.email == email }.first()
  stored = found.map { u => u.password_hash }
  if !Password.verify?(password, stored) {
    return Error(AuthErr::Bad)
  }
  match found {
    Some(u) {
      if u.banned {
        return Error(AuthErr::Bad)
      }
      u.update!(login_count: u.login_count + 1)
      spawn Audit(id: Id.new(), actor: u, event: "login")
      Session.create!(u)
      Ok(u)
    }
    None { Error(AuthErr::Bad) }
  }
}

server action LoginViaHelper(email: String, password: String) -> Result<User, AuthErr>
  reveals [User.banned]
{
  verify_and_login!(email, password)
}

policy LoginViaHelper {
  allow [Action::Call] for Public
}

server function seed_audit!(u: User, ev: String) {
  spawn Audit(id: Id.new(), actor: u, event: ev)
}

seed Demo() -> User {
  h = Password.hash("secret-pass")
  u = ensure User by [email] (email: "alice@example.com", login_count: 0, banned: false, password_hash: h)
  seed_audit!(u, "seeded")
  u
}

view Home {
  Main {
    P("hi")
  }
}

route "/" to Home {}
"#;

    let plan = plan_ok("server_fn_plan", src);
    assert!(
        plan.contains("LoginViaHelper") && plan.contains("INSERT INTO \"audit\""),
        "expected server function SQL statements to propagate into calling server action:\n{plan}"
    );
    assert!(
        plan.contains("reveals [User.banned]")
            && plan.contains("Password.verify? hash (User.password_hash)"),
        "expected reveal points from server function in noon plan:\n{plan}"
    );

    let bundle = build_ok(&dir, src);
    let script = r#"
import assert from "node:assert/strict";
import path from "node:path";
import { pathToFileURL } from "node:url";

const bundle = process.argv.at(-1);
const load = (f) => import(pathToFileURL(path.join(bundle, f)).href);
const app = await load("server.mjs");
const { createSqliteHost, createServerHandler } = await load("server_host.mjs");
const { prepareRuntimeDb } = await load("migrator.mjs");

const host = createSqliteHost(":memory:", "", {
  stmts: app.__STMTS,
  initialTime: 1700000000000,
  seed: 1n,
  deterministicCrypto: true,
});
await prepareRuntimeDb(host, app, { env: "dev" });
await app.executeSeed(host, "Demo", {});
const server = createServerHandler(app, host, { css: "", client: "" });

const bad = await server.handleRequest({
  method: "POST",
  url: "/_noon/action",
  headers: { "content-type": "application/json", "x-noon-request": "1" },
  body: JSON.stringify({
    schema_version: app.schemaVersion,
    path: null,
    action: "LoginViaHelper",
    args: { email: "alice@example.com", password: "wrong" },
  }),
});
assert.equal(bad.status, 200, bad.body);
assert.deepEqual(JSON.parse(bad.body), {
  status: "ok",
  value: { __tag: "Error", value: "Bad" },
});
assert.equal(bad.headers["set-cookie"], undefined);

const ok = await server.handleRequest({
  method: "POST",
  url: "/_noon/action",
  headers: { "content-type": "application/json", "x-noon-request": "1" },
  body: JSON.stringify({
    schema_version: app.schemaVersion,
    path: null,
    action: "LoginViaHelper",
    args: { email: "alice@example.com", password: "secret-pass" },
  }),
});
assert.equal(ok.status, 200, ok.body);
const okBody = JSON.parse(ok.body);
assert.equal(okBody.status, "ok");
assert.equal(okBody.value.__tag, "Ok");
assert.equal(okBody.value.value.email, "alice@example.com");
assert.equal(okBody.session_changed, true);
assert.ok(ok.headers["set-cookie"]?.includes("noon_session="));

const audits = host.sql.raw.all('SELECT event FROM "audit" ORDER BY rowid ASC').map((r) => r.event);
assert.deepEqual(audits, ["seeded", "login"]);
const userRow = host.sql.raw.get('SELECT login_count FROM "user" WHERE email = ?', ["alice@example.com"]);
assert.equal(userRow.login_count, 1);

host.sql.close();
"#;
    run_bundle_script("v09_server_function_confinement", &bundle, script);

    let sf_base = r#"
synced entity User {
  email: String
  server banned: Bool
  server password_hash: String
}
policy User { allow [Action::Read] for Viewer { v, u => v.id == u.id } }
auth User
"#;

    let rejected: &[(&str, &str, &str)] = &[
        (
            "sf_missing_reveals",
            "server function is_banned?(u: User) -> Bool { u.banned }\nserver action Check(u: User) -> Bool { is_banned?(u) }\npolicy Check { allow [Action::Call] for Viewer }\n",
            "User.banned",
        ),
        (
            "sf_from_mutation",
            "server function helper() -> Int { 1 }\nmutation M() { _ = helper() }\n",
            "server function",
        ),
        (
            "sf_from_view",
            "server function helper() -> Int { 1 }\nview Home { Main { P(\"#{helper()}\") } }\nroute \"/\" to Home {}\n",
            "server function",
        ),
        (
            "sf_from_query",
            "server function helper() -> String { \"a\" }\nquery Q() { User.all().where { u => u.email == helper() } }\n",
            "server function",
        ),
        (
            "sf_from_function",
            "server function helper() -> Int { 1 }\nfunction f() -> Int { helper() }\n",
            "server function",
        ),
        (
            "sf_from_client_fn",
            "server function helper() -> Int { 1 }\nclient function cf() -> Int { helper() }\n",
            "server function",
        ),
        (
            "sf_seed_session",
            "server function mk_sess!(u: User) { Session.create!(u) }\nseed DemoSeed() {\n  u = ensure User by [id] (id: Id.named(\"u1\"), email: \"a@b.c\", banned: false, password_hash: \"x\")\n  mk_sess!(u)\n}\n",
            "Session",
        ),
        (
            "sf_seed_pw_verify",
            "server function chk?(p: String, h: Option<String>) -> Bool { Password.verify?(p, h) }\nseed DemoSeed() { _ = chk?(\"a\", None) }\n",
            "Password.verify?",
        ),
        (
            "sf_seed_viewer",
            "server function has_v?() -> Bool { Viewer.current() != None }\nseed DemoSeed() { _ = has_v?() }\n",
            "Viewer.current()",
        ),
        (
            "sf_bootstrap_despawn",
            "server function kill!(u: User) { u.despawn!() }\nbootstrap seed BootSeed() {\n  u = ensure User by [id] (id: Id.named(\"u1\"), email: \"a@b.c\", banned: false, password_hash: \"x\")\n  kill!(u)\n}\n",
            ".despawn!()",
        ),
        (
            "sf_bootstrap_pw_hash",
            "server function mk_h(p: String) -> String { Password.hash(p) }\nbootstrap seed BootSeed() { _ = mk_h(\"secret\") }\n",
            "Password.hash",
        ),
    ];

    for (tag, snippet, expected_substr) in rejected {
        let full = format!("{sf_base}\n{snippet}");
        let err = check_err(tag, &full);
        assert!(
            err.contains(expected_substr),
            "expected `{tag}` error to mention `{expected_substr}`, got:\n{err}"
        );
    }
}

#[test]
fn v09_mutability() {
    let dir = TempDir::new("mutability");
    let src = r#"
function compute_mut() -> (x: Int, list_len: Int, map_has_a: Bool, map_b: Int) {
  x <- 0
  x <- x + 1
  x <- x + 4
  xs: [Int] <- []
  xs.push!(1)
  xs.push!(2)
  m: Map<String, Int> <- Map.empty()
  m.set!("a", 1)
  m.set!("b", 9)
  m.remove!("a")
  (
    x: x,
    list_len: xs.length(),
    map_has_a: m.has?("a"),
    map_b: m.get("b").unwrap_or(-1)
  )
}

server action RunMut() -> (x: Int, list_len: Int, map_has_a: Bool, map_b: Int) {
  compute_mut()
}

policy RunMut {
  allow [Action::Call] for Public
}

view Home {
  Main {
    P("mutability")
  }
}

route "/" to Home {}
"#;

    let bundle = build_ok(&dir, src);
    let script = r#"
import assert from "node:assert/strict";
import path from "node:path";
import { pathToFileURL } from "node:url";

const bundle = process.argv.at(-1);
const load = (f) => import(pathToFileURL(path.join(bundle, f)).href);
const app = await load("server.mjs");
const { createSqliteHost, createServerHandler } = await load("server_host.mjs");
const { prepareRuntimeDb } = await load("migrator.mjs");

const host = createSqliteHost(":memory:", "", {
  stmts: app.__STMTS,
  initialTime: 1700000000000,
  seed: 1n,
  deterministicCrypto: true,
});
await prepareRuntimeDb(host, app, { env: "dev" });
const server = createServerHandler(app, host, { css: "", client: "" });

const res = await server.handleRequest({
  method: "POST",
  url: "/_noon/action",
  headers: { "content-type": "application/json", "x-noon-request": "1" },
  body: JSON.stringify({
    schema_version: app.schemaVersion,
    path: null,
    action: "RunMut",
    args: {},
  }),
});
assert.equal(res.status, 200, res.body);
assert.deepEqual(JSON.parse(res.body), {
  status: "ok",
  value: { x: 5, list_len: 2, map_has_a: false, map_b: 9 },
});

host.sql.close();
"#;
    run_bundle_script("v09_mutability", &bundle, script);

    let bad_cases: &[(&str, &str)] = &[
        (
            "mut_immut_local",
            "function f() -> Int {\n  x = 0\n  x <- 1\n  x\n}\n",
        ),
        (
            "mut_unused_arrow",
            "function f() -> Int {\n  x <- 0\n  x\n}\n",
        ),
        (
            "mut_plus_eq",
            "function f() -> Int {\n  x <- 0\n  x += 1\n  x\n}\n",
        ),
        (
            "mut_push_expr_pos",
            "function f() -> Int {\n  xs: [Int] <- []\n  _ = xs.push!(1)\n  xs.length()\n}\n",
        ),
        (
            "mut_push_on_immut",
            "function f() -> Int {\n  xs: [Int] = []\n  xs.push!(1)\n  xs.length()\n}\n",
        ),
    ];

    for (tag, bad_src) in bad_cases {
        let _ = check_err(tag, bad_src);
    }
}

#[test]
fn v09_view_namespace_isolation() {
    let dir = TempDir::new("view_namespace_isolation");
    let src = r#"
scope Workspace {
  name: String
}

policy Workspace {
  allow [Action::Read] for Public
}

synced entity Table {
  title: String
}

policy Table {
  allow [Action::Read] for Public
}

synced entity Article {
  heading: String
}

policy Article {
  allow [Action::Read] for Public
}

synced entity Form in Workspace {
  title: String
}

struct Row {
  label: String
}

enum Link {
  Internal
  External
}

synced component Input on Form {
  placeholder: String
}

style Section {
  pad: 8px
}

synced tag Button on Form

query AllForms(ws: Workspace) {
  Form.in(ws)
}

query AllArticles() {
  Article.all()
}

query AllTables() {
  Table.all()
}

view Home(ws: Workspace) {
  forms = AllForms(ws: ws)
  articles = AllArticles()
  tables = AllTables()
  sample = Row(label: "row-label")
  kind = Link::Internal
  Main {
    Section(style: Section) {
      Row {
        P(sample.label)
        Span(match kind { Link::Internal { "int" } Link::External { "ext" } })
      }
      Form(on_submit: { _ = forms.length() }) {
        Input(aria_label: "Title", value: "", on_input: { _ => _ = tables.length() })
        Button("Submit", submit: true)
      }
      Link("Reload", to: Routes::Home(ws: ws))
      Article {
        articles.each { a => P(a.heading) }
      }
      forms.each { f =>
        if f.has?(Button) {
          P(f.title)
        }
      }
    }
  }
}

route "/ws/:ws" to Home(ws: Workspace) {
  when Route::NotFound {
    P("Missing")
  }
}
"#;

    let _bundle = build_ok(&dir, src);

    // Query named after a built-in HTML element followed by newline + `.each` in view body
    let query_form_src = r#"
scope Workspace { name: String }
policy Workspace { allow [Action::Read] for Public }
synced entity Table { title: String }
policy Table { allow [Action::Read] for Public }

query Form(ws: Workspace) {
  Table.all().where { t => t.title != ws.name }
}

view Home(ws: Workspace) {
  Main {
    Form(ws: ws)
      .each { t => P(t.title) }
  }
}

route "/ws/:ws" to Home(ws: Workspace) {
  when Route::NotFound { P("Missing") }
}
"#;
    check_ok("view_ns_query_form_newline_each", query_form_src);

    // Built-in view element names still collide with `view` declarations.
    let err = check_err(
        "view_row_collision",
        "view Row { Main { P(\"no\") } }\nroute \"/\" to Row {}\n",
    );
    assert!(
        err.contains("cannot redeclare built-in view element `Row`"),
        "unexpected error for `view Row`:\n{err}"
    );
}

#[test]
fn v09_css_layer_and_layout() {
    let dir = TempDir::new("css_layer_and_layout");
    let src = r##"
enum Tone {
  Primary
  Ghost
}

theme Parchment {
  color {
    bg: Color.hex("#f6f4ef")
    ink: Color.rgb(28, 25, 23)
    accent: Color.rgba(180, 60, 40, 200)
    border: Color.hex("#d6d3cd")
  }
  space {
    xs: 4px
    sm: 8px
    md: 16px
  }
  radius {
    sm: 4px
  }
  font {
    ui: ["Inter", Font::SystemSans]
  }
  when Media::Dark {
    color {
      bg: Color.hex("#141312")
      ink: Color.hex("#f5f2eb")
    }
  }
}

style Card(tone: Tone, hidden: Bool) {
  font: Theme.font.ui
  radius: Theme.radius.sm
  border: (width: 1px, line: Line::Solid, color: Theme.color.border)
  hide: hidden
  if !hidden {
    ink: Theme.color.ink
  }
  match tone {
    Tone::Primary {
      bg: Theme.color.accent
    }
    Tone::Ghost {
      bg: Color::Transparent
    }
  }
  when State::Hover {
    bg: Theme.color.bg
  }
  when Media::Print {
    bg: Color::Transparent
  }
}

style Panel {
  bg: Theme.color.bg
}

view Home {
  Main(layout: Layout::Column, gap: Theme.space.md, pad: Theme.space.sm, align: Align::Center, style: Panel) {
    Row(gap: Theme.space.xs, style: Card(tone: Tone::Primary, hidden: false)) {
      Input(aria_label: "Search query", value: "", on_input: { _ => _ = 1 })
      Button("Go", disabled: false)
    }
    Column(style: Card(tone: Tone::Ghost, hidden: true)) {
      P("Hidden column")
    }
  }
}

route "/" to Home {}
"##;

    let bundle = build_ok(&dir, src);
    let css = std::fs::read_to_string(bundle.join("app.css")).expect("read app.css");
    assert!(
        css.starts_with("@layer reset, layout, base, inline, state, print;"),
        "expected canonical @layer header in app.css:\n{css}"
    );
    assert!(css.contains("@layer layout"), "missing @layer layout");
    assert!(css.contains("@layer base"), "missing @layer base");
    assert!(css.contains("@layer inline"), "missing @layer inline");
    assert!(css.contains("@layer state"), "missing @layer state");
    assert!(css.contains("@layer print"), "missing @layer print");
    assert!(
        css.contains("prefers-color-scheme: dark"),
        "missing dark theme media rule"
    );

    let script = r#"
import assert from "node:assert/strict";
import fs from "node:fs";
import path from "node:path";
import { pathToFileURL } from "node:url";

const bundle = process.argv.at(-1);
const load = (f) => import(pathToFileURL(path.join(bundle, f)).href);
const app = await load("server.mjs");
const client = await load("client.mjs");
const { createSqliteHost, createServerHandler } = await load("server_host.mjs");
const { createSimDocument, loadSsrBody, querySelector } = await load("sim_dom.mjs");
const { prepareRuntimeDb } = await load("migrator.mjs");

const css = fs.readFileSync(path.join(bundle, "app.css"), "utf8");
const host = createSqliteHost(":memory:", "", {
  stmts: app.__STMTS,
  initialTime: 1700000000000,
  seed: 1n,
  deterministicCrypto: true,
});
await prepareRuntimeDb(host, app, { env: "dev" });
const server = createServerHandler(app, host, { css, client: "" });

const res = await server.handleRequest({ method: "GET", url: "/", headers: {} });
assert.equal(res.status, 200);
assert.ok(
  res.body.includes('aria-label="Search query"'),
  "expected aria-label in SSR HTML:\n" + res.body
);

const doc = createSimDocument();
loadSsrBody(doc, res.body);
const store = client.createStore();
const initJson = res.body.match(/<script id="__noon_init" type="application\/json">([\s\S]*?)<\/script>/)[1];
const init = JSON.parse(initJson);
store.applyWireSnapshot(init);
client.mountRoute(doc.body, store, { clock: { now: () => 1700000000000 }, doc, strictAdopt: true }, init, true);
const input = querySelector(doc.body, "input");
assert.ok(input);
assert.equal(input.getAttribute("aria-label"), "Search query");

host.sql.close();
"#;
    run_bundle_script("v09_css_layer_and_layout", &bundle, script);

    let style_base = r##"
theme Parchment {
  color {
    bg: Color.hex("#ffffff")
    ink: Color.hex("#000000")
  }
  space { sm: 8px }
  radius { sm: 4px }
  font { ui: ["Inter", Font::SystemSans] }
}
style S {
  bg: Theme.color.bg
  pad: 8px
}
"##;

    let bad_cases: &[(&str, &str)] = &[
        (
            "inline_bg",
            "view H { Main(bg: Theme.color.bg) { P(\"x\") } }\nroute \"/\" to H {}\n",
        ),
        (
            "inline_ink",
            "view H { Main { P(\"x\", ink: Theme.color.ink) } }\nroute \"/\" to H {}\n",
        ),
        (
            "inline_font",
            "view H { Main { P(\"x\", font: Theme.font.ui) } }\nroute \"/\" to H {}\n",
        ),
        (
            "inline_vs_style_pad",
            "view H { Main(pad: 12px, style: S) { P(\"x\") } }\nroute \"/\" to H {}\n",
        ),
        (
            "layout_on_column",
            "view H { Main { Column(layout: Layout::Row) { P(\"x\") } } }\nroute \"/\" to H {}\n",
        ),
        (
            "layout_on_row",
            "view H { Main { Row(layout: Layout::Column) { P(\"x\") } } }\nroute \"/\" to H {}\n",
        ),
        (
            "layout_on_wrap",
            "view H { Main { Wrap(layout: Layout::Row) { P(\"x\") } } }\nroute \"/\" to H {}\n",
        ),
        (
            "layout_on_grid",
            "view H { Main { Grid(layout: Layout::Row, columns: 2) { P(\"x\") } } }\nroute \"/\" to H {}\n",
        ),
        (
            "disabled_on_box",
            "view H { Main { Box(disabled: true) { P(\"x\") } } }\nroute \"/\" to H {}\n",
        ),
        (
            "disabled_on_section",
            "view H { Main { Section(disabled: true) { P(\"x\") } } }\nroute \"/\" to H {}\n",
        ),
        (
            "bare_non_string_view_body",
            "view H { Main { 42 } }\nroute \"/\" to H {}\n",
        ),
    ];

    for (tag, snippet) in bad_cases {
        let full = format!("{style_base}\n{snippet}");
        let _ = check_err(tag, &full);
    }
}

#[test]
fn v09_doc_surface_parity() {
    let gitattributes = std::fs::read_to_string(".gitattributes").expect("read .gitattributes");
    let readme = std::fs::read_to_string("README.md").expect("read README.md");
    let language_doc = std::fs::read_to_string("docs/language.md").expect("read docs/language.md");
    let lexer_src = std::fs::read_to_string("src/lexer.rs").expect("read src/lexer.rs");
    let view_src = std::fs::read_to_string("src/check/view.rs").expect("read src/check/view.rs");
    let style_src = std::fs::read_to_string("src/style.rs").expect("read src/style.rs");
    let tir_src = std::fs::read_to_string("src/tir.rs").expect("read src/tir.rs");
    let fold_src =
        std::fs::read_to_string("src/migrate/fold.rs").expect("read src/migrate/fold.rs");

    // 1. Zero occurrences of `ruby` / `Ruby` in .gitattributes, README.md, and docs/.
    assert!(
        !gitattributes.to_ascii_lowercase().contains("ruby"),
        ".gitattributes must not mention ruby"
    );
    assert!(
        !readme.to_ascii_lowercase().contains("ruby"),
        "README.md must not mention ruby"
    );
    for entry in std::fs::read_dir("docs").expect("read docs/") {
        let path = entry.expect("docs dir entry").path();
        if path.is_file() {
            let content = std::fs::read_to_string(&path).expect("read doc file");
            assert!(
                !content.to_ascii_lowercase().contains("ruby"),
                "`{}` must not mention ruby",
                path.display()
            );
        }
    }

    // 2. All 24 hard keywords extracted from `src/lexer.rs` (`Kw::as_str`) appear in `docs/language.md`.
    let as_str_start = lexer_src
        .find("pub fn as_str")
        .expect("Kw::as_str in src/lexer.rs");
    let as_str_end = lexer_src[as_str_start..]
        .find("\n    }\n")
        .expect("end of Kw::as_str")
        + as_str_start;
    let as_str_body = &lexer_src[as_str_start..as_str_end];
    let mut hard_keywords = Vec::new();
    for line in as_str_body.lines() {
        if let Some((_, rhs)) = line.split_once("=> \"")
            && let Some((kw, _)) = rhs.split_once('"')
        {
            hard_keywords.push(kw.to_string());
        }
    }
    assert_eq!(
        hard_keywords.len(),
        24,
        "expected exactly 24 hard keywords in src/lexer.rs, found {hard_keywords:?}"
    );
    for kw in &hard_keywords {
        let token = format!("`{kw}`");
        assert!(
            language_doc.contains(&token),
            "docs/language.md is missing hard keyword {token}"
        );
    }

    // 3. All 44 built-in HTML view elements extracted from `src/check/view.rs` (`elem_kind`) appear in `docs/language.md`.
    let elem_start = view_src
        .find("fn elem_kind(")
        .expect("elem_kind in src/check/view.rs");
    let elem_end = view_src[elem_start..]
        .find("\n}\n")
        .expect("end of elem_kind")
        + elem_start;
    let elem_body = &view_src[elem_start..elem_end];
    let mut elements = Vec::new();
    let mut rest = elem_body;
    while let Some(open) = rest.find('"') {
        rest = &rest[open + 1..];
        let close = rest.find('"').expect("closing quote in elem_kind");
        elements.push(rest[..close].to_string());
        rest = &rest[close + 1..];
    }
    assert_eq!(
        elements.len(),
        44,
        "expected exactly 44 built-in view elements in src/check/view.rs, found {elements:?}"
    );
    for elem in &elements {
        let token = format!("`{elem}`");
        assert!(
            language_doc.contains(&token),
            "docs/language.md is missing built-in view element {token}"
        );
    }

    // 3b. All 25 compile-time built-in names extracted from `src/tir.rs` (`is_compile_time_builtin`) appear in `docs/language.md`.
    let builtin_start = tir_src
        .find("pub fn is_compile_time_builtin(")
        .expect("is_compile_time_builtin in src/tir.rs");
    let builtin_end = tir_src[builtin_start..]
        .find("\n}\n")
        .expect("end of is_compile_time_builtin")
        + builtin_start;
    let builtin_body = &tir_src[builtin_start..builtin_end];
    let mut builtins = Vec::new();
    let mut rest = builtin_body;
    while let Some(open) = rest.find('"') {
        rest = &rest[open + 1..];
        let close = rest
            .find('"')
            .expect("closing quote in is_compile_time_builtin");
        builtins.push(rest[..close].to_string());
        rest = &rest[close + 1..];
    }
    assert_eq!(
        builtins.len(),
        25,
        "expected exactly 25 compile-time built-in names in src/tir.rs, found {builtins:?}"
    );
    for name in &builtins {
        let token = format!("`{name}`");
        assert!(
            language_doc.contains(&token),
            "docs/language.md is missing compile-time built-in {token}"
        );
    }

    // 3c. All 27 style properties extracted from `src/style.rs` (`style_prop_css_names`) appear in `docs/language.md`.
    let prop_start = style_src
        .find("pub fn style_prop_css_names(")
        .expect("style_prop_css_names in src/style.rs");
    let prop_end = style_src[prop_start..]
        .find("\n}\n")
        .expect("end of style_prop_css_names")
        + prop_start;
    let prop_body = &style_src[prop_start..prop_end];
    let mut style_props = Vec::new();
    for line in prop_body.lines() {
        if let Some(rest) = line.strip_prefix("        \"")
            && let Some((prop, _)) = rest.split_once("\" =>")
        {
            style_props.push(prop.to_string());
        }
    }
    assert_eq!(
        style_props.len(),
        27,
        "expected exactly 27 style properties in src/style.rs, found {style_props:?}"
    );
    for prop in &style_props {
        let token = format!("`{prop}`");
        assert!(
            language_doc.contains(&token),
            "docs/language.md is missing style property {token}"
        );
    }

    // 4. Migration operators in `src/migrate/fold.rs` align with `docs/language.md`, with zero phantom `drop_table`.
    assert!(
        !fold_src.contains("DropTable"),
        "src/migrate/fold.rs must not define DropTable"
    );
    let migration_ops = [
        "create enum",
        "drop_enum",
        "add_enum_variant",
        "rename_enum_variant",
        "drop_enum_variant",
        "create scope",
        "create synced entity",
        "create server entity",
        "create synced component",
        "create server component",
        "create synced tag",
        "drop_scope",
        "drop_entity",
        "drop_component",
        "drop_tag",
        "rename_table",
        "change_tier",
        "add_column",
        "drop_column",
        "rename_column",
        "alter_column",
        "change_column_modifier",
        "add_index",
        "add_unique_index",
        "drop_index",
        "set_auth",
        "drop_auth",
        "backfill",
    ];
    for op in migration_ops {
        assert!(
            language_doc.contains(op),
            "docs/language.md is missing migration operator `{op}`"
        );
    }

    // 5. No phantom elements, phantom migration ops, or 0.8 syntax remnants in `docs/language.md`.
    let forbidden = [
        "drop_table",
        "elsif",
        "unless",
        "policy Query",
        "Table.get!",
        "get!(",
        "do |",
        "create_entity",
        "create_scope",
        "create_enum",
        "create_component",
        "create_tag",
    ];
    for needle in forbidden {
        assert!(
            !language_doc.contains(needle),
            "docs/language.md must not contain `{needle}`"
        );
    }

    // 6. The route query parameter, gate, and relational query forms are documented,
    // and the single-auth-overlay rule they replace is gone.
    let documented = [
        "route \"/?feed&page\" to HomePage(feed: FeedTab = FeedTab::Global, page: Int = 1)",
        "when Route::Unauthenticated [if <condition>] { goto <target> }",
        "when Route::Authenticated [if <condition>] { goto <target> }",
        "the reserved `/_noon/`",
        "overlap with neither more specific",
        "cannot load as a route slice",
        "`EXISTS`",
        ".distinct()",
        "(tag: String)",
        "query params:",
    ];
    for needle in documented {
        assert!(
            language_doc.contains(needle),
            "docs/language.md is missing `{needle}`"
        );
    }
    assert!(
        !language_doc.contains("at most one auth overlay"),
        "docs/language.md must not contain `at most one auth overlay`"
    );
}
