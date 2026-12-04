// Benchmarks the screenplay example: builds it, generates a database, serves
// it with `run.mjs` on an ephemeral port, and prints one JSON object of
// measurements to stdout. Progress goes to stderr.
//
// Run from the repository root:
//
//   nix develop -c node bench/run.mjs
//
// The `noon` binary is `$NOON_BIN` when set; otherwise the script runs
// `cargo build --release` and uses `target/release/noon`. Everything it
// writes (the bundle, the database, drive scripts) lives in one temporary
// directory that is removed on exit.

import { spawn, spawnSync } from "node:child_process";
import { createHash } from "node:crypto";
import fs from "node:fs";
import http from "node:http";
import os from "node:os";
import path from "node:path";
import { performance } from "node:perf_hooks";
import { fileURLToPath, pathToFileURL } from "node:url";

const USERS = 1000;
const SCREENPLAYS = 2000;
const BLOCKS = 3000;
const SEED = 20070;
const BASE_INSTANT = 1700000000000;

const CONCURRENCY = 8;
const WARMUP_PER_WORKER = 10;
const ROUNDS = 3;
const ROUND_MS = 3000;
const HOME_WARMUP = 20;
const HOME_SAMPLES = 200;
const DRIVE_KEYSTROKES = 300;
const DRIVE_RUNS = 3;

const ROOT = path.resolve(path.dirname(fileURLToPath(import.meta.url)), "..");
const EXAMPLE = path.join(ROOT, "examples", "screenplay.noon");

const children = new Set();
let tmpDir = null;

function cleanup() {
  for (const child of children) {
    if (child.exitCode === null && child.signalCode === null) {
      try {
        child.kill("SIGKILL");
      } catch {
        // The child already exited.
      }
    }
  }
  children.clear();
  if (tmpDir !== null) {
    fs.rmSync(tmpDir, { recursive: true, force: true });
    tmpDir = null;
  }
}

process.on("exit", cleanup);
for (const sig of ["SIGINT", "SIGTERM", "SIGHUP"]) {
  process.on(sig, () => {
    log(`interrupted by ${sig}`);
    process.exit(130);
  });
}
process.on("uncaughtException", (err) => {
  log(`bench failed: ${err && err.stack ? err.stack : String(err)}`);
  process.exit(1);
});
process.on("unhandledRejection", (err) => {
  log(`bench failed: ${err && err.stack ? err.stack : String(err)}`);
  process.exit(1);
});
process.removeAllListeners("warning");
process.on("warning", (w) => {
  if (w.name !== "ExperimentalWarning") log(`${w.name}: ${w.message}`);
});

function log(msg) {
  process.stderr.write(`bench: ${msg}\n`);
}

function fail(msg) {
  throw new Error(msg);
}

// The environment for child processes, without `LD_LIBRARY_PATH`.
function childEnv() {
  const env = { ...process.env };
  delete env.LD_LIBRARY_PATH;
  return env;
}

// Runs a command to completion, sending its stdout and stderr to stderr.
function runToStderr(cmd, args, opts = {}) {
  const res = spawnSync(cmd, args, {
    cwd: ROOT,
    env: childEnv(),
    stdio: ["ignore", "pipe", "pipe"],
    maxBuffer: 64 * 1024 * 1024,
    ...opts,
  });
  if (res.stdout && res.stdout.length > 0) process.stderr.write(res.stdout);
  if (res.stderr && res.stderr.length > 0) process.stderr.write(res.stderr);
  if (res.error) fail(`${cmd} failed to start: ${res.error.message}`);
  if (res.status !== 0) fail(`${cmd} ${args.join(" ")} exited with ${res.status ?? res.signal}`);
}

function noonBinary() {
  const fromEnv = process.env.NOON_BIN;
  if (fromEnv) return path.resolve(fromEnv);
  log("cargo build --release");
  runToStderr("cargo", ["build", "--release", "--quiet"]);
  return path.join(ROOT, "target", "release", "noon");
}

// mulberry32: a small seeded PRNG returning floats in [0, 1).
function makeRng(seed) {
  let a = seed >>> 0;
  return () => {
    a = (a + 0x6d2b79f5) >>> 0;
    let t = a;
    t = Math.imul(t ^ (t >>> 15), t | 1);
    t ^= t + Math.imul(t ^ (t >>> 7), t | 61);
    return ((t ^ (t >>> 14)) >>> 0) / 4294967296;
  };
}

function makeIds(rng) {
  const hex = () => Math.floor(rng() * 16).toString(16);
  const run = (n) => Array.from({ length: n }, hex).join("");
  return () => `${run(8)}-${run(4)}-4${run(3)}-${"89ab"[Math.floor(rng() * 4)]}${run(3)}-${run(12)}`;
}

const WORDS = [
  "rain", "window", "door", "coffee", "night", "street", "light", "shadow",
  "voice", "table", "phone", "engine", "river", "bridge", "station", "train",
  "letter", "smile", "glance", "silence", "harbor", "ticket", "mirror", "storm",
];
const NAMES = ["MARA", "JONAH", "ELLIS", "RUTH", "DEV", "SOPHIE", "OTTO", "LENA"];
const KIND_CYCLE = [
  "SceneHeading", "Action", "Character", "Dialogue", "Character",
  "Parenthetical", "Dialogue", "Action", "Character", "Dialogue",
];

function sentence(rng, min, max) {
  const n = min + Math.floor(rng() * (max - min + 1));
  const words = [];
  for (let i = 0; i < n; i++) words.push(WORDS[Math.floor(rng() * WORDS.length)]);
  const s = words.join(" ");
  return `${s[0].toUpperCase()}${s.slice(1)}.`;
}

function blockText(rng, kind, i) {
  const pick = (xs) => xs[Math.floor(rng() * xs.length)];
  switch (kind) {
    case "SceneHeading":
      return `INT. ${pick(WORDS).toUpperCase()} ${i} - ${rng() < 0.5 ? "DAY" : "NIGHT"}`;
    case "Character":
      return pick(NAMES);
    case "Parenthetical":
      return `(${pick(WORDS)})`;
    case "Transition":
      return "CUT TO:";
    default:
      return sentence(rng, 6, 16);
  }
}

// The deterministic dataset: users, screenplays, memberships, and the blocks
// of screenplay 0, which user 0 (`alice@example.com`) owns.
function makeDataset(OrderKey) {
  const rng = makeRng(SEED);
  const newId = makeIds(rng);
  const users = [];
  for (let i = 0; i < USERS; i++) {
    users.push({
      id: newId(),
      email: i === 0 ? "alice@example.com" : `user${i}@example.com`,
      display_name: i === 0 ? "Alice" : `User ${i}`,
    });
  }
  const screenplays = [];
  for (let j = 0; j < SCREENPLAYS; j++) {
    screenplays.push({
      id: newId(),
      title: j === 0 ? "High Noon" : `Screenplay ${String(j).padStart(4, "0")}`,
      updated_at: BASE_INSTANT + j,
    });
  }
  const memberships = [];
  for (let j = 0; j < SCREENPLAYS; j++) {
    memberships.push({ id: newId(), screenplay: screenplays[j].id, user: users[j % USERS].id, role: "Owner" });
    memberships.push({
      id: newId(),
      screenplay: screenplays[j].id,
      user: users[(j + USERS / 2) % USERS].id,
      role: j % 2 === 0 ? "Writer" : "Reader",
    });
  }
  const blocks = [];
  let key = OrderKey.first();
  for (let b = 0; b < BLOCKS; b++) {
    const kind = b > 0 && b % 50 === 49 ? "Transition" : KIND_CYCLE[b % KIND_CYCLE.length];
    blocks.push({
      id: newId(),
      order_key: key,
      kind,
      text: blockText(rng, kind, b),
      updated_at: BASE_INSTANT + b,
    });
    key = OrderKey.after(key);
  }
  return { users, screenplays, memberships, blocks, nextKey: key, newId, rng };
}

function sha256Hex(s) {
  return createHash("sha256").update(s).digest("hex");
}

// Initializes the database through the bundle's own startup path, then fills
// it with direct SQL in one transaction, including one session per writer.
async function prepareDatabase(dist, dbPath, data, sessionCount) {
  const app = await import(pathToFileURL(path.join(dist, "server.mjs")).href);
  const { createSqliteHost } = await import(pathToFileURL(path.join(dist, "server_host.mjs")).href);
  const { prepareRuntimeDb } = await import(pathToFileURL(path.join(dist, "migrator.mjs")).href);
  const host = createSqliteHost(dbPath, "", { stmts: app.__STMTS });
  try {
    await prepareRuntimeDb(host, app, {});
  } finally {
    host.sql.close();
  }

  const { DatabaseSync } = await import("node:sqlite");
  const db = new DatabaseSync(dbPath);
  db.exec("PRAGMA foreign_keys = ON");
  db.exec("BEGIN IMMEDIATE");
  const insUser = db.prepare("INSERT INTO user(id, email, display_name, password_hash) VALUES (?, ?, ?, ?)");
  for (const u of data.users) insUser.run(u.id, u.email, u.display_name, "$bench$no-login");
  const insScript = db.prepare("INSERT INTO screenplay(id, title, updated_at) VALUES (?, ?, ?)");
  for (const s of data.screenplays) insScript.run(s.id, s.title, s.updated_at);
  const insMember = db.prepare("INSERT INTO membership(id, screenplay, user, role) VALUES (?, ?, ?, ?)");
  for (const m of data.memberships) insMember.run(m.id, m.screenplay, m.user, m.role);
  const insBlock = db.prepare(
    "INSERT INTO block(id, _scope, order_key, kind, text, updated_at) VALUES (?, ?, ?, ?, ?, ?)"
  );
  const scriptId = data.screenplays[0].id;
  for (const b of data.blocks) insBlock.run(b.id, scriptId, b.order_key, b.kind, b.text, b.updated_at);
  const now = Date.now();
  const insSession = db.prepare(
    "INSERT INTO noon_sessions(token_hash, user_id, created_at, expires_at) VALUES (?, ?, ?, ?)"
  );
  const tokens = [];
  for (let i = 0; i < sessionCount; i++) {
    const token = `bench-session-${i}-${sha256Hex(`${SEED}:${i}`).slice(0, 32)}`;
    insSession.run(sha256Hex(token), data.users[0].id, now, now + 30 * 86_400_000);
    tokens.push(token);
  }
  db.exec("COMMIT");
  db.close();
  return tokens;
}

function startServer(dist, dbPath) {
  return new Promise((resolve, reject) => {
    const child = spawn(
      process.execPath,
      ["--disable-warning=ExperimentalWarning", path.join(dist, "run.mjs"), "0", dbPath],
      { cwd: tmpDir, env: childEnv(), stdio: ["ignore", "pipe", "pipe"] }
    );
    children.add(child);
    let out = "";
    let settled = false;
    child.stderr.on("data", (c) => process.stderr.write(c));
    child.stdout.on("data", (c) => {
      out += c.toString("utf8");
      const m = /listening http:\/\/127\.0\.0\.1:(\d+)/.exec(out);
      if (m && !settled) {
        settled = true;
        resolve({ child, port: Number(m[1]) });
      }
    });
    child.on("exit", (code, signal) => {
      children.delete(child);
      if (!settled) {
        settled = true;
        reject(new Error(`server exited before listening (${code ?? signal})`));
      }
    });
  });
}

function stopServer(child) {
  return new Promise((resolve) => {
    if (child.exitCode !== null || child.signalCode !== null) {
      children.delete(child);
      resolve();
      return;
    }
    child.once("exit", () => {
      children.delete(child);
      resolve();
    });
    child.kill("SIGTERM");
  });
}

// One HTTP request; resolves to `{ status, headers, bytes, body }`.
function request(agent, port, method, urlPath, headers, body) {
  return new Promise((resolve, reject) => {
    const req = http.request(
      { host: "127.0.0.1", port, method, path: urlPath, headers, agent },
      (res) => {
        const chunks = [];
        res.on("data", (c) => chunks.push(c));
        res.on("end", () => {
          const buf = Buffer.concat(chunks);
          resolve({ status: res.statusCode, headers: res.headers, bytes: buf.length, body: buf });
        });
        res.on("error", reject);
      }
    );
    req.on("error", reject);
    if (body !== undefined) req.end(body);
    else req.end();
  });
}

function median(xs) {
  const s = [...xs].sort((a, b) => a - b);
  const mid = s.length >> 1;
  return s.length % 2 === 1 ? s[mid] : (s[mid - 1] + s[mid]) / 2;
}

function round1(x) {
  return Math.round(x * 10) / 10;
}

function round3(x) {
  return Math.round(x * 1000) / 1000;
}

// Requests per second with `CONCURRENCY` workers, each sending one request at
// a time: a warm-up of `WARMUP_PER_WORKER` requests per worker, then
// `ROUNDS` rounds of `ROUND_MS`; the result is the median round.
async function throughput(name, makeWorker) {
  const workers = Array.from({ length: CONCURRENCY }, (_, w) => makeWorker(w));
  const check = (res) => {
    if (res.status !== 200) {
      fail(`${name}: HTTP ${res.status}: ${res.body.toString("utf8").slice(0, 200)}`);
    }
  };
  await Promise.all(
    workers.map(async (send) => {
      for (let i = 0; i < WARMUP_PER_WORKER; i++) check(await send());
    })
  );
  const rates = [];
  for (let r = 0; r < ROUNDS; r++) {
    let count = 0;
    const start = performance.now();
    const deadline = start + ROUND_MS;
    await Promise.all(
      workers.map(async (send) => {
        while (performance.now() < deadline) {
          check(await send());
          count++;
        }
      })
    );
    const secs = (performance.now() - start) / 1000;
    rates.push(count / secs);
  }
  log(`${name}: rounds ${rates.map((x) => round1(x)).join(", ")} req/s`);
  return round1(median(rates));
}

function agentFor() {
  return new http.Agent({ keepAlive: true, maxSockets: CONCURRENCY });
}

async function firstLoadBytes(port, scriptPath, cookie) {
  const agent = agentFor();
  const codings = [
    ["identity", "identity"],
    ["gzip", "gzip"],
    ["brotli", "br"],
  ];
  const out = {};
  try {
    for (const [name, accept] of codings) {
      const page = await request(agent, port, "GET", scriptPath, {
        accept: "text/html",
        "accept-encoding": accept,
        cookie,
      });
      if (page.status !== 200) fail(`first load: HTTP ${page.status}`);
      const identityHtml =
        name === "identity"
          ? page.body.toString("utf8")
          : (
              await request(agent, port, "GET", scriptPath, {
                accept: "text/html",
                "accept-encoding": "identity",
                cookie,
              })
            ).body.toString("utf8");
      const css = /<link rel="stylesheet" href="([^"]+)">/.exec(identityHtml);
      const client = /<script type="module" src="([^"]+)"><\/script>/.exec(identityHtml);
      if (!css || !client) fail("first load: asset links not found in the document");
      const cssRes = await request(agent, port, "GET", css[1], { "accept-encoding": accept });
      const clientRes = await request(agent, port, "GET", client[1], { "accept-encoding": accept });
      if (cssRes.status !== 200 || clientRes.status !== 200) fail("first load: asset request failed");
      out[name] = {
        html: page.bytes,
        client: clientRes.bytes,
        css: cssRes.bytes,
        total: page.bytes + clientRes.bytes + cssRes.bytes,
      };
    }
  } finally {
    agent.destroy();
  }
  return out;
}

async function homeLatency(port, cookie, expectedHomeLinks) {
  const agent = new http.Agent({ keepAlive: true, maxSockets: 1 });
  const headers = { accept: "text/html", cookie };
  try {
    for (let i = 0; i < HOME_WARMUP; i++) {
      const res = await request(agent, port, "GET", "/", headers);
      if (res.status !== 200) fail(`home: HTTP ${res.status}`);
      const links = res.body.toString("utf8").match(/<a [^>]*href="\/scripts\//g) ?? [];
      if (links.length !== expectedHomeLinks) {
        fail(`home: ${links.length} screenplay links, expected ${expectedHomeLinks}`);
      }
    }
    const samples = [];
    for (let i = 0; i < HOME_SAMPLES; i++) {
      const t0 = performance.now();
      const res = await request(agent, port, "GET", "/", headers);
      samples.push(performance.now() - t0);
      if (res.status !== 200) fail(`home: HTTP ${res.status}`);
    }
    const ms = median(samples);
    log(`home: median ${round3(ms)} ms over ${HOME_SAMPLES} requests`);
    return round3(ms);
  } finally {
    agent.destroy();
  }
}

// The keystroke drive script: the demo seed, the dataset's blocks added to
// its screenplay after the two seeded ones, Alice connected, and
// `keystrokes` keystrokes typed into the middle block.
function driveScript(data, keystrokes) {
  const rng = makeRng(SEED + 1);
  const newId = makeIds(rng);
  // The seeded blocks hold the keys `OrderKey.first` and the one after it.
  const extra = data.blocks.slice(2).map((b) => ({ ...b, id: newId() }));
  const sqlStr = (s) => `'${s.replaceAll("'", "''")}'`;
  const values = extra
    .map(
      (b) =>
        `(${sqlStr(b.id)}, '$demo.script', ${sqlStr(b.order_key)}, ${sqlStr(b.kind)}, ${sqlStr(b.text)}, ${b.updated_at})`
    )
    .join(", ");
  const target = extra[Math.floor(extra.length / 2)];
  const lines = [
    "seed 12",
    "clock 1700000000000",
    "run_seed DemoScreenplay as demo",
    "client alice as $demo.alice",
    `sql INSERT INTO block(id, _scope, order_key, kind, text, updated_at) VALUES ${values}`,
    "connect alice /scripts/$demo.script",
  ];
  let text = "";
  const letters = "abcdefghijklmnopqrstuvwxyz ";
  for (let i = 0; i < keystrokes; i++) {
    text += letters[Math.floor(rng() * letters.length)];
    lines.push(`input alice textarea[aria-label="Block ${target.id}"] "${text}"`);
  }
  if (keystrokes > 0) lines.push("assert requests alice == 1", "reply alice");
  lines.push("quit");
  return `${lines.join("\n")}\n`;
}

function timeDrive(dist, scriptPath) {
  const t0 = performance.now();
  const res = spawnSync(
    process.execPath,
    ["--disable-warning=ExperimentalWarning", path.join(dist, "drive_entry.mjs"), scriptPath],
    { cwd: tmpDir, env: childEnv(), stdio: ["ignore", "pipe", "pipe"], maxBuffer: 256 * 1024 * 1024 }
  );
  const ms = performance.now() - t0;
  if (res.error) fail(`drive failed to start: ${res.error.message}`);
  if (res.status !== 0) {
    fail(`drive exited with ${res.status ?? res.signal}: ${res.stderr.toString("utf8").slice(0, 400)}`);
  }
  const outText = res.stdout.toString("utf8");
  if (/-> (error|denied|not_found|bad_request)/.test(outText)) {
    fail(`drive reported a failed step:\n${outText.slice(0, 400)}`);
  }
  const reply = /^reply alice: (.*)$/m.exec(outText);
  if (reply && !reply[1].startsWith('{"status":"ok"')) fail(`drive: last keystroke replied ${reply[1]}`);
  return ms;
}

// Steps per second of the keystroke steps alone: the median run of the full
// script minus the median run of its setup.
function driveStepsPerSecond(dist, data) {
  const setupPath = path.join(tmpDir, "setup.drive");
  const fullPath = path.join(tmpDir, "keystrokes.drive");
  fs.writeFileSync(setupPath, driveScript(data, 0));
  fs.writeFileSync(fullPath, driveScript(data, DRIVE_KEYSTROKES));
  timeDrive(dist, fullPath);
  const setup = [];
  const full = [];
  for (let i = 0; i < DRIVE_RUNS; i++) {
    setup.push(timeDrive(dist, setupPath));
    full.push(timeDrive(dist, fullPath));
  }
  const stepMs = median(full) - median(setup);
  if (!(stepMs > 0)) fail("drive: keystroke steps took no measurable time");
  const rate = DRIVE_KEYSTROKES / (stepMs / 1000);
  log(
    `drive: setup ${round1(median(setup))} ms, full ${round1(median(full))} ms, ` +
      `${DRIVE_KEYSTROKES} keystrokes -> ${round1(rate)} steps/s`
  );
  return round1(rate);
}

async function main() {
  tmpDir = fs.mkdtempSync(path.join(os.tmpdir(), "noon-bench-"));
  const noon = noonBinary();
  const dist = path.join(tmpDir, "dist");
  log(`noon build ${path.relative(ROOT, EXAMPLE)}`);
  runToStderr(noon, ["build", EXAMPLE, "-o", dist]);

  const { OrderKey } = await import(pathToFileURL(path.join(dist, "core.mjs")).href);
  const data = makeDataset(OrderKey);
  const dbPath = path.join(tmpDir, "bench.db");
  log(
    `database: ${USERS} users, ${SCREENPLAYS} screenplays, ${data.memberships.length} memberships, ` +
      `${BLOCKS} blocks in one screenplay`
  );
  const tokens = await prepareDatabase(dist, dbPath, data, CONCURRENCY + 1);
  const cookies = tokens.map((t) => `noon_session=${t}`);
  const cookie = cookies[CONCURRENCY];

  const { child, port } = await startServer(dist, dbPath);
  log(`server listening on port ${port}`);
  const scriptId = data.screenplays[0].id;
  const scriptPath = `/scripts/${scriptId}`;
  const result = {};
  try {
    const snap = await request(undefined, port, "GET", scriptPath, {
      accept: "application/vnd.noon+json",
      cookie,
    });
    const snapJson = JSON.parse(snap.body.toString("utf8"));
    if (snap.status !== 200 || snapJson.status !== "ok") fail(`snapshot: HTTP ${snap.status}`);
    const schemaVersion = snapJson.schema_version;
    const sliceRows = snapJson.slices.map((s) => (Array.isArray(s) ? s[0].length : s));
    if (!sliceRows.includes(BLOCKS)) fail(`snapshot: no slice of ${BLOCKS} rows (${sliceRows.join(", ")})`);
    log(`snapshot: ${snap.bytes} bytes, slice sizes ${sliceRows.join(", ")}`);

    result.first_load_bytes = await firstLoadBytes(port, scriptPath, cookie);
    log(`first load: ${JSON.stringify(result.first_load_bytes)}`);
    const aliceId = data.users[0].id;
    const homeLinks = data.memberships.filter((m) => m.user === aliceId).length;
    result.home_ms = await homeLatency(port, cookie, homeLinks);

    const ssrAgent = agentFor();
    result.ssr_rps = await throughput("ssr", () => () =>
      request(ssrAgent, port, "GET", scriptPath, { accept: "text/html", cookie })
    );
    ssrAgent.destroy();

    const snapAgent = agentFor();
    result.snapshot_rps = await throughput("snapshot", () => () =>
      request(snapAgent, port, "GET", scriptPath, { accept: "application/vnd.noon+json", cookie })
    );
    snapAgent.destroy();

    // Each worker is one client typing into its own block, one keystroke per
    // mutation, with the full text sent each time.
    const mutAgent = agentFor();
    const typed = "abcdefghijklmnopqrstuvwxyz ";
    result.mutation_rps = await throughput("mutation", (w) => {
      const block = data.blocks[Math.floor(((w + 0.5) * BLOCKS) / CONCURRENCY)];
      const clientId = `bench-client-${w}`;
      const workerCookie = cookies[w];
      let mutationId = 0;
      let text = block.text;
      return async () => {
        mutationId++;
        text = text.length >= 400 ? block.text : text + typed[mutationId % typed.length];
        const body = JSON.stringify({
          client_id: clientId,
          mutation_id: mutationId,
          schema_version: schemaVersion,
          mutation: "UpdateBlockText",
          args: { block: block.id, text },
          path: scriptPath,
        });
        const res = await request(
          mutAgent,
          port,
          "POST",
          "/_noon/mutate",
          {
            "content-type": "application/json",
            "x-noon-request": "1",
            cookie: workerCookie,
            "content-length": Buffer.byteLength(body),
          },
          body
        );
        if (res.status === 200) {
          const reply = JSON.parse(res.body.toString("utf8"));
          const frames = reply.frames ?? [];
          if (
            reply.status !== "ok" ||
            reply.idempotent ||
            reply.already_applied ||
            !frames.some((f) => Array.isArray(f.u) && f.u[0].includes(block.id))
          ) {
            fail(`mutation: unexpected reply ${res.body.toString("utf8").slice(0, 200)}`);
          }
          if (w === 0 && mutationId === 1) log(`mutation: first reply ${res.body.toString("utf8")}`);
        }
        return res;
      };
    });
    mutAgent.destroy();
  } finally {
    await stopServer(child);
  }

  result.drive_steps_per_s = driveStepsPerSecond(dist, data);

  const ordered = {
    ssr_rps: result.ssr_rps,
    snapshot_rps: result.snapshot_rps,
    home_ms: result.home_ms,
    mutation_rps: result.mutation_rps,
    first_load_bytes: result.first_load_bytes,
    drive_steps_per_s: result.drive_steps_per_s,
  };
  process.stdout.write(`${JSON.stringify(ordered)}\n`);
}

await main();
