// Deterministic single-process multi-client simulation driver (`noon drive`).

import fs from "node:fs";
import { createSeededRng } from "./core.mjs";
import { strTrim } from "./core.mjs";
import { createSqliteHost, createServerHandler, SESSION_IDLE_TTL_MS } from "./server_host.mjs";
import { migrateUp, prepareRuntimeDb } from "./migrator.mjs";
import {
  createSimDocument,
  parseFullSsrBody,
  querySelector,
  serializeSimDOM,
} from "./sim_dom.mjs";

// A script failure reported as one `noon: <message>` line without a stack trace.
export class DriveError extends Error {}

const STEP_COUNTERS = ["statements", "requests", "wire_up", "wire_down", "dom_ops", "renders"];

// Lines that read the previous step's counters instead of starting a new step.
const INSPECTION_COMMANDS = new Set(["stats", "assert", "dom", "tags", "derive_stats"]);

function bodyBytes(body) {
  if (body === undefined || body === null) return 0;
  if (typeof body === "string") return Buffer.byteLength(body, "utf8");
  return body.length;
}

export async function runDriveScript(app, clientMod, assets, scriptText) {
  // Virtual time as set by `clock` and `advance`, read by drive setup steps.
  let driveTime = 1700000000000;
  const host = createSqliteHost(":memory:", "", {
    stmts: app.__STMTS,
    initialTime: driveTime,
    seed: 1n,
    deterministicCrypto: true,
  });
  // Counts statement-table executions against the client whose request is
  // being served; the text path `host.sql.raw` is not counted.
  let servingStep = null;
  for (const method of ["get", "all", "run", "exec"]) {
    const inner = host.sql[method];
    host.sql[method] = (...args) => {
      if (servingStep) servingStep.statements += 1;
      return inner(...args);
    };
  }
  const server = createServerHandler(app, host, assets);
  const clients = new Map();
  const bindings = new Map();
  let dbInitialized = false;

  function newStep() {
    return { statements: 0, requests: 0, wire_up: 0, wire_down: 0 };
  }

  // Sends one HTTP request for `client`, counting it in the client's current step.
  async function send(client, req) {
    const step = client.step;
    step.requests += 1;
    step.wire_up += bodyBytes(req.body);
    const outer = servingStep;
    servingStep = step;
    let res;
    try {
      res = await server.handleRequest(req);
    } finally {
      servingStep = outer;
    }
    step.wire_down += bodyBytes(res.body);
    return res;
  }

  function stepCounters(client) {
    return {
      ...client.step,
      dom_ops: client.doc.domOps,
      renders: client.renders,
    };
  }

  async function ensureDbReady() {
    if (dbInitialized) return;
    await prepareRuntimeDb(host, app, { env: "dev" });
    dbInitialized = true;
  }

  function expandBindings(str, escapeForJsonString, lineNo) {
    let out = "";
    let i = 0;
    while (i < str.length) {
      if (str[i] === "$") {
        if (str[i + 1] === "$") {
          out += "$";
          i += 2;
          continue;
        }
        const m = /^\$([a-z_][a-z0-9_]*(?:\.[a-z_][a-z0-9_]*)*)/.exec(str.slice(i));
        if (m) {
          const full = m[1];
          const parts = full.split(".");
          const alias = parts[0];
          if (!bindings.has(alias)) {
            throw new Error(`line ${lineNo + 1}: undefined binding \`$${alias}\``);
          }
          let cur = bindings.get(alias);
          for (let p = 1; p < parts.length; p++) {
            const key = parts[p];
            if (
              cur === null ||
              typeof cur !== "object" ||
              Array.isArray(cur) ||
              !Object.prototype.hasOwnProperty.call(cur, key)
            ) {
              throw new Error(`line ${lineNo + 1}: missing field \`${key}\` on \`$${full}\``);
            }
            cur = cur[key];
          }
          if (
            cur !== null &&
            typeof cur !== "string" &&
            typeof cur !== "number" &&
            typeof cur !== "boolean"
          ) {
            throw new Error(`line ${lineNo + 1}: binding \`$${full}\` is not a primitive value`);
          }
          if (typeof cur === "string" && escapeForJsonString) {
            out += JSON.stringify(cur).slice(1, -1);
          } else {
            out += String(cur);
          }
          i += m[0].length;
          continue;
        }
      }
      out += str[i];
      i += 1;
    }
    return out;
  }

  function getClient(name) {
    const c = clients.get(name);
    if (!c) throw new Error(`unknown client \`${name}\``);
    return c;
  }

  function cookieHeader(client) {
    const parts = [];
    for (const [k, v] of client.cookies.entries()) {
      parts.push(`${k}=${v}`);
    }
    return parts.join("; ");
  }

  function applySetCookie(client, headerVal) {
    if (!headerVal) return;
    const list = Array.isArray(headerVal) ? headerVal : [headerVal];
    for (const raw of list) {
      const segs = String(raw)
        .split(";")
        .map((s) => strTrim(s));
      if (segs.length === 0) continue;
      const eq = segs[0].indexOf("=");
      if (eq <= 0) continue;
      const name = strTrim(segs[0].slice(0, eq));
      const val = strTrim(segs[0].slice(eq + 1));
      let maxAgeZero = false;
      for (let i = 1; i < segs.length; i++) {
        const m = /^max-age\s*=\s*(-?\d+)$/i.exec(segs[i]);
        if (m && Number(m[1]) <= 0) maxAgeZero = true;
      }
      if (maxAgeZero || val === "") {
        client.cookies.delete(name);
      } else {
        client.cookies.set(name, val);
      }
    }
  }

  function seedClientSessionCookie(clientName, userId, cookies) {
    if (!userId || userId === "public") return;
    const token = `tok_${clientName}_${userId}`;
    const hash = host.crypto.sha256Hex(token);
    const now = driveTime;
    const expires = now + SESSION_IDLE_TTL_MS;
    host.sql.raw.run(
      "INSERT OR REPLACE INTO noon_sessions(token_hash, user_id, created_at, expires_at) VALUES (?, ?, ?, ?)",
      [hash, userId, now, expires]
    );
    cookies.set("noon_session", token);
  }

  async function refreshClient(client) {
    if (!client.path) return { status: client.lastStatus, redirects: [] };
    const res = await send(client, {
      method: "GET",
      url: client.path,
      headers: {
        accept: "application/vnd.noon+json",
        cookie: cookieHeader(client),
      },
    });
    applySetCookie(client, res.headers["set-cookie"]);
    const data = JSON.parse(res.body);
    if (data.status === "redirect" && data.location) {
      const conn = await client.connectPath(data.location);
      return { status: conn.status, redirects: [data.location, ...conn.redirects] };
    }
    client.lastStatus = data.status;
    if (data.status === "ok") {
      client.store.applySnapshot(data.slices, data.viewer ?? null, data.aggregates ?? {});
    } else {
      client.store.awaitingSessionSync = false;
      client.mountNotFound();
    }
    return { status: client.lastStatus, redirects: [] };
  }

  const lines = scriptText.split(/\r?\n/);
  for (let lineNo = 0; lineNo < lines.length; lineNo++) {
    const raw = strTrim(lines[lineNo]);
    if (!raw || raw.startsWith("#")) continue;
    if (raw.startsWith("//")) {
      throw new DriveError(
        `line ${lineNo + 1}: \`//\` is not a comment: use \`#\` for line comments`
      );
    }

    const firstSpace = raw.search(/\s/);
    const cmd = firstSpace < 0 ? raw : raw.slice(0, firstSpace);
    const rest = firstSpace < 0 ? "" : strTrim(raw.slice(firstSpace + 1));

    if (!INSPECTION_COMMANDS.has(cmd)) {
      for (const c of clients.values()) {
        c.step = newStep();
        c.doc.domOps = 0;
        c.renders = 0;
      }
    }

    if (cmd === "quit") {
      break;
    } else if (cmd === "seed") {
      host.rng.reseed(BigInt(rest));
      for (const c of clients.values()) c.rng = createSeededRng(BigInt(rest));
    } else if (cmd === "clock") {
      driveTime = Number(rest);
      host.clock.set(driveTime);
    } else if (cmd === "advance") {
      driveTime += Number(rest);
      host.clock.advance(Number(rest));
    } else if (cmd === "migrate_to") {
      const ver = strTrim(rest);
      if (!ver) {
        throw new Error(`line ${lineNo + 1}: expected \`migrate_to <version>\``);
      }
      let res = null;
      try {
        res = await migrateUp(host, app, ":memory:", {
          toVersion: ver,
          allowDestructive: true,
          noBackup: true,
        });
      } catch (err) {
        if (!err || !err.migrationTrap) throw err;
        process.stdout.write(`migrate_to ${ver} -> aborted (${formatMigrationTrap(err)})\n`);
      }
      dbInitialized = true;
      if (res) {
        process.stdout.write(`migrate_to ${ver} -> ok (${res.applied.length} applied)\n`);
      }
    } else if (cmd === "migrate_up") {
      await ensureDbReady();
      const allowDestructive = rest.split(/\s+/).includes("--allow-destructive");
      let res = null;
      try {
        res = await migrateUp(host, app, ":memory:", {
          allowDestructive,
          noBackup: true,
        });
      } catch (err) {
        if (!err || !err.migrationTrap) throw err;
        process.stdout.write(`migrate_up -> aborted (${formatMigrationTrap(err)})\n`);
      }
      if (res && res.applied.length === 0) {
        process.stdout.write("migrate_up -> ok (0 applied)\n");
      } else if (res) {
        const vers = res.applied.map((a) => a.version).join(", ");
        process.stdout.write(`migrate_up -> ok (${res.applied.length} applied: ${vers})\n`);
      }
    } else if (cmd === "sql") {
      await ensureDbReady();
      host.sql.raw.exec(expandBindings(rest, false, lineNo));
    } else if (cmd === "run_seed") {
      await ensureDbReady();
      // run_seed <SeedName> [<json_args>] [as <alias>]
      let body = rest;
      let alias = null;
      const asMatch = /\s+as\s+([a-z_][a-z0-9_]*)$/.exec(body);
      if (asMatch) {
        alias = asMatch[1];
        body = strTrim(body.slice(0, asMatch.index));
      }
      const sp = body.search(/\s/);
      const seedName = sp < 0 ? body : body.slice(0, sp);
      const rawJson = sp < 0 ? "" : strTrim(body.slice(sp + 1));
      if (!seedName) {
        throw new Error(
          `line ${lineNo + 1}: expected \`run_seed <SeedName> [<json_args>] [as <alias>]\``
        );
      }
      const expandedJson = rawJson ? expandBindings(rawJson, true, lineNo) : "";
      const seedArgs = expandedJson ? JSON.parse(expandedJson) : {};
      const out = await app.executeSeed(host, seedName, seedArgs);
      if (alias !== null) {
        bindings.set(alias, out.result);
        process.stdout.write(`run_seed ${seedName} ok as ${alias}\n`);
      } else {
        process.stdout.write(`run_seed ${seedName} ok\n`);
      }
    } else if (cmd === "client") {
      await ensureDbReady();
      // client <name> as <user_id | public>
      const expanded = expandBindings(rest, false, lineNo);
      const m = /^(\S+)\s+as\s+(\S+)$/.exec(expanded);
      if (!m) throw new Error(`line ${lineNo + 1}: expected \`client <name> as <user_id|public>\``);
      const [, name, who] = m;
      const cookies = new Map();
      seedClientSessionCookie(name, who, cookies);
      const doc = createSimDocument();
      const rng = createSeededRng(BigInt(clients.size + 100));
      const client = {
        name,
        user: who,
        clientId: `client_${name}`,
        clientSeq: 0,
        nextMutationId: 1,
        cookies,
        doc,
        path: null,
        lastStatus: null,
        store: clientMod.createStore(),
        rng,
        mounted: null,
        mountNotFound: () => {},
        hostObj: null,
        step: newStep(),
        renders: 0,
        rotateClientId() {
          client.clientSeq += 1;
          client.clientId = `client_${client.name}_${client.clientSeq}`;
          client.nextMutationId = 1;
        },
        async dispatchMutation(mutName, args, overrides = {}) {
          const clientId = overrides.client_id ?? client.clientId;
          const mutationId =
            overrides.mutation_id !== undefined
              ? overrides.mutation_id
              : client.nextMutationId++;
          const schemaVersion = overrides.schema_version ?? app.schemaVersion;
          const res = await send(client, {
            method: "POST",
            url: "/_noon/mutate",
            headers: {
              "content-type": "application/json",
              "x-noon-request": "1",
              cookie: cookieHeader(client),
            },
            body: JSON.stringify({
              client_id: clientId,
              mutation_id: mutationId,
              schema_version: schemaVersion,
              mutation: mutName,
              args,
            }),
          });
          applySetCookie(client, res.headers["set-cookie"]);
          const parsed = JSON.parse(res.body);
          if (parsed.status === "ok" && client.path) {
            client.store.resetStepStats();
            await refreshClient(client);
          }
          return parsed;
        },
        async dispatchAction(actionName, args, inv) {
          const startGen = client.hostObj ? client.hostObj.routeGeneration : 0;
          client.store.beginAction(actionName);
          try {
            const res = await send(client, {
              method: "POST",
              url: "/_noon/action",
              headers: {
                "content-type": "application/json",
                "x-noon-request": "1",
                cookie: cookieHeader(client),
              },
              body: JSON.stringify({
                schema_version: app.schemaVersion,
                action: actionName,
                args,
              }),
            });
            applySetCookie(client, res.headers["set-cookie"]);
            const data = JSON.parse(res.body);
            if (data.status !== "ok") {
              throw clientMod.__NOON_CANCEL;
            }
            if (inv) inv.calledAction = true;
            if (data.session_changed) {
              if (inv) inv.sessionChanged = true;
              client.store.resetAll();
              client.rotateClientId();
              if (client.hostObj && client.hostObj.routeGeneration !== startGen) {
                await refreshClient(client);
                throw clientMod.__NOON_CANCEL;
              }
            } else if (client.hostObj && client.hostObj.routeGeneration !== startGen) {
              throw clientMod.__NOON_CANCEL;
            }
            return data.value;
          } finally {
            client.store.endAction(actionName);
          }
        },
        async dispatchActionRaw(actionName, args) {
          const res = await send(client, {
            method: "POST",
            url: "/_noon/action",
            headers: {
              "content-type": "application/json",
              "x-noon-request": "1",
              cookie: cookieHeader(client),
            },
            body: JSON.stringify({
              schema_version: app.schemaVersion,
              action: actionName,
              args,
            }),
          });
          applySetCookie(client, res.headers["set-cookie"]);
          const data = JSON.parse(res.body);
          if (data.status === "ok" && data.session_changed) {
            client.store.resetAll();
            client.rotateClientId();
          }
          if (data.status === "ok" && client.path) {
            client.store.resetStepStats();
            await refreshClient(client);
          }
          return data;
        },
        async navigate(path) {
          if (client.hostObj) client.hostObj.routeGeneration += 1;
          await client.connectPath(path);
        },
        async connectPath(path) {
          let curPath = path;
          const redirects = [];
          let ssrRes = null;
          for (let hop = 0; hop < 8; hop++) {
            client.path = curPath;
            ssrRes = await send(client, {
              method: "GET",
              url: curPath,
              headers: { cookie: cookieHeader(client) },
            });
            applySetCookie(client, ssrRes.headers["set-cookie"]);
            if (ssrRes.status === 302 && ssrRes.headers["location"]) {
              curPath = ssrRes.headers["location"];
              redirects.push(curPath);
              continue;
            }
            break;
          }
          const initMatch = /<script id="__noon_init" type="application\/json">([\s\S]*?)<\/script>/.exec(
            ssrRes.body
          );
          const init = initMatch
            ? JSON.parse(initMatch[1])
            : { status: ssrRes.status === 400 ? "bad_request" : "not_found", slices: {}, viewer: null };
          client.lastStatus = init.status;
          client.doc.body.childNodes = [];
          client.store = clientMod.createStore();
          if (init.status === "ok") {
            client.store.applySnapshot(init.slices, init.viewer ?? null, init.aggregates ?? {});
          }
          const clientHost = {
            routeGeneration: client.hostObj ? client.hostObj.routeGeneration : 0,
            clock: host.clock,
            rng: client.rng,
            doc: client.doc,
            dispatchMutation: (mName, args) => client.dispatchMutation(mName, args),
            dispatchAction: (aName, args, inv) => client.dispatchAction(aName, args, inv),
            refreshRoute: () => refreshClient(client),
            navigate: (p) => client.navigate(p),
            countRender: () => {
              client.renders += 1;
            },
          };
          client.hostObj = clientHost;
          client.mounted = clientMod.mountRoute(client.doc.body, client.store, clientHost, init);
          client.mountNotFound = () => {
            client.doc.body.childNodes = [];
            clientMod.mountRoute(client.doc.body, client.store, clientHost, {
              ...init,
              status: "not_found",
              slices: {},
              viewer: null,
            });
          };
          return { status: init.status, redirects };
        },
      };
      clients.set(name, client);
    } else if (cmd === "connect") {
      const expanded = expandBindings(rest, false, lineNo);
      const m = /^(\S+)\s+(\S+)$/.exec(expanded);
      if (!m) throw new Error(`line ${lineNo + 1}: expected \`connect <name> <path>\``);
      const client = getClient(m[1]);
      const { status, redirects } = await client.connectPath(m[2]);
      const chain = redirects.map((r) => `redirect ${r}`).concat([status]);
      process.stdout.write(`connect ${m[1]} ${m[2]} -> ${chain.join(" -> ")}\n`);
    } else if (cmd === "click" || cmd === "focus" || cmd === "submit") {
      const expanded = expandBindings(rest, false, lineNo);
      const sp = expanded.search(/\s/);
      const cname = expanded.slice(0, sp);
      const sel = strTrim(expanded.slice(sp + 1));
      const client = getClient(cname);
      const el = querySelector(client.doc.body, sel);
      if (!el) throw new Error(`line ${lineNo + 1}: ${cmd} ${cname}: no element matches \`${sel}\``);
      client.store.resetStepStats();
      await el.dispatchEvent(cmd);
    } else if (cmd === "input") {
      // input <name> <selector> "<text>"
      const m = /^(\S+)\s+(.+?)\s+"((?:[^"\\]|\\.)*)"$/.exec(rest);
      if (!m) {
        throw new Error(
          `line ${lineNo + 1}: expected \`input <name> <selector> "<text>"\``
        );
      }
      const [, cname, rawSel, rawText] = m;
      const sel = expandBindings(rawSel, false, lineNo);
      const expandedText = expandBindings(rawText, true, lineNo);
      const text = JSON.parse(`"${expandedText}"`);
      const client = getClient(cname);
      const el = querySelector(client.doc.body, sel);
      if (!el) throw new Error(`line ${lineNo + 1}: input ${cname}: no element matches \`${sel}\``);
      client.store.resetStepStats();
      el.setValueAsUser(text);
      await el.dispatchEvent("input", { target: el });
    } else if (cmd === "mutate") {
      // mutate <name> <mut> <json> [client_id=...] [mutation_id=...] [schema_version=...]
      const m = /^(\S+)\s+(\S+)\s+(\{[\s\S]*?\})(.*)$/.exec(rest);
      if (!m) {
        throw new Error(`line ${lineNo + 1}: expected \`mutate <name> <mut> <json> [overrides]\``);
      }
      const [, cname, mutName, rawJsonStr, rawTail] = m;
      const jsonStr = expandBindings(rawJsonStr, true, lineNo);
      const tail = expandBindings(rawTail, false, lineNo);
      const client = getClient(cname);
      const args = JSON.parse(jsonStr);
      const overrides = {};
      for (const tok of strTrim(tail).split(/\s+/).filter(Boolean)) {
        const eq = tok.indexOf("=");
        if (eq > 0) {
          const k = tok.slice(0, eq);
          const v = tok.slice(eq + 1);
          overrides[k] = k === "mutation_id" ? Number(v) : v;
        }
      }
      const res = await client.dispatchMutation(mutName, args, overrides);
      let label = res.status;
      if (res.idempotent) label = "ok (idempotent)";
      else if (res.already_applied) label = "ok (already_applied)";
      process.stdout.write(`mutate ${cname} ${mutName} -> ${label}\n`);
    } else if (cmd === "action") {
      // action <name> <ActionName> [<json>]
      const m = /^(\S+)\s+(\S+)(?:\s+(\{[\s\S]*\}))?$/.exec(rest);
      if (!m) {
        throw new Error(`line ${lineNo + 1}: expected \`action <name> <ActionName> [<json>]\``);
      }
      const [, cname, actName, rawJsonStr] = m;
      const jsonStr = rawJsonStr ? expandBindings(rawJsonStr, true, lineNo) : "";
      const client = getClient(cname);
      const args = jsonStr ? JSON.parse(jsonStr) : {};
      const res = await client.dispatchActionRaw(actName, args);
      let label = res.status;
      if (res.status === "ok" && res.value && typeof res.value === "object") {
        if (res.value.__tag === "Ok") label = "ok (Ok)";
        else if (res.value.__tag === "Err") label = "ok (Err)";
      }
      process.stdout.write(`action ${cname} ${actName} -> ${label}\n`);
    } else if (cmd === "refresh") {
      const client = getClient(rest);
      client.store.resetStepStats();
      const { status, redirects } = await refreshClient(client);
      const chain = redirects.map((r) => `redirect ${r}`).concat([status]);
      process.stdout.write(`refresh ${rest} -> ${chain.join(" -> ")}\n`);
    } else if (cmd === "dom") {
      const client = getClient(rest);
      process.stdout.write(`dom ${rest}:\n${serializeSimDOM(client.doc.body, 1)}\n`);
    } else if (cmd === "tags") {
      const m = /^(\S+)\s+(\S+)$/.exec(rest);
      if (!m) throw new Error(`line ${lineNo + 1}: expected \`tags <name> <ClientTag>\``);
      const client = getClient(m[1]);
      const ids = client.store.getLocalTagIds(m[2]);
      process.stdout.write(`tags ${m[1]} ${m[2]}: [${ids.join(", ")}]\n`);
    } else if (cmd === "derive_stats") {
      const m = /^(\S+)\s+(\S+)$/.exec(rest);
      if (!m) throw new Error(`line ${lineNo + 1}: expected \`derive_stats <name> <Derive>\``);
      const client = getClient(m[1]);
      const st = client.store.getDeriveStats(m[2]);
      process.stdout.write(
        `derive_stats ${m[1]} ${m[2]}: recomputations=${st.recomputations} deltas=${st.deltas}\n`
      );
    } else if (cmd === "stats") {
      const m = /^(\S+)$/.exec(rest);
      if (!m) throw new Error(`line ${lineNo + 1}: expected \`stats <name>\``);
      const counters = stepCounters(getClient(m[1]));
      const fields = STEP_COUNTERS.map((k) => `${k}=${counters[k]}`).join(" ");
      process.stdout.write(`stats ${m[1]}: ${fields}\n`);
    } else if (cmd === "assert" && !/^ssr_parity\s/.test(rest)) {
      const m = /^(\S+)\s+(\S+)\s+(==|<=)\s+(\d+)$/.exec(rest);
      if (!m || !STEP_COUNTERS.includes(m[1])) {
        throw new Error(
          `line ${lineNo + 1}: expected \`assert ssr_parity <name>\` or \`assert <counter> <name> == <n>\` or \`assert <counter> <name> <= <n>\``
        );
      }
      const [, counter, cname, op, rawN] = m;
      const actual = stepCounters(getClient(cname))[counter];
      const expected = Number(rawN);
      const label = `assert ${counter} ${cname} ${op} ${rawN}`;
      const ok = op === "==" ? actual === expected : actual <= expected;
      if (!ok) throw new DriveError(`${label} failed: ${counter}=${actual}`);
      process.stdout.write(`${label} -> ok\n`);
    } else if (cmd === "assert") {
      const m = /^ssr_parity\s+(\S+)$/.exec(rest);
      if (!m) throw new Error(`line ${lineNo + 1}: expected \`assert ssr_parity <name>\``);
      const client = getClient(m[1]);
      const ssrRes = await server.handleRequest({
        method: "GET",
        url: client.path,
        headers: { cookie: cookieHeader(client) },
      });
      const ssrTree = parseFullSsrBody(ssrRes.body);
      const ssrSnap = serializeSimDOM(ssrTree);
      const liveSnap = serializeSimDOM(client.doc.body);
      if (ssrSnap !== liveSnap) {
        throw new Error(
          `ssr_parity failed for ${m[1]}:\n--- SSR ---\n${ssrSnap}\n--- LIVE ---\n${liveSnap}\n`
        );
      }
      process.stdout.write(`assert ssr_parity ${m[1]} -> ok\n`);
    } else {
      throw new Error(`line ${lineNo + 1}: unknown drive command \`${cmd}\``);
    }
  }

  host.sql.close();
}

function formatMigrationTrap(err) {
  return `${err.trap} in ${err.clause}: for ${err.table}.${err.column}`;
}

export function readScriptFile(scriptPath) {
  if (scriptPath === "-") {
    return fs.readFileSync(0, "utf8");
  }
  return fs.readFileSync(scriptPath, "utf8");
}
