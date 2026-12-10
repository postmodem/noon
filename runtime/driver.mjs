// Deterministic single-process multi-client simulation driver (`noon drive`).

import fs from "node:fs";
import { createSeededRng } from "./core.mjs";
import { strTrim } from "./core.mjs";
import { createSqliteHost, createServerHandler, SESSION_IDLE_TTL_MS } from "./server_host.mjs";
import { migrateUp, prepareRuntimeDb } from "./migrator.mjs";
import {
  SimDocument,
  loadSsrBody,
  parseFullSsrBody,
  querySelector,
  serializeSimDOM,
} from "./sim_dom.mjs";

// A script failure reported as one `noon: <message>` line without a stack trace.
export class DriveError extends Error {}

const STEP_COUNTERS = ["statements", "requests", "wire_up", "wire_down", "dom_ops", "renders"];

// Lines that read the previous step's counters instead of starting a new step.
const INSPECTION_COMMANDS = new Set(["stats", "assert", "dom", "path", "tags", "derive_stats", "reply"]);

// A promise with its resolve function.
function deferred() {
  let resolve;
  const promise = new Promise((r) => {
    resolve = r;
  });
  return { promise, resolve };
}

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

  // Sends one HTTP request for `client` and returns its response once
  // delivered. The request and its statements count in the step that sends
  // it; while the client is held, the response is delivered at `release`, and
  // its bytes and cookies count and apply in the step that delivers it.
  async function send(client, req, { holdable = true } = {}) {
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
    if (holdable && client.holding) {
      await new Promise((resolve) => {
        client.heldReplies.push(resolve);
        client.heldSignal.resolve();
      });
    }
    client.step.wire_down += bodyBytes(res.body);
    if (req.url === "/_noon/mutate" || req.url === "/_noon/action") client.lastReply = res.body;
    applySetCookie(client, res.headers["set-cookie"]);
    return res;
  }

  // Sends a JSON POST for `client` and returns the parsed reply.
  async function post(client, url, envelope) {
    const res = await send(client, {
      method: "POST",
      url,
      headers: {
        "content-type": "application/json",
        "x-noon-request": "1",
        cookie: cookieHeader(client),
      },
      body: JSON.stringify(envelope),
    });
    return JSON.parse(res.body);
  }

  // Lets every handler run until it finishes or waits on a reply.
  function settle() {
    return new Promise((resolve) => setImmediate(resolve));
  }

  // Serves the client's queue between handler runs until the queue is empty
  // and all dispatched handlers settle, or the request in flight has a held
  // reply.
  async function drain(client) {
    let held = false;
    for (;;) {
      await settle();
      if (client.serving) {
        const serving = client.serving;
        const r = await Promise.race([
          serving.then(() => "done"),
          client.heldSignal.promise.then(() => "held"),
        ]);
        if (r === "held") {
          held = true;
          break;
        }
        if (client.serving === serving) client.serving = null;
        continue;
      }
      if (client.session.queue.length === 0) {
        if (client.pendingDispatches.size > 0 && !client.holding) {
          await Promise.all([...client.pendingDispatches]);
          if (client.serving || client.session.queue.length > 0) continue;
        }
        break;
      }
      const serving = client.session.serveNext();
      serving.catch(() => {});
      client.serving = serving;
    }
    if (!held) await settle();
    if (client.handlerErrors.length > 0) throw client.handlerErrors.shift();
  }

  // Drains the client's queue after a drive command queued `request`; returns
  // the request's reply, or null when it was not delivered in this step.
  async function queued(client, request) {
    let reply = null;
    request.then((r) => {
      reply = r;
    });
    await drain(client);
    return reply;
  }

  // Tracks a dispatch result's `handlersSettled` promise so rejections surface
  // deterministically in `client.handlerErrors` and `drain(client)` waits for
  // settled handlers once queued replies complete.
  function trackDispatch(client, res) {
    if (!res || !res.handlersSettled) return;
    const p = res.handlersSettled.catch((err) => {
      client.handlerErrors.push(err);
    });
    client.pendingDispatches.add(p);
    p.finally(() => {
      client.pendingDispatches.delete(p);
    });
  }

  async function focusAndTrack(client, el) {
    if (el.isFocusable()) {
      const focusRes = await el.focus();
      trackDispatch(client, focusRes);
    }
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

  const lines = scriptText.split(/\r?\n/);
  try {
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
      const doc = new SimDocument();
      const rng = createSeededRng(BigInt(clients.size + 100));
      const client = {
        name,
        user: who,
        clientSeq: 0,
        cookies,
        doc,
        path: null,
        lastStatus: null,
        store: clientMod.createStore(),
        rng,
        mounted: null,
        mountNotFound: () => {},
        step: newStep(),
        renders: 0,
        // `hold`: replies to this client's requests wait for `release`
        holding: false,
        heldReplies: [],
        heldSignal: deferred(),
        // The queue item being served, as a promise
        serving: null,
        pendingDispatches: new Set(),
        handlerErrors: [],
        session: null,
        // Loads `path` as a new page, following redirects: SSR, a fresh
        // document and store, and the route mounted on it. Requests of a page
        // load the user starts (`connect`) are not held.
        async connectPath(path, { holdable = true } = {}) {
          let curPath = path;
          const redirects = [];
          let ssrRes = null;
          for (let hop = 0; hop < 8; hop++) {
            client.path = curPath;
            ssrRes = await send(
              client,
              {
                method: "GET",
                url: curPath,
                headers: { cookie: cookieHeader(client) },
              },
              { holdable }
            );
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
          client.path = init.path ?? client.path;
          client.mounted?.unmount();
          client.mounted = null;
          client.doc = new SimDocument();
          if (initMatch) loadSsrBody(client.doc, ssrRes.body);
          client.store = clientMod.createStore();
          client.session.store = client.store;
          client.session.path = client.path;
          if (init.status === "ok") {
            client.store.applyWireSnapshot(init);
          }
          const session = client.session;
          const clientHost = {
            clock: host.clock,
            rng: client.rng,
            doc: client.doc,
            dispatchMutation: (mName, args) => session.run(mName, args),
            dispatchAction: (aName, args) => session.call(aName, args),
            navigate: (p) => session.navigate(p),
            countRender: () => {
              client.renders += 1;
            },
            // An adoption mismatch fails the step instead of recreating the view.
            strictAdopt: true,
          };
          const store = client.store;
          try {
            client.mounted = clientMod.mountRoute(client.doc.body, store, clientHost, init);
          } catch (err) {
            if (err && err.adoptMismatch) throw new DriveError(err.message);
            throw err;
          }
          client.mountNotFound = () => {
            client.mounted.unmount();
            client.mounted = clientMod.mountRoute(
              client.doc.body,
              store,
              clientHost,
              { ...init, status: "not_found", slices: {}, viewer: null },
              false
            );
          };
          return { status: init.status, redirects };
        },
      };
      client.session = clientMod.createSession(
        client.store,
        {
          mutate: (envelope) => post(client, "/_noon/mutate", envelope),
          action: (envelope) => post(client, "/_noon/action", envelope),
          async snapshot(path) {
            const res = await send(client, {
              method: "GET",
              url: path,
              headers: {
                accept: "application/vnd.noon+json",
                cookie: cookieHeader(client),
              },
            });
            const data = JSON.parse(res.body);
            if (data.status !== "redirect") client.lastStatus = data.status;
            return data;
          },
          navigate: (path) => client.connectPath(path),
          notFound: () => client.mountNotFound(),
        },
        {
          schemaVersion: app.schemaVersion,
          path: null,
          clientId: `client_${name}`,
          newClientId: () => {
            client.clientSeq += 1;
            return `client_${name}_${client.clientSeq}`;
          },
        }
      );
      clients.set(name, client);
    } else if (cmd === "connect") {
      const expanded = expandBindings(rest, false, lineNo);
      const m = /^(\S+)\s+(\S+)$/.exec(expanded);
      if (!m) throw new Error(`line ${lineNo + 1}: expected \`connect <name> <path>\``);
      const client = getClient(m[1]);
      client.pendingDispatches.clear();
      client.session.reset(client.store, m[2]);
      const { status, redirects } = await client.connectPath(m[2], { holdable: false });
      const chain = redirects.map((r) => `redirect ${r}`).concat([status]);
      process.stdout.write(`connect ${m[1]} ${m[2]} -> ${chain.join(" -> ")}\n`);
    } else if (cmd === "click") {
      const expanded = expandBindings(rest, false, lineNo);
      const sp = expanded.search(/\s/);
      if (sp < 0) {
        throw new DriveError(`line ${lineNo + 1}: expected \`click <name> <selector> [with <Mods>]\``);
      }
      const cname = expanded.slice(0, sp);
      const { sel, mods, hasMod } = parseClickSelectorAndMods(
        strTrim(expanded.slice(sp + 1)),
        lineNo
      );
      if (!sel) {
        throw new DriveError(`line ${lineNo + 1}: expected \`click <name> <selector> [with <Mods>]\``);
      }
      const client = getClient(cname);
      const el = querySelector(client.doc.body, sel);
      if (!el) throw new Error(`line ${lineNo + 1}: click ${cname}: no element matches \`${sel}\``);
      if (client.doc._isInert(el)) {
        throw new DriveError(
          `line ${lineNo + 1}: element \`${sel}\` is inert behind an open dialog`
        );
      }
      client.store.resetStepStats();
      client.doc._userActivated = true;
      await focusAndTrack(client, el);
      const clickRes = await el.dispatchEvent("click", {
        button: 0,
        ctrlKey: mods.ctrlKey,
        altKey: mods.altKey,
        shiftKey: mods.shiftKey,
        metaKey: mods.metaKey,
      });
      trackDispatch(client, clickRes);
      let linkOutput = null;
      if (!clickRes.defaultPrevented) {
        let anchor = el;
        while (anchor && anchor.nodeType === 1) {
          if (anchor._tag === "a") break;
          if (anchor._tag === "body") {
            anchor = null;
            break;
          }
          anchor = anchor.parentNode;
        }
        if (anchor && anchor.nodeType === 1 && anchor._tag === "a" && anchor.hasAttribute("href")) {
          const href = anchor.getAttribute("href");
          const kind = globalThis[Symbol.for("noon.linkKind")]?.get(anchor);
          if (kind === "external") {
            linkOutput = `click ${cname} ${sel} -> external ${href}\n`;
          } else if (kind === "internal_new_tab") {
            linkOutput = `click ${cname} ${sel} -> new tab ${href}\n`;
          } else if (kind === "internal" && hasMod) {
            linkOutput = `click ${cname} ${sel} -> browser default ${href}\n`;
          }
        }
      }
      await drain(client);
      if (linkOutput) process.stdout.write(linkOutput);
    } else if (cmd === "focus") {
      const expanded = expandBindings(rest, false, lineNo);
      const sp = expanded.search(/\s/);
      if (sp < 0) throw new DriveError(`line ${lineNo + 1}: expected \`focus <name> <selector>\``);
      const cname = expanded.slice(0, sp);
      const sel = strTrim(expanded.slice(sp + 1));
      const client = getClient(cname);
      const el = querySelector(client.doc.body, sel);
      if (!el) throw new Error(`line ${lineNo + 1}: focus ${cname}: no element matches \`${sel}\``);
      if (client.doc._isInert(el)) {
        throw new DriveError(
          `line ${lineNo + 1}: element \`${sel}\` is inert behind an open dialog`
        );
      }
      if (!el.isFocusable()) {
        throw new DriveError(`line ${lineNo + 1}: element \`${sel}\` is not focusable`);
      }
      client.store.resetStepStats();
      const focusRes = await el.focus();
      trackDispatch(client, focusRes);
      await drain(client);
    } else if (cmd === "submit") {
      const expanded = expandBindings(rest, false, lineNo);
      const sp = expanded.search(/\s/);
      if (sp < 0) throw new DriveError(`line ${lineNo + 1}: expected \`submit <name> <selector>\``);
      const cname = expanded.slice(0, sp);
      const sel = strTrim(expanded.slice(sp + 1));
      const client = getClient(cname);
      const el = querySelector(client.doc.body, sel);
      if (!el) throw new Error(`line ${lineNo + 1}: submit ${cname}: no element matches \`${sel}\``);
      if (client.doc._isInert(el)) {
        throw new DriveError(
          `line ${lineNo + 1}: element \`${sel}\` is inert behind an open dialog`
        );
      }
      client.store.resetStepStats();
      const submitRes = await el.dispatchEvent("submit");
      trackDispatch(client, submitRes);
      await drain(client);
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
      if (client.doc._isInert(el)) {
        throw new DriveError(
          `line ${lineNo + 1}: element \`${sel}\` is inert behind an open dialog`
        );
      }
      client.store.resetStepStats();
      client.doc._userActivated = true;
      await focusAndTrack(client, el);
      el.setValueAsUser(text);
      const inputRes = await el.dispatchEvent("input");
      trackDispatch(client, inputRes);
      await drain(client);
    } else if (cmd === "select") {
      // select <name> <selector> "<value>"
      const m = /^(\S+)\s+(.+?)\s+"((?:[^"\\]|\\.)*)"$/.exec(rest);
      if (!m) {
        throw new DriveError(
          `line ${lineNo + 1}: expected \`select <name> <selector> "<value>"\``
        );
      }
      const [, cname, rawSel, rawVal] = m;
      const sel = expandBindings(rawSel, false, lineNo);
      const expandedVal = expandBindings(rawVal, true, lineNo);
      const value = JSON.parse(`"${expandedVal}"`);
      const client = getClient(cname);
      const el = querySelector(client.doc.body, sel);
      if (!el) {
        throw new DriveError(`line ${lineNo + 1}: select ${cname}: no element matches \`${sel}\``);
      }
      if (client.doc._isInert(el)) {
        throw new DriveError(
          `line ${lineNo + 1}: element \`${sel}\` is inert behind an open dialog`
        );
      }
      if (el._tag !== "select") {
        throw new DriveError(
          `line ${lineNo + 1}: select ${cname}: element \`${sel}\` is not a <select>`
        );
      }
      if (el.disabled) {
        throw new DriveError(
          `line ${lineNo + 1}: select ${cname}: <select> \`${sel}\` is disabled`
        );
      }
      const opt = el
        .querySelectorAll("option")
        .find((o) => (o.getAttribute("value") ?? "") === value);
      if (!opt) {
        throw new DriveError(
          `line ${lineNo + 1}: select ${cname}: no <option> with value ${JSON.stringify(value)}`
        );
      }
      if (opt.disabled) {
        throw new DriveError(
          `line ${lineNo + 1}: select ${cname}: <option> ${JSON.stringify(value)} is disabled`
        );
      }
      client.store.resetStepStats();
      client.doc._userActivated = true;
      await focusAndTrack(client, el);
      el._selectionSet = true;
      el._selectedOption = opt;
      const inputRes = await el.dispatchEvent("input");
      trackDispatch(client, inputRes);
      const changeRes = await el.dispatchEvent("change");
      trackDispatch(client, changeRes);
      await drain(client);
    } else if (cmd === "key") {
      // key <name> [composing] <spec>
      const expanded = expandBindings(rest, false, lineNo);
      const parts = expanded.split(/\s+/).filter(Boolean);
      let cname;
      let composing = false;
      let spec;
      if (parts.length === 2) {
        [cname, spec] = parts;
      } else if (parts.length === 3 && parts[1] === "composing") {
        cname = parts[0];
        composing = true;
        spec = parts[2];
      } else {
        throw new DriveError(`line ${lineNo + 1}: expected \`key <name> [composing] <spec>\``);
      }
      const parsed = parseKeySpec(spec, lineNo);
      const client = getClient(cname);
      client.store.resetStepStats();
      if (parsed.key !== "Escape") {
        client.doc._userActivated = true;
      }
      const target = client.doc.activeElement;
      const keyRes = await target.dispatchEvent("keydown", {
        key: parsed.key,
        ctrlKey: parsed.ctrlKey,
        altKey: parsed.altKey,
        shiftKey: parsed.shiftKey,
        metaKey: parsed.metaKey,
        isComposing: composing,
        keyCode: composing ? 229 : 0,
      });
      trackDispatch(client, keyRes);
      const prefix = composing ? "composing " : "";
      const hasMod = parsed.ctrlKey || parsed.altKey || parsed.shiftKey || parsed.metaKey;
      if (keyRes.defaultPrevented) {
        await drain(client);
        process.stdout.write(`key ${cname} ${prefix}${spec} -> handled\n`);
      } else if (!composing && !hasMod) {
        const active = client.doc.activeElement;
        if (
          (parsed.key === "Enter" &&
            active &&
            (active._tag === "button" || (active._tag === "a" && active.hasAttribute("href")))) ||
          (parsed.key === " " && active && active._tag === "button")
        ) {
          const clickRes = await active.dispatchEvent("click", { button: 0 });
          trackDispatch(client, clickRes);
          await drain(client);
          process.stdout.write(`key ${cname} ${prefix}${spec} -> default click\n`);
        } else if (parsed.key === "Enter" && active && active._tag === "input") {
          let form = active.parentNode;
          while (form && !(form.nodeType === 1 && form._tag === "form")) {
            form = form.parentNode;
          }
          if (form) {
            const submitRes = await form.dispatchEvent("submit");
            trackDispatch(client, submitRes);
            await drain(client);
            process.stdout.write(`key ${cname} ${prefix}${spec} -> default submit\n`);
          } else {
            await drain(client);
            process.stdout.write(`key ${cname} ${prefix}${spec} -> unhandled\n`);
          }
        } else if (parsed.key === "Escape" && client.doc._modalDialogs.length > 0) {
          const dlgRes = await client.doc.requestCloseTopmostDialog();
          if (dlgRes) {
            trackDispatch(client, dlgRes.cancelRes);
            trackDispatch(client, dlgRes.closeRes);
            await drain(client);
            const outcome = dlgRes.outcome === "canceled" ? "canceled dialog" : "closed dialog";
            process.stdout.write(`key ${cname} ${prefix}${spec} -> ${outcome}\n`);
          } else {
            await drain(client);
            process.stdout.write(`key ${cname} ${prefix}${spec} -> unhandled\n`);
          }
        } else {
          await drain(client);
          process.stdout.write(`key ${cname} ${prefix}${spec} -> unhandled\n`);
        }
      } else {
        await drain(client);
        process.stdout.write(`key ${cname} ${prefix}${spec} -> unhandled\n`);
      }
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
      client.store.resetStepStats();
      const res = await queued(client, client.session.mutateRaw(mutName, args, overrides));
      let label = "held";
      if (res) {
        label = res.status;
        if (res.idempotent) label = "ok (idempotent)";
        else if (res.already_applied) label = "ok (already_applied)";
      }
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
      client.store.resetStepStats();
      const res = await queued(client, client.session.actionRaw(actName, args));
      let label = "held";
      if (res) {
        label = res.status;
        if (res.status === "ok" && res.value && typeof res.value === "object") {
          if (res.value.__tag === "Ok") label = "ok (Ok)";
          else if (res.value.__tag === "Err") label = "ok (Err)";
        }
      }
      process.stdout.write(`action ${cname} ${actName} -> ${label}\n`);
    } else if (cmd === "refresh") {
      const client = getClient(rest);
      client.store.resetStepStats();
      let label = "held";
      if (!client.path) {
        label = String(client.lastStatus);
      } else {
        const res = await queued(client, client.session.loadSnapshot());
        if (res) label = res.redirects.map((r) => `redirect ${r}`).concat([res.status]).join(" -> ");
      }
      process.stdout.write(`refresh ${rest} -> ${label}\n`);
    } else if (cmd === "hold") {
      getClient(rest).holding = true;
    } else if (cmd === "release") {
      const client = getClient(rest);
      client.store.resetStepStats();
      client.holding = false;
      client.heldSignal = deferred();
      for (const deliver of client.heldReplies.splice(0)) deliver();
      await drain(client);
    } else if (cmd === "dom") {
      const client = getClient(rest);
      process.stdout.write(`dom ${rest}:\n${serializeSimDOM(client.doc.body, 1)}\n`);
    } else if (cmd === "path") {
      // path <name>: the client's canonical path and query
      const m = /^(\S+)$/.exec(rest);
      if (!m) throw new Error(`line ${lineNo + 1}: expected \`path <name>\``);
      process.stdout.write(`path ${m[1]} -> ${getClient(m[1]).path ?? "none"}\n`);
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
    } else if (cmd === "reply") {
      // reply <name>: the body of the client's last mutation or action response
      const m = /^(\S+)$/.exec(rest);
      if (!m) throw new Error(`line ${lineNo + 1}: expected \`reply <name>\``);
      const body = getClient(m[1]).lastReply;
      const text = body === undefined ? "none" : typeof body === "string" ? body : Buffer.from(body).toString("utf8");
      process.stdout.write(`reply ${m[1]}: ${text}\n`);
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
  } finally {
    host.sql.close();
  }
}

const CLICK_MOD_MAP = {
  Ctrl: "ctrlKey",
  Alt: "altKey",
  Shift: "shiftKey",
  Meta: "metaKey",
};

const KEY_UNIT_MAP = {
  Enter: "Enter",
  Escape: "Escape",
  Tab: "Tab",
  Backspace: "Backspace",
  Delete: "Delete",
  Space: " ",
  ArrowUp: "ArrowUp",
  ArrowDown: "ArrowDown",
  ArrowLeft: "ArrowLeft",
  ArrowRight: "ArrowRight",
  Home: "Home",
  End: "End",
  PageUp: "PageUp",
  PageDown: "PageDown",
};

// Parses `[Ctrl+][Alt+][Shift+][Meta+]<Key>` into `{ key, ctrlKey, altKey, shiftKey, metaKey }`.
function parseKeySpec(spec, lineNo) {
  const mods = { ctrlKey: false, altKey: false, shiftKey: false, metaKey: false };
  let rem = spec;
  for (;;) {
    const plusIdx = rem.indexOf("+");
    if (plusIdx <= 0 || plusIdx >= rem.length - 1) break;
    const tok = rem.slice(0, plusIdx);
    const prop = CLICK_MOD_MAP[tok];
    if (!prop) {
      throw new DriveError(`line ${lineNo + 1}: unknown modifier \`${tok}\``);
    }
    mods[prop] = true;
    rem = rem.slice(plusIdx + 1);
  }
  if (Object.prototype.hasOwnProperty.call(KEY_UNIT_MAP, rem)) {
    return { key: KEY_UNIT_MAP[rem], ...mods };
  }
  const chars = [...rem];
  if (chars.length === 1) {
    const cp = chars[0].codePointAt(0);
    if (cp > 0x20 && cp !== 0x7f) {
      return { key: rem, ...mods };
    }
  }
  throw new DriveError(`line ${lineNo + 1}: unknown key \`${rem}\``);
}

// Splits `<selector> [with <Mods>]`, recognizing `with` only outside `[...]`
// brackets and quoted strings so selectors like `a[aria-label="Open with Ctrl"]`
// stay intact.
function parseClickSelectorAndMods(tail, lineNo) {
  let bracketDepth = 0;
  let quote = null;
  let withIdx = -1;
  for (let i = 0; i < tail.length; i++) {
    const ch = tail[i];
    if (quote) {
      if (ch === "\\" && i + 1 < tail.length) {
        i += 1;
      } else if (ch === quote) {
        quote = null;
      }
      continue;
    }
    if (ch === '"' || ch === "'") {
      quote = ch;
      continue;
    }
    if (ch === "[") {
      bracketDepth += 1;
      continue;
    }
    if (ch === "]" && bracketDepth > 0) {
      bracketDepth -= 1;
      continue;
    }
    if (bracketDepth === 0 && /\s/.test(ch)) {
      if (/^\s+with(?:\s|$)/.test(tail.slice(i))) {
        withIdx = i;
        break;
      }
    }
  }
  const mods = { ctrlKey: false, altKey: false, shiftKey: false, metaKey: false };
  if (withIdx < 0) {
    return { sel: strTrim(tail), mods, hasMod: false };
  }
  const sel = strTrim(tail.slice(0, withIdx));
  const afterWith = strTrim(tail.slice(withIdx).replace(/^\s+with/, ""));
  if (!afterWith) {
    throw new DriveError(`line ${lineNo + 1}: expected modifier after \`with\``);
  }
  if (/\s/.test(afterWith)) {
    throw new DriveError(`line ${lineNo + 1}: unknown modifier \`${afterWith}\``);
  }
  for (const tok of afterWith.split("+")) {
    const prop = CLICK_MOD_MAP[tok];
    if (!prop) {
      throw new DriveError(`line ${lineNo + 1}: unknown modifier \`${tok}\``);
    }
    mods[prop] = true;
  }
  return { sel, mods, hasMod: true };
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
