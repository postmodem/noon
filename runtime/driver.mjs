// Deterministic single-process multi-client simulation driver (`noon drive`).

import fs from "node:fs";
import { createSeededRng } from "./core.mjs";
import { createSqliteHost, createServerHandler } from "./server_host.mjs";
import {
  createSimDocument,
  parseFullSsrBody,
  querySelector,
  serializeSimDOM,
} from "./sim_dom.mjs";

export async function runDriveScript(app, clientMod, assets, scriptText) {
  const host = createSqliteHost(":memory:", app.ddl, {
    initialTime: 1700000000000,
    seed: 1n,
  });
  const server = createServerHandler(app, host, assets);
  const clients = new Map();

  function getClient(name) {
    const c = clients.get(name);
    if (!c) throw new Error(`unknown client \`${name}\``);
    return c;
  }

  function makeClientSessionCookie(clientName, userId) {
    if (!userId || userId === "public") return "";
    const token = `tok_${clientName}_${userId}`;
    const hash = host.crypto.sha256Hex(token);
    const expires = host.clock.now() + 86400000 * 365;
    host.sql.run(
      "INSERT OR REPLACE INTO noon_sessions(token_hash, user_id, expires_at) VALUES (?, ?, ?)",
      [hash, userId, expires]
    );
    return `noon_session=${token}`;
  }

  function refreshClient(client) {
    if (!client.path) return;
    const res = server.handleRequest({
      method: "GET",
      url: client.path,
      headers: {
        accept: "application/vnd.noon+json",
        cookie: client.cookie,
      },
    });
    const data = JSON.parse(res.body);
    client.lastStatus = data.status;
    if (data.status === "ok") {
      client.store.applySnapshot(data.slices);
    } else {
      client.mountNotFound();
    }
  }

  const lines = scriptText.split(/\r?\n/);
  for (let lineNo = 0; lineNo < lines.length; lineNo++) {
    const raw = lines[lineNo].trim();
    if (!raw || raw.startsWith("#") || raw.startsWith("//")) continue;

    const firstSpace = raw.search(/\s/);
    const cmd = firstSpace < 0 ? raw : raw.slice(0, firstSpace);
    const rest = firstSpace < 0 ? "" : raw.slice(firstSpace + 1).trim();

    if (cmd === "quit") {
      break;
    } else if (cmd === "seed") {
      host.rng.reseed(BigInt(rest));
      for (const c of clients.values()) c.rng = createSeededRng(BigInt(rest));
    } else if (cmd === "clock") {
      host.clock.set(Number(rest));
    } else if (cmd === "advance") {
      host.clock.advance(Number(rest));
    } else if (cmd === "sql") {
      host.sql.exec(rest);
    } else if (cmd === "client") {
      // client <name> as <user_id | public>
      const m = /^(\S+)\s+as\s+(\S+)$/.exec(rest);
      if (!m) throw new Error(`line ${lineNo + 1}: expected \`client <name> as <user_id|public>\``);
      const [, name, who] = m;
      const cookie = makeClientSessionCookie(name, who);
      const doc = createSimDocument();
      const rng = createSeededRng(BigInt(clients.size + 100));
      const client = {
        name,
        user: who,
        clientId: `client_${name}`,
        nextMutationId: 1,
        cookie,
        doc,
        path: null,
        lastStatus: null,
        store: clientMod.createStore(),
        rng,
        mounted: null,
        mountNotFound: () => {},
        async dispatchMutation(mutName, args, overrides = {}) {
          const clientId = overrides.client_id ?? client.clientId;
          const mutationId =
            overrides.mutation_id !== undefined
              ? overrides.mutation_id
              : client.nextMutationId++;
          const schemaVersion = overrides.schema_version ?? app.schemaVersion;
          const res = server.handleRequest({
            method: "POST",
            url: "/_noon/mutate",
            headers: {
              "content-type": "application/json",
              "x-noon-request": "1",
              cookie: client.cookie,
            },
            body: JSON.stringify({
              client_id: clientId,
              mutation_id: mutationId,
              schema_version: schemaVersion,
              mutation: mutName,
              args,
            }),
          });
          const parsed = JSON.parse(res.body);
          if (parsed.status === "ok" && client.path) {
            client.store.resetStepStats();
            refreshClient(client);
          }
          return parsed;
        },
        async navigate(path) {
          client.connectPath(path);
        },
        connectPath(path) {
          client.path = path;
          const ssrRes = server.handleRequest({
            method: "GET",
            url: path,
            headers: { cookie: client.cookie },
          });
          const initMatch = /<script id="__noon_init" type="application\/json">([\s\S]*?)<\/script>/.exec(
            ssrRes.body
          );
          const init = initMatch ? JSON.parse(initMatch[1]) : { status: "not_found", slices: {} };
          client.lastStatus = init.status;
          client.doc.body.childNodes = [];
          client.store = clientMod.createStore();
          if (init.status === "ok") {
            client.store.applySnapshot(init.slices);
          }
          const clientHost = {
            clock: host.clock,
            rng: client.rng,
            doc: client.doc,
            dispatchMutation: (mName, args) => client.dispatchMutation(mName, args),
            navigate: (p) => client.navigate(p),
          };
          client.mounted = clientMod.mountRoute(client.doc.body, client.store, clientHost, init);
          client.mountNotFound = () => {
            client.doc.body.childNodes = [];
            clientMod.mountRoute(client.doc.body, client.store, clientHost, {
              ...init,
              status: "not_found",
              slices: {},
            });
          };
          return init.status;
        },
      };
      clients.set(name, client);
    } else if (cmd === "connect") {
      const m = /^(\S+)\s+(\S+)$/.exec(rest);
      if (!m) throw new Error(`line ${lineNo + 1}: expected \`connect <name> <path>\``);
      const client = getClient(m[1]);
      const status = client.connectPath(m[2]);
      process.stdout.write(`connect ${m[1]} ${m[2]} -> ${status}\n`);
    } else if (cmd === "click" || cmd === "focus" || cmd === "submit") {
      const sp = rest.search(/\s/);
      const cname = rest.slice(0, sp);
      const sel = rest.slice(sp + 1).trim();
      const client = getClient(cname);
      const el = querySelector(client.doc.body, sel);
      if (!el) throw new Error(`line ${lineNo + 1}: ${cmd} ${cname}: no element matches \`${sel}\``);
      client.store.resetStepStats();
      await el.dispatchEvent(cmd);
    } else if (cmd === "input") {
      // input <name> <selector> "<text>" OR input <name> <selector> <text>
      const m = /^(\S+)\s+(.+?)\s+"((?:[^"\\]|\\.)*)"$/.exec(rest);
      if (!m) {
        throw new Error(
          `line ${lineNo + 1}: expected \`input <name> <selector> "<text>"\``
        );
      }
      const [, cname, sel, rawText] = m;
      const text = JSON.parse(`"${rawText}"`);
      const client = getClient(cname);
      const el = querySelector(client.doc.body, sel);
      if (!el) throw new Error(`line ${lineNo + 1}: input ${cname}: no element matches \`${sel}\``);
      client.store.resetStepStats();
      el.value = text;
      await el.dispatchEvent("input", { target: el });
    } else if (cmd === "mutate") {
      // mutate <name> <mut> <json> [client_id=...] [mutation_id=...] [schema_version=...]
      const m = /^(\S+)\s+(\S+)\s+(\{[\s\S]*?\})(.*)$/.exec(rest);
      if (!m) {
        throw new Error(`line ${lineNo + 1}: expected \`mutate <name> <mut> <json> [overrides]\``);
      }
      const [, cname, mutName, jsonStr, tail] = m;
      const client = getClient(cname);
      const args = JSON.parse(jsonStr);
      const overrides = {};
      for (const tok of tail.trim().split(/\s+/).filter(Boolean)) {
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
    } else if (cmd === "refresh") {
      const client = getClient(rest);
      client.store.resetStepStats();
      refreshClient(client);
      process.stdout.write(`refresh ${rest} -> ${client.lastStatus}\n`);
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
    } else if (cmd === "assert") {
      const m = /^ssr_parity\s+(\S+)$/.exec(rest);
      if (!m) throw new Error(`line ${lineNo + 1}: expected \`assert ssr_parity <name>\``);
      const client = getClient(m[1]);
      const ssrRes = server.handleRequest({
        method: "GET",
        url: client.path,
        headers: { cookie: client.cookie },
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

export function readScriptFile(scriptPath) {
  if (scriptPath === "-") {
    return fs.readFileSync(0, "utf8");
  }
  return fs.readFileSync(scriptPath, "utf8");
}
