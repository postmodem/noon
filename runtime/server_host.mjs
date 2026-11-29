// Node 22+ SQLite & HTTP production/simulation host behind the 6-interface Host boundary.

import { DatabaseSync } from "node:sqlite";
import { createHash } from "node:crypto";
import http from "node:http";
import { createSeededRng, escapeInitJson } from "./core.mjs";

export function sha256Hex(input) {
  return createHash("sha256").update(String(input)).digest("hex");
}

export function createSqliteHost(dbPath, ddl, opts = {}) {
  const db = new DatabaseSync(dbPath);
  db.exec("PRAGMA foreign_keys = ON;");
  if (dbPath !== ":memory:") {
    db.exec("PRAGMA journal_mode = WAL;");
  }
  if (ddl && ddl.trim().length > 0) {
    db.exec(ddl);
  }

  let virtualTime = opts.initialTime ?? null;
  let rng = opts.seed !== undefined ? createSeededRng(opts.seed) : createSeededRng(1n);

  const sql = {
    get(query, params = []) {
      const stmt = db.prepare(query);
      const row = stmt.get(...params);
      return row === undefined ? null : row;
    },
    all(query, params = []) {
      const stmt = db.prepare(query);
      return stmt.all(...params);
    },
    run(query, params = []) {
      const stmt = db.prepare(query);
      return stmt.run(...params);
    },
    exec(script) {
      db.exec(script);
    },
    close() {
      db.close();
    },
  };

  const clock = {
    now() {
      return virtualTime !== null ? virtualTime : Date.now();
    },
    set(ms) {
      virtualTime = ms;
    },
    advance(ms) {
      if (virtualTime === null) virtualTime = Date.now();
      virtualTime += ms;
    },
  };

  const crypto = {
    sha256Hex,
  };

  return {
    db,
    sql,
    clock,
    rng: {
      nextU32() {
        return rng.nextU32();
      },
      reseed(seed) {
        rng = createSeededRng(seed);
      },
    },
    crypto,
  };
}

function parseCookies(header) {
  const out = {};
  if (!header) return out;
  for (const part of header.split(";")) {
    const idx = part.indexOf("=");
    if (idx > 0) {
      const k = part.slice(0, idx).trim();
      const v = part.slice(idx + 1).trim();
      out[k] = v;
    }
  }
  return out;
}

export function resolveSessionViewer(app, host, cookieHeader) {
  if (!app.hasAuth) return null;
  const cookies = parseCookies(cookieHeader);
  const token = cookies["noon_session"];
  if (!token) return null;
  const hash = host.crypto.sha256Hex(token);
  const row = host.sql.get(
    "SELECT user_id, expires_at FROM noon_sessions WHERE token_hash = ?",
    [hash]
  );
  if (!row || row.expires_at <= host.clock.now()) {
    return null;
  }
  return { id: row.user_id };
}

export function createServerHandler(app, host, assets) {
  function handleRequest(req) {
    const method = (req.method || "GET").toUpperCase();
    const rawUrl = req.url || "/";
    const urlObj = new URL(rawUrl, "http://127.0.0.1");
    const pathname = urlObj.pathname;
    const headers = {};
    for (const [k, v] of Object.entries(req.headers || {})) {
      headers[k.toLowerCase()] = Array.isArray(v) ? v.join("; ") : String(v);
    }

    if (method === "GET" && pathname === "/_noon/app.css") {
      return {
        status: 200,
        headers: { "content-type": "text/css; charset=utf-8" },
        body: assets.css,
      };
    }
    if (method === "GET" && pathname.startsWith("/_noon/") && pathname.endsWith(".mjs")) {
      const file = pathname.slice("/_noon/".length);
      if (assets.modules[file] !== undefined) {
        return {
          status: 200,
          headers: { "content-type": "text/javascript; charset=utf-8" },
          body: assets.modules[file],
        };
      }
      return { status: 404, headers: { "content-type": "text/plain" }, body: "not found" };
    }

    if (method === "POST" && pathname === "/_noon/mutate") {
      // CSRF protection.
      const ct = (headers["content-type"] || "").toLowerCase();
      if (!ct.startsWith("application/json") || headers["x-noon-request"] !== "1") {
        return {
          status: 403,
          headers: { "content-type": "application/json; charset=utf-8" },
          body: JSON.stringify({ status: "denied", reason: "csrf" }),
        };
      }
      if (headers["origin"] && headers["host"]) {
        const origin = headers["origin"];
        const hostHdr = headers["host"];
        if (origin !== `http://${hostHdr}` && origin !== `https://${hostHdr}`) {
          return {
            status: 403,
            headers: { "content-type": "application/json; charset=utf-8" },
            body: JSON.stringify({ status: "denied", reason: "origin_mismatch" }),
          };
        }
      }

      let payload;
      try {
        payload = typeof req.body === "string" ? JSON.parse(req.body) : req.body;
      } catch {
        return {
          status: 400,
          headers: { "content-type": "application/json; charset=utf-8" },
          body: JSON.stringify({ status: "error", message: "invalid json" }),
        };
      }

      const viewer = resolveSessionViewer(app, host, headers["cookie"]);
      const res = app.executeMutation(host, viewer, payload);
      return {
        status: res.httpStatus,
        headers: { "content-type": "application/json; charset=utf-8" },
        body: JSON.stringify(res.body),
      };
    }

    if (method === "GET") {
      const matched = app.matchRoute(pathname);
      if (!matched) {
        return {
          status: 404,
          headers: { "content-type": "text/plain; charset=utf-8" },
          body: "Not Found",
        };
      }
      const viewer = resolveSessionViewer(app, host, headers["cookie"]);
      const snap = app.loadRouteSnapshot(host, viewer, matched);
      const accept = headers["accept"] || "";

      if (accept.includes("application/vnd.noon+json")) {
        if (snap.status !== "ok") {
          return {
            status: 404,
            headers: { "content-type": "application/vnd.noon+json; charset=utf-8" },
            body: JSON.stringify({ status: "not_found" }),
          };
        }
        return {
          status: 200,
          headers: { "content-type": "application/vnd.noon+json; charset=utf-8" },
          body: JSON.stringify(snap),
        };
      }

      const bodyHtml = app.renderRouteSSR(matched, snap);
      const initPayload = {
        route: matched.name,
        path: pathname,
        params: matched.params,
        status: snap.status,
        schema_version: app.schemaVersion,
        slices: snap.status === "ok" ? snap.slices : {},
      };
      const html =
        `<!doctype html><html><head><meta charset="utf-8">` +
        `<link rel="stylesheet" href="/_noon/app.css"></head><body>` +
        bodyHtml +
        `<script id="__noon_init" type="application/json">${escapeInitJson(initPayload)}</script>` +
        `<script type="module" src="/_noon/client.mjs"></script></body></html>`;

      return {
        status: snap.status === "ok" ? 200 : 404,
        headers: { "content-type": "text/html; charset=utf-8" },
        body: html,
      };
    }

    return {
      status: 405,
      headers: { "content-type": "text/plain" },
      body: "Method Not Allowed",
    };
  }

  return { handleRequest };
}

export function startHttpServer(app, host, assets, port = 3000) {
  const { handleRequest } = createServerHandler(app, host, assets);
  const server = http.createServer((req, res) => {
    const chunks = [];
    req.on("data", (c) => chunks.push(c));
    req.on("end", () => {
      const body = Buffer.concat(chunks).toString("utf8");
      const out = handleRequest({
        method: req.method,
        url: req.url,
        headers: req.headers,
        body,
      });
      res.writeHead(out.status, out.headers);
      res.end(out.body);
    });
  });

  server.listen(port, "127.0.0.1", () => {
    const addr = server.address();
    process.stdout.write(`listening http://127.0.0.1:${addr.port}\n`);
  });

  return server;
}
