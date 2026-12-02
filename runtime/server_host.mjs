// Node 22+ SQLite & HTTP production/simulation host behind the 6-interface Host boundary.

import { DatabaseSync } from "node:sqlite";
import {
  createHash,
  randomBytes as nodeRandomBytes,
  scrypt as nodeScrypt,
  scryptSync as nodeScryptSync,
  timingSafeEqual,
} from "node:crypto";
import http from "node:http";
import { createSeededRng, escapeInitJson } from "./core.mjs";
import { asciiLower, asciiUpper, strTrim } from "./core.mjs";

export const SESSION_IDLE_TTL_MS = 30 * 86_400_000;
export const SESSION_ABSOLUTE_TTL_MS = 90 * 86_400_000;
export const SESSION_RENEW_THRESHOLD_MS = 15 * 86_400_000;

const SCRYPT_PROD = { N: 65536, r: 8, p: 2, saltLen: 16, dkLen: 32 };
const SCRYPT_SIM = { N: 1024, r: 8, p: 1, saltLen: 16, dkLen: 32 };
const MAX_PASSWORD_BYTES = 256;
const MAX_VERIFY_MEM = 256 * 1024 * 1024;
const MAX_SCRYPT_CONCURRENCY = 4;
const DUMMY_SALT = Buffer.from("000102030405060708090a0b0c0d0e0f", "hex");
const NOON_NAMED_ID_NS = Buffer.from("6f2e8c1a4b7d5c9e8a1f0d3e5b7c9a2e", "hex");
const PHC_B64_RE = /^[A-Za-z0-9+/]+$/;

const DYNAMIC_HEADERS = {
  "cache-control": "private, no-store",
  vary: "Cookie",
};

export function sha256Hex(input) {
  return createHash("sha256").update(String(input)).digest("hex");
}

function scryptMaxMem(N, r, p) {
  return 128 * r * (N + p + 2);
}

function toPhcB64(buf) {
  return buf.toString("base64").replace(/=+$/, "");
}

function fromPhcB64(str) {
  if (!str || !PHC_B64_RE.test(str) || str.length % 4 === 1) return null;
  const padLen = (4 - (str.length % 4)) % 4;
  return Buffer.from(str + "=".repeat(padLen), "base64");
}

function isPowerOfTwo(n) {
  return Number.isInteger(n) && n >= 1024 && n <= 1048576 && (n & (n - 1)) === 0;
}

function parseScryptPhc(stored) {
  if (typeof stored !== "string") return null;
  const parts = stored.split("$");
  if (parts.length !== 5 || parts[0] !== "" || parts[1] !== "scrypt") return null;
  const paramMap = {};
  for (const kv of parts[2].split(",")) {
    const eq = kv.indexOf("=");
    if (eq <= 0) return null;
    const k = kv.slice(0, eq);
    const v = kv.slice(eq + 1);
    if (!/^\d+$/.test(v)) return null;
    paramMap[k] = Number(v);
  }
  const N = paramMap.n;
  const r = paramMap.r;
  const p = paramMap.p;
  if (!isPowerOfTwo(N)) return null;
  if (!Number.isInteger(r) || r < 1 || r > 32) return null;
  if (!Number.isInteger(p) || p < 1 || p > 16) return null;
  const maxmem = scryptMaxMem(N, r, p);
  if (!Number.isSafeInteger(maxmem) || maxmem > MAX_VERIFY_MEM) return null;
  const salt = fromPhcB64(parts[3]);
  const hash = fromPhcB64(parts[4]);
  if (!salt || salt.length < 8 || salt.length > 64) return null;
  if (!hash || hash.length < 16 || hash.length > 64) return null;
  return { N, r, p, maxmem, salt, hash };
}

function createSemaphore(limit) {
  let active = 0;
  const queue = [];
  return async function withSlot(fn) {
    if (active >= limit) {
      await new Promise((resolve) => queue.push(resolve));
    }
    active += 1;
    try {
      return await fn();
    } finally {
      active -= 1;
      const next = queue.shift();
      if (next) next();
    }
  };
}

const withScryptSlot = createSemaphore(MAX_SCRYPT_CONCURRENCY);

function deriveScryptAsync(passwordBuf, salt, dkLen, opts) {
  return withScryptSlot(
    () =>
      new Promise((resolve, reject) => {
        nodeScrypt(passwordBuf, salt, dkLen, opts, (err, derived) => {
          if (err) reject(err);
          else resolve(derived);
        });
      })
  );
}

const dummyPhcCache = new Map();
function getDummyParsed(params) {
  const key = `${params.N}:${params.r}:${params.p}`;
  let cached = dummyPhcCache.get(key);
  if (!cached) {
    const maxmem = scryptMaxMem(params.N, params.r, params.p);
    const derived = nodeScryptSync(Buffer.from("noon-dummy-password", "utf8"), DUMMY_SALT, params.dkLen, {
      N: params.N,
      r: params.r,
      p: params.p,
      maxmem,
    });
    cached = {
      N: params.N,
      r: params.r,
      p: params.p,
      maxmem,
      salt: DUMMY_SALT,
      hash: derived,
    };
    dummyPhcCache.set(key, cached);
  }
  return cached;
}

export function formatSessionCookie(token, expiresAt, now, secureCookies = false) {
  const maxAge = Math.max(0, Math.floor((expiresAt - now) / 1000));
  return `noon_session=${token}; Path=/; HttpOnly; SameSite=Lax; Max-Age=${maxAge}${secureCookies ? "; Secure" : ""}`;
}

export function formatClearSessionCookie(secureCookies = false) {
  return `noon_session=; Path=/; HttpOnly; SameSite=Lax; Max-Age=0${secureCookies ? "; Secure" : ""}`;
}

export const SYSTEM_TABLES_DDL = `CREATE TABLE IF NOT EXISTS noon_meta (
  key TEXT PRIMARY KEY,
  value TEXT NOT NULL
) STRICT;

CREATE TABLE IF NOT EXISTS noon_migrations (
  version TEXT PRIMARY KEY,
  name TEXT NOT NULL,
  checksum TEXT NOT NULL,
  target_schema_version TEXT NOT NULL,
  applied_at INTEGER NOT NULL CHECK(applied_at >= -9007199254740991 AND applied_at <= 9007199254740991),
  status TEXT NOT NULL CHECK(status IN ('applied', 'failed'))
) STRICT;

CREATE TABLE IF NOT EXISTS noon_clients (
  client_id TEXT PRIMARY KEY,
  last_mutation_id INTEGER NOT NULL,
  last_response_json TEXT NOT NULL
) STRICT;
`;

export function bootstrapSystemTables(sql) {
  sql.exec(SYSTEM_TABLES_DDL);
}

export function isEmptyDb(sql) {
  const row = sql.get(
    "SELECT COUNT(*) AS cnt FROM sqlite_schema WHERE type = 'table' AND name NOT LIKE 'sqlite_%'"
  );
  return Number(row ? row.cnt : 0) === 0;
}

export function hasTable(sql, name) {
  return (
    sql.get("SELECT 1 AS ok FROM sqlite_schema WHERE type = 'table' AND name = ?", [name]) !== null
  );
}

export function getDbMeta(sql) {
  if (!hasTable(sql, "noon_meta")) return null;
  const rows = sql.all("SELECT key, value FROM noon_meta");
  const out = {};
  for (const r of rows) out[r.key] = r.value;
  return out;
}

export function setDbMeta(sql, key, value) {
  sql.run(
    "INSERT INTO noon_meta(key, value) VALUES (?, ?) ON CONFLICT(key) DO UPDATE SET value = excluded.value",
    [key, String(value)]
  );
}

export function uuidV5(sqlTableName, label) {
  if (typeof label !== "string" || label.length === 0) {
    const err = new Error("InvalidNamedId");
    err.noonTrap = "InvalidNamedId";
    throw err;
  }
  const h = createHash("sha1");
  h.update(NOON_NAMED_ID_NS);
  h.update(Buffer.from(`${sqlTableName}\0${label}`, "utf8"));
  const bytes = h.digest().subarray(0, 16);
  bytes[6] = (bytes[6] & 0x0f) | 0x50;
  bytes[8] = (bytes[8] & 0x3f) | 0x80;
  const hex = bytes.toString("hex");
  return `${hex.slice(0, 8)}-${hex.slice(8, 12)}-${hex.slice(12, 16)}-${hex.slice(16, 20)}-${hex.slice(20, 32)}`;
}

export function createSqliteHost(dbPath, ddl, opts = {}) {
  const db = new DatabaseSync(dbPath);
  db.exec("PRAGMA foreign_keys = ON;");
  db.exec("PRAGMA busy_timeout = 5000;");
  if (dbPath !== ":memory:" && dbPath !== "") {
    db.exec("PRAGMA journal_mode = WAL;");
    db.exec("PRAGMA synchronous = NORMAL;");
  }
  if (ddl && strTrim(ddl).length > 0) {
    db.exec(ddl);
  }

  let virtualTime = opts.initialTime ?? null;
  let seededRng = opts.seed !== undefined ? createSeededRng(opts.seed) : null;
  const scryptParams = opts.deterministicCrypto === true ? SCRYPT_SIM : SCRYPT_PROD;

  // The program's statement table: each statement is prepared on its first
  // use and its handle kept for the life of the connection.
  const stmts = opts.stmts ?? [];
  const handles = new Array(stmts.length).fill(null);
  function handle(id) {
    let h = handles[id];
    if (h === null) {
      h = db.prepare(stmts[id]);
      h.setReturnArrays(true);
      handles[id] = h;
    }
    return h;
  }

  const sql = {
    // Rows as positional arrays in the statement's column order.
    all(id, binds = []) {
      return handle(id).all(...binds);
    },
    get(id, binds = []) {
      const row = handle(id).get(...binds);
      return row === undefined ? null : row;
    },
    run(id, binds = []) {
      const res = handle(id).run(...binds);
      return { changes: Number(res.changes) };
    },
    // Transaction control.
    exec(id) {
      handle(id).run();
    },
    // Text statements for migrations, the migrator's guard queries, and
    // `noon drive` internals; rows are objects by column name.
    raw: {
      get(query, params = []) {
        const row = db.prepare(query).get(...params);
        return row === undefined ? null : row;
      },
      all(query, params = []) {
        return db.prepare(query).all(...params);
      },
      run(query, params = []) {
        return db.prepare(query).run(...params);
      },
      exec(script) {
        db.exec(script);
      },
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

  const rng = {
    nextU32() {
      if (seededRng !== null) {
        return seededRng.nextU32();
      }
      return nodeRandomBytes(4).readUInt32BE(0);
    },
    reseed(seed) {
      seededRng = createSeededRng(seed);
    },
  };

  function randomBytes(n) {
    if (seededRng !== null) {
      const out = Buffer.allocUnsafe(n);
      let i = 0;
      while (i < n) {
        const w = seededRng.nextU32();
        out[i++] = (w >>> 24) & 0xff;
        if (i < n) out[i++] = (w >>> 16) & 0xff;
        if (i < n) out[i++] = (w >>> 8) & 0xff;
        if (i < n) out[i++] = w & 0xff;
      }
      return out;
    }
    return nodeRandomBytes(n);
  }

  const crypto = {
    sha256Hex,
    randomBytes,
    uuidV5,
    async hashPassword(plaintext) {
      const norm = String(plaintext).normalize("NFKC");
      const pwBuf = Buffer.from(norm, "utf8");
      if (pwBuf.length < 1 || pwBuf.length > MAX_PASSWORD_BYTES) {
        const err = new Error("InvalidPassword");
        err.noonTrap = "InvalidPassword";
        throw err;
      }
      const { N, r, p, saltLen, dkLen } = scryptParams;
      const salt = randomBytes(saltLen);
      const maxmem = scryptMaxMem(N, r, p);
      const derived = await deriveScryptAsync(pwBuf, salt, dkLen, { N, r, p, maxmem });
      return `$scrypt$n=${N},r=${r},p=${p}$${toPhcB64(salt)}$${toPhcB64(derived)}`;
    },
    async verifyPassword(plaintext, storedOpt) {
      const norm = String(plaintext).normalize("NFKC");
      const pwBuf = Buffer.from(norm, "utf8");
      if (pwBuf.length < 1 || pwBuf.length > MAX_PASSWORD_BYTES) {
        return false;
      }
      const parsed =
        storedOpt !== null && storedOpt !== undefined ? parseScryptPhc(storedOpt) : null;
      if (!parsed) {
        const dummy = getDummyParsed(scryptParams);
        const derived = await deriveScryptAsync(pwBuf, dummy.salt, dummy.hash.length, {
          N: dummy.N,
          r: dummy.r,
          p: dummy.p,
          maxmem: dummy.maxmem,
        });
        if (derived.length === dummy.hash.length) {
          timingSafeEqual(derived, dummy.hash);
        }
        return false;
      }
      const derived = await deriveScryptAsync(pwBuf, parsed.salt, parsed.hash.length, {
        N: parsed.N,
        r: parsed.r,
        p: parsed.p,
        maxmem: parsed.maxmem,
      });
      if (derived.length !== parsed.hash.length) {
        return false;
      }
      return timingSafeEqual(derived, parsed.hash);
    },
  };

  return {
    db,
    sql,
    clock,
    rng,
    crypto,
  };
}

function parseCookies(header) {
  const out = {};
  if (!header) return out;
  for (const part of header.split(";")) {
    const idx = part.indexOf("=");
    if (idx > 0) {
      const k = strTrim(part.slice(0, idx));
      const v = strTrim(part.slice(idx + 1));
      out[k] = v;
    }
  }
  return out;
}

// The request's session cookie as `{ token, tokenHash }`, or `null`.
export function readSessionCookie(app, host, cookieHeader) {
  if (!app.hasAuth) return null;
  const token = parseCookies(cookieHeader)["noon_session"];
  if (!token) return null;
  return { token, tokenHash: host.crypto.sha256Hex(token) };
}

// The renewed session cookie for a viewer whose sliding expiry moved, or `null`.
export function renewedSessionCookie(session, viewer, now, secureCookies) {
  if (!session || !viewer || viewer.renewedExpires === null) return null;
  return formatSessionCookie(session.token, viewer.renewedExpires, now, secureCookies === true);
}

// The next sliding expiry of a session row, or `null` when no renewal is due.
export function sessionRenewal(createdAt, expiresAt, now) {
  if (expiresAt - now >= SESSION_RENEW_THRESHOLD_MS) return null;
  const next = Math.min(now + SESSION_IDLE_TTL_MS, createdAt + SESSION_ABSOLUTE_TTL_MS);
  return next > expiresAt ? next : null;
}

function checkCsrf(headers) {
  const ct = asciiLower(headers["content-type"] || "");
  if (!ct.startsWith("application/json") || headers["x-noon-request"] !== "1") {
    return {
      status: 403,
      headers: {
        "content-type": "application/json; charset=utf-8",
        ...DYNAMIC_HEADERS,
      },
      body: JSON.stringify({ status: "denied", reason: "csrf" }),
    };
  }
  if (headers["sec-fetch-site"] !== undefined) {
    if (headers["sec-fetch-site"] !== "same-origin") {
      return {
        status: 403,
        headers: {
          "content-type": "application/json; charset=utf-8",
          ...DYNAMIC_HEADERS,
        },
        body: JSON.stringify({ status: "denied", reason: "csrf_fetch_site" }),
      };
    }
  }
  if (headers["origin"] !== undefined) {
    const origin = headers["origin"];
    const hostHdr = headers["host"];
    if (!hostHdr || (origin !== `http://${hostHdr}` && origin !== `https://${hostHdr}`)) {
      return {
        status: 403,
        headers: {
          "content-type": "application/json; charset=utf-8",
          ...DYNAMIC_HEADERS,
        },
        body: JSON.stringify({ status: "denied", reason: "origin_mismatch" }),
      };
    }
  }
  return null;
}

const BAD_REQUEST_JSON = JSON.stringify({ status: "bad_request" });

function badRequestJson(contentType = "application/json; charset=utf-8") {
  return {
    status: 400,
    headers: { "content-type": contentType, ...DYNAMIC_HEADERS },
    body: BAD_REQUEST_JSON,
  };
}

// Parses a JSON request body; byte bodies are decoded as UTF-8 fatally.
// Returns `undefined` for a body that is not valid UTF-8 or not valid JSON.
function parseJsonBody(body) {
  let text = body;
  if (body instanceof Uint8Array) {
    try {
      text = new TextDecoder("utf-8", { fatal: true }).decode(body);
    } catch {
      return undefined;
    }
  }
  if (typeof text !== "string") return text;
  try {
    return JSON.parse(text);
  } catch {
    return undefined;
  }
}

export function createServerHandler(app, appHost, assets, opts = {}) {
  const secureCookies = opts.secureCookies === true;

  async function handleRequest(req) {
    const host = Object.create(appHost, { instant: { value: appHost.clock.now() } });
    const method = asciiUpper(req.method || "GET");
    const rawUrl = req.url || "/";
    const urlObj = new URL(rawUrl, "http://127.0.0.1");
    const pathname = urlObj.pathname;
    const headers = {};
    for (const [k, v] of Object.entries(req.headers || {})) {
      headers[asciiLower(k)] = Array.isArray(v) ? v.join("; ") : String(v);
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
      const csrfErr = checkCsrf(headers);
      if (csrfErr) return csrfErr;

      const payload = parseJsonBody(req.body);
      if (payload === undefined) return badRequestJson();

      const session = readSessionCookie(app, host, headers["cookie"]);
      const res = app.executeMutation(host, session, payload);
      const outHeaders = {
        "content-type": "application/json; charset=utf-8",
        ...DYNAMIC_HEADERS,
      };
      const renewed = renewedSessionCookie(session, res.viewer ?? null, host.instant, secureCookies);
      if (renewed) {
        outHeaders["set-cookie"] = renewed;
      }
      return {
        status: res.httpStatus,
        headers: outHeaders,
        body: JSON.stringify(res.body),
      };
    }

    if (method === "POST" && pathname === "/_noon/action") {
      const csrfErr = checkCsrf(headers);
      if (csrfErr) return csrfErr;

      const payload = parseJsonBody(req.body);
      if (payload === undefined) return badRequestJson();

      const session = readSessionCookie(app, host, headers["cookie"]);
      const viewer = app.resolveViewer(host, session);
      const res =
        typeof app.executeServerAction === "function"
          ? await app.executeServerAction(host, viewer, payload, { secureCookies })
          : { httpStatus: 400, body: { status: "bad_request" } };

      const outHeaders = {
        "content-type": "application/json; charset=utf-8",
        ...DYNAMIC_HEADERS,
      };
      if (res.sessionEffect) {
        if (res.sessionEffect.setCookie) {
          outHeaders["set-cookie"] = res.sessionEffect.setCookie;
        }
        if (res.sessionEffect.clearSiteData && secureCookies) {
          outHeaders["clear-site-data"] = '"cache", "storage"';
        }
      } else {
        const renewed = renewedSessionCookie(session, viewer, host.instant, secureCookies);
        if (renewed) outHeaders["set-cookie"] = renewed;
      }
      return {
        status: res.httpStatus,
        headers: outHeaders,
        body: JSON.stringify(res.body),
      };
    }

    if (method === "GET") {
      const matched = app.matchRoute(pathname);
      if (!matched) {
        return {
          status: 404,
          headers: { "content-type": "text/plain; charset=utf-8", ...DYNAMIC_HEADERS },
          body: "Not Found",
        };
      }
      const accept = headers["accept"] || "";
      if (matched.badRequest) {
        if (accept.includes("application/vnd.noon+json")) {
          return badRequestJson("application/vnd.noon+json; charset=utf-8");
        }
        return {
          status: 400,
          headers: { "content-type": "text/plain; charset=utf-8", ...DYNAMIC_HEADERS },
          body: "Bad Request",
        };
      }
      const session = readSessionCookie(app, host, headers["cookie"]);
      const viewer = app.resolveViewer(host, session);
      const baseHeaders = { ...DYNAMIC_HEADERS };
      const renewed = renewedSessionCookie(session, viewer, host.instant, secureCookies);
      if (renewed) {
        baseHeaders["set-cookie"] = renewed;
      }

      if (typeof app.checkRouteAuthGate === "function") {
        const redirectPath = app.checkRouteAuthGate(matched, viewer);
        if (redirectPath !== null && redirectPath !== undefined) {
          if (accept.includes("application/vnd.noon+json")) {
            return {
              status: 200,
              headers: {
                "content-type": "application/vnd.noon+json; charset=utf-8",
                ...baseHeaders,
              },
              body: JSON.stringify({ status: "redirect", location: redirectPath }),
            };
          }
          return {
            status: 302,
            headers: {
              location: redirectPath,
              ...baseHeaders,
            },
            body: "",
          };
        }
      }

      const snap = app.loadRouteSnapshot(host, viewer, matched);

      if (accept.includes("application/vnd.noon+json")) {
        if (snap.status !== "ok") {
          return {
            status: 404,
            headers: {
              "content-type": "application/vnd.noon+json; charset=utf-8",
              ...baseHeaders,
            },
            body: JSON.stringify({ status: "not_found" }),
          };
        }
        return {
          status: 200,
          headers: {
            "content-type": "application/vnd.noon+json; charset=utf-8",
            ...baseHeaders,
          },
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
        aggregates: snap.status === "ok" ? (snap.aggregates ?? {}) : {},
        viewer: snap.status === "ok" ? (snap.viewer ?? null) : null,
      };
      const html =
        `<!doctype html><html><head><meta charset="utf-8">` +
        `<link rel="stylesheet" href="/_noon/app.css"></head><body>` +
        bodyHtml +
        `<script id="__noon_init" type="application/json">${escapeInitJson(initPayload)}</script>` +
        `<script type="module" src="/_noon/client.mjs"></script></body></html>`;

      return {
        status: snap.status === "ok" ? 200 : 404,
        headers: { "content-type": "text/html; charset=utf-8", ...baseHeaders },
        body: html,
      };
    }

    return {
      status: 405,
      headers: { "content-type": "text/plain", ...DYNAMIC_HEADERS },
      body: "Method Not Allowed",
    };
  }

  return { handleRequest };
}

export function startHttpServer(app, host, assets, port = 3000, opts = {}) {
  const { handleRequest } = createServerHandler(app, host, assets, opts);
  const server = http.createServer((req, res) => {
    const chunks = [];
    req.on("data", (c) => chunks.push(c));
    req.on("end", async () => {
      const body = Buffer.concat(chunks);
      try {
        const out = await handleRequest({
          method: req.method,
          url: req.url,
          headers: req.headers,
          body,
        });
        res.writeHead(out.status, out.headers);
        res.end(out.body);
      } catch {
        res.writeHead(500, {
          "content-type": "application/json; charset=utf-8",
          ...DYNAMIC_HEADERS,
        });
        res.end(JSON.stringify({ status: "error", message: "internal error" }));
      }
    });
  });

  server.listen(port, "127.0.0.1", () => {
    const addr = server.address();
    process.stdout.write(`listening http://127.0.0.1:${addr.port}\n`);
  });

  return server;
}
