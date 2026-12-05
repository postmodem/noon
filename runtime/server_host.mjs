// Node 22+ SQLite & HTTP production/simulation host behind the 6-interface Host boundary.

import { DatabaseSync } from "node:sqlite";
import {
  createHash,
  randomBytes as nodeRandomBytes,
  scrypt as nodeScrypt,
  timingSafeEqual,
} from "node:crypto";
import http from "node:http";
import zlib from "node:zlib";
import { createSeededRng, escapeInitJson, snapshotJson, notFoundInitJson } from "./core.mjs";
import { asciiLower, asciiUpper, strTrim } from "./core.mjs";

export const SESSION_IDLE_TTL_MS = 30 * 86_400_000;
export const SESSION_ABSOLUTE_TTL_MS = 90 * 86_400_000;
export const SESSION_RENEW_THRESHOLD_MS = 15 * 86_400_000;

const SCRYPT_PROD = { N: 65536, r: 8, p: 2, saltLen: 16, dkLen: 32 };
const SCRYPT_SIM = { N: 1024, r: 8, p: 1, saltLen: 16, dkLen: 32 };
const MAX_PASSWORD_BYTES = 256;
const MAX_VERIFY_MEM = 256 * 1024 * 1024;
const MAX_SCRYPT_CONCURRENCY = 4;
export const MAX_SCRYPT_QUEUE = 64;
export const MAX_REQUEST_BODY_BYTES = 1024 * 1024;
const DEFAULT_MAX_CLIENTS = 10_000;
const DEFAULT_CLIENT_PRUNE_EVERY = 64;
const DUMMY_SALT = Buffer.from("000102030405060708090a0b0c0d0e0f", "hex");
const NOON_NAMED_ID_NS = Buffer.from("6f2e8c1a4b7d5c9e8a1f0d3e5b7c9a2e", "hex");
const PHC_B64_RE = /^[A-Za-z0-9+/]+$/;

const SECURITY_HEADERS = {
  "x-content-type-options": "nosniff",
  "x-frame-options": "DENY",
  "referrer-policy": "same-origin",
};

const HTML_CSP =
  "default-src 'self'; img-src 'self' https: http:; script-src 'self'; style-src 'self'; object-src 'none'; base-uri 'self'; frame-ancestors 'none'";

const DYNAMIC_HEADERS = {
  "cache-control": "private, no-store",
  vary: "Cookie",
  ...SECURITY_HEADERS,
};

const IMMUTABLE_CACHE = "public, max-age=31536000, immutable";

// Responses shorter than this are sent uncompressed.
export const COMPRESS_MIN_BYTES = 1024;

// The quality of the qvalue `q=<v>` parameter list of one `Accept-Encoding`
// entry; a malformed qvalue counts as 0.
function codingQuality(params) {
  let q = 1;
  for (const p of params) {
    const eq = p.indexOf("=");
    if (eq < 0 || asciiLower(strTrim(p.slice(0, eq))) !== "q") continue;
    const v = strTrim(p.slice(eq + 1));
    q = /^(0(\.\d{0,3})?|1(\.0{0,3})?)$/.test(v) ? Number(v) : 0;
  }
  return q;
}

// The content coding for a request's `Accept-Encoding` header: `"br"` when
// it accepts `br` (listed, or covered by `*`, with a qvalue above 0), else
// `"gzip"` under the same rule, else `null` for identity. Identity is the
// fallback even when the header refuses it with `identity;q=0`.
export function selectEncoding(header) {
  if (typeof header !== "string") return null;
  const quality = new Map();
  for (const entry of header.split(",")) {
    const parts = entry.split(";");
    const coding = asciiLower(strTrim(parts[0]));
    if (coding === "") continue;
    quality.set(coding, codingQuality(parts.slice(1)));
  }
  const accepts = (coding) => {
    if (quality.has(coding)) return quality.get(coding) > 0;
    return quality.has("*") && quality.get("*") > 0;
  };
  if (accepts("br")) return "br";
  if (accepts("gzip")) return "gzip";
  return null;
}

function compressSync(encoding, body, isStatic) {
  if (encoding === "br") {
    return zlib.brotliCompressSync(body, {
      params: {
        [zlib.constants.BROTLI_PARAM_MODE]: zlib.constants.BROTLI_MODE_TEXT,
        [zlib.constants.BROTLI_PARAM_QUALITY]: isStatic ? 11 : 5,
        [zlib.constants.BROTLI_PARAM_SIZE_HINT]: body.length,
      },
    });
  }
  return zlib.gzipSync(body, { level: isStatic ? 9 : 6 });
}

function compressAsync(encoding, body) {
  return new Promise((resolve, reject) => {
    const done = (err, out) => (err ? reject(err) : resolve(out));
    if (encoding === "br") {
      zlib.brotliCompress(
        body,
        {
          params: {
            [zlib.constants.BROTLI_PARAM_MODE]: zlib.constants.BROTLI_MODE_TEXT,
            [zlib.constants.BROTLI_PARAM_QUALITY]: 5,
            [zlib.constants.BROTLI_PARAM_SIZE_HINT]: body.length,
          },
        },
        done
      );
    } else {
      zlib.gzip(body, { level: 6 }, done);
    }
  });
}

function toBuffer(body) {
  if (body === undefined || body === null) return Buffer.alloc(0);
  if (typeof body === "string") return Buffer.from(body, "utf8");
  return Buffer.isBuffer(body) ? body : Buffer.from(body);
}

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

function createSemaphore(limit, maxQueue = MAX_SCRYPT_QUEUE) {
  let active = 0;
  const queue = [];
  return async function withSlot(fn) {
    if (active >= limit) {
      if (queue.length >= maxQueue) {
        const err = new Error("service unavailable");
        err.httpStatus = 503;
        err.retryAfter = "1";
        throw err;
      }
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

const defaultScryptSlot = createSemaphore(MAX_SCRYPT_CONCURRENCY, MAX_SCRYPT_QUEUE);

function deriveScryptAsync(passwordBuf, salt, dkLen, opts, withSlot = defaultScryptSlot) {
  return withSlot(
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
    cached = new Promise((resolve, reject) => {
      nodeScrypt(
        Buffer.from("noon-dummy-password", "utf8"),
        DUMMY_SALT,
        params.dkLen,
        { N: params.N, r: params.r, p: params.p, maxmem },
        (err, derived) => {
          if (err) {
            dummyPhcCache.delete(key);
            reject(err);
          } else {
            resolve({
              N: params.N,
              r: params.r,
              p: params.p,
              maxmem,
              salt: DUMMY_SALT,
              hash: derived,
            });
          }
        }
      );
    });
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
  const withScryptSlot =
    opts.maxScryptConcurrency !== undefined || opts.maxScryptQueue !== undefined
      ? createSemaphore(
          opts.maxScryptConcurrency ?? MAX_SCRYPT_CONCURRENCY,
          opts.maxScryptQueue ?? MAX_SCRYPT_QUEUE
        )
      : defaultScryptSlot;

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
      const derived = await deriveScryptAsync(pwBuf, salt, dkLen, { N, r, p, maxmem }, withScryptSlot);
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
        const dummy = await getDummyParsed(scryptParams);
        const derived = await deriveScryptAsync(
          pwBuf,
          dummy.salt,
          dummy.hash.length,
          {
            N: dummy.N,
            r: dummy.r,
            p: dummy.p,
            maxmem: dummy.maxmem,
          },
          withScryptSlot
        );
        if (derived.length === dummy.hash.length) {
          timingSafeEqual(derived, dummy.hash);
        }
        return false;
      }
      const derived = await deriveScryptAsync(
        pwBuf,
        parsed.salt,
        parsed.hash.length,
        {
          N: parsed.N,
          r: parsed.r,
          p: parsed.p,
          maxmem: parsed.maxmem,
        },
        withScryptSlot
      );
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
  const out = Object.create(null);
  if (!header) return out;
  for (const part of header.split(";")) {
    const idx = part.indexOf("=");
    if (idx > 0) {
      const k = strTrim(part.slice(0, idx));
      const v = strTrim(part.slice(idx + 1));
      if (!(k in out)) out[k] = v;
    }
  }
  return out;
}

// Deletes up to `limit` expired rows from `noon_sessions` using `idx_noon_sessions_expires_at`.
export function pruneExpiredSessions(rawSql, now, limit = 64) {
  if (!hasTable(rawSql, "noon_sessions")) return 0;
  const res = rawSql.run(
    "DELETE FROM noon_sessions WHERE token_hash IN (SELECT token_hash FROM noon_sessions WHERE expires_at <= ? LIMIT ?)",
    [now, limit]
  );
  return Number(res?.changes ?? 0);
}

// Deletes up to `limit` oldest rows from `noon_clients` beyond `maxClients`.
export function pruneStaleClients(rawSql, maxClients = DEFAULT_MAX_CLIENTS, limit = 64) {
  if (!hasTable(rawSql, "noon_clients")) return 0;
  const res = rawSql.run(
    "DELETE FROM noon_clients WHERE rowid IN (SELECT rowid FROM noon_clients ORDER BY rowid DESC LIMIT ? OFFSET ?)",
    [limit, maxClients]
  );
  return Number(res?.changes ?? 0);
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

// The hashed static assets by URL path: `client.mjs` and `app.css` at the
// paths `server.mjs` names in `assetPaths`.
function staticAssetTable(app, assets) {
  const table = new Map();
  const paths = app.assetPaths ?? {};
  if (paths.client) {
    table.set(paths.client, {
      contentType: "text/javascript; charset=utf-8",
      body: toBuffer(assets.client),
    });
  }
  if (paths.css) {
    table.set(paths.css, { contentType: "text/css; charset=utf-8", body: toBuffer(assets.css) });
  }
  return table;
}

export function createServerHandler(app, appHost, assets, opts = {}) {
  const secureCookies = opts.secureCookies === true;
  const maxClients = opts.maxClients ?? DEFAULT_MAX_CLIENTS;
  const clientPruneEvery = opts.clientPruneEvery ?? DEFAULT_CLIENT_PRUNE_EVERY;
  let mutateCount = 0;
  const staticAssets = staticAssetTable(app, assets);
  const assetPaths = app.assetPaths ?? { client: "", css: "" };

  async function handleRequest(req) {
    const host = Object.create(appHost, { instant: { value: appHost.clock.now() } });
    const method = asciiUpper(req.method || "GET");
    const rawUrl = req.url || "/";
    let urlObj;
    try {
      urlObj = new URL(rawUrl, "http://127.0.0.1");
    } catch {
      return {
        status: 400,
        headers: { "content-type": "text/plain; charset=utf-8", ...DYNAMIC_HEADERS },
        body: "Bad Request",
      };
    }
    const pathname = urlObj.pathname;
    const headers = {};
    for (const [k, v] of Object.entries(req.headers || {})) {
      headers[asciiLower(k)] = Array.isArray(v) ? v.join("; ") : String(v);
    }

    if (method === "GET" && pathname.startsWith("/_noon/")) {
      const asset = staticAssets.get(pathname);
      if (asset !== undefined) {
        return {
          status: 200,
          headers: {
            "content-type": asset.contentType,
            "cache-control": IMMUTABLE_CACHE,
            "x-content-type-options": "nosniff",
          },
          body: asset.body,
          staticAsset: pathname,
        };
      }
      return {
        status: 404,
        headers: { "content-type": "text/plain; charset=utf-8", ...DYNAMIC_HEADERS },
        body: "Not Found",
      };
    }

    if (method === "POST" && pathname === "/_noon/mutate") {
      const csrfErr = checkCsrf(headers);
      if (csrfErr) return csrfErr;

      const payload = parseJsonBody(req.body);
      if (payload === undefined) return badRequestJson();

      const session = readSessionCookie(app, host, headers["cookie"]);
      const res = app.executeMutation(host, session, payload);
      if (res.httpStatus === 200 && clientPruneEvery > 0) {
        mutateCount += 1;
        if (mutateCount % clientPruneEvery === 0) {
          pruneStaleClients(host.sql.raw, maxClients);
        }
      }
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

      // Validate the action envelope and schema version before touching the database.
      if (
        payload === null ||
        typeof payload !== "object" ||
        Array.isArray(payload) ||
        Object.keys(payload).length !== 4 ||
        typeof payload.action !== "string" ||
        typeof payload.schema_version !== "string" ||
        !Object.prototype.hasOwnProperty.call(payload, "args") ||
        !Object.prototype.hasOwnProperty.call(payload, "path")
      ) {
        return badRequestJson();
      }
      if (payload.schema_version !== app.schemaVersion) {
        return {
          status: 409,
          headers: {
            "content-type": "application/json; charset=utf-8",
            ...DYNAMIC_HEADERS,
          },
          body: JSON.stringify({ status: "schema_mismatch" }),
        };
      }

      const session = readSessionCookie(app, host, headers["cookie"]);
      const viewer = app.resolveViewer(host, session);
      const res =
        typeof app.executeServerAction === "function"
          ? await app.executeServerAction(host, viewer, payload, { secureCookies })
          : { httpStatus: 400, body: { status: "bad_request" } };

      if (app.hasAuth && res.sessionEffect) {
        pruneExpiredSessions(host.sql.raw, host.instant);
      }

      const outHeaders = {
        "content-type": "application/json; charset=utf-8",
        ...DYNAMIC_HEADERS,
      };
      if (res.retryAfter) {
        outHeaders["retry-after"] = String(res.retryAfter);
      }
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
          body: snapshotJson(app.schemaVersion, pathname, snap),
        };
      }

      const bodyHtml = app.renderRouteSSR(matched, snap);
      const initJson =
        snap.status === "ok"
          ? snapshotJson(app.schemaVersion, pathname, snap)
          : notFoundInitJson(app.schemaVersion, matched, pathname);
      const html =
        `<!doctype html><html><head><meta charset="utf-8">` +
        `<link rel="stylesheet" href="${assetPaths.css}">` +
        `<script type="module" src="${assetPaths.client}"></script></head><body>` +
        bodyHtml +
        `<script id="__noon_init" type="application/json">${escapeInitJson(initJson)}</script>` +
        `</body></html>`;

      return {
        status: snap.status === "ok" ? 200 : 404,
        headers: {
          "content-type": "text/html; charset=utf-8",
          "content-security-policy": HTML_CSP,
          ...baseHeaders,
        },
        body: html,
      };
    }

    return {
      status: 405,
      headers: { "content-type": "text/plain", ...DYNAMIC_HEADERS },
      body: "Method Not Allowed",
    };
  }

  return { handleRequest, staticAssets };
}

// Each static asset's body in every content coding, compressed once.
function precompressAssets(staticAssets) {
  const out = new Map();
  for (const [p, asset] of staticAssets) {
    const big = asset.body.length >= COMPRESS_MIN_BYTES;
    out.set(p, {
      br: big ? compressSync("br", asset.body, true) : null,
      gzip: big ? compressSync("gzip", asset.body, true) : null,
    });
  }
  return out;
}

// The response as sent for a request's `Accept-Encoding`: bodies of at least
// `COMPRESS_MIN_BYTES` vary by it and are compressed when it allows.
async function encodeResponse(out, acceptEncoding, compressed) {
  let body = toBuffer(out.body);
  const headers = { ...out.headers };
  if (body.length >= COMPRESS_MIN_BYTES) {
    headers.vary = headers.vary ? `${headers.vary}, Accept-Encoding` : "Accept-Encoding";
    const encoding = selectEncoding(acceptEncoding);
    if (encoding !== null) {
      const pre = out.staticAsset !== undefined ? compressed.get(out.staticAsset) : undefined;
      body = pre !== undefined ? pre[encoding] : await compressAsync(encoding, body);
      headers["content-encoding"] = encoding;
    }
  }
  headers["content-length"] = String(body.length);
  return { status: out.status, headers, body };
}

export function startHttpServer(app, host, assets, port = 3000, opts = {}) {
  const maxBodyBytes = opts.maxBodyBytes ?? MAX_REQUEST_BODY_BYTES;
  const { handleRequest, staticAssets } = createServerHandler(app, host, assets, opts);
  const compressed = precompressAssets(staticAssets);
  const server = http.createServer((req, res) => {
    const chunks = [];
    let totalBytes = 0;
    let tooLarge = false;
    req.on("error", () => {
      if (!res.writableEnded) res.destroy();
    });
    req.on("data", (c) => {
      if (tooLarge) return;
      totalBytes += c.length;
      if (totalBytes > maxBodyBytes) {
        tooLarge = true;
        chunks.length = 0;
        const body = Buffer.from(JSON.stringify({ status: "payload_too_large" }), "utf8");
        res.writeHead(413, {
          "content-type": "application/json; charset=utf-8",
          "content-length": String(body.length),
          connection: "close",
          ...DYNAMIC_HEADERS,
        });
        res.end(body);
        req.resume();
        return;
      }
      chunks.push(c);
    });
    req.on("end", async () => {
      if (tooLarge || res.writableEnded) return;
      const body = Buffer.concat(chunks);
      try {
        const out = await encodeResponse(
          await handleRequest({
            method: req.method,
            url: req.url,
            headers: req.headers,
            body,
          }),
          req.headers["accept-encoding"],
          compressed
        );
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

  server.headersTimeout = opts.headersTimeout ?? 15_000;
  server.requestTimeout = opts.requestTimeout ?? 30_000;
  server.keepAliveTimeout = opts.keepAliveTimeout ?? 5_000;

  server.listen(port, "127.0.0.1", () => {
    const addr = server.address();
    process.stdout.write(`listening http://127.0.0.1:${addr.port}\n`);
  });

  return server;
}
