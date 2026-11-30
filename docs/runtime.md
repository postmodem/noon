# Noon Runtime Architecture

Noon compiles a `.12pm` program into a self-contained ESM bundle running on
Node 22+ (using built-in `node:sqlite`, `node:http`, and `node:crypto` with
zero npm packages) and modern browsers.

## Host boundary

Both production (`noon run`) and deterministic simulation (`noon drive`) execute
the same compiled `server.mjs` and `client.mjs` behind a 6-interface `Host`:
`sql`, `clock`, `rng`, `net`, `crypto`, and `dom`.

## SQLite lowering (`src/rir.rs`)

- All tables use `CREATE TABLE IF NOT EXISTS ... STRICT;` with explicit `CHECK`
  constraints for 53-bit `Int`, `Bool` (`0`/`1`), `Instant`, and unit `enum`
  discriminants.
- Foreign keys use `PRAGMA foreign_keys = ON;`; file-backed databases enable
  `PRAGMA journal_mode = WAL;`.
- Scoped entities store `_scope TEXT NOT NULL REFERENCES <scope>(id) ON DELETE
  CASCADE` and automatically prepend `_scope` to declared indexes.
- String sorting uses `COLLATE BINARY` with explicit `NULLS FIRST` or `NULLS
  LAST` (default `NULLS LAST` for nullable keys) and `id COLLATE BINARY ASC` as
  a deterministic tie-breaker. Unordered table slices and `every` loops default
  to `id COLLATE BINARY ASC`.
- Joined `synced component` slices select `(comp.entity_id IS NOT NULL)` as an
  exact presence flag and normalize SQLite `0`/`1` `Bool` columns on both server
  reads and client snapshots.
- `schema_version` is the first 16 lowercase hex characters of `SHA-256(ddl)`.

## HTTP, SSR, CSRF & XSS

- `GET /_noon/app.css` serves the deterministic `@layer reset, base, state,
  media, print;` stylesheet.
- `GET <route>` evaluates optional route auth gates (`unauthenticated:` /
  `authenticated:`) before loading data. Gate redirects return HTTP `302`
  with `Location` for HTML requests, or HTTP `200` `{ status: "redirect",
  location }` for `Accept: application/vnd.noon+json`. Otherwise `GET <route>`
  runs hoisted route guards and shredded SQL slices inside one read
  transaction, emitting either snapshot JSON (including projected `viewer` when
  signed in) or SSR HTML with XSS-escaped `<script id="__noon_init"
  type="application/json">` (`<`, `>`, `&`, `\u2028`, `\u2029` escaped as
  Unicode sequences) and hydrates with `/_noon/client.mjs`.
- Responses for apps with `auth` carry `Cache-Control: private, no-store` and
  `Vary: Cookie`.
- Missing and unauthorized route loads both return `404` (`not_found`) so
  protected routes do not leak row existence.
- `POST /_noon/mutate` and `POST /_noon/action` share a 4-layer CSRF guard:
  `Content-Type: application/json`, `X-Noon-Request: 1`, `Sec-Fetch-Site:
  same-origin` (when present), and exact `Origin`/`Host` matching (when
  `Origin` is present).

## Authentication, sessions & password hashing

- `noon_sessions(token_hash TEXT PRIMARY KEY, user_id TEXT NOT NULL,
  created_at INTEGER NOT NULL, expires_at INTEGER NOT NULL)` stores opaque
  32-byte base64url session tokens hashed with SHA-256 (`Cookie:
  noon_session=<token>; Path=/; HttpOnly; SameSite=Lax`, plus `Secure` when
  started with `--secure-cookies` or behind `X-Forwarded-Proto: https`).
- Production sessions use `node:crypto.randomBytes`; deterministic simulations
  use the seeded host PRNG.
- Sessions use a 30-day idle TTL with extend-at-half-life sliding renewal
  capped at 90 days from `created_at`. Expired rows are pruned lazily on lookup.
- `Password.hash` and `Password.verify` use RFC 7914 `scrypt` (`N=65536, r=8,
  p=2`, 32-byte key, 16-byte salt, PHC string format, NFKC normalization,
  256-byte cap, bounded concurrency semaphore of 4, constant-time comparison,
  and fixed-salt dummy verification on `None`/malformed hashes). Deterministic
  simulation uses `N=1024` with deterministic host salts.

## Server actions (`POST /_noon/action`)

Every `server action` request carries `(schema_version, action, args)`:

1. Mismatched `schema_version` returns HTTP `409` (`schema_mismatch`); invalid
   wire arguments return HTTP `400` (`bad_request`).
2. Synced entity/scope parameters resolve with `Action::Read` (`404`
   `not_found` on missing or denied) before checking `policy ActionName`
   (`403` `denied`).
3. Password crypto executes outside SQLite locks (enforced statically before
   any write or `Session.*` call). The write transaction (`BEGIN IMMEDIATE`)
   opens lazily on the first write or `Session.*` call; if the action suspended
   for crypto while authenticated, the active session row is re-verified inside
   the transaction before any write commits.
4. Returning `Ok(...)` or `Err(...)` commits database writes and projects
   returned values through fail-closed wire projectors (stripping all `server`
   columns). Traps, policy denials, and unhandled SQLite constraint errors
   roll back cleanly (`409` on `UNIQUE`/foreign-key constraint conflict).
5. Session changes emit a consolidated `Set-Cookie` header (plus
   `Clear-Site-Data: "cookies", "storage"` on revoke over HTTPS /
   `--secure-cookies`) and set `session_changed: true` so the client wipes
   cached rows, derives, `client tag`s, and `client resource`s via
   `ClientStore.resetAll()` and rotates `client_id`.

## Idempotent mutations & `SAVEPOINT` recovery

Every mutation request carries `(client_id, mutation_id, schema_version)` and
executes inside `BEGIN IMMEDIATE`:

1. Mismatched `schema_version` rolls back with HTTP `409` (`schema_mismatch`).
2. `mutation_id == last_mutation_id` returns the cached response from
   `noon_clients` idempotently without re-executing.
3. `mutation_id < last_mutation_id` returns `{ status: "ok", already_applied: true }`.
4. `mutation_id > last_mutation_id + 1` rolls back with HTTP `409` (`out_of_order`).
5. `mutation_id == last_mutation_id + 1` runs inside `SAVEPOINT m_body`. If a
   `read` check fails (`not_found`, `404`) or a write policy denies the change
   (`denied`, `403`), `ROLLBACK TO m_body` reverts domain tables while
   advancing `last_mutation_id` in `noon_clients` so subsequent mutations never
   stall.

## Client reactivity & `SimDOM`

`ClientStore` applies incoming snapshots via structural row diffing, emitting
row-level deltas to incremental `derive` nodes (unaffected downstream derives do
zero recomputations and emit zero deltas). `SimDOM` implements the same DOM
surface headlessly for `noon drive` and verifies `assert ssr_parity` against
fresh SSR HTML.
