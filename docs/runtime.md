# Noon Runtime Architecture

Noon compiles a `.12pm` program into a self-contained ESM bundle running on
Node 22+ (using built-in `node:sqlite`, `node:http`, and `node:crypto` with
zero npm packages) and modern browsers.

## Host boundary

Both production (`noon run`) and deterministic simulation (`noon drive`) execute
the same compiled `server.mjs` and `client.mjs` behind a 6-interface `Host`:
`sql`, `clock`, `rng`, `net`, `crypto`, and `dom`.

Each pure `def` compiles to one function over hydrated rows, emitted
byte-for-byte identically for SSR views, compute derives, and the client, plus a
server variant that reads through `Host.sql` for mutations, server actions,
policies, queries, and seeds.

## SQLite lowering (`src/rir.rs`)

- All tables use `CREATE TABLE IF NOT EXISTS ... STRICT;` with explicit `CHECK`
  constraints for 53-bit `Int`, `Bool` (`0`/`1`), `Instant`, and unit `enum`
  columns (`TEXT CHECK(col IN (...))` with lexicographically sorted variant
  names).
- Foreign keys use `PRAGMA foreign_keys = ON;`, `PRAGMA busy_timeout = 5000;`,
  and file-backed databases enable `PRAGMA journal_mode = WAL;` and
  `PRAGMA synchronous = NORMAL;`.
- Runtime metadata lives in `noon_meta(key, value)` (`env`, `mode`,
  `schema_version`), `noon_migrations(version, name, checksum,
  target_schema_version, applied_at, status)`, `noon_clients`, and
  `noon_sessions` (when `auth` is declared). `Noon*` / `Sqlite*` table names
  are reserved.
- Scoped entities store `_scope TEXT NOT NULL REFERENCES <scope>(id) ON DELETE
  CASCADE` and automatically prepend `_scope` to declared indexes.
- String and unit `enum` sorting uses `COLLATE BINARY` with explicit `NULLS
  FIRST` or `NULLS LAST` (default `NULLS LAST` for nullable keys) and `id
  COLLATE BINARY ASC` as a deterministic tie-breaker. Unordered table slices
  and `every` loops default to `id COLLATE BINARY ASC`.
- Joined `synced component` slices select `(comp.entity_id IS NOT NULL)` as an
  exact presence flag and normalize SQLite `0`/`1` `Bool` columns on both server
  reads and client snapshots. Type-directed `(TableRef, col)` read tracking
  prunes unused entity and component columns transitively across views,
  derives, queries, predicates, and `def`s.
- Pushable relational `.where` predicates (including route-parameter FK filters
  and NULL-safe `Option<T>` / `Bool` comparisons) lower into parameterized
  SQLite `WHERE` clauses for both route slices and server-side `query`/`derive`
  calls (never applying SQL `LIMIT`/`OFFSET`/`COUNT(*)` ahead of unpushed
  residual predicates). Routes reading a table solely via `.count` emit scalar
  `SELECT COUNT(*) AS count` slices (`wire: [count]`, transferring zero rows)
  and cache them in `ClientStore.aggregates` (cleared on `session_changed`).
- `NoonMap` enforces copy-on-write value semantics, canonical sorted-key
  iteration, duplicate-key wire validation, recursive `__projectVal` server-column
  stripping, and recursive `hydrateWireVal` hydration. `NoonRegex` executes
  compiler-emitted PikeVM bytecode (`__NOON_REGEXES`) over Unicode scalar code
  points in guaranteed linear time.
- `schema_version` is the first 16 lowercase hex characters of `SHA-256` over a
  declaration-order-independent canonical schema descriptor (sorted tables,
  columns, types, `synced`/`server` tiers, `stamped` modifiers, indexes,
  `auth`, and sorted unit enum variants).

## Migrations, 12-step rebuilds, backups & fail-closed startup (`runtime/migrator.mjs`)

- **Pre-flight verification:** Every `noon run`, `noon seed`, and `noon migrate`
  command checks empty-DB status, `noon_meta` mode/env consistency (refusing
  `prod -> dev` downgrades and `direct`/`migrated` mismatches), contiguous
  `noon_migrations` SHA-256 checksums, and live `PRAGMA`-based structural drift
  (`sqlite_schema` `STRICT` + enum `CHECK`s, `PRAGMA table_info`, `PRAGMA
  index_list`/`index_info`, `PRAGMA foreign_key_list`) against the
  compiler-embedded expected catalog snapshot.
- **SQLite 12-step table rebuilds:** Migrations requiring table rebuilds
  disable `PRAGMA foreign_keys = OFF` outside `BEGIN IMMEDIATE` (asserting `0`),
  execute `CREATE TABLE __noon_new_<tbl> ... STRICT` → `INSERT INTO ... SELECT`
  → `DROP TABLE <tbl>` → `ALTER TABLE __noon_new_<tbl> RENAME TO <tbl>` →
  recreate indexes, run mandatory `PRAGMA foreign_key_check` before `COMMIT`,
  clear `noon_clients`, update `noon_migrations` and `noon_meta`, and restore
  `PRAGMA foreign_keys = ON` in a `finally` block.
- **WAL-safe backups & destructive gate:** On populated file-backed databases,
  `noon migrate up` refuses any `destructive` migration unless
  `--allow-destructive` is passed and takes a parameterized `VACUUM INTO ?`
  `.bak.db` snapshot before any rebuild or drop unless `--no-backup` is passed.
- **Fail-closed startup (`noon run`):** Initializes brand-new empty databases
  (applying all migrations in `migrated` mode or `app.ddl` in `direct` mode),
  and refuses to start on populated databases with pending migrations, checksum
  mismatches, mode mismatches, or live structural drift.

## Deterministic seeding (`seed_entry.mjs`)

- Compiled seeds run through `Host` (`sql`, `clock`, `rng`, `crypto` including
  RFC 4122 UUIDv5 `Host.crypto.uuidV5(sqlTableName, label)`) inside a lazy
  `BEGIN IMMEDIATE` transaction (completing all `Password.hash` calls before
  opening the write lock).
- `noon seed` uses real OWASP `scrypt` (`N=65536`) and refuses non-`bootstrap`
  seeds when `--env prod` is passed or `noon_meta.env == 'prod'`. Returned
  `Scope`/`Entity` handles serialize to string IDs via `__serializeSeedResult`
  with zero `server` column exposure. `noon migrate up` never runs seeds
  automatically.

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
