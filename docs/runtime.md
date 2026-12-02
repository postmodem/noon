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

## Instants

- Each server request reads `Host.clock` once, on entry. Session expiry and
  renewal, `Instant.now`, `stamped` column values (on insert, on update, and
  in the image a policy checks), `Id.new` timestamps, and session creation and
  expiry in that request all use this request instant.
- A server action that suspends (`Password.hash`, `Password.verify`) before
  opening its write transaction reads `Host.clock` a second time, at its first
  use of the instant after the suspension and at the latest when the
  transaction opens; that reading is the transaction instant from then on.
- Each client event-handler dispatch reads `Host.clock` once, on entry; every
  `Instant.now` and `Id.new` in that run and in the `client def`s it calls use
  it.
- Seeds, backfills, and migrations read the clock once per run.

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
- `NoonMap` is a B-tree of order 32 ordered by the canonical key comparator:
  `.get`, `.has?`, `.set`, and `.remove` cost O(log n) key comparisons, and
  `.keys`, `.values`, `.entries`, `==`, and wire encoding walk the leaves in
  key order without comparing keys. Emitted code updates maps only through
  `setOwned` and `removeOwned` (in place) and `copy`: the compiler's ownership
  pass copies a map once before updating it exactly when another live binding,
  container, constant, effect, or the caller's argument may hold it, and
  applies the same rule to `[T].push` (copying with `slice`). It counts copies and key comparisons in `NoonMap.copies` and
  `NoonMap.comparisons` for tests, and implements duplicate-key wire
  validation, recursive `__projectVal` server-column stripping, and recursive
  `hydrateWireVal` hydration. `NoonRegex` executes
  compiler-emitted PikeVM bytecode (`__NOON_REGEXES`) over Unicode scalar code
  points in guaranteed linear time.
- `NoonCaseTable` implements `.to_lower` / `.to_upper` over the Unicode 17.0
  case table (`__NOON_CASE`, generated into `src/emit/case_table.js`) that the
  emitter embeds only in modules that call them; `strTrim` removes the fixed
  `.trim` set. No emitted or shipped runtime module calls `toLowerCase`,
  `toUpperCase`, or `trim`.
- `OrderKey.first` / `.after` / `.before` / `.between` in `core.mjs` implement
  the logarithmic-growth key arithmetic of `docs/language.md`; every non-empty
  base-62 string stays a valid input.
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
- **SQL functions:** Before applying migrations, `migrateUp` registers the
  deterministic, direct-only SQL functions that lowered `fill:` / `using:`
  expressions call: `noon_trim(x)` (`strTrim`) and, when a migration calls
  `.to_lower` or `.to_upper`, `noon_lower(x)` and `noon_upper(x)` over
  `server.mjs`'s `migrationCaseTable` (the case table, embedded only then;
  otherwise `null`). Each maps `NULL` to `NULL`.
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

## Trust boundary

- Request bodies are decoded as UTF-8 fatally (never repaired); a body that is
  not valid UTF-8 or not valid JSON is malformed.
- Mutation and server action arguments are checked by type: `Int` and
  `Instant` take an integer within ±9007199254740991, `Float` any finite
  number (`-0` is read as `0` for all three), `Bool` `true` or `false`,
  `String` and `Id<T>`, entity, and scope parameters a well-formed string,
  `OrderKey` a non-empty string of `0-9A-Za-z`, unit enums a declared variant
  name, `Option<T>` `null` or a valid `T`, and lists, maps, structs, and
  payload enums their wire encodings, recursively valid. Every string, at any
  depth, must be well-formed UTF-16 (no unpaired surrogate). Objects (the
  `args` object, structs, payload enum variants) carry exactly their declared
  keys.
- The mutation envelope carries exactly `client_id` (a non-empty string),
  `mutation_id` (a positive integer), `schema_version`, `mutation` (a declared
  mutation name), and `args`; the server action envelope carries exactly
  `schema_version`, `action` (a declared action name), and `args`. Either may
  also carry `path`: `null` or a string that starts with `/`, contains no
  `?`, `#`, or control characters, and is at most 2,048 bytes.
- Route matching decodes parameters before the auth gate; a malformed
  percent-escape, a decoding that is not valid UTF-8, or a lone surrogate is
  malformed for public and signed-in requests alike.
- Every malformed request answers HTTP `400`: `{"status":"bad_request"}` for
  `POST /_noon/mutate`, `POST /_noon/action`, and snapshot requests, and
  `Bad Request` as `text/plain` for HTML route requests. A malformed envelope
  changes nothing; a mutation rejected for its arguments runs no body but
  advances `last_mutation_id` and stores its `bad_request` reply, like a
  `denied` mutation.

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

1. A malformed envelope or argument returns HTTP `400` (`bad_request`);
   mismatched `schema_version` returns HTTP `409` (`schema_mismatch`).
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

1. A malformed envelope returns HTTP `400` (`bad_request`) and mismatched
   `schema_version` HTTP `409` (`schema_mismatch`), both without changes.
2. `mutation_id == last_mutation_id` returns the cached response from
   `noon_clients` idempotently without re-executing.
3. `mutation_id < last_mutation_id` returns `{ status: "ok", already_applied: true }`.
4. `mutation_id > last_mutation_id + 1` rolls back with HTTP `409` (`out_of_order`).
5. `mutation_id == last_mutation_id + 1` checks the arguments, then runs the
   body inside `SAVEPOINT m_body`. If the arguments are rejected
   (`bad_request`, `400`, no body runs), a `read` check fails (`not_found`,
   `404`), or a write policy denies the change (`denied`, `403`), domain
   tables stay unchanged (`ROLLBACK TO m_body`) while `last_mutation_id` in
   `noon_clients` advances so subsequent mutations never stall.

## Client reactivity & `SimDOM`

`ClientStore` applies incoming snapshots via structural row diffing, emitting
row-level deltas to incremental `derive` nodes (unaffected downstream derives do
zero recomputations and emit zero deltas). `SimDOM` implements the same DOM
surface headlessly for `noon drive` and verifies `assert ssr_parity` against
fresh SSR HTML. Each client's `SimDOM` document counts the mutations the client
runtime makes, and the driver counts each client's requests, body bytes,
`Host.sql` statements, and view mounts per step (`stats`, `assert <counter>`).
