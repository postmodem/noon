# Noon Runtime Architecture

Noon compiles a `.noon` program into a self-contained ESM bundle running on
Node 22.16+ (using built-in `node:sqlite`, `node:http`, and `node:crypto` with
zero npm packages) and modern browsers.

## Host boundary

Both production (`noon run`) and deterministic simulation (`noon drive`) execute
the same compiled `server.mjs` and `client.mjs` behind a 6-interface `Host`:
`sql`, `clock`, `rng`, `net`, `crypto`, and `dom`.

The compiler lowers every function body, query, derive, policy rule, view, and
routing function to NIR, a typed first-order IR, and `server.mjs` and
`client.mjs` print it. A reference interpreter of NIR in the compiler folds
constant expressions and is the oracle the emitted code is tested against
(`docs/testing.md`).

Each pure `function` compiles to one function over hydrated rows, emitted
byte-for-byte identically for SSR views, derives, and the client, plus a
server variant that reads through `Host.sql` for mutations, server actions,
server functions, policies, queries, and seeds.

## Statement table and `Host.sql`

- Every statement `server.mjs` runs against the program's schema is a
  compile-time constant in one table, exported as `__STMTS`: route slices and
  guards, policy checks, mutation, action, query, derive, and seed statements,
  the viewer and session statements, transaction control, and the
  `noon_clients` statements. Ids follow the owning declaration kind, then its
  name, then position; identical texts share one id.
- `Host.sql` is a prepared interface: `all(id, binds)` returns rows as
  positional arrays in the statement's column order, `get(id, binds)` the first
  row or `null`, `run(id, binds)` `{ changes }`, and `exec(id)` runs
  transaction control. The Node host prepares each statement on its first use
  with `DatabaseSync.prepare` and `setReturnArrays(true)` and keeps the handle
  for the life of the connection, so a fresh or partly migrated database never
  prepares a statement it does not run.
- `Host.sql.raw.exec(text)` and `Host.sql.raw.get/all/run(text, binds)` take
  statement text and return rows by column name. Migrations, backfills, the
  migrator's guard queries, and `noon drive` internals (its `sql` command and
  session seeding) use it; `server.mjs` never does, and the drive counters do
  not count it.
- Emitted code reads driver rows by index. A row that becomes a value (an
  entity handle passed to a `function`, a returned row) is built by its table's
  constructor (`__row_<Table>`) with fixed fields in declaration order; no
  emitted code spreads a driver row or reads one by column name. Snapshot rows
  keep their wire shape.
- `stmt_table_sha256` is the SHA-256 of the statement texts in id order, each
  followed by `\n`, as UTF-8. `noon build` writes `manifest.json` to the
  bundle: one JSON object with keys `noon` (the compiler version),
  `schema_version`, and `stmt_table_sha256`, in that order, followed by a
  newline. The program's certificate header and `noon prove`'s report carry
  the same values, so matching hashes bind a certificate to a bundle's
  statements (not to the JavaScript that decides how they are used).
- `noon run` prints `schema_version <v>, stmt_table_sha256 <h>` as its first
  line at start-up, before `listening …`, so an operator can match a running
  server to a certificate.
- `node:sqlite` binds every JavaScript number as `REAL`: `Int`, `Bool`, and
  `Instant` arguments reach SQLite as `REAL` values equal to the integer and
  compare numerically with `INTEGER` columns.
- `run.mjs`, `drive_entry.mjs`, `seed_entry.mjs`, and `migrate_entry.mjs`
  check `process.versions.node` before loading anything else and refuse Node
  older than 22.16:
  `` error: Node 22.16 or newer is required (found `v22.12.0`); set `NOON_NODE` to a newer `node` ``.

## Policies as SQL (`src/policy_sql.rs`)

- Every policy question lowers through one translation from the policy's rules
  to a SQL boolean: `(allow₁ OR …) AND NOT (forbid₁ OR …)` with rules filtered
  by action. The viewer id binds as a parameter that is `NULL` for a public
  request; each `for Viewer` rule is guarded with `? IS NOT NULL` unless its
  body is one `EXISTS` comparing a column with the viewer id. Equality with a
  nullable side uses `IS`/`IS NOT`, so no rule is `NULL`.
- A predicate call inlines its relational `.any?()` chain as
  `EXISTS (SELECT 1 FROM <t> AS pN WHERE <every conjunct> LIMIT 1)` correlated
  to the row; `has?(Tag)` and `get(Component)` presence are `EXISTS` on the
  tag or component table; literals print inline. Scoped entities inherit their
  scope's question over `_scope` (`read` for `read`, `update` otherwise), and
  tags and components inherit their target's.
- A route slice that needs a read decision after the hoisted guards adds the
  question to its `WHERE`. When the question is one `.any?()` chain on a table
  with a unique index containing both the column matching the slice row and
  the column compared with the viewer id, the slice joins from that table
  (`FROM membership AS p1 JOIN screenplay AS t ON t.id = p1.screenplay WHERE
  p1.user = ?`), and `noon plan` prints the index on each side
  (`INDEX idx_membership_user (seek) + PRIMARY KEY (screenplay.id)`, or
  `SCAN membership` without one). A policy `EXISTS` or join whose table has
  no index led by one of its bound equality columns adds an `index warnings`
  entry.
- A hoisted guard is one `SELECT EXISTS (…) AS ok` point check. Questions about
  one fetched row are boolean columns of the statement that fetches it
  (`read_ok`, `update_ok`, …). A question about a row image (an inserted row, an
  update's new image) runs in JavaScript when it needs no other table, and as
  one `SELECT <question> AS ok` otherwise.
- A rule atom the translation cannot express (a call to a `function` that reads
  no table, string functions) is a residual, evaluated in JavaScript over the
  row: the slice or point statement selects every column the residuals read
  plus each SQL atom (an `.any?()` `EXISTS`, a comparison) as a boolean column,
  and each row is decided by evaluating every rule body in declaration order
  with Noon's short-circuit semantics, then `(allow₁ || …) && !(forbid₁ ||
  …)`. A residual never issues a statement. A question with an atom that is
  neither (one that reads another row, or a `function` that reads a table) is
  answered by the general row-at-a-time definition of the whole question.

## Transaction memory

- Within one mutation or server action transaction, emitted code holds every
  row image it fetched or wrote; a later read or write of that row uses the
  held image, and a write updates it to the exact new image (assigned columns,
  defaults, and the transaction instant for `stamped` columns), so no write is
  followed by a re-read. The answers to policy questions are reused until the
  transaction writes a table the question reads.
- An update re-checks a write question on the new image only when the question
  reads a column the update assigns.
- A `.despawn!()` first runs one `SELECT` per synced child table its delete
  cascades to (recursively, by the parent key), collecting the child rows'
  images.
- Each write to a synced table records `(table, old image, new image)` in the
  transaction's change list: cascaded deletes their collected images, and a
  tag or component write the owning row's image with the presence flag (and
  component columns) before and after; the old tag flag comes from the
  write's change count. Every write, `server` tables included, also enters a
  write log of `(table, assigned columns)`.
- A mutation's fused fetch also records each read answer in transaction
  memory by question and row id; an answer stays valid until the write log
  holds a write to a table it reads (or to a subject column it reads), and an
  answer recorded before any such write is the row's readability before the
  transaction. Questions that read viewer columns depend on the `auth` table.
- After a write to the viewer's own row, later statements bind its new
  values. Transaction memory is dropped at `COMMIT` or `ROLLBACK`.

## Write routing and replies

- RIR gives every route slice a maintenance class, printed on its
  `maintenance:` line: `keyed (<key>)` (or `keyed` for an unbound slice) when
  its rows need no read decision after the hoisted guards; `keyed[ (<key>)],
  policy point check[; requery on write to <T>, …]` for a slice filtered by a
  read policy; `requery` for a count. The key is `_scope` for a scoped slice
  and `id` for a slice bound by primary key. A `Query` slice, and a `Count`
  slice with `EXISTS` or a bind computed from the route or the viewer, is
  `requery on [<tables>]`: its base table, every `EXISTS` inner table, every
  table the read policies of those tables and of its tags and components
  read (including `server` tables), its projected tags and components, and
  the `auth` table when it binds a viewer column. Any write to one of them
  re-runs the slice; it has no routing function.
- For each route and each synced table a slice reads, `server.mjs` carries a
  routing function printed from NIR: `(old | null, new | null) →
  [{ s, k, e }]` with the slice number, the instance key taken from the image,
  and `enter`, `leave`, `update`, or `requery`. Membership is the slice's
  pushed predicate evaluated with SQL semantics (a `NULL` operand makes a
  comparison false; `IS` / `IS NOT` are `NULL`-safe; text compares by code
  point) plus the key match. A row moving between scopes leaves the old key
  and enters the new one. A `requery` from a write to a table the slice's
  read policy reads has key `null` and applies to every instance; a count
  re-runs when a row enters or leaves it.
- Reply construction runs inside the transaction, after the body and before
  `RELEASE m_body` (mutations) or `COMMIT` (server actions). The change list
  is folded per `(table, id)` in write order. With a non-`null` `path` that
  matches a route whose auth gate passes, the route's hoisted guards are
  answered from transaction memory or by one point check each (a failure
  adds `"route":"not_found"`); each change runs through the route's routing
  functions, effects whose key is not the writer's instance are dropped, and
  each re-queried slice runs its statement once (`all` frame, or `n` for a
  count). In a keyed slice an update whose `wire:` columns are unchanged has
  no effect. In a policy slice an entered or updated image is upserted only
  when the viewer can read it (transaction memory, else a check on the
  image); a leave names an id only when the old image was readable before
  the transaction (transaction memory, or a check on the old image when the
  transaction wrote nothing the policy reads), and re-queries the slice when
  that is not known. Upserted rows are built from the image in `wire:` order;
  when an image lacks a presence flag the slice sends, or presence needs a
  read decision, the row is read with the slice's statement restricted to
  `t.id = ?`.
- Replies consider every write of the transaction, including writes to
  `server` tables, tags, and components, which only the transaction's write
  log records: such a write re-runs the slices whose `requery on` list or
  whose route's read-revocation dependencies name its table, and an
  unrelated one runs no reply statement. A `Query` or `Count` slice whose
  branch condition was false at load is skipped in every reply (no check, no
  statement, no frame): a reply runs on the writer's route with the same
  parameters and viewer.
- Frames are ordered by slice number, upserts and removals by id code-point
  order: `{"s":2,"k":"…","u":[[…],…],"r":["…"]}`, `{"s":1,"k":null,"all":[…]}`,
  `{"s":3,"k":"…","n":4}`. A re-run `Query` slice sends
  `{"s":4,"k":null,"all":[…]}` with its rows in the slice's encoding; the
  client rebuilds its key. When the viewer's own user row changed, the reply
  adds `viewer` (the `viewer wire:` tuple, or `null` if the row was deleted).
  A trap during reply construction aborts the request like a trap in the
  body.
- A mutation reply is
  `{"status":"ok"[,"result":…][,"frames":[…]][,"viewer":…][,"route":"not_found"]}`;
  a server action reply is
  `{"status":"ok","value":…[,"session_changed":true][,"frames":[…]][,"viewer":…][,"route":"not_found"]}`.
  An action that sets `session_changed` carries no frames, and a non-ok
  reply carries none.

## Route loads

The viewer statement joins `noon_sessions` and the `auth` user table and
selects only the user columns the program reads anywhere (by any expression
of the user type or of `Viewer`), plus `id`; when a mutation or server action
result can carry a user row, it also selects every non-`server` column. The
snapshot's viewer carries the non-`server` columns of that list.

A route load runs the viewer statement (when the request carries a session
cookie and the program has `auth`); then `checkRouteAuthGate(matched,
viewer)`, which evaluates the route's gates from the route parameters and
viewer presence and returns a redirect before any route statement; then,
when the route has a guard or a slice, `BEGIN DEFERRED`, one point check per
hoisted guard, one statement per slice, and `COMMIT`. A `Query` or `Count`
slice under a static branch first evaluates its branch condition from the
route parameters and viewer presence (`__viewer !== null &&
__viewer.readOk`), and when it is false runs no statement and leaves `null`
in its snapshot slot. Route bind expressions (`LIMIT ? OFFSET ?` arguments
computed from parameters and constants) evaluate with the checked `Int`
operations; a trap (`IntOverflow`, `InvalidOffset`, `InvalidLimit`) answers
`500`. Sliding session renewal, the one write a route load makes, is one
`UPDATE` after the viewer statement, outside the read transaction.

## Wire

- Values are JSON written byte-exactly: numbers as ECMAScript
  `Number::toString`; strings with only `"` and `\` escaped (`\"`, `\\`),
  U+0008, U+0009, U+000A, U+000C, and U+000D as `\b`, `\t`, `\n`, `\f`, and
  `\r`, other U+0000–U+001F as lowercase `\u00xx`, and nothing else (no `/`,
  no non-ASCII); no whitespace between tokens. `JSON.stringify` writes exactly
  this for Noon values, so the encoders use it. `Int`, `Instant`, and `Float`
  columns are numbers; `Bool` columns and tag and component presence flags
  are `true`/`false`; `String`, `OrderKey`, and `Id<T>` columns are strings;
  unit enums are variant names; `Option<T>` is `null` or the value;
  `Result<T, E>` encodes as `{"__tag":"Ok","value":…}` or
  `{"__tag":"Error","value":…}`.
- A snapshot (`GET <route>` with `Accept: application/vnd.noon+json`) and the
  SSR init payload are the same object, with keys in this order:

  ```json
  {"status":"ok","schema_version":"…","route":"ScriptWorkspace","path":"/scripts/ac52…","params":{"script":"ac52…"},"viewer":["…","alice@example.com","Alice"],"slices":[[["ac52…"],["High Noon"],[1700000000001],[false]],[["9218…","59fa…"],["a0","a1"],["SceneHeading","Action"],["INT. CAFE - DAY","Rain taps the window."]]]}
  ```

  `slices` has one entry per slice in `noon plan` order. A row slice is an
  array of columns in its `wire:` order (`id` first, once), each column an
  array with one value per row in the slice statement's order; component
  columns are `null` where the component is absent. A count slice is a
  number. An entity `Query` slice is encoded like a row slice; a tuple
  `Query` slice (a `.select`, with or without `.distinct()`) is its projected
  columns in `.select` order, with no `id`. A slice skipped by its branch
  condition is `null`. `params` holds each route parameter in its run-time
  form (`Int` a number, `Bool` `true`/`false`, a unit `enum` its variant
  name, never its URL wire name, an `Option` `null` or the value), and `path`
  is the canonical path and query. `viewer` is the tuple in `viewer wire:`
  order, or `null`. No row carries a table tag: the slice number identifies
  the table.
- `loadRouteSnapshot` builds the slices in this shape, writing each column by
  position from the positional rows. A snapshot of a route that is not found
  is `{"status":"not_found"}`; a redirect is
  `{"status":"redirect","location":"/login"}`. The init payload of an SSR
  not-found page is
  `{"status":"not_found","schema_version":"…","route":"…","path":"…","params":{…}}`.
- `server.mjs` and `client.mjs` both carry the schema tables (`__WIRE`): per
  route, slice number to the table, its `wire:` columns, and its row builder
  (row slices), its derive key builder (count slices), or its row builder and
  key builder (`Query` slices, with `first` and `tuple` flags), plus the
  viewer builder. Key builders take `(params, getRow, viewer)`; a key is
  `JSON.stringify([deriveName, ...args])` with ids for rows, so a `:` in a
  `String` argument cannot collide and `None` differs from `Some("")`.
  `decodeSlices` decodes the viewer first, then turns a route load into rows
  by table, counts by key, `Query` rows by key (never into tables or
  instances), and the viewer row, skipping `null` slots; `SliceReader` and
  `ClientStore.applyWireSnapshot` both use it. Store rows hold the selected
  columns, `has_<Tag>`, and `__comp_<Component>` (an object of its columns,
  or `null`).

## Instants

- Each server request reads `Host.clock` once, on entry. Session expiry and
  renewal, `Instant.now()`, `stamped` column values (on insert, on update, and
  in the image a policy checks), `Id.new()` timestamps, and session creation
  and expiry in that request all use this request instant.
- A server action that suspends (`Password.hash`, `Password.verify?`) before
  opening its write transaction reads `Host.clock` a second time, at its first
  use of the instant after the suspension and at the latest when the
  transaction opens; that reading is the transaction instant from then on.
- Each client event-handler dispatch reads `Host.clock` once, on entry; every
  `Instant.now()` and `Id.new()` in that run and in the `client function`s it
  calls use it.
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
  default to `id COLLATE BINARY ASC`.
- Joined `synced component` slices select `(comp.entity_id IS NOT NULL)` as an
  exact presence flag and normalize SQLite `0`/`1` `Bool` columns on both server
  reads and client snapshots. Type-directed `(TableRef, col)` read tracking
  prunes unused entity and component columns transitively across views,
  derives, queries, predicates, and `function`s.
- Pushable relational `.where` predicates (including route-parameter FK filters
  and NULL-safe `Option<T>` / `Bool` comparisons) lower into parameterized
  SQLite `WHERE` clauses for both route slices and server-side `query`
  calls (never applying SQL `LIMIT`/`OFFSET`/`COUNT(*)` ahead of unpushed
  residual predicates). Routes reading a table solely via `.count()` emit scalar
  `SELECT COUNT(*) AS count` slices (`wire: [count]`, transferring zero rows)
  and cache them in `ClientStore.aggregates` (cleared on `session_changed`).
- A nested `.any?()` in a relational `.where` lowers to a correlated
  `EXISTS (SELECT 1 FROM "<inner>" AS e<N> WHERE … LIMIT 1)` (`NOT EXISTS`
  when negated). `eN` aliases count up in text order and never share the
  `pN` aliases of policy subqueries; column-to-column comparisons use
  `IS`/`IS NOT` when either side is an `Option`. In a route slice the
  subquery conjoins the inner table's read policy (`AND <policy>`); a server
  action's or server function's subquery runs with server authority. An
  inner `.where` that does not lower to SQL, or (on a route) an inner read
  policy that does not, never drops the policy: a server-side query filters
  in JavaScript, and a route query call is a compile error.
- `.select { … }.distinct()` lowers to `SELECT DISTINCT` over the projected
  columns, ordered by the `.order` keys and then the other projected columns
  ascending (no `id` tie-breaker). A `Query` slice binds `.limit` and
  `.offset` as `LIMIT ?` and `OFFSET ?` (`LIMIT 1` for `.first()`,
  `LIMIT -1 OFFSET ?` for `.offset` alone). In a server action, `Viewer.required().id` binds
  `__viewer.id` and a non-`server` column binds `__viewer.user.<col>`; in a
  route slice, `me.id` and `me.<col>` under `if Some(me) = Viewer.current()`
  bind the same values.
- `schema_version` is the first 16 lowercase hex characters of `SHA-256` over a
  declaration-order-independent canonical schema descriptor (sorted tables,
  columns, types, `synced`/`server` tiers, `stamped` modifiers, indexes,
  `auth`, and sorted unit enum variants).

## Values and primitives (`runtime/core.mjs`)

- Emitted code calls type-specialized primitives. `Int` arithmetic is
  plain JS arithmetic with range and divisor checks and no `BigInt` (`intMul`
  returns `0`, never `-0`); `Float` operations trap non-finite results and
  canonicalize `-0.0`, skipping the canonicalization where the result cannot
  be `-0.0`. Scalar equality is `===`, and composite equality a comparator
  generated per type. `strCmp` compares UTF-16 code units with a surrogate
  fix-up, which equals code-point order and allocates nothing; `strLen`,
  `strSlice`, and `strIndexOf` take the UTF-16 path for a string with no
  surrogates. `escapeHtml` is one `replace` pass behind a `/[&<>"']/` test.
- `NoonMap` is a B-tree of order 32 ordered by the canonical key comparator:
  `.get`, `.has?`, `.set!`, and `.remove!` cost O(log n) key comparisons, and
  `.keys()`, `.values()`, `.entries()`, `==`, and wire encoding walk the leaves
  in key order without comparing keys. Emitted code updates maps only through
  `setOwned` and `removeOwned` (in place) and `copy`: the compiler's ownership
  pass copies a map once before updating it exactly when another live
  binding, container, constant, effect, or the caller's argument may hold it,
  and applies the same rule to `[T].push!` (copying with `slice`). It counts
  copies and key comparisons in `NoonMap.copies` and `NoonMap.comparisons`
  for tests, and implements duplicate-key wire validation, recursive
  `__projectVal` server-column stripping, and recursive `hydrateWireVal`
  hydration.
- `NoonRegex` executes compiler-emitted PikeVM bytecode (`__NOON_REGEXES`)
  over Unicode scalar code points in guaranteed linear time.
- `NoonCaseTable` implements `.to_lower()` / `.to_upper()` over the Unicode 17.0
  case table (`__NOON_CASE`, generated into `src/emit/case_table.js`) that the
  emitter embeds only in modules that call them; `strTrim` removes the fixed
  `.trim()` set. No emitted or shipped runtime module calls `toLowerCase`,
  `toUpperCase`, or `trim`.
- `OrderKey.first()` / `.after` / `.before` / `.between` implement the
  logarithmic-growth key arithmetic of `docs/language.md`; every non-empty
  base-62 string stays a valid input.
- `safeUrl(raw, kind)` (`"image"` for `Img(src:)`, `"link"` for `Link(href:)`)
  implements the same safe-URL recognizer as `src/safe_url.rs` and
  `proofs/Noon/SafeUrl.lean` without calling `new URL`: a non-empty string
  containing no ASCII C0 control (`U+0000`–`U+001F`), space (`U+0020`), or
  `U+007F` that matches ASCII case-insensitive `https://` or `http://` with a
  non-empty authority free of `/`, `\`, `?`, `#`, and `@`; `mailto:` followed by
  one or more characters (`"link"` only); or `/` alone or `/` followed by a
  character other than `/` or `\` (`"image"` only). Static literals are checked
  at compile time and emitted directly; dynamic strings call `safeUrl` during
  SSR and surgical client updates, omitting or removing `src` on `Img` or
  `href`, `target`, and `rel` on `Link` (rendering an inert placeholder `<a>`
  and suppressing `on_click:`) when a value fails.

## Migrations, 12-step rebuilds, backups & fail-closed startup (`runtime/migrator.mjs`)

- **Pre-flight verification:** Every `noon run`, `noon seed`, and `noon migrate`
  command checks empty-DB status, `noon_meta` mode/env consistency (refusing
  `prod -> dev` downgrades and `direct`/`migrated` mismatches), contiguous
  `noon_migrations` SHA-256 checksums, and live `PRAGMA`-based structural drift
  (`sqlite_schema` `STRICT`, enum/`Bool`/53-bit `Int` `CHECK`s, unexpected
  inline `UNIQUE` constraints, `PRAGMA table_info`, `PRAGMA
  index_list`/`index_info`, `PRAGMA foreign_key_list`) against the
  compiler-embedded expected catalog snapshot.
- **SQL functions:** Before applying migrations, `migrateUp` registers the
  deterministic, direct-only SQL functions that lowered `fill` / `using`
  expressions call: `noon_trim(x)` (`strTrim`) and, when a migration calls
  `.to_lower()` or `.to_upper()`, `noon_lower(x)` and `noon_upper(x)` over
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
- **Process lifetime & bundle cleanup (`noon run`, `noon drive`, `noon seed`,
  `noon migrate`):** On Unix, `noon` sets `NOON_CLEANUP_BUNDLE=1` in the child
  environment and replaces its own process with `node` via
  `std::os::unix::process::CommandExt::exec`, so signals (`SIGTERM`, `SIGKILL`)
  reach `node` directly with no polling loop and no orphan process (non-Unix
  platforms run `Command::status()` and remove the bundle on exit). Each entry
  module (`run.mjs`, `drive_entry.mjs`, `seed_entry.mjs`, `migrate_entry.mjs`)
  deletes its temporary bundle directory **only when**
  `process.env.NOON_CLEANUP_BUNDLE === "1"`—immediately after its dynamic
  `await import(...)` calls and startup asset reads (`app.css` and `client.mjs`
  are read into memory first) finish, and also inside the `NODE_CHECK_JS`
  version-check failure branch before `process.exit(1)` so old-Node invocations
  do not leak temp directories. A bundle emitted by `noon build -o dist` and
  started directly with `node dist/run.mjs` does not set `NOON_CLEANUP_BUNDLE`
  and is never deleted.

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

- `client.mjs` and the deterministic `@layer reset, layout, base, inline,
  state, print;` stylesheet `app.css` are served at content-hashed URLs,
  `/_noon/client.<h>.mjs` and `/_noon/app.<h>.css`, where `<h>` is the first
  16 hex characters of the SHA-256 of the file's bytes. The compiler computes
  both paths and exports them from `server.mjs` as `assetPaths`. Hashed assets
  carry `Cache-Control: public, max-age=31536000, immutable`; every other
  `GET /_noon/` path, including `/_noon/client.mjs` and `/_noon/app.css`,
  returns `404`.
- `client.mjs` is one self-contained module: the compiled client program
  plus only the runtime declarations it reaches (client store, view walker,
  `NoonMap`, `OrderKey`, the regex VM, the case table, and the primitives
  these name), with no imports. The compiler links it by splitting
  `runtime/core.mjs`, `runtime/client_store.mjs`, and
  `runtime/client_view.mjs` into top-level declarations and including every
  declaration the program names, directly or through an included
  declaration; the runtime part is scoped in one function that returns the
  names the program uses. `noon drive` imports the same `client.mjs`.
- `matchRoute(target)` in `server.mjs` is the one function that turns a
  request target (path and query, exactly as received in `req.url`) into a
  route; page `GET`s, the `path` of mutation and server-action envelopes,
  reply frames, and the drive oracle all call it. It answers `400` for a
  target that does not start with `/`, starts with `//`, holds `#` or a C0,
  DEL, or C1 control, exceeds 2,048 UTF-8 bytes, or has a path segment that
  does not decode (malformed percent-encoding or UTF-8, NUL) or decodes to
  `.` or `..`. These checks run on every segment before a route is chosen,
  and an envelope that fails them is answered `400` before its write runs.
  A target whose first decoded segment is `_noon` matches no route. Otherwise
  the first route in specificity order whose shape matches is the only
  candidate: a typed `Int`, `Bool`, or `enum` segment that does not parse
  answers `404`. The query string parses with the route's defaults, and the
  match carries the canonical path and query (`/tag//%72ust/` is
  `/tag/rust`, `/?utm=x&page=1` is `/`), which becomes `init.path` and the
  client's path for later envelopes. Outside `matchRoute`, the text before
  the first `?` selects `/_noon/` assets and endpoints by exact match.
- `GET <route>` evaluates optional route auth gates
  (`when Route::Unauthenticated` / `when Route::Authenticated`, each with an
  optional condition over route parameters) before loading data. Gate
  redirects return HTTP `302` with `Location` for HTML requests, or HTTP
  `200` `{ status: "redirect", location }` for
  `Accept: application/vnd.noon+json`. Otherwise `GET <route>` runs hoisted
  route guards and shredded SQL slices inside one read transaction, emitting
  either snapshot JSON (including projected `viewer` when signed in) or SSR
  HTML.
- The SSR document shell is
  `<!doctype html><html><head><meta charset="utf-8"><link rel="stylesheet" href="/_noon/app.<h>.css"><script type="module" src="/_noon/client.<h>.mjs"></script></head><body>\u2026markup\u2026<script id="__noon_init" type="application/json">\u2026</script></body></html>`.
  The module script is deferred, so it runs after the init payload is parsed,
  and no second module request follows it. The init payload is escaped in one
  pass: `<`, `>`, `&`, U+2028, and U+2029 become `\uXXXX` escapes.
- HTML and JSON responses carry `Cache-Control: private, no-store`,
  `Vary: Cookie`, `X-Content-Type-Options: nosniff`, `X-Frame-Options: DENY`,
  and `Referrer-Policy: same-origin`; HTML SSR responses also set a baseline
  `Content-Security-Policy` (`default-src 'self'; img-src 'self' https: http:;
  script-src 'self'; style-src 'self'; object-src 'none'; base-uri 'self';
  frame-ancestors 'none'`), and static assets carry
  `X-Content-Type-Options: nosniff`.
- The HTTP server caps request bodies at 1 MiB (`413` `payload_too_large`),
  sets `headersTimeout`, `requestTimeout`, and `keepAliveTimeout`, returns
  `400` on malformed request URLs, and uses first-match prototype-safe cookie
  parsing.
- `noon run` compresses responses of at least 1,024 bytes by the request's
  `Accept-Encoding`: `br` when it accepts `br`, otherwise `gzip` when it
  accepts `gzip`, otherwise identity. A coding is accepted when it is listed,
  or not listed and covered by `*`, with a qvalue above 0; identity is the
  fallback even under `identity;q=0`. Dynamic responses use brotli quality 5
  or gzip level 6 from `node:zlib`; the hashed assets are compressed once at
  server start (brotli quality 11, gzip level 9) and kept in memory. Responses
  of at least 1,024 bytes carry `Vary: Accept-Encoding`, joined with `Cookie`
  where present (`Vary: Cookie, Accept-Encoding`). `noon drive` sends no
  `Accept-Encoding`, so its byte counts are identity bytes.
- Compressing authenticated pages and snapshots is safe because bodies never
  contain the session token or another per-session secret (the cookie is
  `HttpOnly`), the session cookie is `SameSite=Lax`, snapshots require
  `Accept: application/vnd.noon+json`, which a navigation cannot set, and
  not-found responses carry no slices or viewer.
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
  depth, must be well-formed UTF-16 (no unpaired surrogate) and contain no
  U+0000. Objects (the `args` object, structs, payload enum variants) carry
  exactly their declared keys.
- The mutation envelope carries exactly `client_id` (a non-empty string with
  no U+0000), `mutation_id` (a positive integer), `schema_version`, `mutation`
  (a declared mutation name), and `args`; the server action envelope carries exactly
  `schema_version`, `action` (a declared action name), and `args`. Both also
  carry `path`, the client's current route path: `null` or a string that
  starts with `/`, contains no `?`, `#`, or control characters, and is at
  most 2,048 bytes. `null` yields no frames.
- Route matching decodes parameters before the auth gate; a malformed
  percent-escape, a decoding that is not valid UTF-8, a lone surrogate, or a
  U+0000 is malformed for public and signed-in requests alike.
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
  started with `--secure-cookies`).
- Production sessions use `node:crypto.randomBytes`; deterministic simulations
  use the seeded host PRNG.
- Sessions use a 30-day idle TTL with extend-at-half-life sliding renewal
  capped at 90 days from `created_at`. Expired `noon_sessions` rows are pruned
  in bounded batches on session writes (`pruneExpiredSessions`), and oldest
  `noon_clients` rows beyond the configured cap are pruned periodically
  (`pruneStaleClients`).
- `Password.hash` and `Password.verify?` use RFC 7914 `scrypt` (`N=65536, r=8,
  p=2`, 32-byte key, 16-byte salt, PHC string format, NFKC normalization,
  256-byte cap, bounded concurrency semaphore of 4 with a bounded wait queue
  that returns HTTP `503` + `Retry-After` when saturated, constant-time
  comparison, and asynchronous fixed-salt dummy verification on
  `None`/malformed hashes). Deterministic simulation uses `N=1024` with
  deterministic host salts.

## Server actions (`POST /_noon/action`)

Every `server action` request carries `(schema_version, action, args, path)`:

1. A malformed envelope or mismatched `schema_version` returns HTTP `400`
   (`bad_request`) or HTTP `409` (`schema_mismatch`) before touching the
   database; malformed arguments return HTTP `400`.
2. Synced entity/scope parameters resolve with `Action::Read`, each in one
   statement that fetches the row with its read check (`404` `not_found` on
   missing or denied), before checking `policy ActionName` (`403` `denied`).
   The viewer statement and any sliding renewal run before the action.
3. Password crypto executes outside SQLite locks (enforced statically before
   any write or `Session.*!` call, including across `server function` calls).
   The write transaction (`BEGIN IMMEDIATE`) opens lazily on the first write or
   `Session.*!` call; if the action suspended before opening the transaction,
   `ensureTx` re-fetches the viewer, re-resolves entity/scope arguments, and
   re-checks `policy ActionName` inside the transaction before any write
   commits.
4. Returning `Ok(...)` (or completing a `Unit` action normally) commits
   database writes, streams synced row deltas, emits `Session.*!` cookie
   headers, and projects returned values through fail-closed wire projectors
   (stripping all `server` columns). Returning `Error(...)` without `commit`
   rolls back open writes and discards pending synced row deltas and
   `Session.*!` cookie headers; returning `commit Error(...)` explicitly
   commits writes, streams deltas, and emits session headers before returning
   `Error(...)`. Traps, policy denials, and unhandled SQLite constraint errors
   always roll back cleanly (`409` on `UNIQUE`/foreign-key constraint conflict;
   `500` reports only Noon trap codes or `"internal error"`, never raw internal
   error messages).
5. Session changes emit a consolidated `Set-Cookie` header (plus
   `Clear-Site-Data: "cache", "storage"` on revoke over `--secure-cookies`)
   and set `session_changed: true` so the client wipes cached rows, derives,
   `client tag`s, and `client resource`s via `ClientStore.resetAll()`, rotates
   `client_id` (via `crypto.randomUUID`), and loads a fresh snapshot of its
   route.

## Idempotent mutations & `SAVEPOINT` recovery

Every mutation request carries `(client_id, mutation_id, schema_version)` and
runs `BEGIN IMMEDIATE`, the viewer statement (under the write lock, so session
revocation and viewer columns are read in the writing transaction), the
`noon_clients` row, `SAVEPOINT m_body`, the body, `RELEASE m_body`, the
`noon_clients` upsert, and `COMMIT`. The body fetches each entity or scope
parameter in one statement with its read check and every write check the body
applies to it:

1. A malformed envelope returns HTTP `400` (`bad_request`) and mismatched
   `schema_version` HTTP `409` (`schema_mismatch`), both without changes.
2. `mutation_id == last_mutation_id` returns the cached response from
   `noon_clients` (stored without `frames`, `viewer`, and `route`, keeping
   `result`) with `"idempotent":true,"resync":true`, without re-executing.
3. `mutation_id < last_mutation_id` returns
   `{"status":"ok","already_applied":true,"resync":true}`.
4. `mutation_id > last_mutation_id + 1` returns HTTP `409` (`out_of_order`) without changes.
5. `mutation_id == last_mutation_id + 1` checks the arguments, then runs the
   body inside `SAVEPOINT m_body`. If the arguments are rejected
   (`bad_request`, `400`, no body runs), a `read` check fails (`not_found`,
   `404`), or a write policy denies the change (`denied`, `403`), domain
   tables stay unchanged (`ROLLBACK TO m_body`) while `last_mutation_id` in
   `noon_clients` advances so subsequent mutations never stall. A trap in the
   body or in reply construction rolls back the whole transaction (the client
   row included) and returns HTTP `500` `{"status":"error","message":"<trap>"}`.

## Server rendering

- Each view lowers to a NIR template: static markup and holes in document
  order, plus a slot per dynamic part (text, attribute, class, `value`,
  `disabled`, region, list, child view, view-body binding) recording the
  sources it reads and their columns or fields.
- `renderRouteSSR` renders from the route load's slice rows through a
  `SliceReader` (rows by table in slice order, rows by id, the viewer, and
  server-computed counts); it builds no `ClientStore`. `query` declarations run
  their evaluator over the slice rows, with no sort when every route's slice
  of the source table is ordered like the query; `derive` declarations run
  their body; each query/derive instance is evaluated once per render. Client
  tags are empty, no server action is pending, and client resources hold their
  defaults.
- A view prints as string concatenation: each run of static markup (tags,
  folded class strings, literal text and attributes, escaped at compile time)
  is one string literal. Holes of type `Int`, `Float`, `Bool`, `Instant`,
  `OrderKey`, or a unit enum are not escaped; other holes pass through
  `escapeHtml`, and an interpolated string is split so only its non-literal
  string parts are escaped. Zero-parameter styles and parameterized styles
  with constant arguments fold into the markup; other parameterized styles
  index their class table.
- Every region (`if`, `if Pat =`, `match`) and every list (`.each`) ends with
  an empty comment `<!---->`, unless the region always renders exactly one
  element. Adjacent text (static text or a text hole next to another) is
  separated by an empty comment, so each text slot parses to its own node.
- A `TextArea` value is written with one extra line feed first when it
  starts with a line feed, and every CR as `&#13;` (`escapeTextarea`), so the
  HTML parser yields exactly the value. `Pre` emits one line feed immediately
  after `<pre>` in SSR and static HTML, matching HTML parsing and `SimDOM`'s
  leading-LF strip so a `Pre` starting with `\n` renders identically in SSR and
  client. `Select` emits the bare `selected` attribute on the first `<option>`
  whose `value` equals the bound `value:`, and an active `Dialog` emits
  `<dialog class="..." open aria-label="...">...</dialog>`.

## Client views

- The client prints each view template as a template table that one runtime
  walker (`runtime/client_view.mjs`) adopts, creates, and updates. Static
  subtrees (no slots, no handlers) are markup only: adoption steps over their
  nodes, and creation clones them from a template. Every slot has an
  evaluation function over its instance's scope and the list of what it
  reads: tables, derives, client tags (by the id of the row they are read
  on, when every read is), client resource fields, the viewer, pending
  actions, and the scope names and columns it reads. Every range (a view, a
  region branch, a list row) records what its whole subtree reads.
- On load, `mountRoute` walks the server-rendered body in template order
  with `firstChild`/`nextSibling`, binding each slot to its node and each
  region and list to its range. It creates no element and sets no attribute;
  a text hole whose value is empty gets an empty text node, the only
  mutation adoption makes. A node of the wrong type or tag is an adoption
  mismatch: the browser discards the route's nodes and creates them, and
  `noon drive` fails the step with
  `` adopt mismatch in `View` at body > main > div:nth-of-type(2) ``.
- `ClientStore` publishes changes per batch (a handler's synchronous part,
  one applied set of reply frames, one route load) and flushes them once.
  The flush visits only the ranges whose subtree reads a changed source or a
  changed scope name, and re-evaluates only the slots whose dependencies
  intersect the change: text slots set `data`, attribute, class, and
  `disabled` slots write when their value changes, and `value` slots write
  only when the element's current `.value` differs. A view-body binding or a
  child view's parameter that changes passes on the columns that changed, so
  a row update reaches only the slots that read those columns. A parameter
  that only handlers read is not stored: the handler evaluates the parent's
  argument when it runs.
- A region whose branch changes removes the old branch's nodes and creates
  the new branch. Lists are keyed by row id (or `key:`; by position for
  other values, disambiguating duplicate keys so repeated keys never orphan
  nodes): a new key is created before its successor's nodes, a removed
  key's nodes are removed, kept rows outside the longest run of rows already
  in order move with one `insertBefore` per top-level node, and a kept row
  whose item changed updates only its slots. A client tag change visits only
  the rows whose id it names when the row body reads that tag only on the
  row.
- `mountRoute` adds one listener per delegated event type (`click`, `input`,
  `change`, `submit`, `focusin`) to the route root and records each element's
  handlers in a map. The listener runs the handlers recorded on the path from
  the event target to the root, innermost first; `on_focus:` runs on `focusin`
  only at the focused element itself. A handler reads its instance's parameters,
  loop row, and bindings as they are when it runs. `Form` `on_submit:` prevents
  the default submission. `<a>` elements are excluded from static-markup folding
  and have their link kind (`"internal"`, `"internal_new_tab"`, or `"external"`)
  tracked in a `WeakMap` without adding DOM attributes. An internal `Link(to:)`
  without `new_tab:` ignores non-primary or modifier clicks (`ctrlKey`,
  `metaKey`, `shiftKey`, `altKey`), otherwise lets the browser navigate natively
  when no `on_click:` is present and `host.followLink?.(href)` returns `true`,
  or calls `ev.preventDefault()` synchronously, awaits any `on_click:`, and
  queues navigation (`goto`) unless `on_click:` already called `goto` or threw.
- **`<select>` selection sync and controlled snap-back:** On creation,
  adoption, `value:` updates, dynamic `.each` / `if` / `match` option updates,
  and after an `on_change:` handler finishes, the client synchronizes `<option>`
  `selected` attributes and `select.value` after child options are mounted or
  updated. Only the first matching `<option>` receives `selected` (adoption
  writes only when `hasAttribute("selected")` differs, preserving zero `domOps`
  on matching SSR markup), and if `on_change:` leaves bound state unchanged,
  `select.value` snaps back to the bound value.
- **Tree-shakable `<dialog>` hook:** `mountView` does not lexically reference
  dialog helpers; `src/emit/view.rs` passes a dialog runtime hook object into
  `mountView(..., hooks)` only when the program contains a `Dialog`, so
  programs without `Dialog` emit no dialog helpers, `.focus(` calls, or
  `activeElement` reads. On client creation, a `Dialog` saves
  `document.activeElement` (when focusable), attaches direct non-bubbling
  `cancel` and `close` listeners, inserts `<dialog>` without `open`, and runs
  `el.showModal()` in a post-mount pass after the subtree connects to
  `document`. On SSR adoption of `<dialog open>`, the hook removes `open`
  without firing `on_close` and promotes the dialog via `el.showModal()` in
  document order. Open modal dialogs form a top-layer stack in `showModal()`
  order: `cancel` calls `ev.preventDefault()` synchronously and runs `on_close`
  once on the topmost dialog when cancelable; non-cancelable closes run
  `on_close` once in the `close` listener and re-call `el.showModal()` if the
  dialog stays mounted. Surgical updates patch children and attributes in place
  without disturbing focus. On unmount (including `removeRange` running
  outgoing unmount cleanup before mounting an incoming region branch), the
  dialog removes its listeners, pops the modal stack, never fires `on_close`,
  and restores focus to the saved element if it is still connected, not inert,
  and focusable (otherwise `body`).
- **Tree-shakable `on_key` / `matchKeyBind` dispatch:** `src/emit/view.rs`
  passes a keybind hook into `mountView(..., hooks)` only when the program uses
  `on_key`, installing one `keydown` listener on `document` and removing it on
  `unmount`. Active `TNode::KeyBind` entries stay in the live mounted part tree
  in document order without emitting DOM nodes. On `keydown`,
  `matchKeyBind(openDialogs, active, ev, bindings)` evaluates the pure dispatch
  decision (mirroring `proofs/Noon/KeyBind.lean`): it returns no match when
  `ev.defaultPrevented`, `ev.isComposing`, or `ev.keyCode === 229`, or on
  `Escape` while a dialog is open; restricts eligible bindings to the topmost
  open dialog (or page scope when none is open); skips unmodified bindings
  (`!(ctrl || alt || meta)`) in text fields (`input`, `textarea`, `select`,
  `contenteditable`); skips bare `Enter` and `Space` on focused `button` or
  `a[href]`; matches unit keys by exact modifiers and `Key::Char` without
  comparing `ev.shiftKey`; and returns the first matching binding in document
  order. When a binding matches, the listener calls `ev.preventDefault()`
  synchronously before running its handler.
- Outside `Dialog` open/close focus handoff, no update calls `focus()`, reads
  `activeElement`, or rebuilds a node that still exists, so focus, selection,
  and composition stay on their node.
- A view instance created or adopted counts as one render.

## Client reactivity & `SimDOM`

`ClientStore` keeps each route slice's rows as a slice instance (one per slice
of the loaded route) and holds a row in its table while any instance holds
it. Route loads and reply frames apply in batches: `u` upserts rows by id,
`r` removes ids, `all` replaces an instance's rows, `n` sets a count, and
`viewer` replaces the viewer; table changes are computed from the resulting
rows and reach incremental `query` and `derive` nodes as row-level deltas
(unaffected downstream nodes do zero recomputations and emit zero deltas),
flushed once per batch. A `query` keeps its rows in a sorted array maintained
by binary search on its order (sort keys, then `id`): one search and one splice
per row change, never a full re-sort. The array changes in place, so a value
a handler read before an `await` holds the current rows after it. A `derive`
recomputes only when a query, derive, client tag, client resource, pending
action, or the viewer that its body reads changes. A `query` that loads as
`Query` slices reads only its slice rows (`[]`, or `None` for `.first()`,
when its key has no slice) and never evaluates its chain over store rows, so
`.offset` and `.limit` apply once, in SQL; a frame that changes the rows
updates its node in place and emits row deltas to keyed lists and
downstream derives like any query. SSR reads the same slice rows. Derives
stay cached across snapshots (an unchanged `refresh` recomputes nothing);
a derive with parameters is evicted least recently used once the cache
exceeds `maxDerives`, and one without parameters is never evicted. A session
change (`resetAll()`) drops every derive, and a navigation loads the new
page into a fresh store.

Each client has one request queue for mutations (`run`), server actions
(`call`), snapshot loads, and navigations (`goto`), served in issue order with
at most one request in flight. Mutation and server action envelopes carry
`path`, the client's current route path. `run` queues the mutation and returns
at once. A reply's frames apply when it arrives with nothing else queued;
otherwise they are held, and every held frame set applies in arrival order in
one batch when the queue drains. `call` resolves once its reply's frames have
applied (`Name.pending?()` is true until then) and is canceled when the action
fails. `goto` is a queue item: it runs after every earlier reply, discards held
frames, and cancels the calls waiting on them. A successful mutation or action
never triggers a snapshot load; `resync` and `session_changed` (after
`ClientStore.resetAll()`) queue one, which is skipped when a navigation is
queued behind it. `route: "not_found"` mounts the route's `when Route::NotFound`
block. `SimDOM` implements the same DOM
surface headlessly for `noon drive` and verifies `assert ssr_parity` against
fresh SSR HTML. Each client's `SimDOM` document counts the mutations the client
runtime makes, and the driver counts each client's requests, body bytes,
`Host.sql` statements, and view instances created or adopted per step (`stats`,
`assert <counter>`).
`SimDOM`'s HTML parser follows the browser parser where it changes text: CR
and CRLF become LF, one line feed right after `<textarea>` or `<pre>` is
dropped, and numeric character references are decoded. Its canonical
serialization omits comments.

`SimDOM` nodes keep their identity across updates: `insertBefore` of a
connected node moves it and counts as one operation, and a reference node that
is not a child of the parent is an error. `SimElement.tagName` returns
uppercase HTML tag names (selectors and `domPath` compare/emit lowercase), and
elements support `contains`, `querySelectorAll`, `isConnected`, `focus()`,
`removeEventListener`, `<input>`/`<textarea>` selection properties, `<select>`
selectedness and disabled gating, and `<dialog>` `open`/`showModal()`/`close()`
with a top-layer modal stack, inertness outside the topmost dialog, and user
activation tracking (`click`, `select`, `input`, and non-`Escape` keys grant
activation; a canceled `cancel` consumes it). `dispatchEvent(type, init)`
follows WHATWG dispatch: it snapshots the propagation path from target through
`body` to `document`, runs listeners on each node in registration order with an
inter-listener microtask checkpoint (`await Promise.resolve()`), honors
`stopPropagation()` and `cancelable`/`preventDefault()`, runs the default
action if not prevented, and resolves to
`{ event, defaultPrevented, handlersSettled }` so `driver.mjs` can drain
`ClientSession`'s FIFO request queue deterministically (preserving
`hold`/`release`). `document.activeElement` falls back to `body` whenever the
focused element disconnects, becomes inert, becomes disabled, or (`<a>`) loses
`href`; `focus()` on an already-focused element is a no-op, and otherwise
updates `activeElement` and dispatches non-bubbling `focus` followed by
bubbling `focusin`. Each `connect`, `navigate`, or redirect calls `unmount()`
on the previous route and creates a fresh simulated document.
