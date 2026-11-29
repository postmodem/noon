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
- `GET <route>` runs hoisted route guards and shredded SQL slices inside one
  read transaction. With `Accept: application/vnd.noon+json`, it returns the
  snapshot JSON (`200` or `404`). Otherwise it renders SSR HTML with
  XSS-escaped `<script id="__noon_init" type="application/json">` (`<`, `>`,
  `&`, `\u2028`, `\u2029` escaped as Unicode sequences) and hydrates with
  `/_noon/client.mjs`.
- Missing and unauthorized route loads both return `404` (`not_found`) so
  protected routes do not leak row existence.
- `POST /_noon/mutate` enforces `Content-Type: application/json`,
  `X-Noon-Request: 1`, and exact `Origin`/`Host` matching when `Origin` is
  present. Sessions authenticate via `Cookie: noon_session=<token>`, looked up
  by `SHA-256(token)` in `noon_sessions`.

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
