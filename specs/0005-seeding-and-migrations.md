# 0005 — First-class seeding and safe database migrations

- **Status:** implemented
- **Depends on:** `0004-server-actions-and-auth.md`

## Goal

Bring database schema evolution and database seeding into the Noon language and
compiler—with static verification, explicit risk classification, fail-closed
operational safety, and full determinism across SQLite, the CLI, `noon plan`,
and `noon drive`:

1. **Compiler-verified dialect-free migrations (`migrations/`):**
   Keep `.12pm` as the single declarative source of truth for the current
   schema while expressing schema transitions as explicit, versioned,
   dialect-free `.12pm` migration files in a sibling `migrations/` directory
   (`0001_<name>.12pm`, `0002_<name>.12pm`, …). `noon check` symbolically folds
   the migration chain from the empty schema $S_0 \xrightarrow{M_1} \dots
   \xrightarrow{M_k} S_k$ in Rust (with zero shadow database) and proves
   $S_k \equiv S_{\text{program}}$. Apps without a `migrations/` directory
   continue to run in direct mode with zero migration boilerplate.
2. **Typed data transforms (`fill:` / `using:`) and server-authority `backfill` blocks:**
   Migrations control *how* existing data transforms during evolution using both
   inline typed `fill:` / `using:` expressions (lowered to SQL inside atomic
   12-step table rebuilds) and optional server-authority `backfill ... end`
   blocks typechecked and emitted against the intermediate schema $S_i$ at that
   step and executed deterministically through `Host`.
3. **Fail-closed migration runtime, SQLite 12-step rebuilds, and automatic backups:**
   Store unit `enum` columns as variant-name `TEXT CHECK(col IN (...))` and
   compute `schema_version` from a declaration-order-independent canonical
   schema descriptor (including `synced`/`server` tiers, `stamped`, and sorted
   enum variants). Track applied history and environment tags in
   `noon_migrations` and `noon_meta`. Execute SQLite's exact 12-step rebuild
   safely (`PRAGMA foreign_keys = OFF` outside `BEGIN IMMEDIATE`, `CREATE
   __noon_new_X` → `INSERT` → `DROP X` → `RENAME`, mandatory `PRAGMA
   foreign_key_check`), classify every step as `safe`, `risky`, or
   `destructive`, gate destructive migrations behind `--allow-destructive`,
   take automatic WAL-safe `VACUUM INTO` snapshots before rebuilds or drops on
   populated databases, and fail closed on `noon run` when a populated database
   has pending migrations, checksum mismatches, or live structural drift.
4. **First-class deterministic seeding (`seed` and `bootstrap seed`):**
   Replace ad-hoc raw SQL setup with compiler-checked `seed Name` (dev/test-only
   by default, refused on `prod`-tagged databases or `--env prod`) and
   `bootstrap seed Name` (production-eligible, statically forbidding
   `Password.hash`, `.despawn`, and calls to dev/test seeds). Provide
   handle-returning idempotent `ensure Table(by: unique_index | id, ...)`,
   deterministic table-scoped `Id.named("...")` (RFC 4122 UUIDv5), acyclic
   `apply SubSeed` composition with whole-DAG crypto-before-write checking,
   strict decoupling from `noon migrate`, and deterministic `noon seed` /
   `noon drive` (`run_seed ... as alias` with `$alias.field` bindings)
   execution.

After this spec, seeding and schema evolution are first-class, compiler-checked
artifacts alongside the application schema:

```ruby
# examples/screenplay.12pm (excerpt)
seed DemoUsers -> (alice: User, bob: User)
  alice_hash = Password.hash("alice-dev-pass")
  bob_hash = Password.hash("bob-dev-pass")

  alice = ensure User(
    by: by_email,
    email: "alice@example.com",
    display_name: "Alice",
    password_hash: alice_hash,
  )
  bob = ensure User(
    by: by_email,
    email: "bob@example.com",
    display_name: "Bob",
    password_hash: bob_hash,
  )
  (alice: alice, bob: bob)
end

seed DemoScreenplay -> (
  alice: User,
  bob: User,
  script: Screenplay,
  b1: Block,
  b2: Block,
)
  users = apply DemoUsers

  script = ensure Screenplay(
    by: id,
    id: Id.named("high-noon"),
    title: "High Noon",
  )
  ensure Membership(
    by: by_script_user,
    screenplay: script,
    user: users.alice,
    role: Role::Owner,
  )
  ensure Membership(
    by: by_script_user,
    screenplay: script,
    user: users.bob,
    role: Role::Reader,
  )

  k1 = OrderKey.first
  k2 = OrderKey.after(k1)
  b1 = ensure Block(
    by: id,
    id: Id.named("b1"),
    scope: script,
    order_key: k1,
    kind: BlockKind::SceneHeading,
    text: "INT. CAFE - DAY",
  )
  b2 = ensure Block(
    by: id,
    id: Id.named("b2"),
    scope: script,
    order_key: k2,
    kind: BlockKind::Action,
    text: "Rain taps the window.",
  )
  b1.add(BeatNote(summary: "Opening atmosphere"))

  (alice: users.alice, bob: users.bob, script: script, b1: b1, b2: b2)
end
```

```ruby
# migrations/0002_rename_block_text_and_add_archived.12pm
migration 0002, name: "rename_block_text_and_add_archived"
  rename_column Block.text, to: body
  add_column Screenplay.archived: Bool = false, fill: false
end
```

```text
# examples/screenplay.drive (excerpt)
seed 12
clock 1700000000000

run_seed DemoScreenplay as demo

client alice as $demo.alice
client bob as $demo.bob
client anon as public

action anon Login {"email":"alice@example.com","password":"alice-dev-pass"}
action anon Logout
connect anon /scripts/$demo.script
```

## How this serves the principles

- **The domain is in the language:** Schema evolution and database seeding are
  first-class constructs checked by `noon check`. The compiler proves that the
  migration chain builds the declared schema, validates every backfill and seed
  against real table/enum/column types, and prevents accidental dev-credential
  seeding in production.
- **Agents write, people review:** A reviewer reads the current schema in one
  `.12pm` file, audits each historical transition in its own immutable file
  under `migrations/`, and inspects all risk classes, table rebuilds, and seed
  entry points in `noon plan`. Ambiguous diffs (rename vs. drop+add) are never
  guessed silently.
- **Built in broad daylight:** Unit enums store human-readable variant names in
  SQLite (`'Owner'`, `'SceneHeading'`), `schema_version` reflects tier and
  `stamped` boundary changes, `noon migrate plan` prints exact generated SQLite
  DDL and risk classes before execution, and `noon seed` never runs implicitly
  during migrations or over HTTP.
- **Observable and repeatable:** Seeds and migrations execute through the
  6-interface `Host` boundary (`sql`, `clock`, `rng`, `crypto`). Both `noon
  drive` and `noon migrate` / `noon seed` run the exact same compiled code, with
  deterministic UUIDv7, UUIDv5 (`Id.named`), virtual clocks, and fast simulation
  `scrypt` in `noon drive`.
- **Errors teach:** Schema divergence, ambiguous diffs, checksum tampering,
  live drift, missing `--allow-destructive`, and `bootstrap seed` violations
  each emit a one-line actionable diagnostic naming the exact fix.
- **Grown by building things in it:** `examples/screenplay.12pm` and
  `examples/screenplay.drive` eliminate every raw `sql INSERT`, fake password
  placeholder, leaked `_scope` column, and raw enum integer, while real
  multi-version migrations are verified end-to-end in `noon drive`.

## Foundational vs. deferrable choices

### Foundational (locked in by this spec)

- **Dialect-free versioned migration files in `migrations/` (`NNNN_<name>.12pm`)**
  folded statically from $S_0$ to $S_{\text{program}}$ by `noon check`, with
  zero migrations required when no `migrations/` directory exists.
- **Unit `enum` storage as `TEXT CHECK(col IN (...))` with sorted variant names**
  and **declaration-order-independent semantic `schema_version`** covering
  table/column/index structure, `synced`/`server` tiers, `stamped`, and sorted
  enum variants.
- **Reserved `Noon*` / `noon_*` and `Sqlite*` / `sqlite_*` SQL namespaces** and
  persistent `noon_meta` and `noon_migrations` system tables.
- **Fail-closed operational contract:** `noon run` never auto-migrates a
  populated database; destructive migrations require `--allow-destructive`;
  forward-only history with automatic `VACUUM INTO` snapshots before rebuilds
  or drops on populated databases; `noon migrate` never auto-runs seeds.
- **Two fail-closed seed profiles (`seed` vs. `bootstrap seed`)** using zero
  new hard keywords, plus handle-returning `ensure`, table-scoped `Id.named`,
  acyclic `apply` composition, and `.drive` `run_seed ... as alias` with
  `$alias.field` bindings.

### Deferrable (out of scope for this spec)

- PostgreSQL backend DDL lowering (`CREATE INDEX CONCURRENTLY`, `NOT VALID` +
  `VALIDATE CONSTRAINT`, `lock_timeout`).
- Multi-file application modules (beyond the sibling `migrations/` directory).
- Stage 3 offline client mutation `upcast` lenses and `min_schema_version`
  negotiation.
- Dead-code stripping of non-bootstrap seeds via a separate `noon build --prod`
  flag (runtime refusal via `noon_meta.env == 'prod'` and `--env prod` enforces
  the safety boundary today).
- Automatic batched/throttled online backfills for multi-million-row rolling
  deployments.

## What this spec must not preclude

1. **PostgreSQL backend (`src/rir.rs`):** Migration files contain zero SQLite
   syntax (`STRICT`, `PRAGMA`, `INTEGER` booleans, `rowid`, `sqlite_schema`).
   Each migration is compiled as an ordered sequence of logical steps so a
   future PostgreSQL emitter can run `CREATE INDEX CONCURRENTLY` outside a
   transaction and split constraint creation into `NOT VALID` + `VALIDATE
   CONSTRAINT` without changing user-authored `.12pm` migration files.
   `noon_meta` and `noon_migrations` use only `TEXT` and 53-bit `INTEGER`
   columns.
2. **Stage 3 offline sync & mutation `upcast`:** Versioned migration identifiers
   (`0001`, `0002`, …), semantic `schema_version`, and `noon_migrations`
   preserve a clean anchor for future `min_schema_version` checks and offline
   mutation upcasters.
3. **Production bundle stripping (`noon build --prod`):** Because `seed` and
   `bootstrap seed` are distinct AST/TIR declarations with an acyclic call
   graph where `bootstrap seed` can never reference a dev/test `seed`, a future
   `--prod` build flag can omit dev/test seeds from the emitted bundle cleanly.
4. **Multi-file modules:** Auto-discovering `migrations/` beside the entry
   `.12pm` file (or via `--migrations DIR`) composes naturally with a future
   project manifest or module graph without introducing ad-hoc `import` syntax.
5. **Non-interactive agent and CI workflows:** Every `noon migrate` and
   `noon seed` subcommand is strictly non-interactive (zero TTY prompts),
   supports `--json` structured output, and fails fast with exact CLI flags
   when human/agent disambiguation is required.

---

## 1. Schema representation, system tables, and SQLite hardening

### 1.1 Unit `enum` storage (`TEXT` variant names)

Unit `enum` columns lower to `TEXT` with a lexicographically sorted `CHECK`
constraint:

```sql
role TEXT NOT NULL CHECK(role IN ('Editor', 'Owner', 'Reader'))
```

- **Lexicographic sort invariant:** Variant names inside `CHECK(<col> IN (...))`
  are sorted in ASCII code-point order (Rust `str::cmp`), regardless of
  declaration order in `.12pm`. Reordering variants in `enum Role ... end`
  produces byte-for-byte identical DDL and `schema_version`, requiring zero
  migration and zero table rebuild.
- **Runtime and wire representation:** Unit enum values are represented in JS,
  SQLite bindings, SSR `__noon_init`, JSON snapshots, mutation arguments,
  `server action` arguments/returns, and `noon drive` JSON payloads as their
  exact `PascalCase` variant name string (e.g., `"Owner"`, `"SceneHeading"`).
  Wire validators check `typeof v === "string" && spec.variants.includes(v)`.
- **Ordering:** `ORDER BY` on a unit `enum` column emits `COLLATE BINARY`
  (adding unit `Ty::Enum(_)` to `is_string_col` in `src/rir.rs`), ordering
  lexicographically by variant name consistently across SQLite and PostgreSQL
  `TEXT`. Relational `<`/`<=`/`>`/`>=` operators remain disallowed on enum
  values.

### 1.2 Semantic `schema_version`

`schema_version` is the first 16 lowercase hexadecimal characters of `SHA-256`
over a canonical UTF-8 descriptor built exclusively from the compiled schema in
**declaration-order-independent canonical sorted order**:

- All declared SQL-backed items grouped by kind (`scope`, global `entity`,
  scoped `entity`, `component`, `synced tag`) and sorted lexicographically by
  `sql_table_name` within each group, recording:
  - Kind, `PascalCase` name, `sql_table_name`, tier (`Synced` | `Server`), and
    parent scope or target `sql_table_name`;
  - Every column sorted lexicographically by column name: name, canonical type
    (for unit enums: enum name plus lexicographically sorted variant names),
    `Option` flag, and `ColumnModifier` (`None` | `Server` | `Stamped`);
  - Every index sorted lexicographically by index name: `unique` flag, name,
    and ordered resolved SQL column list (preserving composite column order
    within each index);
- Declared `auth` entity `sql_table_name` (if present).

Consequences:
- Because `schema_version` hashes the canonical sorted descriptor rather than
  declaration-ordered DDL text, reordering tables, columns, indexes, or enum
  variants in `.12pm` leaves `schema_version` byte-identical, and
  $S_k \equiv S_{\text{program}}$ mathematically guarantees
  `M_k.target_schema_version === app.schemaVersion`.
- Toggling a column or table between `synced` and `server`, toggling `stamped`,
  adding/removing/renaming a unit `enum` variant, or changing any table/column/
  index/auth declaration changes `schema_version` and triggers HTTP `409
  schema_mismatch` for stale clients.
- Adding/editing `seed` declarations or editing views/styles/policies leaves
  `schema_version` unchanged.
- `noon_meta` and `noon_migrations` are excluded from the `schema_version`
  input so migration-ledger housekeeping never alters domain `schema_version`.

### 1.3 Reserved system namespaces and system tables

The typechecker—and migration `create_*`/`rename_table` checks—reject any
user-declared `scope`, `entity`, `component`, or `tag` whose `sql_table_name`
is `noon`, starts with `noon_`, is `sqlite`, or starts with `sqlite_` (e.g.,
`NoonClients`, `NoonMeta`, `SqliteSequence`):

```text
table name `NoonMigrations` is reserved for system tables
```

System tables (all `STRICT`, using only `TEXT` and 53-bit `INTEGER`):

1. **`noon_clients`** (existing, unchanged schema):
   On any successful migration execution, the migration runner executes
   `DELETE FROM noon_clients;` inside the migration transaction so cached
   mutation responses from older wire shapes cannot persist across schema
   upgrades.
2. **`noon_sessions`** (existing, emitted iff `auth <User>` is declared).
3. **`noon_meta`**:
   ```sql
   CREATE TABLE IF NOT EXISTS noon_meta (
     key TEXT PRIMARY KEY,
     value TEXT NOT NULL
   ) STRICT;
   ```
   Canonical keys:
   - `env`: `"dev"` or `"prod"`. Set when a brand-new database is initialized
     (`"dev"` by default, or `"prod"` when initialized with `--env prod`). Once
     set to `"prod"`, `env` is immutable: any command passing `--env dev` or
     attempting to run a dev/test `seed` against a `"prod"`-tagged database
     fails immediately. A `"dev"`-tagged database may be promoted to `"prod"`
     only when `--env prod` is explicitly passed to `noon migrate up` (never
     downgraded from `"prod"` to `"dev"`).
   - `schema_version`: latest verified Noon `schema_version` present in the
     database.
   - `mode`: `"direct"` (initialized directly from `.12pm` without
     `migrations/`) or `"migrated"` (managed by `migrations/`).
4. **`noon_migrations`**:
   ```sql
   CREATE TABLE IF NOT EXISTS noon_migrations (
     version TEXT PRIMARY KEY,
     name TEXT NOT NULL,
     checksum TEXT NOT NULL,
     target_schema_version TEXT NOT NULL,
     applied_at INTEGER NOT NULL CHECK(applied_at >= -9007199254740991 AND applied_at <= 9007199254740991),
     status TEXT NOT NULL CHECK(status IN ('applied', 'failed'))
   ) STRICT;
   ```
   On SQLite, every migration executes atomically inside `BEGIN IMMEDIATE ...
   COMMIT`; if any step or `PRAGMA foreign_key_check` fails, the transaction
   rolls back cleanly and `noon_migrations` is left unchanged so the issue can
   be resolved and retried. The `'failed'` status value in `noon_migrations` is
   reserved for future non-transactional DDL backends (e.g., PostgreSQL
   `CREATE INDEX CONCURRENTLY`) and causes pre-flight verification (§2.5.1) to
   fail closed if ever present in the ledger.

`noon emit-sql` continues to print domain DDL (including `noon_clients` and
`noon_sessions`) followed by route slice SQL, keeping `schema.sql` focused on
the application schema. The runtime bootstrap helper in `server_host.mjs`
creates `noon_meta`, `noon_migrations`, and `noon_clients`
(`CREATE TABLE IF NOT EXISTS ... STRICT;`) before running any migration or
direct-mode DDL. `noon_sessions` (along with `idx_noon_sessions_user_id` and
`idx_noon_sessions_expires_at`) is created by `set_auth` and dropped by
`drop_auth` in migrated mode (or created by `app.ddl` in direct mode).

### 1.4 SQLite connection PRAGMAs

`createSqliteHost` sets the following PRAGMAs on every connection before
executing any SQL:

```sql
PRAGMA foreign_keys = ON;
PRAGMA busy_timeout = 5000;
```

And for every file-backed database (`dbPath !== ":memory:" && dbPath !== ""`):

```sql
PRAGMA journal_mode = WAL;
PRAGMA synchronous = NORMAL;
```

Setting `busy_timeout = 5000` ensures concurrent readers/writers and CLI
commands serialize cleanly under `BEGIN IMMEDIATE` instead of failing
immediately with `SQLITE_BUSY`.

---

## 2. Versioned dialect-free migrations (`migrations/`)

### 2.1 Lexical rules and directory discovery

Zero new hard keywords are added to `src/lexer.rs`. `migration` is a contextual
top-level starter valid only in migration files; step keywords (`create_enum`,
`drop_enum`, `add_enum_variant`, `rename_enum_variant`, `drop_enum_variant`,
`create_scope`, `create_entity`, `create_component`, `create_tag`, `drop_scope`,
`drop_entity`, `drop_component`, `drop_tag`, `rename_table`, `change_tier`,
`add_column`, `drop_column`, `rename_column`, `alter_column`,
`change_column_modifier`, `add_index`, `add_unique_index`, `drop_index`,
`set_auth`, `drop_auth`, `backfill`) are contextual keywords recognized only
inside a `migration ... end` body.

**Discovery rules:**
- If `--migrations DIR` is passed on the CLI (`check`, `plan`, `build`, `run`,
  `drive`, `seed`, `migrate`), the compiler loads migrations from `DIR`. If
  `DIR` does not exist (except for `noon migrate create`, which creates `DIR`
  on demand), compilation fails with an error.
- If `--migrations` is omitted, the compiler checks for a sibling directory
  `<dir_of_app_file>/migrations`. If that directory exists, migrations are
  loaded from it; otherwise the program runs in **direct mode** (zero
  migrations).
- Inside the migrations directory, every `.12pm` file MUST match
  `^([0-9]{4})_([a-z][a-z0-9_]*)\.12pm$` with version in `0001..=9999` (`0000`
  is rejected). Any non-matching `.12pm` file or duplicate 4-digit version
  prefix (e.g., `0003_a.12pm` and `0003_b.12pm` after a branch merge) is a
  compile error.
- Files are sorted strictly by their 4-digit numeric version (`0001` < `0002` <
  …). Strictly increasing version numbers with no duplicates are required across
  `0001..=9999`; gaps (e.g., after squashing) are allowed without warnings,
  while `noon migrate create` always picks `max_version + 1` zero-padded to 4
  digits (failing cleanly if `max_version == 9999`).
- Every migration file must contain exactly one top-level `migration` block
  whose declared version token lexes as a decimal `Int` whose exact raw source
  slice at `tok.span` is the 4-digit ASCII string matching the filename prefix
  (rejecting `2`, `00_02`, `0x02`, and `0000`), and whose `name:` static string
  literal matches the filename's `<name>` slug verbatim:
  ```ruby
  migration 0002, name: "rename_block_text_and_add_archived"
    ...
  end
  ```
- **Canonical checksum:** `SHA-256` (64 lowercase hex chars) of the file's
  UTF-8 bytes after normalizing `\r\n` to `\n`.

### 2.2 Closed schema-operator algebra

Every persistent schema construct in Noon (`enum`, `scope`, `synced`/`server`
`entity`, `synced`/`server` `component`, `synced tag`, columns, modifiers,
indexes, `auth`) is evolved through an explicit, closed set of dialect-free
operators:

| Operator | Syntax | Risk class | SQLite rebuild? |
|---|---|---|---|
| Create unit enum | `create_enum Name ... end` | `safe` | No |
| Drop unit enum | `drop_enum Name` | `destructive` | No |
| Add enum variant | `add_enum_variant Enum::Variant` | `safe` | Yes (tables using `Enum`) |
| Rename enum variant | `rename_enum_variant Enum::Old, to: New` | `risky` | Yes (tables using `Enum`) |
| Drop enum variant | `drop_enum_variant Enum::Old[, map_to: Enum::New]` | `destructive` | Yes (tables using `Enum`) |
| Create scope | `create_scope Name ... end` | `safe` | No |
| Create entity | `create_entity (synced \| server) Name[, in: Scope] ... end` | `safe` | No |
| Create component | `create_component (synced \| server) Name, on: Target ... end` | `safe` | No |
| Create synced tag | `create_tag synced Name, on: Target` | `safe` | No |
| Drop table | `drop_scope Name` / `drop_entity Name` / `drop_component Name` / `drop_tag Name` | `destructive` | No |
| Rename table | `rename_table Old, to: New` | `risky` | No (`ALTER TABLE RENAME TO` + index recreate) |
| Change table tier | `change_tier Name, to: synced \| server` | `risky` | No (wire/security change) |
| Add column | `add_column Table.[server\|stamped ]col: Type [= default][, fill: expr \| \|r\| expr]` | `safe` (nullable/const fill) / `risky` (row expr fill or FK) | No if `Option<T>` non-FK (with `UPDATE` if non-`None` `fill:`); Yes if `NOT NULL`, `stamped`, or FK |
| Drop column | `drop_column Table.col` | `destructive` | Yes if FK or `CHECK`-constrained (`Int`/`Instant`/`Bool`/`Enum`/`Scope`/`Entity`); else `ALTER TABLE DROP COLUMN` |
| Rename column | `rename_column Table.old, to: new` | `risky` | No (`ALTER TABLE RENAME COLUMN`) |
| Alter column | `alter_column Table.col: NewType [= default][, using: \|r\| expr]` | `safe` (`T -> Option<T>`) / `risky` (`Option<T> -> T`, type conversion) | Yes |
| Change column modifier | `change_column_modifier Table.col, to: synced \| server \| stamped` | `risky` | No (wire/security change) |
| Add index | `add_index Table.name(c1, c2)` | `safe` | No |
| Add unique index | `add_unique_index Table.name(c1, c2)` | `risky` | No (fails atomically on duplicates) |
| Drop index | `drop_index Table.name` | `safe` | No |
| Set auth entity | `set_auth UserEntity` | `safe` | No (`CREATE TABLE noon_sessions`) |
| Drop auth | `drop_auth` | `destructive` | No (`DROP TABLE noon_sessions`) |
| Imperative data backfill | `backfill ... end` | `risky` | No (data transform via `Host`) |

Renaming a column-backed enum type is expressed explicitly via `create_enum
New ... end` + `alter_column` + `drop_enum Old`.

**Operator rules and preconditions:**

1. **`create_enum`, `create_scope`, `create_entity`, `create_component`, `create_tag`:**
   Use the exact same body syntax and validation rules as top-level `.12pm`
   declarations (variants, columns with optional `server`/`stamped` and
   `= default`, `index`, `unique index`, reserved `Noon*`/`Sqlite*` table name
   rejection, and reserved column names `id`, `scope`, `_scope`, and
   `entity_id` on components). Inside `create_entity` and `create_component`,
   `synced` or `server` is required (matching `.12pm`). `client tag` and
   `client resource` have no SQL tables and do not appear in migrations.
2. **`drop_enum Name`:** Requires that no column in the current intermediate
   schema $S_i$ has type `Name` or `Option<Name>`.
3. **`add_enum_variant`, `rename_enum_variant`, `drop_enum_variant`:**
   - For `drop_enum_variant Enum::Old[, map_to: Enum::New]`: if any table in
     $S_i$ has a column of type `Enum` or `Option<Enum>`, `map_to: Enum::New`
     (naming a distinct remaining variant of `Enum`) is **required**; the
     rebuild maps `'Old'` to `'New'` before tightening the `CHECK` constraint.
     If no column in $S_i$ uses `Enum`, `map_to:` may be omitted.
   - When an enum operation affects multiple tables, tables are rebuilt in
     canonical sorted `sql_table_name` order; if a table has multiple columns
     of that enum, all affected columns are mapped and constrained in a single
     12-step rebuild of that table.
4. **`drop_scope` / `drop_entity` / `drop_component` / `drop_tag`:**
   Requires that no other table in $S_i$ references the dropped table via
   `in: Scope`, `on: Target`, an entity/scope-typed column, or `auth`. Drop
   dependents first in the same or an earlier migration.
5. **`rename_table Old, to: New`:**
   `Old` must exist as a `scope`, `entity`, `component`, or `tag`; `New` must
   not already exist, must not equal `Old`, and must satisfy the reserved
   `Noon*`/`Sqlite*` rule. Updates all references in $S_i$ (child `in: Scope`,
   component/tag `on: Target`, entity/scope-typed columns, `auth`, and index
   prefixes). On SQLite, after `ALTER TABLE <old> RENAME TO <new>;` (which
   automatically rewrites child `REFERENCES` clauses on SQLite ≥ 3.26), the
   executor recreates every index on the table—including the automatic
   `idx_<old>__scope` index on scoped entities—via `DROP INDEX idx_<old>_<n>;
   CREATE [UNIQUE] INDEX idx_<new>_<n> ON <new>(...);`.
6. **`add_column Table.[server|stamped ]col: Type [= default][, fill: ...]`:**
   - Rejected on `synced tag`s and for reserved column names (`id`, `scope`,
     `_scope`, and `entity_id` on components).
   - Parser disambiguation matches `parse_column_decl`: `server` or `stamped`
     after `Table.` is parsed as a column modifier only when not immediately
     followed by `:` (so `add_column Config.server: String, fill: "us"` remains
     valid for a column literally named `server`).
   - `server` and `stamped` modifiers are rejected on `server` tables.
   - If `Type` is `Option<T>`: `fill:` is optional (omitted defaults to
     `None`). When `Type` is `Option<T>` non-FK with an omitted or `None`
     `fill:`, SQLite executes fast `ALTER TABLE <tbl> ADD COLUMN <col> <TYPE>`
     without a table rebuild; when a non-`None` `fill:` is supplied on an
     `Option<T>` non-FK column, SQLite executes `ALTER TABLE <tbl> ADD COLUMN
     <col> <TYPE>;` followed by `UPDATE <tbl> SET <col> = <fill_sql>;` inside
     the same transaction (`safe` for constant fill, `risky` for row-expression
     fill).
   - If modifier is `stamped`: `Type` must be non-`Option` `Instant`,
     `= default` is forbidden (matching `.12pm`), and `fill:` is optional
     (when omitted, the 12-step rebuild fills existing rows via a bound SQL `?`
     parameter set to `__host.clock.now()`—never SQLite wall-clock
     `unixepoch()`—and `noon migrate plan` prints `? /* host.clock.now() */`).
   - If `Type` is non-`Option` and modifier is not `stamped`: `fill:` is
     **mandatory** (even if `= default` is written on the column, `fill:` must
     be explicit so the migration file states the backfill value in plain sight;
     `noon migrate create` populates `fill:` from `= default` automatically).
   - `fill:` accepts either a pure expression (`fill: false`,
     `fill: Role::Reader`, `fill: 0`) or a single-parameter row lambda
     (`fill: |r| r.title.trim.to_lower`) parsed as a single Noon expression
     bound to the pre-step table row shape in $S_{i-1}$.
7. **`drop_column Table.col`:**
   Rejected on `synced tag`s and for reserved columns (`id`, `_scope`,
   `entity_id`). Requires that no index on `Table` in $S_i$ still references
   `col` (drop the index first).
8. **`rename_column Table.old, to: new`:**
   Rejected on `synced tag`s and for reserved column names (`id`, `scope`,
   `_scope`, `entity_id`). Updates column references in all indexes on `Table`
   in $S_i$.
9. **`alter_column Table.col: NewType [= default][, using: |r| expr]`:**
   - Rejected on `synced tag`s and for reserved columns.
   - Rejects no-op alterations where `NewType` equals the existing type and
     rejects changing a `stamped` column to any type other than non-`Option`
     `Instant` (remove `stamped` via `change_column_modifier` first).
   - Widening `T -> Option<T>`: `using:` is optional (identity if omitted).
   - Narrowing `Option<T> -> T`, changing between `Int`/`Float`/`String`/`Bool`/
     `Instant`/`OrderKey`/enum/entity types: `using:` is **required**.
   - `using: |r| expr` binds `r` to the pre-step table row in $S_{i-1}$ and
     must evaluate to `NewType`.
   - Clears any prior `= default` on `col` in $S_i$ unless a new `= default`
     (checked in `ContextKind::Const` against `NewType`) is provided.
10. **`change_tier` and `change_column_modifier`:**
    - `change_tier Name, to: synced | server` applies only to `entity` or
      `component`. Moving a `server` table or `server` column to `synced` is
      flagged in `noon plan` and `noon migrate plan` with an explicit
      `exposes server data to clients` warning.
    - `change_tier Name, to: server` fails if `Name` is the active `auth`
      entity (run `drop_auth` first), is a scoped entity (`in: Scope`), is
      targeted by any `synced component` or `synced tag`, or has any `server`
      or `stamped` column modifiers (clear them via `change_column_modifier`
      first).
    - `change_tier Comp, to: synced` fails if `Comp` targets a `server entity`.
    - `change_column_modifier Table.col, to: synced | server | stamped` fails on
      `server` tables and `synced tag`s; `to: stamped` requires `col` to have
      non-`Option` type `Instant` and no `= default`.
11. **`add_index`, `add_unique_index`, `drop_index`:**
    - `add_index` and `add_unique_index` follow the exact same column-
      resolution and scoped `_scope`-prepending rules as `.12pm` table
      declarations (permitting `scope` and `id` in the column list), and are
      rejected on `synced tag`s.
    - `drop_index Table.name` requires `name` to exist on `Table` in $S_{i-1}$.
12. **`set_auth UserEntity` / `drop_auth`:**
    - `set_auth UserEntity` requires `UserEntity` to be an existing global
      `synced entity` (matching Spec 0004 §4.1) and no active `auth` target in
      $S_{i-1}$.
    - `drop_auth` requires an active `auth` target in $S_{i-1}$ and drops
      `noon_sessions` (and its two indexes).
13. **`backfill ... end`:**
    - Typechecked in `ContextKind::MigrationBackfill` against the exact
      intermediate schema $S_i$ at that step (tables, columns, modifiers,
      `= default` expressions, indexes, and unit enums existing in $S_i$), and
      emitted using $S_i$'s own column, default, and `__BOOL_COLS` metadata
      (never $S_{\text{program}}$'s).
    - Server authority: allows `Table.all`, `Table.in`, `Table.where`,
      `Table.get`, `Table.get!`, `row.has?(Tag)`, `row.get(Component)`, full
      relational combinators (`.where`, `.join`, `.order`, `.limit`, `.select`,
      `.first`, `.any?`), `spawn`, `ensure`, `.update`, `.despawn`,
      `.add(Comp/Tag)`, `.remove(Comp/Tag)`, `Id.new`, `Id.named`,
      `Instant.now`, `OrderKey.*`, `while`, `.each`, and `Password.hash`.
    - May call top-level pure `def`s and reference `UPPER_CASE` constants from
      the application `.12pm` file **only when** their parameter/return/value
      types and bodies do not reference any schema table (`scope`, `entity`,
      `component`, `tag`, `Id<T>`) or column-backed unit `enum` (guaranteeing
      schema-version independence). Referencing a schema-dependent `def` or
      constant inside `backfill` is a compile error with a hint to inline the
      logic against $S_i$.
    - Forbids `Viewer.current`, `Session.*`, `Password.verify`, `apply` (seeds
      cannot be invoked from migrations—keeping migrations immutable and
      independent of current seed code), `query`, `derive`, and all `client`
      constructs.
    - **No `.despawn` in rebuild migrations:** If a migration contains any step
      requiring a 12-step SQLite table rebuild (where `PRAGMA foreign_keys =
      OFF` is active for the transaction), any `backfill` block in that same
      migration is statically forbidden from calling `.despawn` (because SQLite
      skips `ON DELETE CASCADE` while `foreign_keys = OFF`):
      ```text
      cannot call `.despawn` inside `backfill` in a migration that rebuilds tables
        hint: move the `backfill` into a separate migration where `PRAGMA foreign_keys = ON`
      ```
    - **Transaction & crypto-before-write rule:**
      - A `backfill` block that does **not** call `Password.hash` runs
        synchronously inside the migration's `BEGIN IMMEDIATE` transaction
        (atomic with all surrounding DDL steps in that migration).
      - A `backfill` block that **does** call `Password.hash` must satisfy Spec
        0004's static crypto-before-write rule (every `Password.hash` call must
        precede any DB write on all control-flow paths) **and** must be the
        **only step** in its migration file (no DDL steps or other `backfill`
        blocks before or after it). At runtime, its `Password.hash` calls await
        before the first write opens `BEGIN IMMEDIATE` via `ensureTx()`, and
        the ledger, metadata, and `noon_clients` updates commit in that same
        transaction. Combining DDL and a `Password.hash`-calling `backfill` in
        one migration is a compile error:
        ```text
        `backfill` calling `Password.hash` must be the only step in its migration
          hint: split schema DDL and password-hashing backfill into sequential migrations
        ```

### 2.3 SQL-lowerable expression subset for `fill:` and `using:`

Inline `fill:` and `using:` expressions lower directly to SQL inside
`INSERT INTO __noon_new_X (...) SELECT ... FROM X` (or `UPDATE <tbl> SET <col>
= ...`), guaranteeing cross-dialect portability and atomic validation under
SQLite `STRICT` + `CHECK`:

- Literals and interpolation: `Int`, `Float`, `Bool` (`0`/`1`), `String`
  (including `"#{...}"` interpolation over SQL-lowerable `String`, `Int`,
  `Float`, `Bool`, `Id<T>`, `OrderKey`, and unit `enum` sub-expressions,
  lowering to SQL `||` with `CAST(... AS TEXT)` for non-`String` scalars and
  `CASE WHEN <b_expr> THEN 'true' ELSE 'false' END` for `Bool`), `None`
  (`NULL`), `Some(e)`, unit `Enum::Variant` (quoted variant name `'Variant'`),
  and top-level schema-independent `UPPER_CASE` constants of those types.
- Row reads: `r.col`, `r.id`, `r.scope` (for scoped entities → `_scope`).
- Operators: unary `!` (`NOT`), `-`; binary `+`, `-`, `*`, `/` (numeric-only,
  matching Noon; `Int / 0` yields `NULL` in SQLite and fails `NOT NULL`
  checks), `==` (`IS`), `!=` (`IS NOT`), `<`, `<=`, `>`, `>=`, `&&` (`AND`),
  `||` (`OR`).
- Conditionals: `if ... then ... elsif ... else ... end`, ternary `c ? a : b`,
  and `case <expr> when <pat> then <expr> ... [else <expr>] end` (unit enum
  variants, `Some(x)`/`None`, scalar literals, `_` wildcard, multi-pattern
  `when A, B then ...`) lowering to SQL `CASE WHEN ... END` (use `case r.col
  when Some(v) then v when None then fallback end` to unwrap `Option<T>`).
- Scalar methods:
  - `Int.to_f` → `CAST(<x> AS REAL)`
  - `Float.to_i` → `CAST(<x> AS INTEGER)` (truncation toward zero)
  - `String.trim` → `trim(<x>)` *(ASCII space trim in SQL; use `backfill` for
    Unicode whitespace)*
  - `String.to_lower` → `lower(<x>)` *(ASCII case fold in SQL; use `backfill`
    for Unicode case folding)*

Any expression outside this subset (e.g., `Id.new`, `Instant.now`,
`Password.hash`, `String.length`, `Float.floor`/`ceil`/`round`, cross-table
queries, user `def` calls) is rejected at compile time with:

```text
expression in `fill:` cannot lower to SQL
  hint: add the column as `Option<T>`, populate it in a `backfill ... end` block, then narrow with `alter_column`
```

### 2.4 Static schema-folding proof in `noon check`

When a `migrations/` directory is present, `noon check` performs the symbolic
fold after typechecking the application `.12pm` file:

1. Initialize empty schema state $S_0$ (no enums, no tables, `auth: None`).
2. For each migration $M_1, \dots, M_k$ in ascending version order:
   - Parse and validate header (`version`, `name` matching filename, no
     duplicate version).
   - Fold each step sequentially: validate preconditions against $S_{i-1}$,
     typecheck `fill:`/`using:` or `backfill` against $S_{i-1}$ / $S_i$, compute
     step risk class and SQLite rebuild plan, and produce $S_i$.
   - Record $M_i$'s `target_schema_version` (computed from $S_i$ using §1.2) and
     canonical file SHA-256 `checksum`.
3. Compare final folded schema $S_k$ structurally against $S_{\text{program}}$
   (column-referenced unit enums + sorted variants, scopes, entities,
   components, synced tags, tiers, parents, columns, types, modifiers, indexes,
   and `auth` target; column `= default` expressions are JS spawn/add defaults
   rather than DDL constraints and are typechecked in `ContextKind::Const`
   without affecting structural DDL equality).
   - $S_{\text{program}}$'s enum set consists solely of unit enums referenced
     by at least one table column in $S_{\text{program}}$ (UI/error-only enums
     such as `BadgeTone` or `AuthError` never appear in migrations). Every enum
     remaining in $S_k$ must match an enum in $S_{\text{program}}$'s
     column-referenced enum set (so an enum whose last referencing column was
     dropped must be removed with `drop_enum`).
4. If $S_k \neq S_{\text{program}}$, `noon check` fails with a one-line
   diagnostic naming the first concrete divergence (missing/extra table, column,
   type/modifier/tier mismatch, enum variant mismatch, index mismatch, or `auth`
   mismatch) and the hint:
   ```text
   run `noon migrate create <file> --name <name>` to scaffold a migration
   ```

### 2.5 Exact SQLite execution, 12-step rebuilds, locking, backups, and drift

#### 2.5.1 Pre-flight checks (mode, checksums, and live structural drift)

Before applying any migration—and on `noon run` startup, `noon seed`,
`noon migrate status`, and `noon migrate verify`—the runtime performs four
deterministic checks:

1. **Empty-database detection:** Query `sqlite_schema` for any user/system
   tables (`type = 'table' AND name NOT LIKE 'sqlite_%'`). If 0 tables exist,
   the database is **brand new (empty)**.
2. **Metadata & mode consistency (for non-empty databases):**
   - If `noon_meta` does not exist on a non-empty database: fail closed with
     `` database has existing tables without `noon_meta`; initialize a fresh database or run `noon migrate baseline <file> --db <path>` ``.
   - If `noon_meta.env == 'prod'` and `--env dev` was passed: fail closed
     immediately (`cannot downgrade production database to dev`).
   - If `noon_meta.mode == 'direct'` and the compiled program has
     `migrations/`: fail closed with
     `` database is in `direct` mode; run `noon migrate baseline <file> --db <path>` to adopt `0001_...` ``.
   - If `noon_meta.mode == 'migrated'` and the compiled program has no
     `migrations/`: fail closed with
     `` database is managed by migrations (`mode = migrated`), but no `migrations/` directory was loaded; pass `--migrations DIR` ``.
3. **Ledger & checksum integrity (when `noon_meta.mode == 'migrated'`):**
   - Reject if any row in `noon_migrations` has `status = 'failed'`.
   - For every row `(version, name, checksum)` in `noon_migrations` (ordered by
     `version`), verify that the compiled migration table contains that exact
     `version` with matching `name` and `checksum`, and that applied versions
     form a contiguous prefix of the compiled migration chain (no out-of-order
     gaps, no deleted applied migrations, no database ahead of the binary).
   - Verify `noon_meta.schema_version` matches the expected version for the last
     applied migration (or the current `SCHEMA_VERSION` in direct mode).
4. **Live structural drift check:**
   Inspect the live SQLite catalog for all tables excluding `sqlite_%`,
   `noon_meta`, and `noon_migrations`:
   - `SELECT name, sql FROM sqlite_schema WHERE type = 'table' AND name NOT LIKE 'sqlite_%'`
     — used strictly to enumerate table names, verify each table is `STRICT`,
     and parse normalized `CHECK(<col> IN (...))` variant sets on unit `enum`
     columns (never compared by raw `sql` string equality, since `ALTER TABLE`
     rewrites whitespace and quoting).
   - `PRAGMA table_info(<table>)` — compare as a **map by column name** (column
     order within a table is ignored): declared SQLite type
     (`TEXT`/`INTEGER`/`REAL`), `notnull` flag, and `pk` flag.
   - `PRAGMA index_list(<table>)` + `PRAGMA index_info(<index>)` — compare
     non-autoindex indexes as a **map by index name**: `unique` flag and exact
     ordered column list.
   - `PRAGMA foreign_key_list(<table>)` — compare as a **set** of
     `(from_col, target_table, to_col = 'id', on_delete = 'CASCADE')` tuples
     (unquoted names).
   Compare this normalized catalog structure against the compiler-embedded
   expected structural snapshot for the database's current version (last
   applied migration $S_m$, including `noon_clients` and `noon_sessions` when
   `auth` is active in $S_m$, or $S_{\text{program}}$ in direct mode). Any
   mismatch fails immediately with a `schema_drift` error naming the exact
   table and difference.

#### 2.5.2 SQLite 12-step table-rebuild executor

Before running any migration batch, the runtime bootstrap helper ensures
`noon_meta`, `noon_migrations`, and `noon_clients` exist. Whenever a migration
contains any step requiring a table rebuild (listed in §2.2), the runtime
executes the migration using SQLite's exact 12-step order:

1. **Pre-migration backup (outside transaction):** If the database is **not**
   brand new (empty), the overall pending migration batch contains any
   `destructive` step or any 12-step table rebuild, `dbPath !== ":memory:" &&
   dbPath !== ""`, and `--no-backup` was not passed:
   - Compute `<backup_path>` as
     `<dbPath>.pre-<first_pending_version>-<YYYYMMDDTHHMMSSZ>.bak.db` using
     `host.clock.now()` formatted in UTC (if a file already exists at that
     path, append `-1`, `-2`, …).
   - Execute via a bound SQL parameter (`db.prepare("VACUUM INTO
     ?").run(backupPath)`)—never string interpolation. If `VACUUM INTO` fails
     (e.g., unwritable directory or full disk), abort immediately with exit
     code `1` before modifying the database.
   - Print the backup path to stdout (and include `backup_path` in `--json`
     output).
2. **Disable foreign keys outside the transaction:**
   - Execute `PRAGMA foreign_keys = OFF;`
   - Assert `Number(db.prepare("PRAGMA foreign_keys;").get().foreign_keys) === 0`
     (defensive guard against open-transaction no-op).
3. **Acquire write lock up front:** Execute `BEGIN IMMEDIATE;`.
4. **Execute migration steps in order:**
   - Non-rebuild steps run their direct DDL (`CREATE TABLE ... STRICT;`,
     `CREATE [UNIQUE] INDEX ...;`, `DROP INDEX IF EXISTS ...;`,
     `ALTER TABLE ... ADD COLUMN ...;` + optional `UPDATE <tbl> SET <col> =
     <fill_sql>;`, `ALTER TABLE ... RENAME TO ...;` + `DROP INDEX`/`CREATE
     INDEX` renames including `idx_<tbl>__scope`, `ALTER TABLE ... RENAME
     COLUMN ...;`, `DROP TABLE ...;`).
   - Rebuild steps execute (in canonical sorted `sql_table_name` order when an
     enum operation rebuilds multiple tables):
     1. `CREATE TABLE __noon_new_<tbl> (...) STRICT;` using the exact target
        intermediate schema DDL for `<tbl>`.
     2. `INSERT INTO __noon_new_<tbl> (<target_cols>) SELECT <mapped_exprs> FROM <tbl>;`
        (binding `?` to `__host.clock.now()` for defaulted `stamped` column
        additions; validated atomically by `STRICT` and all `CHECK`
        constraints).
     3. `DROP TABLE <tbl>;` *(never rename `<tbl>` to `old_<tbl>` first, which
        would rewrite child FKs on SQLite ≥ 3.26)*.
     4. `ALTER TABLE __noon_new_<tbl> RENAME TO <tbl>;`
     5. Recreate every declared index (and `idx_<tbl>__scope` for scoped
        entities) on `<tbl>` from the target intermediate schema.
   - Synchronous `backfill` blocks run against `Host` inside the same
     transaction (using $S_i$'s own metadata).
5. **Mandatory foreign-key check before commit:**
   Execute `const fkErrors = db.prepare("PRAGMA foreign_key_check;").all();`.
   If `fkErrors.length > 0`, execute `ROLLBACK;` and fail with an error naming
   the first violating `(table, rowid, parent, fkid)`.
6. **Ledger, metadata, and client-cache update:**
   - `INSERT INTO noon_migrations(version, name, checksum, target_schema_version, applied_at, status) VALUES (?, ?, ?, ?, ?, 'applied');`
   - Upsert `noon_meta` keys: `schema_version = target_schema_version`,
     `mode = 'migrated'`, and `env` (if not yet set, or promoting `dev -> prod`
     when `--env prod`).
   - `DELETE FROM noon_clients;` (clear stale cached mutation responses).
7. **Commit and restore foreign keys:**
   Execute `COMMIT;` (on any error, `ROLLBACK;` leaves `noon_migrations`
   unchanged so the issue can be fixed and retried), and in a `finally` block
   (always running even after `ROLLBACK`): execute `PRAGMA foreign_keys = ON;`.

For migrations that require **no** table rebuild (e.g., purely additive
`CREATE TABLE` / `CREATE INDEX` / nullable `ADD COLUMN` / `backfill` without
rebuilds), `PRAGMA foreign_keys` stays `ON` throughout `BEGIN IMMEDIATE` …
`COMMIT`.

#### 2.5.3 Startup policy (`noon run`)

- **Brand-new empty database (0 tables):**
  - Bootstraps `noon_meta`, `noon_migrations`, and `noon_clients`, initializes
    `noon_meta.env` (`"dev"` by default or `"prod"` per `--env`), runs all
    migrations `0001..N` if `migrations/` exists (recording each in
    `noon_migrations` and `mode = 'migrated'`; zero destructive gate and zero
    backup needed on an empty DB because zero rows exist) or executes `app.ddl`
    in direct mode (`mode = 'direct'`), and starts the HTTP server.
- **Populated database:**
  - Runs pre-flight checks (§2.5.1), including refusing `--env dev` against a
    `prod`-tagged database.
  - If any pending migrations exist, any checksum mismatches, mode mismatches,
    `schema_version` differs from the compiled app, or live structural drift is
    detected, **refuses to start** (exit code `1`) with a one-line actionable
    error:
    - Pending migrations: `` database has 2 pending migration(s) (`0002_...`, `0003_...`); run `noon migrate up <file> --db <path>` ``
    - Checksum mismatch: `` migration `0002_...` checksum mismatch (db: <a..>, compiled: <b..>) ``
    - Direct-mode schema mismatch: `` database schema_version `<db_ver>` does not match compiled `<app_ver>` ``
    - Live drift: `` database schema drift detected on table `block`: missing column `body` ``
  - `noon run` **never** modifies schema on a populated database.

### 2.6 Scaffolding diffs with `noon migrate create`

```bash
noon migrate create FILE --name <snake_name> [--migrations DIR]
  [--rename Table.old=new]...
  [--rename-table Old=New]...
  [--rename-variant Enum::Old=New]...
  [--map-variant Enum::Old=New]...
  [--fill Table.col=<expr>]...
  [--accept-drops]
  [--json]
```

- Validates `--name` against `^[a-z][a-z0-9_]*$` and fails cleanly if the next
  version would exceed `9999`.
- Compiles `FILE` and folds existing migrations in `DIR` (default
  `<dir_of_file>/migrations`, created if absent) to $S_k$ (or $S_0$ if no
  migrations exist yet).
- If $S_k \equiv S_{\text{program}}$, prints `schema is up to date; no migration
  created` (or `{"up_to_date":true}` with `--json`) and exits `0`.
- Otherwise computes a deterministic diff from $S_k$ to $S_{\text{program}}$
  applying any explicit `--rename`, `--rename-table`, `--rename-variant`,
  `--map-variant`, and `--fill` overrides (when combined with `--rename-table
  Old=New`, `--rename` and `--fill` flags refer to the target `New` table name):
  - **Refuses ambiguous diffs (never guesses destructively):**
    - If a table drops column `a` and adds column `b` of compatible type without
      `--rename Table.a=b` or `--accept-drops`, aborts without writing a file
      and prints both explicit options (`--rename Table.a=b` or
      `--accept-drops`).
    - Same ambiguity refusal for simultaneous table drop+create of the same
      kind (`--rename-table` vs. `--accept-drops`) and enum variant drop+add
      (`--rename-variant` vs. `--accept-drops`).
    - If a variant is removed from a column-referenced enum without
      `--rename-variant`, aborts without writing a file and instructs the
      caller to supply `--map-variant Enum::Old=New` (or write
      `drop_enum_variant Enum::Old, map_to: Enum::New` directly).
    - If a non-`Option`, non-`stamped` column is added without a `.12pm`
      `= default` and without `--fill Table.col=<expr>`, aborts without writing
      a file and tells the caller to supply `--fill` or add a `= default`.
    - If a column type narrows (`Option<T> -> T`) or changes type, aborts and
      instructs the author to write the explicit `alter_column ..., using: |r|
      ...` step.
- When unambiguous, writes `<DIR>/<next_4digit>_<name>.12pm`, re-runs the
  static fold proof to guarantee the generated file passes `noon check`
  immediately, and prints the new file path and risk summary (or
  `{"created":"<path>","version":"0002","name":"...","risk":"..."}` with
  `--json`).

### 2.7 `noon migrate` CLI subcommands

| Command | Behavior |
|---|---|
| `noon migrate create FILE --name <slug> [flags] [--json]` | Diffs $S_k \to S_{\text{program}}$ and writes the next migration file (non-interactive; refuses ambiguous diffs). |
| `noon migrate plan FILE [--db PATH] [--migrations DIR] [--json]` | Dry-run: if `--db` is omitted, prints the full migration chain (`0001..N`), risk classes, `[rebuild]` markers, and generated SQLite SQL. If `--db` is given, runs pre-flight checks and prints only pending migrations and exact SQL that would run (zero DB writes). |
| `noon migrate up FILE --db PATH [--migrations DIR] [--env dev\|prod] [--allow-destructive] [--no-backup] [--json]` | Applies all pending migrations in order. Refuses if any pending migration has risk class `destructive` unless `--allow-destructive` is passed (except on a brand-new empty DB). Takes automatic `VACUUM INTO` snapshot before rebuilds/drops on populated file-backed DBs unless `--no-backup`. |
| `noon migrate status FILE --db PATH [--migrations DIR] [--json]` | Prints `env`, `mode`, `schema_version`, applied migrations, and pending migrations (read-only). |
| `noon migrate verify FILE --db PATH [--migrations DIR] [--json]` | Runs mode, ledger checksum, and live structural drift verification without modifying the DB; exits `0` if clean, `1` on drift/tampering. |
| `noon migrate baseline FILE --db PATH [--migrations DIR] [--env dev\|prod] [--json]` | Transitions an existing `"direct"`-mode DB or a pre-0.5 DB lacking `noon_meta` into `"migrated"` mode by verifying that its live structure matches migration `0001`'s schema snapshot, creating `noon_meta`/`noon_migrations`/`noon_clients` if absent, recording `0001` as applied, and setting `noon_meta.mode = 'migrated'`. Refuses an empty DB (0 tables), any DB with existing rows in `noon_migrations`, or any DB whose live structure does not match `0001`. |

---

## 3. First-class deterministic seeding (`seed` and `bootstrap seed`)

### 3.1 Declaration syntax and lexical rules

Zero new hard keywords are added to `src/lexer.rs`. `seed` and `bootstrap` are
contextual top-level declaration starters; `ensure` and `apply` are contextual
expression/statement keywords recognized inside `seed` (and `ensure` inside
`backfill`) bodies.

```ruby
seed Name[(param: Type [= const_default], ...)] [-> RetType]
  <statements / final expression>
end

bootstrap seed Name[(param: Type [= const_default], ...)] [-> RetType]
  <statements / final expression>
end
```

- **Naming & bare zero-arg rule:** Seed names are `PascalCase` and share the
  top-level declaration namespace (no collision with tables, enums, structs,
  mutations, server actions, queries, derives, views, or styles). Zero-parameter
  seeds MUST omit `()` (`seed DemoUsers`, never `seed DemoUsers()`).
- **Parameters:** Allowed types are `Int`, `Float`, `Bool`, `String`,
  `Instant`, `OrderKey`, `Id<T>`, `Scope`/`Entity` handles, `NamedTuple`,
  `Struct`, unit/payload `enum`, `Option<T>`, and `[T]` (forbidding `Viewer`,
  `ClientResource`, `RouteTarget`, `Stamped<T>`, and `Component`), with
  optional `ContextKind::Const` defaults (`archived: Bool = false`). When
  invoked via `noon seed --arg JSON` or `noon drive`, `Scope`/`Entity`
  parameters accept string IDs and resolve via `__srvGetRow` (server authority;
  failing loudly if the row does not exist); when invoked via `apply`, handles
  or `Id<T>` pass directly.
- **Return type:** Defaults to `Unit` when omitted. Allowed return types:
  `Unit`, scalars (`Int`, `Float`, `Bool`, `String`, `Instant`, `OrderKey`),
  `Scope`/`Entity` handles (both `synced` and `server`), `Id<T>`, `Struct`,
  `NamedTuple`, `Option<T>`, `[T]`, and unit/payload `enum` (forbidding
  `Viewer`, `ClientResource`, `RouteTarget`, `Stamped<T>`, `Component`, and
  `Result`). Emitted seeds use a dedicated `__serializeSeedResult(val, spec)`
  helper (distinct from `__projectVal`) that recursively converts every
  `Scope`/`Entity` handle to its string `id` (`idOf(v)`), guaranteeing zero
  `server` column leakage in `noon seed --json` or `noon drive`.

### 3.2 Capabilities, profiles, and compile-time guardrails

Seeds are typechecked in `ContextKind::Seed { is_bootstrap: bool }`:

| Capability | `seed` (dev/test) | `bootstrap seed` (prod-eligible) |
|---|---|---|
| `synced` & `server` tables, `server` columns, bypasses table `policy` | Yes | Yes |
| `spawn`, `ensure`, `.update`, `.add(Comp/Tag)`, `.remove(Comp/Tag)` | Yes | Yes |
| `.despawn` | Yes | **Compile error** (non-destructive guarantee) |
| `Password.hash(String) -> String` | Yes (crypto-before-write checked) | **Compile error** (CWE-798 guard: bootstrap seeds populate reference data, not credentials) |
| `Id.new`, `Id.named(String)`, `Instant.now`, `OrderKey.*`, `while`, `.each`, pure `def`s | Yes | Yes |
| DB reads (`Table.all`, `Table.in`, `Table.where`, `Table.get`, `Table.get!`, `row.has?(Tag)`, `row.get(Component)`, relational combinators `.where`/`.join`/`.order`/`.limit`/`.select`/`.first`/`.any?`, non-`Viewer` `query`, pure-synced non-`Viewer` `derive`) | Yes | Yes |
| `apply <BootstrapSeed>` | Yes | Yes |
| `apply <DevSeed>` | Yes | **Compile error** (profile monotonicity) |
| `Viewer.current`, `Session.*`, `Password.verify`, `query`/`derive` with `uses_viewer == true` | **Compile error** | **Compile error** |
| `client` constructs (`client tag`/`resource`/`def`, `run`, `call`, `navigate`, `.pending?`) | **Compile error** | **Compile error** |
| Reachable over HTTP / client `call` | **No** | **No** |

Calling a `query` or `derive` with `uses_viewer == true` from a `seed` fails at
compile time with `` cannot call query/derive `X` in a seed because it reads `Viewer.current` ``.

**Runtime environment guard (fail-closed):**
- Executing a plain (dev/test) `seed` when `--env prod` is passed OR when the
  database's `noon_meta.env == 'prod'` **aborts before executing a single
  statement** with exit code `1`:
  ```text
  cannot run dev/test seed `DemoScreenplay` against a production database
    hint: only `bootstrap seed` declarations may run in production
  ```
- `noon migrate up` **never** runs any `seed` or `bootstrap seed`
  automatically.

### 3.3 Idempotent `ensure`, discard `_ =`, and deterministic `Id.named`

#### `ensure` expression

```ruby
alice = ensure User(
  by: by_email,
  email: "alice@example.com",
  display_name: "Alice",
  password_hash: alice_hash,
)

script = ensure Screenplay(
  by: id,
  id: Id.named("high-noon"),
  title: "High Noon",
)
```

- **Valid contexts:** `seed`, `bootstrap seed`, and migration `backfill` blocks.
- **Targets:** Valid only on `scope` and `entity` tables. Using `ensure` on a
  `component` or `tag` is a compile error pointing to
  `entity.add(Component(...))` or `entity.add(Tag)`.
- **Return type & statement use:** Returns the `Scope` or `Entity` row handle
  (`Table`). May be bound (`alice = ensure User(...)`) or used directly as a
  bare expression statement (`ensure Membership(...)`). Additionally, `_ =
  <expr>` is treated as a true discard across Noon (evaluating `<expr>` without
  declaring a typed local variable `_`, so multiple `_ = ...` statements of
  different types work cleanly).
- **`by:` clause (mandatory, first named argument):**
  - Parsed and consumed as the lookup selector before column-name matching and
    duplicate-column checking (so tables with a column named `by` remain
    supported).
  - `by: id` — matches by primary key; requires explicit `id: Id<Table>` in the
    field list.
  - `by: <index_name>` — `<index_name>` must be a declared `unique index` on
    `Table` whose indexed columns are **all non-`Option`** (because SQL
    `UNIQUE` does not deduplicate `NULL` values); requires every column of that
    index (plus `scope:` for scoped entities, since scoped unique indexes
    prepend `_scope`). `id:` is optional and defaults to `Id.new` (evaluated
    only on insert) when omitted.
  - Non-unique indexes fail at compile time with:
    `` `ensure` requires `by: id` or a `unique index` on `Table` ``.
  - Unique indexes containing any `Option<T>` column fail at compile time with:
    ```text
    `ensure` index `by_external_id` contains nullable column `external_id`
      hint: use `by: id` with `Id.named(...)` or a `unique index` over non-`Option` columns
    ```
- **Field checking & evaluation order:**
  - Field checking matches `spawn` (all required non-defaulted, non-`stamped`
    columns must be present; `stamped` columns are forbidden as explicit
    arguments and auto-populated from `__host.clock.now()` on insert).
  - Explicit call-site arguments evaluate before `__ensureTx()` (consistent
    with `spawn` and crypto-before-write); omitted `id:` (`Id.new`), column
    `= default` expressions, and `stamped` timestamps evaluate only on the
    insert branch (so re-runs do not consume RNG calls).
- **Runtime semantics (inside active `BEGIN IMMEDIATE` transaction):**
  1. Execute `SELECT * FROM <tbl> WHERE <key_cols = ?>`.
  2. If a row exists: return the existing row handle **untouched** (with
     `__noon_table` set and `Bool` columns normalized via `__normBools`, never
     overwriting existing column values or bumping `stamped` timestamps).
  3. If no row exists: execute `INSERT INTO <tbl> (...) VALUES (...)` and
     return the newly inserted row handle (with `__noon_table` set and `Bool`
     columns normalized). A constraint violation on any *other* `UNIQUE` index
     or `PRIMARY KEY` fails and rolls back the transaction.

#### `Id.named(label: String) -> Id<T>`

- **Valid contexts:** `seed`, `bootstrap seed`, and migration `backfill` blocks.
- **Target type inference:** Like `Id.new`, requires a known expected type
  `Id<Table>` (from `ensure Table(by: id, id: Id.named("..."), ...)`,
  `spawn Table(id: Id.named("..."), ...)`, or an explicit annotation
  `sid: Id<Screenplay> = Id.named("high-noon")`). Calling `Id.named(...)`
  without a known expected `Id<Table>` fails at compile time with:
  ```text
  cannot infer type of `Id.named`
    hint: add a type annotation such as `id: Id<Screenplay> = Id.named("...")`
  ```
- **Deterministic UUIDv5 specification:** Computes RFC 4122 §4.3 version 5 UUID
  via `Host.crypto.uuidV5(sqlTableName, label)` (using Node's built-in
  `node:crypto.createHash("sha1")`): SHA-1 over the **16-byte big-endian binary
  bytes** of fixed Noon namespace UUID `6f2e8c1a-4b7d-5c9e-8a1f-0d3e5b7c9a2e`
  concatenated with the UTF-8 bytes of `"<sql_table_name>\0<label>"`, taking
  the first 16 bytes, setting `bytes[6] = (bytes[6] & 0x0f) | 0x50` and
  `bytes[8] = (bytes[8] & 0x3f) | 0x80`, and formatting as lowercase
  `8-4-4-4-12` hex. Empty `label` (`""`) traps at runtime with
  `NoonTrap("InvalidNamedId")`.
- Because the input is scoped by `<sql_table_name>`, `Id.named("main")` on
  `Screenplay` and `Id.named("main")` on `User` always produce distinct,
  collision-resistant, repeatable UUIDs across runs and machines.

### 3.4 Composition (`apply`), transactions, and whole-DAG crypto-before-write

- Inside a `seed` or `bootstrap seed` body, `apply OtherSeed` (for
  zero-parameter seeds or when omitting all defaulted parameters; `apply
  OtherSeed()` is a compile error matching Noon's bare zero-arg rule) or
  `apply OtherSeed(arg1, ...)` (supporting positional and named arguments with
  omitted defaulted parameters filled from their `ContextKind::Const` defaults)
  invokes another seed as an expression returning `OtherSeed`'s return type.
- Using `run SeedName` or `call SeedName` emits a teaching diagnostic pointing
  to `apply SeedName`; using `apply MutationName` or `apply ActionName` points
  to `run` or `call`.
- **Acyclic DAG check:** The compiler checks the seed call graph and rejects
  direct or mutual recursion (`seed cycle: A -> B -> A`).
- **Whole-DAG crypto-before-write check:**
  The compiler computes `(may_hash: bool, may_write: bool)` bottom-up over the
  acyclic seed DAG (`may_hash` = calls `Password.hash` directly or applies a
  sub-seed with `may_hash`; `may_write` = executes `spawn`/`ensure`/`.update`/
  `.despawn`/`.add`/`.remove` directly or applies a sub-seed with `may_write`).
  Extending Spec 0004's `check_crypto_before_write_block`, any call to
  `Password.hash` or `apply SubSeed` (with `SubSeed.may_hash == true`) reachable
  after any DB write (direct write or earlier `apply` with `may_write == true`,
  including across `while`/`.each` loop back-edges) is a compile error:
  ```text
  cannot call `Password.hash` or hashing seed `SeedB` after a database write
    hint: hash passwords and apply user-hashing seeds before writing to the database
  ```
- **Single-transaction atomicity:** A top-level seed invocation runs with a
  shared lazy transaction state (`ensureTx()`). All `Password.hash` calls
  complete before the first DB write opens `BEGIN IMMEDIATE`; nested `apply`
  calls share the active transaction without nesting `BEGIN`; the top-level
  seed commits on normal return and rolls back atomically on any runtime error
  or constraint violation.

### 3.5 CLI, `noon plan`, and `noon drive` integration

#### CLI commands

1. **`noon seed FILE <SeedName> --db PATH [--migrations DIR] [--env dev|prod] [--arg JSON] [--json]`:**
   - Compiles `FILE` (plus `migrations/` if present), verifies `<SeedName>`
     exists, validates `--arg` JSON against `<SeedName>`'s parameter types
     (defaulting omitted optional parameters; error on missing required params
     or unknown keys).
   - Runs pre-flight DB checks (§2.5.1): initializes a brand-new empty DB
     cleanly (recording `noon_meta.env`), refuses a populated DB with pending
     migrations/drift/checksum/mode mismatches, and refuses dev/test seeds if
     `--env prod` or `noon_meta.env == 'prod'`.
   - Executes the seed against `Host` (real CSPRNG, real wall clock, real OWASP
     `scrypt N=65536`—simulation fast-crypto is never reachable from `noon
     seed`).
   - With `--json`, prints `{"seed":"<Name>","result":<serialized_value>}` on
     stdout (using `__serializeSeedResult`, converting entity/scope handles to
     their string `id`s).
2. **`noon run FILE [--port N] [--db PATH] [--migrations DIR] [--env dev|prod] [--secure-cookies] [--seed <SeedName>]`:**
   - Validates `--seed <SeedName>` (that `<SeedName>` exists and has zero
     required non-defaulted parameters) before opening the database or binding
     the HTTP port.
   - After DB initialization/pre-flight verification succeeds (on both
     `:memory:` and file-backed DBs), runs `<SeedName>` before starting the
     HTTP server (subject to the same fail-closed `prod` refusal for
     non-bootstrap seeds).
3. **`noon build FILE [-o DIR] [--migrations DIR]`:**
   - Emits the compiled migrations metadata, expected structural catalog
     snapshots, and seed functions into `server.mjs`, plus `migrate_entry.mjs`
     and `seed_entry.mjs` for standalone execution against `node:sqlite`.
   - Zero host filesystem paths are embedded in any emitted file, keeping
     `noon build` 100% deterministic across build locations.

#### `noon plan` output

`noon plan FILE [--migrations DIR]` adds two optional sections (each omitted
when absent, preserving exact existing plans for programs without migrations or
seeds). All `writes:`, `applies:`, and `rebuild:` lists are sorted
lexicographically (`BTreeSet`) for deterministic output:

```text
migrations: 2 (head: 0002_rename_block_text_and_add_archived)
  0001_initial [safe] (sha256:a1b2c3d4, 5 steps)
  0002_rename_block_text_and_add_archived [risky, rebuild: screenplay] (sha256:e5f60718, 2 steps)

seeds:
  seed DemoUsers [dev/test] -> (alice: User, bob: User)
    writes: user
    uses: Password.hash
  seed DemoScreenplay [dev/test] -> (alice: User, bob: User, script: Screenplay, b1: Block, b2: Block)
    applies: DemoUsers
    writes: beat_note, block, membership, screenplay, user
    uses: Password.hash (via DemoUsers)
```

When a migration contains `change_tier ... to: synced` or
`change_column_modifier ... to: synced` (moving `server` data to `synced`),
`noon plan` and `noon migrate plan` annotate that migration with
`exposes server data to clients`.

#### `noon drive` integration

`noon drive FILE [SCRIPT | -] [--migrations DIR]` preserves every existing
command (including `seed <u64>` for PRNG reseeding and `sql <SQL>` for
low-level drift/legacy test setup) and adds:

1. **`run_seed <SeedName> [<json_args>] [as <alias>]`:**
   - Executes the compiled seed deterministically through `Host` (`Host.rng`,
     `Host.clock`, `Host.crypto` sim `scrypt N=1024`, `Host.sql`).
   - If `as <alias>` is given (`alias` matching `[a-z_][a-z0-9_]*`), stores the
     serialized result (entity/scope handles normalized to string `id`s via
     `__serializeSeedResult`) in the driver's binding table (overwriting any
     prior binding of the same alias).
   - Subsequent commands (`run_seed`, `client`, `connect`, `mutate`, `action`,
     `input`, `click`, `focus`, `submit`, `sql`) expand `$$` to a literal `$`
     and interpolate `$alias` / `$alias.field` (matching
     `\$[a-z_][a-z0-9_]*(?:\.[a-z_][a-z0-9_]*)*`) before argument parsing. The
     resolved value must be a primitive (`string`, `number`, `boolean`,
     `null`); interpolating an object/array, undefined `$alias`, or missing
     field fails the script loudly. Inside JSON payloads (`run_seed`, `mutate`,
     `action`) and quoted `input "..."` strings, interpolated string values
     escape `\` and `"` safely; literal `$` characters are written `$$`.
   - Prints `run_seed <SeedName> ok` (or `run_seed <SeedName> ok as <alias>`
     when bound).
2. **Lazy DB initialization, `migrate_to <version>`, and `migrate_up [--allow-destructive]`:**
   - `runDriveScript` creates the in-memory SQLite connection lazily: leading
     `seed` and `clock` commands configure `host.rng` and `host.clock` first.
   - If the first DB-touching directive is `migrate_to <version>` (e.g.,
     `migrate_to 0001`), the driver bootstraps `noon_meta`/`noon_migrations`/
     `noon_clients` and applies migrations `0001..=<version>` deterministically
     through `Host`, printing `migrate_to <version> -> ok (<N> applied)`.
     Calling `migrate_to` after the DB is already initialized fails the script.
   - Otherwise, before the first DB-touching command (`run_seed`, `sql`,
     `client`, `connect`, `mutate`, `action`), the driver initializes the DB to
     head (all migrations if present, or `app.ddl` in direct mode).
   - `migrate_up [--allow-destructive]` runs all remaining pending migrations
     through `Host` (enforcing the `--allow-destructive` gate on populated DBs)
     and prints `migrate_up -> ok (<N> applied: <v1>, ...)` (or `migrate_up ->
     ok (0 applied)`), enabling end-to-end multi-version migration tests
     followed by v2 queries, mutations, actions, and SSR parity.

---

## 4. Implementation slices

Implementation proceeds in five incremental, independently testable slices:

1. **Slice 1 — Unit enum `TEXT` storage, semantic `schema_version`, reserved namespaces & SQLite PRAGMAs:**
   - Switch unit `enum` DDL (`src/rir.rs`, including `is_string_col`), JS
     codegen (`src/emit/js.rs`), wire validators, and existing raw-SQL `.drive`
     scripts/goldens to sorted `TEXT` variant names.
   - Compute declaration-order-independent semantic `schema_version` (§1.2),
     reject `Noon*`/`Sqlite*` table names (`src/check/mod.rs`), implement true
     `_ = <expr>` discard, add `PRAGMA busy_timeout = 5000` and `PRAGMA
     synchronous = NORMAL` in `runtime/server_host.mjs`, and add `noon_meta` +
     `noon_migrations` + `noon_clients` bootstrap helpers.
2. **Slice 2 — First-class `seed` & `bootstrap seed` compiler + runtime:**
   - Parse and typecheck `seed`, `bootstrap seed`, `ensure Table(by: ...)`,
     `Id.named("...")`, and `apply SubSeed` (`src/ast.rs`, `src/parser.rs`,
     `src/tir.rs`, `src/check/`).
   - Implement profile monotonicity, CWE-798 no-`Password.hash` and
     no-`.despawn` checks on `bootstrap seed`, nullable-index check on
     `ensure`, `uses_viewer` rejection, acyclic seed DAG check, and whole-DAG
     crypto-before-write checking.
   - Emit compiled seed functions and `__serializeSeedResult`
     (`src/emit/js.rs`), `Host.crypto.uuidV5` (`runtime/server_host.mjs`),
     `noon plan` `seeds:` output (`src/plan.rs`), `noon seed` CLI + `noon run
     --seed`, and `run_seed ... as alias` + `$alias.field` interpolation in
     `runtime/driver.mjs`.
3. **Slice 3 — Migration AST, parser, static schema folder & `noon migrate create`:**
   - Implement `migrations/` discovery, strict 4-digit source-slice header
     validation, SHA-256 checksums, full closed operator algebra parser,
     SQL-lowerable `fill:` / `using:` checker, intermediate-schema $S_i$
     `backfill` checker & emitter (with schema-independent `def`/constant guard
     and no-`.despawn`-in-rebuild / sole-step `Password.hash` rules), symbolic
     fold $S_0 \to S_k \equiv S_{\text{program}}$, risk classification,
     `noon plan` `migrations:` section, and `noon migrate create`
     ambiguity-refusing scaffolding.
4. **Slice 4 — SQLite 12-step rebuild executor, drift/checksum checks, backups & CLI:**
   - Emit compiled migration bundles, expected normalized catalog snapshots,
     and SQLite 12-step rebuild SQL (`src/rir.rs`, `src/emit/`).
   - Implement `noon_migrations` / `noon_meta` ledger, mode consistency checks,
     checksum verification, live `PRAGMA`-based structural drift detection,
     automatic parameterized `VACUUM INTO ?` backups, fail-closed `noon run`
     startup, `noon migrate {plan, up, status, verify, baseline}`, and lazy DB
     init + `migrate_to` / `migrate_up` in `runtime/driver.mjs`.
5. **Slice 5 — Proving-ground upgrade, comprehensive tests & docs:**
   - Add `DemoUsers` and `DemoScreenplay` seeds to `examples/screenplay.12pm`
     and rewrite `examples/screenplay.drive` and
     `tests/drive/v04_auth_and_actions.drive` to use `run_seed` with zero raw
     `sql INSERT`s (including real `Login` on seeded Alice).
   - Update `tests/suite.rs` (`live_http_server_smoke` using `noon seed --json`
     instead of raw `DatabaseSync` inserts, extending `build_determinism` to
     `migrate_entry.mjs` and `seed_entry.mjs`, plus end-to-end CLI migration,
     backup, drift, checksum tampering, destructive gate, baseline, and `prod`
     seed refusal tests), add `tests/fail/v05_*` diagnostics and
     `tests/drive/v05_*` simulations, and update `docs/language.md`,
     `docs/runtime.md`, `docs/testing.md`, `tests/COVERAGE.md`, and `README.md`.

---

## 5. Acceptance criteria

1. **Unit enums, semantic `schema_version`, & reserved namespaces:**
   - Unit `enum` columns emit `TEXT CHECK(col IN (...))` with sorted variant
     names and `COLLATE BINARY` on `ORDER BY`; reordering variants, columns,
     indexes, or tables in `.12pm` produces byte-identical `schema_version`.
   - Toggling `synced` ↔ `server` or `stamped` changes `schema_version` and
     triggers `409 schema_mismatch` on stale clients.
   - Declaring `synced entity NoonClients`, `scope NoonMeta`, or `synced entity
     SqliteTemp` fails `noon check` with a clear reserved-namespace diagnostic.
2. **Static migration folding & `noon migrate create`:**
   - `noon check` folds `migrations/` from $S_0$ to $S_k$ and rejects any
     divergence from $S_{\text{program}}$ with a concrete delta and hint, while
     guaranteeing `M_k.target_schema_version === app.schemaVersion`.
   - Duplicate version numbers (e.g., two `0003_*.12pm` files), `0000`,
     non-4-digit headers (`migration 2`), or mismatched filename/header names
     fail `noon check`.
   - `noon migrate create` scaffolds safe/unambiguous diffs into valid files
     that immediately pass `noon check`, and refuses ambiguous drop+add diffs
     unless `--rename` / `--rename-table` / `--rename-variant` /
     `--map-variant` or `--accept-drops` is supplied.
3. **Safe SQLite execution, 12-step rebuilds, backups & fail-closed startup:**
   - Multi-version migration exercising `rename_table`, `rename_column`,
     `add_column` (`Option<T>` with and without `fill:`, `NOT NULL` with
     `fill:`, and `stamped`), `alter_column` (`Option<T> -> T` with `using:`),
     enum variant add/rename/drop with `map_to:`, `add_unique_index`,
     `drop_column`, and `backfill` passes deterministically in both `noon
     migrate up` and `noon drive` (`migrate_to` / `migrate_up`), preserving
     existing `noon_sessions` and child FK integrity (`PRAGMA
     foreign_key_check` clean) and clearing stale `noon_clients`.
   - Running `noon migrate up` with a `destructive` step refuses without
     `--allow-destructive` and leaves the DB untouched.
   - Running `noon migrate up` on a populated file-backed DB with a rebuild or
     drop automatically creates a valid, readable WAL-safe `VACUUM INTO ?`
     `.bak.db` snapshot (verified by opening the backup and reading
     pre-migration rows, including paths containing `'`), while empty DBs skip
     creating empty backups.
   - Editing an already-applied migration file fails `noon migrate verify`,
     `noon migrate up`, and `noon run` with a checksum mismatch error.
   - Altering a live table out-of-band via raw SQL fails `noon migrate verify`
     and `noon run` with a structural drift error, while cleanly migrated DBs
     pass verification with zero false positives.
   - `noon run` initializes a brand-new empty DB cleanly and refuses to start on
     a populated DB with pending migrations, mode mismatches, or `--env dev` on
     a `prod`-tagged DB.
   - `noon migrate baseline` cleanly adopts an existing `"direct"`-mode or
     pre-0.5 DB matching `0001` into `"migrated"` mode and refuses empty or
     mismatched DBs.
4. **First-class seeding & guardrails:**
   - `seed` and `bootstrap seed` parse with zero new hard keywords and enforce
     bare zero-arg syntax (including on all-defaulted seeds).
   - `bootstrap seed` statically rejects `Password.hash`, `.despawn`, and
     `apply <DevSeed>` (`tests/fail/v05_*`).
   - `ensure` statically rejects non-unique indexes, unique indexes containing
     `Option<T>` columns, and `component`/`tag` targets (`tests/fail/v05_*`).
   - Whole-DAG crypto-before-write statically rejects calling `Password.hash` or
     applying a hashing sub-seed after any DB write (`tests/fail/v05_*`).
   - `ensure Table(by: unique_index | id, ...)` returns the existing row
     untouched on re-run (preserving edits and `stamped` timestamps) and inserts
     once on first run; `Id.named("...")` produces deterministic RFC 4122
     UUIDv5s scoped by table name.
   - Running a dev/test `seed` against a `--env prod` or `noon_meta.env ==
     'prod'` DB is refused with exit code `1` and zero writes; `bootstrap seed`
     succeeds against a `prod`-tagged DB.
   - `noon migrate up` never executes seeds automatically.
5. **Proving ground, determinism & build hygiene:**
   - `examples/screenplay.drive` and `tests/drive/v04_auth_and_actions.drive`
     use `run_seed ... as ...` with zero raw `sql INSERT` statements, and seeded
     Alice authenticates through the real `Login` `server action`.
   - `tests/suite.rs` (`live_http_server_smoke`) seeds via `noon seed --json`
     instead of raw `DatabaseSync` `INSERT`s.
   - `noon plan` emits deterministic sorted `migrations:` and `seeds:` sections
     (and omits them when unused).
   - `cargo fmt --check`, `cargo clippy --all-targets -- -D warnings`,
     `cargo test` (including `build_determinism` covering `migrate_entry.mjs`
     and `seed_entry.mjs`), and `nix flake check -L` all pass cleanly with zero
     external Rust crates and zero npm dependencies.

---

## Outcome

Implemented in `0.5.0`:

- **Unit `enum` `TEXT` storage, semantic `schema_version`, reserved namespaces & SQLite PRAGMAs (`src/rir.rs`, `src/emit/js.rs`, `src/check/`, `runtime/server_host.mjs`):** Unit enum columns emit sorted `TEXT CHECK(col IN (...))` with `COLLATE BINARY` ordering; `schema_version` hashes a declaration-order-independent canonical schema descriptor including `synced`/`server` tiers, `stamped`, and sorted enum variants; `Noon*`/`Sqlite*` table names are rejected; `_ = <expr>` is a true discard; SQLite hosts enable `PRAGMA busy_timeout = 5000`, `PRAGMA synchronous = NORMAL` on file DBs, and bootstrap `noon_meta`, `noon_migrations`, and `noon_clients`.
- **First-class deterministic seeding (`src/ast.rs`, `src/parser.rs`, `src/tir.rs`, `src/check/`, `src/emit/`, `src/plan.rs`, `src/main.rs`, `runtime/driver.mjs`):** Added contextual `seed` and `bootstrap seed`, handle-returning `ensure Table(by: id | unique_index, ...)`, RFC 4122 UUIDv5 `Id.named("...")` (`Host.crypto.uuidV5`), acyclic `apply SubSeed` composition with whole-DAG crypto-before-write checking, `bootstrap seed` CWE-798/non-destructive/profile-monotonicity checks, `noon seed`, `noon run --seed`, `noon plan` `seeds:`, and `.drive` `run_seed ... as alias` + `$alias.field` interpolation.
- **Static migration folding & scaffolding (`src/migrate/`, `src/parser.rs`, `src/plan.rs`):** Added sibling `migrations/` discovery, strict 4-digit header validation, canonical SHA-256 checksums, all 23 schema operators, SQL-lowerable `fill:`/`using:`, intermediate-$S_i$ `backfill` checking and JS emission (with schema-independent `def`/constant enforcement, no-`.despawn`-in-rebuild, and sole-step `Password.hash` rules), structural divergence proof $S_k \equiv S_{\text{program}}$, `noon plan` `migrations:`, and ambiguity-refusing `noon migrate create`.
- **Fail-closed runtime migrator & CLI (`runtime/migrator.mjs`, `src/emit/mod.rs`, `src/main.rs`, `runtime/driver.mjs`):** Added `noon_meta`/`noon_migrations` pre-flight verification, `PRAGMA`-based normalized structural drift checks, parameterized `VACUUM INTO ?` WAL-safe backups, SQLite 12-step table rebuilds with mandatory `PRAGMA foreign_key_check`, `--allow-destructive` gating, fail-closed `noon run` startup, `noon migrate {plan, up, status, verify, baseline}`, and lazy DB initialization + `migrate_to`/`migrate_up` in `noon drive`.
- **Proving ground & verification:** Upgraded `examples/screenplay.12pm`, `examples/screenplay.drive`, `tests/drive/v04_auth_and_actions.{12pm,drive}`, and `live_http_server_smoke` to use first-class seeds (`DemoUsers`, `DemoScreenplay`, `DemoWorkspace`, `noon seed --json`) with zero raw `sql INSERT`s; verified with `cargo fmt --check`, `cargo clippy --all-targets -- -D warnings`, `cargo test` (16 unit + 14 integration tests), and `nix flake check -L`.
