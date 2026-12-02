# 0006 — Multi-file modules, query pushdown, collections, and pure stdlib

- **Status:** implemented
- **Depends on:** `0005-seeding-and-migrations.md`

## Goal

Scale Noon from single-file prototypes to full multi-file applications with
truthful SQL pushdown, exact wire pruning, deterministic in-memory grouping and
sorting, and a complete pure standard library including linear-time regular
expressions:

1. **Multi-file `.12pm` modules (`require "rel/path"`) with file-split determinism:**
   Split applications cleanly across files and subdirectories using top-of-file
   `require "rel/path"` directives into Noon's single whole-program namespace,
   with strict portable path validation, exact disk-case matching, symlink
   confinement, diamond DAG deduplication, and cycle rejection. Canonicalize
   constant dependency ordering, SQL DDL, derive ordering, route matching
   specificity, `noon plan`, and emitted ESM so splitting a single file into
   multiple files (or reordering `require` lines) produces byte-for-byte
   identical artifacts.
2. **Exact column pruning, general SQL predicate pushdown, and SQLite-accurate index analysis:**
   Track `(TableRef, col)` reads directly during type-checking transitively
   across views, derives, queries, predicates, and `def`s so both entity and
   component columns are pruned accurately without cross-table name collisions.
   Push relational `.where` predicates (including route-parameter FK filters and
   NULL-safe comparisons) into SQLite `WHERE` clauses for both route slices and
   server-side `query`/`derive` calls, and upgrade `noon plan` to report exact
   SQLite index seeks, sorts, and covering indexes.
3. **Relational `.count` and `.offset(n)`:**
   Add bare `.count -> Int` backed by $O(\Delta)$ / $O(1)$-memory incremental
   client counters and scalar `SELECT COUNT(*)` route slices (so inactive views
   or tab badges transfer a single integer rather than entire tables), plus
   `.offset(n)` canonically preceding `.limit(m)` with checked non-negative
   bounds (`InvalidOffset`).
4. **Deterministic `Map<K, V>`, `[T].group_by`, and pure stable `[T].sort_by`:**
   Eliminate $O(N \times M)$ nested loops when assembling 1-to-many child data
   under zero-N+1 via canonical sorted-key `Map<K, V>` and `[T].group_by`, fix
   `.id` codegen on FK entity/scope columns (`idOf`), and add pure stable
   `[T].sort_by` with dynamic `desc:` and SQLite-matching `COLLATE BINARY` /
   `Nulls::Last` order while keeping relational `.order` static for exact index
   verification.
5. **Pure `String`, `[T]`, `Int`/`Float`, `Option` stdlib and compile-time PikeVM `Regex`:**
   Add Unicode-scalar-consistent string, list, numeric, and `Option` utilities
   needed by real domain logic, plus compile-time-compiled `Regex.compile(...)`
   running on a non-backtracking PikeVM in `runtime/core.mjs`—zero external
   crates, zero npm dependencies, guaranteed $O(n \cdot m)$ ReDoS-free linear
   time, and exact Unicode scalar offsets across Node 22+ and browsers.

After this spec, a multi-file Noon application looks like this:

```ruby
# app.12pm
require "schema"
require "policies"
require "domain/filtering"
require "views/catalog"

route "/items/:item" -> ItemDetail(item: Item)
  loading
    P("Loading...")
  end
  not_found
    P("Not found.")
  end
end
```

```ruby
# domain/filtering.12pm
TAG_RE = Regex.compile("\\b(archive|draft)\\b", ignore_case: true)

derive ItemAttachments(item: Item)
  Attachment.all
    .where do |a| a.item == item end
    .order do |a| a.position end
end

derive ArchivedCount -> Int
  Item.all
    .where do |it| it.status == ItemStatus::Archived end
    .count
end

derive CatalogCards -> [ItemCard]
  by_item = AllAttachments.group_by do |a| a.item.id end
  AllItems
    .filter do |it| !TAG_RE.match?(it.title) end
    .sort_by(desc: FilterUi.newest_first) do |it| it.price_cents end
    .map do |it|
      ItemCard(item: it, attachments: by_item.get(it.id).unwrap_or([]))
    end
end
```

---

## How this serves `docs/principles.md`

- **Agents write, people review:** Explicit top-of-file `require` manifests make
  every file included in an application immediately auditable without directory
  globbing surprises. One canonical ordering for `.offset` before `.limit`, bare
  zero-arg `.count`/`.first`/`.last`/`.abs`/`.to_upper`/`.parse_int`/`.parse_float`,
  and static relational `.order` vs. pure `[T].sort_by` preserve *one obvious
  way to write a thing*.
- **The domain is in the language:** Pushing FK and filter predicates into
  SQLite, pruning unused component columns, emitting scalar `SELECT COUNT(*)`
  slices, and verifying SQLite B-tree indexes in `noon plan` exploit the
  compiler's whole-program view directly.
- **Built in broad daylight:** `noon plan` reports loaded files, pushed `WHERE`
  predicates, pruned component columns, scalar `COUNT(*)` slices, and truthful
  SQLite index statuses before code runs. Policy-only columns continue to be
  checked server-side without leaking onto the client wire tuple.
- **Observable and repeatable:** File-split invariance, canonical sorted-key
  `Map<K, V>`, explicit index tie-breaking in `[T].sort_by`, Unicode-scalar
  string offsets, and a single zero-dependency PikeVM regex engine guarantee
  byte-for-byte determinism across `noon check`, `noon plan`, `noon build`,
  `noon drive`, SSR, and browsers.
- **Errors teach:** Foreign import keywords (`import`, `use`, `include`, `mod`),
  parenthesized `require("...")`, `.12pm` suffixes, disk-case mismatches,
  directory arguments, `.offset` after `.limit`, `.count()` with parens, and
  unsupported backtracking regex constructs (backreferences, lookarounds) all
  emit one-line diagnostics with concrete fix hints.
- **Grown by building things in it:** Every feature here addresses concrete
  walls encountered when scaling real Noon applications beyond single-file
  examples (multi-file layout, FK detail-route full scans, component wire bloat,
  1-to-many view assembly under zero-N+1, dynamic sorting, and text parsing).

---

## 1. Multi-file `.12pm` modules (`require`) and file-split determinism

### 1.1 Syntax and placement

- Add hard keyword `require` (bringing hard keywords from 29 to 30).
- Syntax:
  ```ruby
  require "schema"
  require "domain/pricing"
  ```
- The path argument must be a plain double-quoted `String` literal with **no
  interpolation** and **no parentheses**.
- **Placement:** `require` declarations must appear at the top of a `.12pm` file
  before any non-`require` declaration (comments and blank lines are allowed
  before and between `require` lines). A `require` after any other declaration
  is a compile error:
  - `` `require` declarations must appear at the top of the file ``
  - Hint: ``move `require` declarations above other declarations``
- **Teaching parser diagnostics for foreign idioms:**
  - Top-level `import`, `use`, `include`, or `mod`:
    ``unknown declaration `<word>`; Noon loads other files with `require "path"` ``
  - `require("schema")`:
    ``unexpected `(` after `require` `` / hint: ``write `require "schema"` without parentheses``
  - Interpolated string `require "#{x}"`:
    `` `require` path cannot contain string interpolation ``

### 1.2 Portable path resolution and confinement

Path validation and loading live in a dedicated `src/loader.rs` module and
follow strict portable rules:

1. **Relative path grammar:**
   - Resolved relative to the directory of the `.12pm` file containing the
     `require`.
   - Path segments are separated by `/`.
   - Reject empty paths, leading `/` (absolute paths), `\` (backslash
     separators), `.` segments (including `"./schema"`), and `..` segments
     (parent traversal).
   - Each segment must be non-empty, contain only ASCII letters, digits, `_`,
     `-`, `.`, and space, must not begin or end with space, and must not end
     with `.`. Reject Windows reserved device names (`CON`, `PRN`, `AUX`, `NUL`,
     `COM1`–`COM9`, `LPT1`–`LPT9`, case-insensitive, bare or before `.`) in any
     segment for cross-platform portability.
   - **Omit `.12pm`:** If the path ends with `.12pm` (case-insensitive), reject
     with:
     ``omit `.12pm` from `require` path; write `require "<stem>"` ``
2. **Exact disk-case matching:**
   - Resolve each path segment (and the final `<name>.12pm` filename) against
     the directory listing (`fs::read_dir`) using exact byte-for-byte filename
     comparison.
   - On case-insensitive filesystems, if a case-insensitive match exists with
     different casing, fail with:
     ``file `<path>.12pm` does not match on-disk casing`` / hint: ``the file on disk is named `<actual>` ``
   - If the target does not exist or is a directory, fail with
     ``cannot find required file `<path>.12pm` `` (or
     `` `<path>.12pm` is a directory, not a `.12pm` file ``).
3. **Symlink confinement to `program_dir`:**
   - Normalize an empty `entry_file.parent()` to `.` before calling
     `fs::canonicalize` to compute `program_dir` (the canonical directory
     containing the CLI entry `.12pm` file, `FileId(0)`).
   - Every resolved target file's canonical path must satisfy
     `canonical_target.starts_with(&program_dir)`. Symlinks escaping
     `program_dir` fail with:
     `` `require` path escapes the application directory ``
4. **Migration file exclusion:**
   - Reject any `require` targeting a file inside either
     `program_dir/migrations` or an explicit `--migrations DIR`, or any file
     whose top-level item is `migration NNNN ...` (teaching `parse_item` to
     recognize top-level `migration` for this diagnostic):
     ``migrations are loaded automatically from `migrations/`; do not `require` them``
   - Reject `require` declarations inside `migrations/*.12pm` files.

### 1.3 Module graph semantics and namespace

- **Whole-program flat namespace:** All declarations across the entry file and
  its transitive `require` closure share one program namespace. `scope`,
  `entity`, `component`, `tag`, `policy`, `auth`, `theme`, `page`, `style`,
  `derive`, `query`, `mutation`, `server action`, `seed`, `route`, `view`,
  `def`, `client def`, `predicate`, `enum`, `struct`, and `const` resolve
  identically regardless of which file declares them.
- **No visibility modifiers in `0.6`:** Neither `pub` nor `private` is added.
- **Diamond DAG reuse:** Files are deduplicated by canonical path. If `a.12pm`
  requires `"b"` and `"c"`, and both require `"common"`, `common.12pm` is loaded
  and parsed once.
- **Duplicate `require` in the same file:** Deduplicate per-file `require`s by
  canonical target path (catching symlink aliases within the same file) and
  report a compile error pointing to both spans:
  ``duplicate `require "<path>"` `` with `note: first required here`.
- **Self-require and cycles:** Track the active DFS stack during loading. A
  self-require or cycle fails with the cycle chain and multi-hop notes:
  ``circular `require`: `a.12pm` -> `b.12pm` -> `a.12pm` ``.
- **Single-file programs:** Programs with zero `require` lines behave
  identically with zero boilerplate.

### 1.4 Multi-file spans, diagnostics, and CLI behavior

- **`SourceMap` (`src/source.rs`):**
  - Store `root: Option<FileId>`, `program_dir: PathBuf`, and
    `pub fn slice(&self, span: Span) -> &str`.
  - Display filenames in diagnostics: the entry file uses the CLI-supplied path
    (normalized to `/` separators); each `require`d file displays relative to
    the entry file's CLI directory using `/` separators (never leaking absolute
    host paths into diagnostics or test snapshots).
- **Cross-file duplicate notes:**
  - Attach `.note("first declared here", prev_span)` to duplicate `auth`
    declarations (`src/check/mod.rs`) and duplicate `route` paths
    (`src/check/mod.rs`), matching all other duplicate-declaration diagnostics.
- **Multi-file `noon migrate create` fix (`src/migrate/create.rs`):**
  - Pass `&SourceMap` into `generate_diff_steps`, `format_default_clause`, and
    `format_create_table_step`, slicing default expressions with
    `sources.slice(def_e.span)` instead of indexing only the root file's text.
- **CLI and `migrations/` discovery (`src/main.rs`, `src/migrate/mod.rs`):**
  - Keep `noon <cmd> FILE [--migrations DIR]` unchanged with no `noon.toml`
    manifest.
  - Discover sibling `migrations/` at `sources.program_dir().join("migrations")`
    (relative to the entry file, never a `require`d file's subdirectory).
  - If a directory is passed where `FILE` is expected, fail with a clear hint
    suggesting `<dir>/app.12pm` (if present) or the sole `.12pm` file directly
    in `<dir>/`, otherwise `` `<dir>` is a directory; pass the entry `.12pm` file ``.

### 1.5 File-split and `require`-order invariance

Splitting a program across files or reordering `require` lines must produce
byte-for-byte identical outputs across `schema_version`, `noon emit-sql`,
`noon emit-css`, `noon build`, `noon drive`, and `noon plan` (modulo the
`files:` header on multi-file programs):

1. **Top-level `const` dependency DAG (`src/check/mod.rs`, `src/emit/js.rs`, `src/emit/mod.rs`):**
   - Extract constant-to-constant references before type-checking constants.
   - Reject circular constant definitions with a clear cycle diagnostic.
   - Run `check_consts` **before** `validate_schemas` (`src/check/mod.rs`),
     type-check and emit `export const` declarations in canonical Kahn
     topological order (using a `BTreeSet` ready queue keyed by constant name),
     and emit `export const` declarations **before** `INITIAL_RESOURCES`
     (`src/emit/mod.rs`) so column defaults, `client resource` defaults, and
     cross-file constant forward references never trigger `Ty::Error` or JS ESM
     TDZ `ReferenceError`.
2. **Canonical `derive_order` (`src/check/mod.rs`, `src/rir.rs`, `src/emit/js.rs`):**
   - Compute `derive_order` via Kahn's topological sort with a `BTreeSet` ready
     queue keyed by derive name (retaining DFS cycle reporting when a cycle is
     present), and deduplicate + sort `DeriveInfo.deps` by derive name.
3. **Canonical route specificity and ambiguity rejection (`src/check/mod.rs`, `src/emit/js.rs`):**
   - Normalize each route path to its non-empty `/` segment list
     (`path.split('/').filter(|s| !s.is_empty())`) so `/items/` and `/items`
     compare identically.
   - Reject structurally ambiguous routes whose normalized segments have the
     exact same static-vs-`:param` skeleton (e.g., `/items/:a` and `/items/:b`,
     or `/items/:a/edit` and `/items/:b/edit`) at compile time with a
     cross-file `.note("first declared here", prev_span)`.
   - Sort routes canonically in `matchRoute` and `noon plan` by the total
     comparator key: segment-by-segment `(is_param: bool, if is_param { "" }
     else { seg_text })` (so `false < true` places static literals before
     `:param` at the leftmost differing segment, deterministically ordering
     `/items/new` before `/items/:id` and `/items/special/:b` before
     `/items/:a/new`), then by segment count ascending.
4. **Canonical SQL DDL (`src/rir.rs`):**
   - Within each FK-safe DDL phase (`scopes`, global `entities`, scoped
     `entities`, `components`, `synced tags`), sort tables by `sql_table_name`.
   - Within global entities that reference other global entities via FK, keep
     foreign keys valid (SQLite allows forward table references in `CREATE
     TABLE` DDL and validates FKs at DML time, so alphabetical `sql_table_name`
     order is always valid and split-invariant).
5. **Canonical `noon plan`, `rir.rs`, and ESM emission (`src/rir.rs`, `src/plan.rs`, `src/emit/`):**
   - Emit a `files:` header in `noon plan` **only** when more than 1 `.12pm`
     file was loaded, listing canonical relative paths sorted lexicographically
     (leaving single-file `noon plan` output uncluttered). Update existing
     golden `.plan` files (`tests/plan/*.plan`, `examples/screenplay.plan`) for
     the canonical section sorting and upgraded index diagnostics.
   - Never rely on `TableRef(usize)` or AST declaration order in `rir.rs`,
     `plan.rs`, or `emit/`:
     - Sort `RoutePlan.slices` canonically (scopes by name, then synced
       entities by name, then scalar count slices by `(table_name,
       aggregate_key)`), sort `joined_tags`, `joined_components`,
       `pruned_components`, `hoisted_guards.predicates`, and `index_warnings` by
       name.
     - Sort `server actions`, `seeds`, and `routes` canonically in `noon plan`.
     - Emit all top-level JS declarations and dispatch/metadata tables
       (`INITIAL_RESOURCES`, `Routes`, `__BOOL_COLS`, `__TABLE_PROJECTORS`,
       `__TABLE_SQL`, `policy_*`, `__MUTATIONS`, `__SERVER_ACTIONS`, `seeds`,
       `checkRouteAuthGate`, `matchRoute`, `loadRouteSnapshot`,
       `renderRouteSSR`, `mountRoute`, `def`, `client def`, `predicate`,
       `query`, `mutation`, `server action`, `seed`, `view`, `style`) in
       canonical sorted order by name/specificity (with `const` and `derive` in
       canonical Kahn order, and deduplicated compiled `Regex` tables sorted by
       `(pattern, ignore_case)`).

---

## 2. Exact column pruning, SQL predicate pushdown, and index analysis

### 2.1 Type-directed, table-qualified, transitive column tracking

Replace untyped AST field-name harvesting in `src/rir.rs` with type-directed
column tracking recorded during type-checking (`src/check/expr.rs`,
`src/tir.rs`):

- Add `read_columns: BTreeMap<TableRef, BTreeSet<String>>`,
  `called_defs: BTreeSet<usize>`, and `called_queries: BTreeSet<usize>` to
  `DefInfo`, `DeriveInfo`, `QueryInfo`, `ViewInfo`, and `PredicateInfo` in
  `src/tir.rs`.
- Whenever `ExprChecker` resolves a column access on `Ty::Scope(i)`,
  `Ty::Entity(i)`, or `Ty::Component(i)` (including inside `.where`, `.join`,
  `.order`, `.then_order`, `.select`, `every ... order:`, `def` / `client def`
  bodies, and view event handlers `on_click`/`on_focus`/`on_input`/`on_submit`),
  record `(tref, col_name)` in the enclosing declaration's `read_columns`.
  Also record `TableRef::Entity`/`Scope` FK columns compared in `.where`/`.join`
  and `TableRef::Component` presence checks (`with:` / `without:` / `.get(Comp)`).
  `ViewInfo.read_columns` and `ViewInfo.called_defs` include reads and
  `def`/`client def` calls inside view event handlers.
- In `plan_route` (`src/rir.rs`):
  1. Compute the transitive closure of reachable `views`, `derives`, `queries`,
     and `defs` (both `def` and `client def`) starting from the route's target
     view.
  2. Union `read_columns` across all reachable declarations for every
     `TableRef`—covering scopes, synced entities, **and synced components**.
  3. In `build_table_slice`:
     - Project `id`, `_scope` on scoped entities **only** when
       `(tref, "_scope")` is in `read_columns` (e.g., via `.scope`) or the slice
       has no single `scope_binding`, and **only** non-`server` columns present
       in `read_columns[tref]`. Remove the `set.is_empty()` fallback so a table
       whose rows are only inspected via `.id`, `.has?(Tag)`, or `.get(Comp)`
       projects solely `id`.
     - For each joined synced component `c_idx`, always select
       `(comp_alias.entity_id IS NOT NULL) AS __has_<Comp>`, and project
       **only** non-`server` columns present in
       `read_columns[TableRef::Component(c_idx)]`. If zero component data
       columns are projected (presence-only check), emit `has_<Comp>` in `wire:`
       and zero component data columns in SQL `SELECT` or `wire:`.
     - Keep `read_columns` for client wire projection strictly separate from
       server-side row policy evaluation: policies continue reading full rows
       locally from SQLite without leaking policy-only columns onto the wire.

### 2.2 General SQL predicate pushdown (`SqlPred` IR)

Add a typed SQL predicate IR (`SqlVal` / `SqlPred`) to `src/rir.rs`:

- **`SqlVal` variants:** `Int(i64)`, `Float(f64)`, `Bool(bool)` (bound as
  SQLite integer `0`/`1`), `Str(String)` (including unit enum variant names),
  `RouteParam { param_name: String, col: Option<String>, ty: Ty }` (restricted
  to depth-0 `param`/`param.id`, depth-1 direct column `param.col`/`param.scope`
  → `_scope`, or depth-2 `.id` on a direct FK/scope column; deeper FK traversals
  stay `Dynamic`), `QueryParam { name: String, ty: Ty }`, and compile-time
  `Const(usize)` scalars/lists. All bound parameters apply `sql_bind_expr`
  (`Bool` → `0`/`1`, `Entity`/`Scope`/`Id` → `idOf(...)`).
- **`SqlPred` variants:** `Eq { col, val, nullable }`,
  `Neq { col, val, nullable }`, `Cmp { col, op, val }` (`<`, `<=`, `>`, `>=`),
  `In(col, Vec<SqlVal>)` (empty list lowers to `0 = 1`), `IsNull(col)`,
  `IsNotNull(col)`, `HasTag(tag_idx)`, `WithoutTag(tag_idx)`,
  `HasComp(comp_idx)`, `WithoutComp(comp_idx)`, `And(Vec<SqlPred>)`,
  `Or(Vec<SqlPred>)`, and `True`. Logical `!` in source is normalized via De
  Morgan's laws down to NULL-safe atomic `SqlPred` variants—never emitting raw
  SQL `NOT (...)` over any predicate that can evaluate to SQL `UNKNOWN`; if a
  negated subexpression cannot be normalized soundly, treat it as `Dynamic`.

**Extraction and soundness rules:**

1. **Call-site parameter substitution:** Traverse `route → view → child view* →
   derive/query → upstream derive*`, maintaining a substitution map from formal
   parameters to `SqlVal` (or `Dynamic` when bound to a `client resource`, loop
   variable, or non-pushable expression).
   - For `route "/items/:item" -> ItemDetail(item: Item)` calling
     `ItemAttachments(item)` whose `.where` is `a.item == item` (or
     `a.item == item.id`), substitute `item` → `RouteParam("item")` and lower to
     `t.item = ?` bound to `idOf(__param_item)`.
   - Symmetric comparisons (`item == a.item`, `100 < x.price`) normalize the
     column to the LHS and flip `<`/`<=`/`>`/`>=` accordingly.
2. **Exact SQLite 3-valued NULL and `Bool` fidelity:**
   - Bare boolean column `row.flag` lowers to `t.flag = 1`; `!row.flag` lowers
     to `t.flag = 0`.
   - Non-nullable column: `==`, `!=`, `<`, `<=`, `>`, `>=` lower to `=`, `!=`,
     `<`, `<=`, `>`, `>=`.
   - `Option<T>` column:
     - `row.col == None` → `t.col IS NULL`
     - `row.col != None` → `t.col IS NOT NULL`
     - `row.col == Some(v)` → `t.col = ?` (indexable; SQL `NULL = v` is falsy,
       matching `None == Some(v) == false`)
     - `row.col != Some(v)` → `t.col IS NOT ?` (matches `NULL` rows, matching
       `None != Some(v) == true`)
     - `row.col == opt_val` / `row.col != opt_val` (where `opt_val` has type
       `Option<T>`) → `t.col IS ?` / `t.col IS NOT ?` so runtime `None == None`
       evaluates to true and `None != Some(v)` evaluates to true.
   - `String`, `Id<T>`, `OrderKey`, and unit `enum` comparisons rely on SQLite's
     default `BINARY` collation, matching Noon's `strCmp`.
3. **Sound partial pushdown:**
   - For `A && B`, if `A` lowers to `SqlPred` and `B` is `Dynamic` (e.g., reads
     a `client resource` or calls a `def`), push `A` into SQL and keep the full
     `A && B` filter in the client/SSR derive.
   - For `A || B`, push only if **both** `A` and `B` lower cleanly (otherwise
     widen that conjunct to `True`). Fold disjunctions of equalities on the same
     column (`t.col = ? OR t.col = ?`) into `t.col IN (?, ?)`.
   - Push `with:`/`without:` tag/component filters into SQL `WHERE`
     (`alias.entity_id IS NOT NULL` / `IS NULL`) when every consumer of the
     table on that route requires the same presence constraint.
4. **Route-level coalescing across multiple consumers of table `T`:**
   - Deduplicate structurally identical predicates (`P1 == P2` → `P1`).
   - If any row-fetching consumer of `T` on the route has `True` (unfiltered
     `T.all`), widen the coalesced row slice to `True` (preserving PK/scope
     filters).
   - Otherwise coalesce via `Or([P1, ..., Pk])`, factoring common `And` prefixes
     (`(A && B) || (A && C)` → `A && (B || C)`) and folding equalities on the
     same column into `IN (...)`.
   - Consumers of `T` that are pure `.count` aggregates remain separate scalar
     slices (Section 3.1) and never force row slices to widen.
5. **Server-side relational SQL lowering (`src/emit/js.rs`):**
   - Lower `query`, pure-synced relational `derive` calls, and inline relational
     chains executed inside `server action`s, `seed`s, and `backfill`s to
     parameterized SQLite `SELECT ... WHERE ...` using the same `SqlPred`
     builder instead of loading whole tables via `__srvAllRows`.
   - Push `ORDER BY`, `LIMIT`, `OFFSET`, and `SELECT COUNT(*)` into SQL **only
     when** 100% of `.where` and `with:`/`without:` predicates lowered to SQL
     (zero residual JS filter), there is no unlowered `.join`, and all
     `.order`/`.then_order` keys lowered to SQL columns (or the chain is
     unordered, using `ORDER BY t.id COLLATE BINARY ASC`). Whenever any residual
     JS predicate, non-SQL sort key, or unlowered `.join` remains, push only the
     sound `WHERE` prefix to SQLite and apply the residual filter, sort,
     `.offset`, `.limit`, or `.count` in JS on the narrowed result set.
   - Ensure `plan_route` traverses `ViewInfo.called_queries` and
     `DeriveInfo.called_queries` alongside `called_derives`.

### 2.3 SQLite-accurate index analysis in `noon plan`

Upgrade index analysis (`src/rir.rs`) to mirror SQLite's B-tree query planner:

1. Normalize every declared index via `canonical_index_sql_cols(idx, is_scoped)`
   (prepending `_scope` for scoped tables).
2. Extract top-level `AND` constraints from the slice's `SqlPred`:
   - `eq_cols`: columns constrained by `=`, `IS NULL`, or 1-element `IN` (plus
     `_scope` when scoped, `id` when PK-bound).
   - `in_cols`: columns constrained by multi-element `IN`.
   - `range_cols`: columns constrained by `<`, `<=`, `>`, `>=`.
3. Score each index left-to-right:
   - Consume the maximal leading prefix in `eq_cols` (in any order).
   - Optionally consume at most one column in `in_cols` or `range_cols`
     (stopping further filter-prefix consumption per SQLite's rule).
   - Match remaining index columns (or the single range column) against
     `order_by` keys, verifying consistent sort direction (`ASC` vs. `DESC`; all
     matched `ORDER BY` keys must share the same direction so SQLite can scan
     the `ASC` B-tree forward or in reverse) and SQLite NULL-order compatibility
     (`ASC` aligns with non-nullable or `Nulls::First`; `DESC` aligns with
     non-nullable or `Nulls::Last`; nullable `ASC NULLS LAST` requires a temp
     sort).
   - Recognize when a `UNIQUE` index on the matched filter + sort columns, or an
     explicit `id` column in an all-`ASC` sort, eliminates the trailing `id ASC`
     tie-break sort. (Under a `DESC` primary sort, an `ASC` index containing
     `id` still requires an `id ASC` tie-break sort unless the leading columns
     are `UNIQUE`.)
   - Check the covering condition (when no `LEFT JOIN`s are present): every
     base-table column referenced in `WHERE`, `ORDER BY`, and projected `SELECT`
     is present in the index (`id` is **not** implicitly stored in SQLite
     secondary indexes on `TEXT PRIMARY KEY` rowid tables; it must appear
     explicitly in the index columns, or be absent from `SELECT`/`ORDER BY` as
     in `SELECT COUNT(*)`).
   - Recognize built-in indexes: `PRIMARY KEY (<tbl>.id)` for PK lookups and
     unscoped `ORDER BY id COLLATE BINARY ASC` with no extra `WHERE`, and
     `idx_<tbl>__scope` for scoped tables.
4. Emit truthful status in `noon plan`:
   - `PRIMARY KEY (<tbl>.id)`
   - `COVERING INDEX <name> (count)` / `INDEX <name> (count)` *(for scalar
     `COUNT(*)` slices)*
   - `COVERING INDEX <name> (seek + ordered)`
   - `INDEX <name> (seek + ordered)`
   - `INDEX <name> (seek + tie-break sort)` *(no index warning)*
   - `INDEX <name> (seek only; temp sort on <cols>)` *(no full-scan warning)*
   - `FULL SCAN` *(emits `index warnings:` entry with a concrete suggested
     `index` column list)*

---

## 3. Relational `.count` and `.offset(n)`

### 3.1 Relational `.count -> Int`

- **Syntax:** Bare zero-argument terminal combinator (no `()`):
  ```ruby
  derive OpenCount -> Int
    Task.all
      .where do |t| t.status == TaskStatus::Open end
      .count
  end
  ```
  Writing `.count()` is a compile error with hint ``write `.count` without `()` ``.
- **Stage and context rules:**
  - Terminal combinator (like `.first` and `.any?`); cannot be followed by
    additional stages.
  - Valid in `derive`, `query`, `server action`, `seed`, and `backfill`
    (rejected in `policy` and `predicate`, which remain `.any?`-only). Writing
    `Table.count` directly emits a hint ``use `Table.all.count` ``.
  - Valid after a relational root (`Table.all`, `Table.in`, `Table.where`, or
    upstream relational `derive`), `.where`, or `.join`.
  - Rejected after `.order`, `.then_order`, `.limit`, `.offset`, or `.select`
    in the same chain with hint ``remove ordering/slicing/projection before `.count`, or use `.length` on the resulting list``.
    Calling `.count` on an upstream relational `derive` counts the upstream
    derive's rows (and is ineligible for a scalar `SELECT COUNT(*)` slice if the
    upstream derive has `.limit`, `.offset`, or `.join`).
- **Incremental client maintenance (`runtime/client_store.mjs`):**
  - Single-table relational `.count` derives (over `Table.all`/`Table.in` +
    optional `.where`) compile to an $O(\Delta)$ / $O(1)$-memory counter node
    (`kind: "relational_count"`). On each row delta, evaluate `oldMatch` and
    `newMatch`, adjust the integer count by `-1`/`0`/`+1`, and notify downstream
    derives only when the integer count changes.
  - Joined `.count` derives fall back to recomputing cleanly on upstream deltas.
- **Scalar aggregate route slices (`src/rir.rs`, `src/emit/`, `runtime/server_host.mjs`, `runtime/client_store.mjs`, `runtime/driver.mjs`):**
  - A `.count` derive call reachable on a route is eligible for a **scalar
    aggregate slice** when it is a single-table, non-joined relational `.count`
    whose arguments (if any) bind to static `SqlVal`s (route params/consts),
    whose `.where` predicates have no `client resource`/`client tag` reads, and
    either (a) no row-fetching consumer of `T` exists on the route or (b) `T`'s
    coalesced row slice does not cover this `.count`'s predicate (so the row
    slice is never forced to widen). Ineligible `.count` calls (dynamic
    arguments, client-state filters, upstream `.limit`/`.offset`, or `.join`s)
    fall back to standard row slices.
  - Aggregate slice key: canonical `[deriveName, ...paramIds].join(":")`
    (matching `derive_<Name>`'s memo key).
  - **SQL and policy truthfulness:**
    - When `T`'s `Action::Read` policy is hoisted or unconditional (no per-row
      condition) AND 100% of `.where`/`with:`/`without:` filters lower to SQL,
      emit `SELECT COUNT(*) AS count FROM <tbl> AS t ...`.
    - When `T` has an unhoisted row-level `Action::Read` policy or a residual JS
      `.where` filter, the server queries matching rows inside the read
      transaction, filters by policy/residual predicate in JS, and emits only
      the scalar `Int` count on the wire; `noon plan` prints the actual SQL
      executed and notes `(policy-filtered count)` / `(residual-filtered count)`
      rather than claiming `SELECT COUNT(*)`.
  - **Snapshot wire, hydration, `ClientStore`, and `session_changed`:**
    - `loadRouteSnapshot` returns `aggregates: { [key]: count }` alongside
      `slices` and `viewer`. `server_host.mjs` (`__noon_init`), `emit/view.rs`
      (SSR, browser hydration, `refreshRoute`), `runtime/driver.mjs`
      (`connectPath`, `refreshClient`), and
      `ClientStore.applySnapshot(slices, viewer, aggregates)` all thread
      `aggregates`.
    - `ClientStore.resetAll()` clears `this.aggregates.clear()` on
      `session_changed` so signed-out users' aggregate counts never leak across
      sessions.
    - In `derive_<Name>(__store, ...)`, if `__store.hasAggregate(__key)` is
      true, return the scalar node backed by `this.aggregates.get(__key)`
      (incrementing `derive_stats` and notifying downstream compute derives
      whenever the integer changes on snapshot refresh); otherwise evaluate
      incrementally via `kind: "relational_count"` over `this.tables`.
  - `noon plan` prints scalar slices explicitly:
    ```text
    1. Task (count: OpenCount)
       sql: SELECT COUNT(*) AS count FROM task AS t WHERE t.status = ?
       wire: [count]
       index: COVERING INDEX idx_task_by_status (count)
    ```
  - `derives:` in `noon plan` reports single-table `.count` derives as
    `incremental (relational count)`.

### 3.2 Relational `.offset(n)`

- **Syntax:**
  ```ruby
  query TaskPage(status: TaskStatus, skip: Int, take: Int) -> [Task]
    Task.all
      .where do |t| t.status == status end
      .order(desc: true) do |t| t.created_at end
      .offset(skip)
      .limit(take)
  end
  ```
- **Canonical stage order:** `.offset(n)` must appear **before** `.limit(m)` (if
  `.limit` is present) and after `.where`/`.join`/`.order`/`.then_order`.
  Writing `.offset` after `.limit` is a compile error with hint
  ``place `.offset(...)` before `.limit(...)` ``. Duplicate `.offset` in the
  same chain is rejected, and `.where`, `.join`, `.order`, `.then_order`, and
  `.count` cannot follow `.offset`; `.limit`, `.select`, and `.first` may follow
  `.offset`.
- **Type and runtime semantics:**
  - `n` must have type `Int`.
  - Add `checkOffset(n)` in `runtime/core.mjs` trapping `InvalidOffset` when
    `!Number.isInteger(n) || n < 0` (mirroring `checkLimit(n)`).
  - `.offset(n)` with `n >= rows.length` yields `[]` (or `None` with `.first`)
    without trapping.
  - Unordered chains with `.offset` sort deterministically by
    `id COLLATE BINARY ASC` before skipping `n` rows.
  - SQLite lowering: emits `LIMIT ? OFFSET ?` when both `.offset` and `.limit`
    are present, and `LIMIT -1 OFFSET ?` when `.offset` appears without
    `.limit` (subject to Section 2.2 item 5's zero-residual-filter soundness
    guard).
  - Client relational derives containing `.offset` use the full-pipeline
    recompute path (`needs_full = true`, matching `.limit`).

---

## 4. Deterministic `Map<K, V>`, `[T].group_by`, `[T].sort_by`, and `fk.id` fix

### 4.1 Canonical sorted-key `Map<K, V>`

- **Type syntax & reservation:** Add `Map<K, V>` (`Ty::Map(Box<Ty>, Box<Ty>)` in
  `src/tir.rs`) and reserve `Map` in `is_reserved_pascal_name`.
- **Allowed key types `K`:** Add a dedicated `Ty::is_valid_map_key_type` helper
  allowing `Int`, `Bool`, `String`, `Instant`, `Id<T>`, `OrderKey`, and unit
  `enum`s (distinct from `Ty::is_valid_key_type` used for view `.each(key:)`).
  - Reject `Float`, `Option<T>`, `Result<T, E>`, `[T]`, `Map`, tuples, structs,
    and entity/scope handles as map keys.
  - When an entity or scope type `E` is used as a map key, emit a teaching hint:
    ``use `Id<E>` via `.id` as the `Map` key``
- **Nested `Option` and `Unit` sound representation:**
  - Noon's runtime represents `Option<T>` as unboxed `T | null` and `Unit` as
    `null`. To prevent `Some(None)` or `Some(Unit)` from collapsing into `None`
    in `Map.get`, `[T].first`, `[T].last`, and `Option.unwrap_or`, reject
    `Option<Option<T>>` and `Option<Unit>` in `resolve_type` (and reject
    `Option<_>` or `Unit` as `Map` value type `V` or as the element type of
    `[T].first`/`.last`) with teaching hints:
    ``use an explicit `enum` instead of nested `Option<Option<T>>` `` and
    ``use a `Bool` or `enum` instead of `Option<Unit>` ``.
- **Schema, trust, and wire boundaries:**
  - `Map<K, V>` is an in-memory value type; it is **not** valid as a database
    table or component column type (compile error with hint: ``store relational
    key-value data in an `entity` table``).
  - `Map<K, V>` is wire-safe for `server action`, `mutation`, and `seed`
    parameters and return values when **both** `K` and `V` are wire-safe
    (rejecting `Id<ServerEntity>` keys as well as server-only or non-wire
    values; `is_server_only_type`, `contains_viewer_type`,
    `forbidden_wire_type`, and `forbidden_seed_type` all recurse into both `K`
    and `V`), and is valid in `client resource` fields when both `K` and `V`
    are client-safe.
  - Wire serialization and hydration:
    - Over JSON and the wire, `Map<K, V>` serializes (via
      `NoonMap.prototype.toJSON` and `__projectVal`) as a canonical key-sorted
      array of `[key, value]` pairs (avoiding JS `Object` string-key coercion
      and `JSON.stringify(new Map()) === "{}"`).
    - `__projectVal` (`src/emit/js.rs`) recursively projects `Map` values
      (`case "map":`) before returning from `server action`s, stripping all
      `server` columns from synced entity/scope rows anywhere inside `V`
      (including nested structs, lists, `Option`, `Result`, and nested `Map`s).
    - `__validateVal` validates `case "map":` as an array of 2-element `[k, v]`
      pairs where every `k` passes `spec.key`, every `v` passes `spec.val`, and
      no duplicate keys appear in the wire array.
    - Add recursive `__hydrateVal(v, spec)` on both server (after
      `__validateVal` in `executeServerAction` / `executeMutation` /
      `__resolveSeedVal`, before running policies or bodies) and client
      (wrapping `dispatchAction` return values when `ret` contains `Ty::Map`)
      so wire `[[k, v], ...]` arrays are hydrated back into `NoonMap` instances
      with the key comparator for `K`. Add `case "map":` to
      `__serializeSeedResult`.
- **Value semantics & surface API:**
  - `Map<K, V>` enforces true value semantics via copy-on-write on `NoonMap`:
    each `NoonMap` tracks a `shared` flag (initially `false`; `true` on
    top-level `const` maps and marked `true` whenever a map value is read from
    a local variable, stored in a struct/tuple/list/map/`client resource`, or
    returned). Calling `.set(k, v)` or `.remove(k)` on a mutable local `m`
    emits `m = m.set(k, v)` / `m = m.remove(k)` where `NoonMap` mutates in
    place in $O(1)$ amortized time when `!this.shared`, and clones its backing
    `Map` into a fresh unshared `NoonMap` first when `this.shared` is `true`.
    Tight build loops stay $O(1)$ per insert while `m2 = m1; m2.set(...)`,
    `m2 = m1; m1.set(...)`, and `m = CONST_MAP; m.set(...)` never alias.
  - Mutating methods (`.set`, `.remove`) are **statement-only** on mutable
    local variables (rejected in expression position, rejected on parameters,
    loop variables, `const`s, and rejected inside `view`, `StaticRouteView`,
    `policy`, `predicate`, and `const` bodies).

  | Spelling | Return type | Semantics |
  |---|---|---|
  | `Map.empty` | `Map<K, V>` | Bare (no `()`). Empty map; requires type context (e.g., `m: Map<String, Int> = Map.empty` or return type) when uninferrable. |
  | `m.set(k, v)` | statement | Inserts or overwrites entry `k -> v` on mutable local `m`. |
  | `m.remove(k)` | statement | Removes `k` if present (no-op if absent) on mutable local `m`. |
  | `m.get(k)` | `Option<V>` | Returns `Some(v)` or `None`. |
  | `m.has?(k)` | `Bool` | Returns `true` iff `k` is present. |
  | `m.length` | `Int` | Bare (no `()`). Entry count. |
  | `m.keys` | `[K]` | Bare (no `()`). Keys in canonical sorted order. |
  | `m.values` | `[V]` | Bare (no `()`). Values ordered by their canonical sorted keys. |
  | `m.entries` | `[(key: K, value: V)]` | Bare (no `()`). Named `(key:, value:)` tuples in canonical sorted key order. |

- **Canonical key order & equality (`runtime/core.mjs`, `runtime/client_store.mjs`):**
  - `NoonMap` wraps a JS `Map` for $O(1)$ amortized `.get`/`.has?`/`.set`/`.remove`.
  - Canonical key comparator: numeric `<` for `Int`/`Instant`, `false < true`
    for `Bool`, `strCmp` (`COLLATE BINARY`) for `String`/`Id<T>`/`OrderKey`/unit
    `enum`.
  - `deepEq` and `structuralEq` compare `NoonMap` instances by entry set
    (independent of insertion order).

### 4.2 `[T].group_by`

- **Syntax:**
  ```ruby
  by_parent = children.group_by do |c| c.parent.id end
  ```
- **Type:** Given receiver `[T]` and block returning `K` (where `K` is a valid
  `Map` key type), returns `Map<K, [T]>`.
- **Semantics:** Single $O(M)$ pass. Elements within each `[T]` bucket preserve
  their exact input order from the receiver list.
- **View zero-N+1 guard:** Inside a `view`, `.group_by` increments
  `in_view_each_depth` (the same guard as `.each` and `every`, rejecting
  `Table.get`, `Table.get!`, `query`, and relational `derive` calls inside the
  block; it does **not** set `in_loop`).

### 4.3 Pure stable `[T].sort_by`

- **Syntax:**
  ```ruby
  sorted = items.sort_by(desc: is_desc, nulls: Nulls::Last) do |x| x.price_cents end
  ```
- **Type & options:**
  - `desc: Bool` (optional, default `false`; accepts any `Bool` expression,
    including `client resource` fields and locals).
  - `nulls: Nulls::First | Nulls::Last` (optional static built-in enum, default
    `Nulls::Last`).
  - Block return type must satisfy `Ty::is_sortable_type` (`Int`, `Float`,
    `Bool`, `String`, `Instant`, `OrderKey`, `Id<T>`, unit `enum`, or
    `Option<...>` of any of those).
  - Returns a new `[T]` without mutating the receiver.
- **Evaluation & comparison semantics:**
  - **Schwartzian evaluation:** Evaluate `key_expr` once per element in input
    order (`0..xs.length`), so any trap occurs deterministically at the first
    failing element and key cost is $O(N)$ rather than $O(N \log N)$.
  - **Comparator:** Exact parity with SQLite & relational `.order`:
    - `None` vs. `Some(_)` ordered strictly by `nulls:` regardless of `desc:`.
    - `String`, `Id<T>`, `OrderKey`, and unit `enum`: `strCmp` (`COLLATE BINARY`).
    - `Int`, `Float`, `Instant`, `Bool`: exact numeric/boolean order (Noon
      canonicalizes `-0.0` → `0.0` and forbids `NaN`/`Infinity`).
    - **Stability:** Equal keys break ties by original input index `i`.
  - Relational `.order` remains static so `noon plan` verifies database indexes
    statically; dynamic server-side sorting dispatches across static relational
    chains with `case`.

### 4.4 FK `.id` codegen fix (`src/emit/js.rs`)

- When emitting `ExprKind::Field` with `field.name == "id"` on any expression of
  type `Ty::Entity(_)` or `Ty::Scope(_)`, always emit `idOf(<target>)` rather
  than `<target>.id`. This ensures both hydrated row objects (`parent.id`) and
  foreign-key column values stored as raw UUID strings (`child.parent.id`)
  reliably yield `Id<T>` instead of `undefined`.

---

## 5. Pure standard library and compile-time linear-time `Regex`

All string offsets, lengths, splits, and regex match positions operate on
**Unicode scalar values (code points)**, matching Noon's existing `.length` and
`.slice(start, end)` semantics.

### 5.1 `String` methods

| Spelling | Return type | Exact semantics |
|---|---|---|
| `s.to_upper` | `String` | Bare (no `()`). Unicode uppercase, mirror of `.to_lower`. |
| `s.contains(sub: String)` | `Bool` | Literal substring test (`s.contains("") == true`). |
| `s.starts_with(prefix: String)` | `Bool` | Literal prefix test. |
| `s.ends_with(suffix: String)` | `Bool` | Literal suffix test. |
| `s.index_of(sub: String)` | `Option<Int>` | First occurrence as a **Unicode scalar index** (`Some(i)` where `s.slice(i, i + sub.length) == sub`), or `None`. `s.index_of("") == Some(0)`. |
| `s.split(sep: String)` | `[String]` | Splits on literal `sep`. If `sep == ""`, returns Unicode scalar strings (`Array.from(s)`, never splitting surrogate pairs; `"".split("") == []`). Otherwise standard literal split (`"".split(",") == [""]`). |
| `s.replace(from: String, to: String)` | `String` | Replaces all non-overlapping literal occurrences of `from` with literal `to` (no `$1`/`$&` expansion). If `from == ""`, inserts `to` at Unicode scalar boundaries (before first scalar, between every pair of scalars, and after the last scalar; `"".replace("", "x") == "x"`). |
| `s.parse_int` | `Option<Int>` | Bare (no `()`). Strict base-10 signed integer matching `^-?[0-9]+$` checked with `BigInt` against `[-9_007_199_254_740_991, 9_007_199_254_740_991]` (avoiding IEEE 754 rounding near `±2^53`), canonicalizing `"-0"` → `Some(0)`. No implicit trimming; never traps. |
| `s.parse_float` | `Option<Float>` | Bare (no `()`). Strict finite decimal/scientific float matching `^-?(?:[0-9]+(?:\.[0-9]+)?|\.[0-9]+)(?:[eE][+-]?[0-9]+)?$`; rejects whitespace, `NaN`, `Infinity`, and overflow to `±Infinity`; canonicalizes `-0.0` → `Some(0.0)`. Never traps. |

### 5.2 `[T]` methods

| Spelling | Receiver | Return type | Exact semantics |
|---|---|---|---|
| `xs.first` | `[T]` | `Option<T>` | Bare (no `()`). `Some(xs[0])` or `None` when empty (rejects `T = Option<_> \| Unit`, Section 4.1). |
| `xs.last` | `[T]` | `Option<T>` | Bare (no `()`). `Some(xs[xs.length - 1])` or `None` when empty (rejects `T = Option<_> \| Unit`, Section 4.1). |
| `xs.contains(x: T)` | `[T]` | `Bool` | Structural `deepEq` membership check (requires `T` to support `==`). |
| `xs.join(sep: String)` | `[String]` | `String` | Joins with `sep`; compile error on non-`[String]` receiver. |
| `xs.any? do \|x\| cond end` | `[T]` | `Bool` | Short-circuit existential check (`cond: Bool`). |
| `xs.all? do \|x\| cond end` | `[T]` | `Bool` | Short-circuit universal check (`[].all? ... == true`). |
| `xs.filter do \|x\| cond end` | `[T]` | `[T]` | Pure order-preserving filter (`cond: Bool`). |
| `xs.map do \|x\| expr end` | `[T]` | `[U]` | Pure order-preserving transform. |
| `xs.group_by do \|x\| k end` | `[T]` | `Map<K, [T]>` | Section 4.2. |
| `xs.sort_by[(desc:, nulls:)] do \|x\| k end` | `[T]` | `[T]` | Section 4.3. |

- Add `"all?"`, `"filter"`, `"map"`, `"group_by"`, and `"sort_by"` to
  `is_combinator_block_method` in `src/parser.rs`.
- All `[T]` block combinators (`.any?`, `.all?`, `.filter`, `.map`, `.group_by`,
  `.sort_by`) require a single `|x|` block parameter and reject empty `()`
  parens (`xs.filter() do ... end`, `xs.sort_by() do ... end`) with
  `empty_parens_call_diag`.
- Inside a `view`, every `[T]` block combinator (`.any?`, `.all?`, `.filter`,
  `.map`, `.group_by`, `.sort_by`) increments `in_view_each_depth` (matching
  `.each` and `every`, never `in_loop`) so `Table.get`, `Table.get!`, `query`,
  and relational `derive` calls cannot execute per element.
- In `src/check/expr.rs`, replace the existing `[T].first` rejection arms with
  `[T].first -> Option<T>`, and narrow `looks_like_relational_chain` so
  `DeriveName.first` and `DeriveName.any?` dispatch as `[T]` list methods (not
  relational chains) whenever: (a) `self.kind` does not allow relational chains
  (e.g., `View`, `Handler`, `LocalDef`, `Def`, `Mutation`), (b) the referenced
  derive is `DeriveKind::Compute`, or (c) for `.any?`, `self.kind` is outside
  `Policy`/`Predicate` and `!self.in_rel_where`. Bare `xs.any?` without a
  `do |x| cond end` block on a `[T]` list is a compile error with hint
  ``add `do |x| <Bool> end`, or use `.length > 0` ``.

### 5.3 `Int`, `Float`, and `Option<T>` methods

| Spelling | Receiver | Return type | Exact semantics |
|---|---|---|---|
| `n.abs` | `Int` | `Int` | Bare (no `()`). Exact absolute value (safe because 53-bit signed range is symmetric). |
| `n.min(other: Int)` | `Int` | `Int` | Smaller of `n` and `other`. |
| `n.max(other: Int)` | `Int` | `Int` | Larger of `n` and `other`. |
| `x.abs` | `Float` | `Float` | Bare (no `()`). `floatCanon(Math.abs(x))`. |
| `x.min(other: Float)` | `Float` | `Float` | `floatCanon(x < other ? x : other)`. |
| `x.max(other: Float)` | `Float` | `Float` | `floatCanon(x > other ? x : other)`. |
| `opt.unwrap_or(default: T)` | `Option<T>` | `T` | Returns inner value on `Some(v)` without evaluating `default` (short-circuit), or evaluates and returns `default` on `None`. |

- `opt.unwrap_or(default: T)` propagates `Some(T)` as the expected type when
  checking `default` (so `[]` and `Map.empty` infer cleanly) and lowers to
  `((<opt>) ?? (<default>))` so short-circuiting works identically with `await`
  inside `default` in `server action`s, `client def`s, and event handlers.
- Update `JsEmitter::infer_expr_ty` (or record `TirProgram.expr_types`) for all
  new `Map`, `String`, `[T]`, `Option`, and `Regex` expressions so downstream
  `.id` (`idOf`), `.length` (`strLen`), and `strCmp` always see exact types.

### 5.4 Compile-time linear-time PikeVM `Regex`

- **Reserved built-in types:** Reserve `Regex` and `RegexMatch` in
  `is_reserved_pascal_name` (`src/tir.rs`).
- **Trust, wire, and equality boundaries:** `Regex` and `RegexMatch` are pure,
  deterministic in-memory values valid in `const`, `def`, `client def`,
  `derive` (compute and relational `.where`, never pushed to SQL), `query`,
  `view`, `mutation`, `server action`, `seed`, `backfill`, `policy`, and
  `predicate`. Neither `Regex` nor `RegexMatch` is valid as a SQL column type,
  `client resource` field (checked recursively alongside server-only/`Viewer`
  field checks on `client resource`), `Map` key, or parameter/return type of a
  `server action`, `mutation`, or `seed`. `Regex` does not support `==`/`!=` or
  `[T].contains` (compile error with hint ``compare source strings or match
  results instead``); `RegexMatch` supports structural `==`/`!=`.
- **Compile-time construction:**
  ```ruby
  PRICE_RE = Regex.compile("\\$(\\d+(?:\\.\\d{2})?)")
  KEYWORD_RE = Regex.compile("\\bvintage\\b", ignore_case: true)
  ```
  - `Regex.compile(pattern: String[, ignore_case: Bool]) -> Regex` requires a
    compile-time constant string literal (no interpolation, no runtime variable)
    and optional static `Bool` literal `ignore_case:` (default `false`).
  - The zero-crate Rust regex compiler (`src/regex_vm.rs`) parses `pattern`
    during `noon check`, validates the linear-time subset, compiles it to flat
    PikeVM bytecode, enforces a static instruction budget (**4,096 instructions**
    max, preventing bounded-repetition blowup like `a{1000000}`), and records
    deduplicated compiled bytecode in `TirProgram` sorted canonically by
    `(pattern, ignore_case)` for frozen emission in JS.
- **Supported RE2-style linear-time syntax:**
  - Literal characters (full Unicode scalars) and `.` (any scalar except `\n`).
  - Escapes: `\d` (`[0-9]`), `\D`, `\w` (`[A-Za-z0-9_]`), `\W`, `\s`
    (`[ \t\n\r\f\v]`), `\S`, `\n`, `\t`, `\r`, `\\`, and escaped regex
    metacharacters (`\.`, `\+`, `\*`, `\?`, `\(`, `\)`, `\[`, `\]`, `\{`, `\}`,
    `\|`, `\^`, `\$`, `\/`, `\-`).
  - Character classes `[abc]`, ranges `[a-z0-9._-]`, negated classes `[^...]`,
    and shorthand escapes inside classes (`[\d\s_-]`). Reject empty classes
    `[]`/`[^]`, reversed ranges (`[z-a]`), and ranges involving shorthand
    escapes (`[\d-z]`). Literal `-` is permitted as `\-` or at the start/end of
    a class (`[-a]`, `[a-]`).
  - Anchors and assertions: `^` (start of string), `$` (end of string), `\b` /
    `\B` (ASCII word boundary relative to `[A-Za-z0-9_]`).
  - Quantifiers: `*`, `+`, `?`, non-greedy `*?`, `+?`, `??`, and bounded `{m}`,
    `{m,}`, `{m,n}` (including non-greedy `{m,n}?`), with zero-width repetition
    guards in the PikeVM so patterns like `(a*)*` or `(\b)*` never infinite-loop.
    Reject dangling/empty/double quantifiers (`*a`, `(+a)`, `a**`), malformed
    `{...}` quantifiers (escape literal braces as `\{`, `\}`), and inverted
    bounds `{m,n}` with `n < m`. `{0}` and `{0,0}` compile to epsilon.
  - Alternation `a|b`, capturing groups `(...)` (numbered `1..N`), and
    non-capturing groups `(?:...)`.
  - `ignore_case: true`: expands ASCII letters (`A`–`Z` ↔ `a`–`z`) in literals
    and character classes **before** applying class negation (so `[^a-z]`
    excludes both `a`–`z` and `A`–`Z`). Inline flag groups (`(?i)`, `(?m)`,
    `(?s)`) are rejected at compile time (with hint ``pass `ignore_case: true`
    to `Regex.compile` `` for `(?i)`).
  - **Explicit compile-time rejections with teaching diagnostics:**
    - Backreferences (`\1`..`\9`): ``backreferences are not supported in linear-time `Regex` `` / hint: ``capture the group and compare values in Noon``
    - Lookarounds (`(?=...)`, `(?!...)`, `(?<=...)`, `(?<!...)`): ``lookaround assertions are not supported in `Regex` `` / hint: ``inspect context around `match.start` or `match.end` in Noon``
    - Unrecognized escapes or malformed syntax/ranges/quantifiers: exact error
      message pointing at the `Regex.compile(...)` pattern span.
- **Runtime PikeVM (`runtime/core.mjs`):**
  - ~150-line non-backtracking Thompson/PikeVM operating on `Array.from(text)`
    (Unicode scalar code points), maintaining thread priority order for exact
    RE2 / leftmost-first greedy & non-greedy capture semantics in guaranteed
    $O(n \cdot m)$ worst-case time.
  - `find_all` and `replace` invoke the PikeVM with `(chars, startPos)` on the
    **full** Unicode scalar array (never slicing the string) so `^`, `$`, and
    `\b`/`\B` remain anchored to the original string boundaries. After a
    non-empty match `[start, end]`, search resumes at `end`; after a zero-width
    match `[pos, pos]`, search resumes at `pos + 1` (stopping once
    `startPos > chars.length`, matching RE2/Rust `regex` semantics where
    `Regex.compile("a*").find_all("a")` yields `["a" at 0..1, "" at 1..1]`).
  - `Regex` methods:
    - `re.match?(text: String) -> Bool` — `true` iff `re` matches anywhere in
      `text` (use `^...$` for full-string match).
    - `re.find(text: String) -> Option<RegexMatch>` — leftmost-first match.
    - `re.find_all(text: String) -> [RegexMatch]` — all non-overlapping
      leftmost-first matches using `(chars, startPos)`.
    - `re.replace(text: String, with: String) -> String` — replaces all
      non-overlapping leftmost-first matches with literal string `with` (no
      `$1`/`$&` expansion in `with`).
  - `RegexMatch` members:
    - `m.text -> String` (bare; matched substring)
    - `m.start -> Int` (bare; inclusive Unicode scalar offset)
    - `m.end -> Int` (bare; exclusive Unicode scalar offset, always satisfying
      `text.slice(m.start, m.end) == m.text`)
    - `m.group(index: Int) -> Option<String>` (1-indexed capture group; returns
      `None` if group did not participate or `index < 1` or `index > group_count`)

---

## 6. Foundational choices vs. deferrable features

### Foundational choices (locked in by Spec 0006)

1. **Top-of-file `require "rel/path"` into a whole-program flat namespace**
   with strict portable path rules, disk-case enforcement, symlink confinement,
   diamond deduplication, cycle rejection, and file-split build invariance.
2. **Canonical route specificity ordering and compile-time ambiguity rejection**
   (static literal before `:param`).
3. **Type-directed transitive column pruning and NULL-safe `SqlPred` pushdown**
   (entities + components + `def`s; route slices + server-side queries).
4. **Bare relational `.count -> Int`** (with scalar `SELECT COUNT(*)` slices and
   $O(\Delta)$ client counters) and **`.offset(n)` before `.limit(m)`**.
5. **Canonical sorted-key `Map<K, V>`** with value semantics, **`[T].group_by`**,
   and **pure stable `[T].sort_by`** (keeping relational `.order` static).
6. **Unicode-scalar `String` / `[T]` / `Int` / `Float` / `Option` stdlib** and
   **compile-time linear-time PikeVM `Regex.compile`** (no `/.../` literals).

### Deferrable features (not in Spec 0006)

- File-local `private` helpers or external package namespaces (`use pkg::...`,
  `pub`, `noon.toml`).
- `Set<T>` type and `Map` literal syntax.
- Raw string literals (`r"..."`), runtime `Regex.from_string`, named capture
  groups `(?<name>...)`, Unicode `\p{...}` classes, and linear-time lookarounds.
- Partial/descending SQLite index declarations, SQL `GROUP BY` aggregates,
  typed URL query parameters on `route`, and row-level policy SQL pushdown.
- UI/media/interaction primitives (`Img`, external `Link(href:)`, `Select` /
  `SelectOption`, `Dialog`, `Table`, `KeyBind`, `SimDOM` bubbling), scheduled
  for Spec 0007.

### What this must not preclude

1. **Additive `private` file-local helpers and external packages:** Leaving
   declarations program-visible by default keeps additive `private def` /
   `private CONST` (scoped to `FileId`) and future `noon.toml` + external
   package imports (`use pkg::...` + `pub`) 100% backward-compatible.
2. **Typed URL query parameters and server-paginated subscriptions:**
   `SqlPred`'s `RouteParam` substitution extends cleanly to typed URL query
   params (`route "/items", query: (...)`) without changing `.where`, `.offset`,
   `.limit`, or `.count`.
3. **Keyset pagination and partial/descending SQLite indexes:** Manual keyset
   predicates already lower through `SqlPred`; SQLite row-value `(a, b) < (?, ?)`
   or `DESC` index declarations can plug directly into `rir.rs`'s index analyzer
   later.
4. **Raw string literals (`r"..."`) and linear-time lookarounds:** `Regex.compile`
   accepts any constant string literal, so `Regex.compile(r"\d+")` composes
   directly if raw strings are added later; PikeVM bytecode can adopt
   reverse-pass lookarounds without changing the `Regex` / `RegexMatch` API.
5. **Relational `GROUP BY` / `SUM` / `MIN` / `MAX`:** `[T].group_by` operates on
   lists while relational `.count` is a scalar aggregate terminal, leaving room
   for future relational `.sum`/`.min`/`.max` or SQL `GROUP BY` without syntax
   collisions.

---

## 7. Implementation slices

1. **Slice 1 — Multi-file `require` loader, multi-file spans, and file-split determinism:**
   - Add hard keyword `require` (`src/lexer.rs`), top-of-file `require` AST &
     parser with teaching diagnostics (`src/ast.rs`, `src/parser.rs`),
     `SourceMap` `program_dir`/`slice` (`src/source.rs`), and portable
     cycle-checking `src/loader.rs`.
   - Fix `src/migrate/create.rs` to use `SourceMap::slice(span)` and add missing
     cross-file `.note(...)` on duplicate `auth` and duplicate `route`.
   - Implement `const` dependency DAG + cycle detection + Kahn topo sort,
     canonical Kahn `derive_order`, canonical route specificity + ambiguity
     rejection, sorted DDL, canonical JS emission, `noon plan` `files:` header
     (for multi-file programs), and directory-argument hint in `src/main.rs`.
2. **Slice 2 — Exact column pruning, `SqlPred` pushdown, index analyzer, `.count`, and `.offset`:**
   - Record type-directed `(TableRef, col)` reads and `called_defs` /
     `called_queries` in `src/check/expr.rs` and `src/tir.rs`; update `src/rir.rs`
     for exact entity + component column pruning, `SqlPred` pushdown with
     call-site substitution and NULL-safe SQL lowering, server-side SQL lowering
     for `query`/`derive` calls, and SQLite-accurate index analysis in
     `noon plan`.
   - Implement relational `.count` (including $O(\Delta)$ client counters and
     scalar `SELECT COUNT(*)` route slices) and `.offset(n)` (canonical before
     `.limit(m)`, `checkOffset` / `InvalidOffset`).
3. **Slice 3 — `Map<K, V>`, `[T].group_by`, `[T].sort_by`, and `fk.id` fix:**
   - Add `Ty::Map`, key-type checks, `Map.empty`/`.get`/`.has?`/`.set`/`.remove`/
     `.length`/`.keys`/`.values`/`.entries`, `NoonMap` runtime + canonical
     sorting + `deepEq`/`structuralEq`/wire serialization.
   - Add `[T].group_by` and pure stable Schwartzian `[T].sort_by` (with view
     zero-N+1 loop guards).
   - Fix `src/emit/js.rs` `.id` field access on `Ty::Entity`/`Ty::Scope` to emit
     `idOf(...)`.
4. **Slice 4 — Pure stdlib, compile-time PikeVM `Regex`, tests, and docs (`0.6.0`):**
   - Implement `String` (`.to_upper`, `.contains`, `.starts_with`, `.ends_with`,
     `.index_of`, `.split`, `.replace`, `.parse_int`, `.parse_float`), `[T]`
     (`.first`, `.last`, `.contains`, `.join`, `.any?`, `.all?`, `.filter`,
     `.map`), `Int`/`Float` (`.abs`, `.min`, `.max`), and lazy
     `Option.unwrap_or`.
   - Implement zero-crate Rust regex parser & bytecode compiler
     (`src/regex_vm.rs`) and non-backtracking PikeVM in `runtime/core.mjs`
     (`Regex.compile`, `.match?`, `.find`, `.find_all`, `.replace`,
     `RegexMatch`).
   - Add unit tests, `tests/fail/v06_*`, `tests/plan/v06_*`,
     `tests/drive/v06_*`, multi-file split-invariance & `migrate create`
     integration tests in `tests/suite.rs`, update `docs/language.md`,
     `docs/runtime.md`, `docs/testing.md`, `tests/COVERAGE.md`, and `README.md`,
     and bump version to `0.6.0`.

---

## 8. Acceptance criteria

1. **Multi-file `require` and file-split determinism:**
   - Splitting a full-stack application (with cross-file `const` forward
     references, `enum`s, `struct`s, `scope`, `entity`, `component`, `tag`,
     `policy`, `derive`, `mutation`, `server action`, `seed`, `theme`, `style`,
     `route`, `view`, and `migrations/`) across 6+ files and subdirectories—and
     reordering `require` lines—produces byte-for-byte identical
     `schema_version`, `noon emit-sql`, `noon emit-css`, `noon build`
     (`schema.sql`, `app.css`, `server.mjs`, `client.mjs`), and `noon drive`
     output, plus identical `noon plan` output apart from the sorted `files:`
     header.
   - `noon migrate create` on a multi-file app where column defaults live in a
     `require`d file emits exact default expressions without corrupting bytes.
   - `require` rejects cycles (with multi-hop notes), self-requires, duplicate
     `require`s, `..`/`.`/absolute/backslash paths, `.12pm` suffixes, case
     mismatches, symlink escapes, non-top-of-file placement, migration files,
     and foreign `import`/`use`/`include`/`mod` syntax (`tests/fail/v06_*`).
   - Structurally ambiguous routes (`/items/:a` vs. `/items/:b`) fail
     `noon check` with cross-file notes; `/items/new` always matches before
     `/items/:id` regardless of file or declaration order.
   - Circular `const` definitions fail `noon check`; cross-file `const` forward
     references compile and run without TDZ errors.
2. **Exact column pruning, `SqlPred` pushdown, and index analysis:**
   - A detail route `/items/:item` querying `Attachment.all.where do |a| a.item == item end.order do |a| a.position end` with `index by_item_pos(item, position)` emits `WHERE t.item = ?` in `noon plan`, uses `INDEX idx_attachment_by_item_pos` with zero `FULL SCAN` warnings, and sends only that item's attachments over the wire.
   - Component columns not read by a route (or its reachable derives/queries/defs)
     are omitted from both SQL `SELECT` and `wire:` tuples; cross-table column
     name collisions do not over-project; columns read solely inside a helper
     `def` called by a view or derive *are* projected.
   - `Option<T>` predicates (`== None`, `!= None`, `== Some(v)`, `!= Some(v)`,
     `== opt_param`, `!= opt_param`) and bare `Bool` predicates lower to exact
     NULL-safe SQL (`IS NULL`, `IS NOT NULL`, `= ?`, `IS ?`, `IS NOT ?`, `= 1`,
     `= 0`) and match JS semantics identically on `NULL` rows.
   - Server-side `query`/`derive` calls inside `server action`s push `WHERE`,
     `ORDER BY`, `LIMIT`, and `OFFSET` to SQLite; when a server-side query
     combines a pushable `.where` predicate with a non-pushable residual JS
     predicate (or non-SQL `.order`) and `.offset`/`.limit`/`.count`, SQLite
     does not apply `LIMIT`/`OFFSET`/`COUNT(*)` prematurely, and results match
     full in-memory evaluation.
3. **Relational `.count` and `.offset(n)`:**
   - A route reading table `T` solely via `.count` emits a scalar
     `SELECT COUNT(*) AS count ...` slice (`wire: [count]`) transferring zero
     rows; a route with a row-level `Action::Read` policy on a `.count`-only
     table returns only the authorized count without leaking rows;
     `session_changed` clears cached scalar aggregates; single-table `.count`
     derives update incrementally in $O(\Delta)$ on mutations and report
     accurate `derive_stats`.
   - `.offset(n)` works with and without `.limit(m)` (emitting `LIMIT -1 OFFSET ?`
     when un-limited), rejects `.offset` after `.limit`, and traps
     `InvalidOffset` on negative integers.
4. **`Map<K, V>`, `[T].group_by`, `[T].sort_by`, and `fk.id`:**
   - `Map<K, V>` enforces allowed key types (rejecting `Id<ServerEntity>` on
     client and wire boundaries), rejects nested `Option<Option<T>>` /
     `Option<Unit>` (and `V = Option<_> | Unit`), enforces copy-on-write value
     semantics (`m2 = m1; m2.set(...)` and `m = CONST_MAP; m.set(...)` never
     alias), statement-only `.set`/`.remove` on mutable locals, canonical
     sorted `.keys`/`.values`/`.entries`, insertion-order-independent `==`, and
     deterministic wire round-tripping in `server action`s (including stripping
     `server` columns on `User` values inside `Map<Id<User>, User>` and
     hydrating back into a working `NoonMap` on the client).
   - `[T].group_by` preserves per-bucket input order and works with
     `child.parent.id` (verified end-to-end with FK columns).
   - `[T].sort_by` supports dynamic `desc: Bool`, `Nulls::First`/`Nulls::Last`,
     `COLLATE BINARY` strings, single-pass Schwartzian key evaluation, and
     stable index tie-breaking.
5. **Pure stdlib and PikeVM `Regex`:**
   - Every new `String`, `[T]`, `Int`, `Float`, and `Option` method is tested
     for exact edge cases including non-BMP Unicode scalars (emoji in
     `.index_of`, `.split("")`, `.replace("", ...)`), exact `BigInt`-checked
     53-bit `parse_int` bounds, strict `parse_float` (`-0.0`, rejecting
     `NaN`/`Infinity`/whitespace), lazy `unwrap_or` (including with `await`
     defaults and `[]` inference), `DeriveName.first` and
     `DeriveName.any? do |x| ... end` inside `view`s, and view zero-N+1 loop
     rejection (`in_view_each_depth`) inside `.filter`/`.map`/`.any?`/`.all?`/
     `.group_by`/`.sort_by`.
   - `Regex.compile` rejects invalid syntax, backreferences, lookarounds,
     inline flags (`(?i)`), runtime string variables, and >4,096-instruction
     patterns at compile time (`tests/fail/v06_*`), and matches pathological
     patterns like `(a+)+$` / `(a?){25}a{25}` in linear time with exact
     Unicode-scalar `start`/`end` offsets, leftmost-first greedy/non-greedy
     captures, zero-width `find_all` termination (`Regex.compile("^a").find_all("aa")`
     matches only at offset `0`; `Regex.compile("[^a-z]", ignore_case: true)`
     excludes uppercase `A`–`Z`), and literal `replace`.
6. **Build hygiene:**
   - `cargo fmt --check`, `cargo clippy --all-targets -- -D warnings`,
     `cargo test`, and `nix flake check -L` all pass with zero external Rust
     crates and zero npm dependencies.

---

## Outcome

Implemented across four commits for `0.6.0`:

- **Multi-file `require` & split invariance (`src/loader.rs`, `src/source.rs`, `src/parser.rs`, `src/migrate/create.rs`):**
  Top-of-file `require "rel/path"` loader with portable path validation, disk-case
  matching, symlink confinement, diamond deduplication, multi-hop cycle diagnostics,
  `const` dependency DAG + Kahn topo sort, canonical Kahn `derive_order`, canonical
  route specificity + ambiguity rejection, and byte-for-byte file-split and
  `require`-order build invariance.
- **Exact column pruning, `SqlPred` pushdown, `.count`, and `.offset` (`src/sql_pred.rs`, `src/rir.rs`, `src/check/`, `src/emit/`, `runtime/client_store.mjs`):**
  Type-directed `(TableRef, col)` read tracking across views, derives, queries,
  predicates, and `def`s; NULL-safe SQL predicate lowering for route slices and
  server-side `query`/`derive` calls with zero-residual-filter guard before
  `ORDER BY`/`LIMIT`/`OFFSET`/`COUNT(*)`; SQLite-accurate index analysis in
  `noon plan`; relational `.count` (scalar `SELECT COUNT(*)` slices,
  `ClientStore.aggregates` reset on `session_changed`, and $O(\Delta)$ client
  counters); and `.offset(n)` before `.limit(m)` with `checkOffset`/`InvalidOffset`.
- **Canonical `Map<K, V>`, `[T].group_by`, `[T].sort_by`, and FK `.id` (`src/tir.rs`, `src/check/`, `src/emit/`, `runtime/core.mjs`, `runtime/client_store.mjs`):**
  Copy-on-write `NoonMap` with canonical sorted keys, insertion-order-independent
  equality, duplicate-key wire validation, recursive `__projectVal` server-column
  stripping, recursive `hydrateWireVal` hydration, rejection of nested
  `Option<Option<T>>` and `Option<Unit>`, `[T].group_by`, pure stable Schwartzian
  `[T].sort_by`, and `idOf(...)` emission for `.id` on `Entity`/`Scope`.
- **Pure stdlib & compile-time linear-time PikeVM `Regex` (`src/regex_vm.rs`, `runtime/core.mjs`, `src/check/expr.rs`, `src/emit/js.rs`, `src/parser.rs`):**
  Unicode-scalar `String`, `[T]`, `Int`, `Float`, and lazy `Option.unwrap_or`
  methods; narrowed `looks_like_relational_chain` for `DeriveName.first`/`.any?`;
  view zero-N+1 loop guards across all `[T]` block combinators; parser support for
  keyword member `.end`; and zero-crate compile-time PikeVM `Regex.compile` with
  4,096-instruction budget, canonical `__NOON_REGEXES` emission, and linear-time
  `NoonRegex` / `NoonRegexMatch` runtime.
- **`0.6.1` — component reads in `def`s (`src/emit/js.rs`):**
  Pure `def`s emit a hydrated-row `fn_<name>` shared by SSR, compute derives,
  and the client, plus a server `srvfn_<name>(__host, ...)` for mutations,
  server actions, policies, queries, and seeds, so a `def` that reads a
  component renders under SSR (`tests/drive/v06_def_component_reads`).
