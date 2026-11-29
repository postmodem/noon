# 0001 — Core language

- **Status:** implemented
- **Depends on:** none

## Goal

Noon (`.12pm`) is a compiled full-stack web language built around multi-tenant
scopes, typed entities, composable components and tags, declarative
authorization policies, pure derivations, deterministic mutations,
compiler-owned styling, and compiled reactive views. After this spec, a single
`.12pm` program defines its scopes, entities, components, tags, access
policies, shared derivations, mutations, visual styles, routes, and peer views;
`noon check` verifies every type, trust boundary, HTML5 nesting rule, and style
token; `noon plan` prints the `schema_version`, hoisted scope guards,
read-revocation and write-policy dependencies, shredded SQL slices, derive DAG,
wire tuple schemas, and atomic CSS budget without running the app; `noon build`
and `noon run` compile and serve the application on Node 22+ and SQLite; and
`noon drive` executes the database, server, and multiple simulated browser
clients deterministically in one process:

```noon
enum Role
  Owner
  Writer
  Reader
end

enum BlockKind
  SceneHeading
  Action
  Character
  Parenthetical
  Dialogue
  Transition
end

synced entity User
  email: String
  display_name: String
  server password_hash: String

  policy
    allow read for user when row.id == user.id
  end
end

auth User

scope Screenplay
  title: String
  stamped updated_at: Instant

  policy
    allow read for user when is_member(user, scope)
    allow insert for user when true
    allow update for user when can_edit(user, scope)
    allow delete for user when is_owner(user, scope)
    forbid update, delete when scope.has?(Archived)
  end
end

synced entity Membership
  screenplay: Screenplay
  user: User
  role: Role

  index by_script_user(screenplay, user) unique

  policy
    allow read for user when row.user == user.id || is_member(user, row.screenplay)
    allow insert, update, delete for user when is_owner(user, row.screenplay)
  end
end

synced entity Block in Screenplay
  order_key: OrderKey
  kind: BlockKind
  text: String
  stamped updated_at: Instant

  index by_script_order(order_key, id)
end

synced tag Archived on Screenplay

synced component BeatNote on Block
  summary: String
end

server component Moderation on Block
  flag: Bool = false
  reason: String = ""
end

local tag Selected on Block

server entity AuditLog
  actor: User
  event: String
  created_at: Instant
end

predicate is_member(user: Viewer, script: Screenplay) -> Bool
  exists(
    from Membership as m
      |> where m.screenplay == script && m.user == user.id
  )
end

predicate can_edit(user: Viewer, script: Screenplay) -> Bool
  exists(
    from Membership as m
      |> where m.screenplay == script && m.user == user.id
      |> where m.role == Role.Owner || m.role == Role.Writer
  )
end

predicate is_owner(user: Viewer, script: Screenplay) -> Bool
  exists(
    from Membership as m
      |> where m.screenplay == script && m.user == user.id && m.role == Role.Owner
  )
end

derive OrderedBlocks(script: Screenplay)
  from Block as b in script
    |> order by b.order_key asc, b.id asc
end

derive Scenes(script: Screenplay)
  from OrderedBlocks(script) as b
    |> where b.kind == BlockKind.SceneHeading
end

derive AnnotatedBlocks(script: Screenplay)
  from Block as b in script, with: BeatNote
    |> order by b.order_key asc, b.id asc
end

def next_block_kind(kind: BlockKind) -> BlockKind
  case kind
  when BlockKind.SceneHeading
    BlockKind.Action
  when BlockKind.Character
    BlockKind.Dialogue
  when BlockKind.Parenthetical
    BlockKind.Dialogue
  when BlockKind.Transition
    BlockKind.SceneHeading
  else
    kind
  end
end

mutation update_block_text(block: Block, text: String)
  update block(text: text)
end

mutation split_block(
  block: Block,
  offset: Int,
  new_id: Id<Block>,
  new_order_key: OrderKey,
)
  head = block.text.slice(0, offset)
  tail = block.text.slice(offset, block.text.len)

  update block(text: head)
  spawn Block(
    id: new_id,
    order_key: new_order_key,
    kind: next_block_kind(block.kind),
    text: tail,
  ) in block.scope
end

mutation archive_screenplay(script: Screenplay)
  add Archived to script
end

local def select_only(target: Block)
  clear Selected
  add Selected to target
end
```

### How this serves the principles

- **Agents write, people review.** Every trust boundary (`scope`, `synced
  entity`, `server entity`, `synced component`, `server component`, `synced
  tag`, `local tag`, `local resource`, `policy`, `mutation`, `view`) is
  unmistakable at top level. Multi-tenant policies live once on each `scope`
  rather than repeating across every child table, views stay flat through
  direct text arguments and `when:` guards, peer views connect visibly through
  shared entities, `derive`s, and `local` tags with zero manual DTO projection
  glue, and there are zero `.css` files.
- **The domain is in the language.** Scopes, entities, components, tags,
  indexes, session verification (`auth`), authorization policies, relational
  derivations, pure mutations, design tokens (`theme`), print pages (`page`),
  visual styles (`style`), typed routes, and semantic HTML5 views are all
  first-class constructs checked and optimized by one compiler.
- **Built in broad daylight.** Server-only entities, components, and columns
  cannot cross into client views, derives, or synced mutations; every `scope`
  and global `synced entity` requires a default-deny `policy`; `route`
  boundaries declare `loading` and `not_found` explicitly; and `noon plan`
  prints every hoisted guard, read-revocation dependency, write-policy
  dependency, SQL statement, projected column, wire tuple schema, incremental
  derive mode, and generated atomic CSS rule.
- **Local-first where it fits, server-authoritative where it must.** Stage 1
  executes mutations authoritatively on the server over HTTP, while enforcing
  every semantic rule required for Stage 2 live diffs and Stage 3 client-side
  optimistic rebase (explicit `Id<T>`, no ambient `now()` or `random()`,
  `stamped` columns, `OrderKey`, pure mutations, and idempotent
  `(client_id, mutation_id, schema_version)` envelopes with `SAVEPOINT`
  recovery).
- **Observable and repeatable.** `noon drive` runs in-memory SQLite, the
  compiled server, and N simulated clients (executing the real compiled client
  JS against a deterministic `SimDOM`) in one single-threaded process with a
  seeded PRNG and virtual clock.
- **Errors teach.** Every diagnostic is one lowercase line with backticked
  names, no trailing period, and a caret hint saying what to write instead,
  including targeted redirects for common foreign-language habits.
- **Grown by building things in it.** The core feature set is sized directly to
  build the Stage-1 vertical slice of the collaborative screenplay workspace
  (multi-pane editor, scene outline, live stats, role-based access, archiving,
  and 12pt Courier print layout).
- **Built through agentic engineering.** Everything builds and tests inside a
  pinned Nix flake (`nix flake check`), with explicit IR stage contracts and
  golden program suites (`tests/fail`, `tests/plan`, `tests/drive`, and
  `examples/`).

One principle carries an intentional trade-off: `docs/language.md` is paid at
the start of every agent session. Low-level wire encoding, SQLite lowering
rules, and atomic CSS generation details therefore live in dedicated docs
(`docs/runtime.md`, `docs/building.md`) so `docs/language.md` stays compact
for authors.

## Scope

- Zero-crate Rust compiler (`noon`, `#![forbid(unsafe_code)]`, version
  `0.1.0`) with explicit IR contracts (`ast.rs`, `tir.rs`, `rir.rs`, `vir.rs`,
  `style.rs`).
- Pinned Nix flake (`flake.nix`, `.envrc`) providing the Rust toolchain,
  `nodejs_22`, `sqlite`, `nixfmt`, wrapped `packages.default`,
  `devShells.default`, `formatter`, and `checks.{package, clippy, rustfmt,
  nixfmt, sim}`.
- Core `.12pm` language: lexical structure, `do [|...|] ... end` blocks,
  `&&`/`||`/`!`, cross-target primitive types, `Option<T>`, `Result<T, E>`,
  `ServerField<T>`, `[T]`, named tuples, `struct`, payload-carrying `enum`,
  `UPPER_CASE` top-level constants, bare `snake_case` locals, `def`, `local
  def`, `if / elsif / else`, `unless / else`, exhaustive `case / when / else`,
  `each <expr> do |item| ... end`, and `while`.
- Scoped Web-ECS data model: multi-tenant `scope`, global and scoped `synced
  entity`, `server entity`, attachable `synced component`, `server component`,
  `synced tag`, client-only `local tag` and `local resource`, `server` columns,
  `stamped` columns, direct entity-type foreign-key links, `index`,
  and `auth <UserEntity>` with compiler-managed runtime session verification
  (`noon_sessions`, `HttpOnly; SameSite=Lax` cookie, `Viewer`; `.12pm`
  `Session.create` / `Session.revoke` calls unlock with `server action` in
  Spec 0003).
- Default-deny Cedar-style `policy` blocks (`allow` / `forbid` with
  forbid-dominance, explicit `for user` / `for public`, explicit `row.` /
  `scope`), reusable tame `predicate` helpers, member-mutation policy
  inheritance from `scope` / `target`, and route-level policy hoisting.
- Pure acyclic `derive` declarations (and optional named `query`) using
  GoogleSQL pipe syntax (`|>`) with mandatory aliases and `with:` / `without:`
  component/tag filters, lowered via fixed-k query shredding to SQLite
  (`STRICT`, WAL, `BEGIN IMMEDIATE`, `COLLATE BINARY`, explicit `NULLS LAST` /
  `NULLS FIRST`).
- Pure deterministic `mutation`s with parenthesized `spawn`, `update`,
  `despawn`, `set`, `remove`, `add`, `get`, `get!`, read/write policy
  enforcement, and `(client_id, mutation_id, schema_version)` idempotency with
  `SAVEPOINT` rollback in `noon_clients`.
- Compiler-owned styling (`theme Name` with `dark`, `page Name`, `style Name`
  with exhaustive unit-enum/bool matching and
  `hover`/`focus`/`active`/`disabled`/`print`) compiled to deduplicated
  `@layer` atomic CSS with zero `.css` files.
- Typed `route`s with explicit `loading` / `not_found` boundaries and compiled
  transitively read-only semantic HTML5 + layout `view`s (direct leaf text
  arguments, `when:` guards, `align_self`, SSR linear HTML + XSS-safe
  positional tuple snapshot + `Accept: application/vnd.noon+json` route
  refresh + single-pass comment-anchor client hydration + snapshot-to-delta
  incremental DOM updates, no VDOM, compile-time HTML5 nesting & display-mode
  checks, Stage-1 HTTP server contract with CSRF protection).
- CLI commands: `check`, `plan`, `build`, `run`, `emit-sql`, `emit-js`,
  `emit-css`, `drive`, `--version`, `--help`.
- Single-process deterministic multi-client `noon drive` simulator running
  `:memory:` SQLite, compiled server JS, and N compiled client JS instances on
  `SimDOM` with virtual clock, seeded PRNG, `derive_stats`, and envelope
  overrides.
- Authoritative `docs/language.md` (`0.1`), `docs/building.md`,
  `docs/runtime.md`, `docs/testing.md`, `tests/COVERAGE.md`, golden test
  suites, and `examples/screenplay.12pm`.

## Non-goals

- `--format json`, `NOON_FORMAT=json`, interactive Unix-socket `noon session`,
  `noon audit`, and `skills/noon/SKILL.md` (Spec 0002).
- `port`, `server action`, `Session.create` / `Session.revoke` calls in `.12pm`,
  transactional `enqueue` outbox, and `webhook` (Spec 0003).
- Stage 2 live WebSocket/SSE row-diff subscriptions and live `move-out`
  revocation pushes (Spec 0004).
- Stage 3 client-side IndexedDB persistence, offline mutation queue,
  0ms client-side mutation execution/rebase, `local entity`, and `noon fuzz`
  swarm fuzzing (Spec 0005).
- `EditableBlock` browser `contenteditable`/IME runtime primitive, `sticky`,
  container queries, structural overlays (`in_front`/Popover), real-browser
  Playwright parity harness, and full 12pt Courier PDF/Fountain/FDX screenplay
  export (Spec 0006).
- Multi-file `import`/`module` loading, multi-theme switching, schema
  migration upcasters (`schema.lock`), PostgreSQL emitter, `CollabText`
  (Eg-walker/FugueMax), CSS `transition`, and native Rust/Go server backends
  (Specs 0007+).
- Raw SQL escape hatches, raw HTML/CSS injection, arbitrary third-party JS
  imports, or client-authored dynamic queries.

## Foundational vs. deferrable choices

### Foundational (locked in by this spec)

- Top-level Scoped Web-ECS declaration vocabulary (`scope`, `synced entity`,
  `server entity`, `synced component`, `server component`, `synced tag`,
  `local tag`, `local resource`, `auth`, `predicate`, `derive`, `query`,
  `mutation`, `def`, `local def`, `enum`, `struct`, `theme`, `page`, `style`,
  `route`, `view`).
- Cross-target primitive semantics: exact checked 53-bit `Int`, IEEE 754
  `Float` with `-0.0` canonicalization and non-finite guards, strict `Bool`,
  Unicode scalar-value `String` with code-point collation, nominal epoch-ms
  `Instant`, typed entity handles / `Id<T>`, opaque lexicographic ASCII
  `OrderKey`, no implicit `Int -> Float`.
- Stage 1→3 sync invariants: client-generatable `Id<T>` args on `spawn`,
  no ambient `now()` or `random()` in synced mutations/derives/views,
  `stamped` columns typed as `ServerField<Instant>` in views, pure mutations,
  and `(client_id, mutation_id, schema_version)` envelopes with `SAVEPOINT`
  recovery.
- Default-deny Cedar-style `policy` semantics (`allow`/`forbid` dominance,
  explicit `for user` / `for public`, explicit `row.` / `scope`, member-mutation
  inheritance from `Scope.update` / `Target.update`) and static `ServerOnly`
  visibility propagation.
- `do [|...|] ... end` block syntax with `&&`/`||`/`!`, `UPPER_CASE` top-level
  constants, bare `snake_case` locals, `.` member/enum access, parenthesized
  `Type(field: val)` / `spawn` / `update`, `|>` pipe queries with mandatory
  aliases and `with:`/`without:` filters, `each <expr> do |item| ... end`,
  transitively read-only `view`/`derive`, direct leaf text args, `when:`
  guards, and compiler-owned styling with zero `.css` files.

### Deferrable (free to evolve behind IR contracts)

- Internal SQLite vs. PostgreSQL SQL dialect lowering behind `rir.rs`.
- Production server runtime host (Node 22+ ESM now vs. optional native Rust
  or Go server backend later) behind `tir.rs` and the 6-interface `Host`.
- Internal `OrderKey` string generator upgrades (behind opaque `OrderKey`).
- Atomic CSS class naming and compression strategy (behind `style.rs`).
- Client reactive store implementation details (in-memory Stage 1/2 →
  IndexedDB-backed Stage 3) behind `vir.rs`.

## What this spec must not preclude

1. **Stage 2 live subscriptions & immediate `move-out` revocation:** Every
   route's synthesized slices and every policy's read-revocation vs.
   write-policy table dependencies must be statically recorded in `rir.rs` so
   Spec 0004 can subscribe to row diffs and emit `move-out` evictions without
   changing `.12pm` syntax.
2. **Stage 3 local-first offline rebase:** Every Stage-1 `mutation` must pass
   full Stage-3 purity checks (no `server` entities/components/columns, no
   `local` tags/resources, no ambient clock/RNG, explicit `Id<T>` args on
   `spawn`, bounded read scope) and use the `(client_id, mutation_id,
   schema_version)` envelope with `SAVEPOINT` recovery so Spec 0005 compiles
   the exact same `tir.rs` mutation body for client optimistic execution.
3. **External effects (`port`, `server action`, `enqueue`, `webhook`):** Keep
   `server` as a contextual modifier prefix (`server entity` / `server
   component` now, `server action` in 0003) and keep `mutation` syntax open to
   `enqueue` statements that are pure no-ops on client runs.
4. **PostgreSQL & native Rust/Go server backends:** Nothing in `.12pm`,
   `tir.rs`, `rir.rs`, or the wire protocol may depend on SQLite quirks
   (`rowid`, dynamic affinity, implicit `NULLS FIRST`, case-insensitive `LIKE`)
   or JavaScript quirks (`undefined`, prototypes, UTF-16 indexing, numbers
   beyond `±(2^53 - 1)`).
5. **Offline schema migrations & `CollabText`:** Mutations are named semantic
   operations with flat schema-typed value arguments (zero cross-tier closures)
   and versioned envelopes, preserving clean `upcast` lenses and an opaque
   `CollabText` column type later.
6. **Multi-file modularity & multi-theme switching:** Every top-level
   declaration's `(tier, effect, visibility, policy)` summary lives cleanly in
   `tir.rs` so future module imports check incrementally and `noon plan`
   composes module summaries; named `theme Name` declarations prepare for
   multi-theme switching without breaking syntax.

---

## Language specification

### 1. Lexical structure

- Source files are UTF-8 with extension `.12pm`.
- **Comments:** `//` to end of line. No block comments.
- **Statement termination:** The lexer tracks an open-delimiter stack of `(`,
  `[`, and block openers (`do`, `if`, `unless`, `case`). A newline ends a
  statement unless:
  1. The innermost open delimiter is `(` or `[` (newlines inside a nested `do
     ... end`, `if ... end`, `unless ... end`, or `case ... end` inside
     `(...)` still terminate statements).
  2. Immediately after a binary operator, `,`, `=`, `+=`, `-=`, `*=`, `/=`,
     `%=`, `->`, or `|>`.
  3. The next non-blank, non-comment line begins with `.` or `|>`.
  Single-line `do ... end` blocks may omit the newline after `do [|...|]` and
  before `end`. Semicolons are not part of the grammar; a trailing `;` is a
  syntax error with a one-line hint.
- **Identifier casing (enforced by lexer; total disjoint partition):**
  - `UPPER_CASE` (`^[A-Z][A-Z0-9_]+$` with no lowercase letters): top-level
    compile-time constants (`MAX_PAGES`, `DEFAULT_LIMIT`, `V2`).
  - `PascalCase` (`^[A-Z]$` or `^[A-Z][A-Za-z0-9]*[a-z][A-Za-z0-9]*$`, no
    `_`): types, scopes, entities, components, tags, enums, enum variants,
    structs, local resources, derives, styles, pages, themes, views
    (`Screenplay`, `BlockKind`, `SceneHeading`, `Id`, `X`).
  - `snake_case` (`^[a-z_][a-z0-9_]*[?]?$`): local variables, parameters,
    fields/columns, functions, predicates, queries, mutations, style
    properties, HTML/layout elements (`block_id`, `order_key`, `split_block`,
    `has?`). A trailing `?` is allowed only on boolean-returning method and
    predicate names (`has?`, `empty?`, `is_member?`).
  - `get!` is lexed as a single built-in contextual token when `get` is
    immediately followed by `!` with no intervening whitespace (`!` is not
    permitted on user-defined identifiers).
  - Any other identifier casing (such as `camelCase` or `Foo_Bar`) is a
    lexical error with a one-line casing hint.
- **Hard reserved keywords (29):**
  `auth`, `break`, `case`, `continue`, `def`, `derive`, `do`, `each`, `else`,
  `elsif`, `end`, `enum`, `false`, `if`, `in`, `mutation`, `predicate`,
  `return`, `route`, `scope`, `struct`, `style`, `then`, `theme`, `true`,
  `unless`, `view`, `when`, `while`.
- **Contextual keywords (valid as column, field, parameter, and local names):**
  `active`, `add`, `allow`, `as`, `asc`, `by`, `clear`, `color`, `column`,
  `component`, `dark`, `desc`, `despawn`, `disabled`, `entity`, `exists`,
  `first`, `focus`, `font`, `for`, `forbid`, `from`, `get`, `get!`, `hover`,
  `index`, `insert`, `join`, `key`, `last`, `limit`, `loading`, `local`,
  `navigate`, `not_found`, `nulls`, `on`, `order`, `page`, `policy`, `print`,
  `public`, `query`, `radius`, `read`, `remove`, `resource`, `row`, `run`,
  `select`, `server`, `set`, `space`, `spawn`, `stamped`, `submit`, `synced`,
  `tag`, `to`, `unique`, `update`, `user`, `where`, `with`, `without`.
- **Literals:**
  - `Int`: decimal `42`, `1_000_000`, hex `0xff`, binary `0b1010`. A literal
    outside `[-9_007_199_254_740_991, 9_007_199_254_740_991]` is a compile
    error.
  - `Float`: `3.14`, `1_000.5`, `1e-3`, `2.5e6`.
  - `Bool`: `true`, `false`.
  - `String`: double-quoted `"..."` supporting `\n`, `\t`, `\r`, `\\`, `\"`,
    `{{` (literal `{`), `}}` (literal `}`), and `{expr}` interpolation (calls
    `.to_s()` on `expr` and auto-escapes in `view` text/attribute contexts).
    An unescaped `}` is a lexical error (hint: use `}}`). `{expr}` accepts any
    non-block expression (including nested string literals via balanced brace
    lexing). `route` path strings and `theme` font family names must be static
    literals with no `{expr}` interpolation.
  - Dimension literals (valid only in `theme`, `page`, `style`, and `view`
    layout arguments): `<number>` immediately followed by `px`, `pt`, `in`,
    `rem`, `vh`, or `%` (e.g., `12pt`, `1.5in`, `16px`, `100vh`).
  - Color literals (valid only in `theme` and `style`): `#rgb` or `#rrggbb`
    (normalized to lowercase 6-digit hex).
  - Lists: `[a, b, c]`, `[]`.
- **Operators and precedence (highest to lowest):**
  1. Postfix `.field`, `.method(...)`, `[index]`, `(args)`
  2. Unary `!`, `-`
  3. `*`, `/`, `%`
  4. `+`, `-`
  5. `<`, `<=`, `>`, `>=`
  6. `==`, `!=`
  7. `&&`
  8. `||`
  9. `|>` (relational query pipe, left-associative)
  Compound assignments `+=`, `-=`, `*=`, `/=`, `%=` are sugar for checked
  `x = x <op> y` on mutable local variables and `local resource` fields.

### 2. Type system & cross-target primitive semantics

Every expression and binding has a static type. All values have **value
semantics** (copied on assignment; no aliasing between locals and database
rows).

| Type | Exact cross-target definition | SQLite storage | Wire tuple tag |
|---|---|---|---|
| `Int` | Checked 53-bit signed integer `[-(2^53-1), 2^53-1]`; overflow traps with `IntOverflow`, div/mod by `0` traps with `DivByZero`; `/` truncates toward zero, `%` carries dividend sign (`-0` canonicalized to `0`) | `INTEGER CHECK(...)` | JSON number |
| `Float` | IEEE 754 binary64; `-0.0` canonicalized to `0.0` after arithmetic, `.to_s()`, `==`, and serialization; `NaN`/`Infinity`/`-Infinity` trap with `NonFiniteFloat` when stored in a table, serialized on wire, or compared in relational keys | `REAL` | JSON number |
| `Bool` | `true` or `false`; zero truthiness anywhere (`if`, `while`, `where`, `when`, `&&`, `||`, `!` require `Bool`) | `INTEGER CHECK(c IN (0,1))` | JSON boolean |
| `String` | Valid UTF-8; `.len` and `.slice(start, end)` operate on **Unicode scalar values**; `<`/`<=`/`>`/`>=` compare by Unicode code point (matching SQLite `COLLATE BINARY` and PostgreSQL `COLLATE "C"`) | `TEXT` | JSON string |
| `Instant` | Nominal Unix epoch milliseconds stored as exact 53-bit integer (not interchangeable with `Int`); supports `==`, `!=`, `<`, `<=`, `>`, `>=` with `Instant` and `.to_ms() -> Int`; no ambient timezone or `Date` object | `INTEGER CHECK(...)` | JSON number |
| `Id<T>` | Nominal opaque typed ID for scope or entity `T`; generated deterministically via `Id.new()` (UUIDv7 from `Host.clock` + `Host.rng`); never `AUTO_INCREMENT` | `TEXT` | JSON string |
| `<Entity>` / `<Scope>` | Typed handle / row reference to scope or entity `T`; stored as foreign-key ID column (`TEXT NOT NULL REFERENCES T(id)`) when used as a field on another entity/component; supports identity `==`/`!=` with `T` or `Id<T>`, `.id -> Id<T>`, `.scope -> <Scope>` (for scoped entities), `.field`, `.has?(Tag)`, `.get(Component) -> Option<Component>` | `TEXT` | JSON string (as FK) or tuple (as row) |
| `OrderKey` | Pure deterministic opaque lexicographic ASCII position string (Weidner non-interleaving base-62 printable ASCII, sorted identically in UTF-8/UTF-16/SQL `BINARY`/`"C"`): `OrderKey.first()`, `OrderKey.after(k)` (strictly `> k`), `OrderKey.before(k)` (strictly `< k`), `OrderKey.between(a, b)` (strictly `a < result < b`; traps with `InvalidOrderKeyRange` if `a >= b`). Valid in all expression tiers. | `TEXT` | JSON string |
| `Option<T>` | Built-in enum `Some(T) \| None`; maps to SQL `NULL` on nullable columns; one spelling only | nullable column | value or `null` |
| `Result<T, E>` | Built-in enum `Ok(T) \| Err(E)` | not a column type | `[0, v]` / `[1, e]` |
| `ServerField<T>` | Built-in enum `Pending \| Confirmed(T)` for `stamped` columns in views and compute derives | underlying `T` | value or `null` |
| `[T]` | Ordered value-copied list; `.len`, `[i]`, `.push(x)` (on mutable local), `.slice(a, b)` | not a column type | JSON array |
| `(a: T, b: U)` | Named tuple value (≥2 fields), accessed via `.a`, `.b` | not a column type | JSON array |
| `enum Name` | Algebraic sum type with unit variants and/or named-field payload variants (`DeliveryFailed(message: String)`), qualified via `.` (`Role.Owner`); unit enums (≤256 variants) serialize as `u8` discriminant `0..N-1` | `INTEGER CHECK(...)` (unit enums) | `u8` or `[u8, ...]` |
| `struct Name` | Named value record with typed fields (optional const defaults), constructed via `Name(field: val, ...)` | not a column type | JSON array |
| `Unit` | Unit type `()` for statements/mutations returning no value | not a column type | omitted |

**Arithmetic, conversions, indexing & equality:**
- **No implicit `Int -> Float` coercion.** Convert explicitly via `.to_float()`
  and `.to_int()` (truncates toward zero) / `.floor()` / `.ceil()` / `.round()`
  (half away from zero: `(0.5).round() == 1`, `(-0.5).round() == -1`; all
  `Float -> Int` conversions trap if non-finite or outside 53-bit `Int` range).
- **`+` and `.to_s()`:** `+` is numeric-only (`Int + Int` or `Float + Float`);
  string composition uses `"{a}{b}"` interpolation. `.to_s()` (parenthesized
  method, called automatically by `{expr}` interpolation) is defined on `Int`,
  `Float`, `Bool` (`"true"` / `"false"`), `String`, `Instant` (decimal epoch
  ms), `Id<T>`, `OrderKey`, and unit `enum`s (variant name).
- **Indexing & slicing:** `String.slice(start, end)` (Unicode scalar-value
  indices) and `[T].slice(start, end)` require `0 <= start <= end <= len`,
  trapping with `OutOfBounds` otherwise (no negative indices, no clamping).
  `[T][i]` requires `0 <= i < len`, trapping with `OutOfBounds` otherwise.
- **Equality (`==`, `!=`):**
  - **Identity equality** for `<Entity>` / `<Scope>` handles and `Id<T>`: two
    handles of the same type `T` are equal iff `a.id == b.id`; handles compare
    symmetrically with `Id<T>` (`entity == id` and `id == entity`).
  - **Structural equality** for all primitives, `OrderKey`, `Option<T>`,
    `Result<T, E>`, `ServerField<T>`, `enum`, `struct`, named tuples, and
    `[T]`.
- **Built-in prelude variants:** User-defined enum variants are always
  qualified as `EnumName.Variant` (unqualified user variant is a compile
  error). The six built-in prelude constructors `Some(v)`, `None`, `Ok(v)`,
  `Err(e)`, `Pending`, and `Confirmed(v)` are in scope unqualified and are the
  sole spelling (never `Option.Some`).
- **Explicit boundary constructors (`Id.new()`, `Instant.now()`):**
  - `Id.new()` returns a freshly generated `Id<T>` (UUIDv7 from
    `Host.clock.now()` + `Host.rng`; `T` inferred from contextual type or
    annotated as `x: Id<Block> = Id.new()`; unconstrained `Id.new()` is a
    compile error).
  - `Instant.now()` returns the current `Instant` from `Host.clock.now()`.
  - Both `Id.new()` and `Instant.now()` are permitted **only inside client view
    event handlers** (`on_click`, `on_input`, `on_focus`, `on_submit`). Calling
    either in `mutation`, `def`, `local def`, `derive`, `query`, `policy`,
    `predicate`, or a `view` render body is a compile error with a one-line
    hint to pass an explicit `Id<T>` or `Instant` argument.
- **Argument passing rules:**
  - `struct` and payload-carrying user `enum` variant constructors take all
    fields by name: `Name(field: val, ...)` (omitting a field only if it has a
    declared default).
  - `spawn Entity(id: expr, field: val, ...) [in scope_expr]` and `spawn
    Scope(id: expr, field: val, ...)` take `id:` and all required fields by
    name (`Option<T>` fields default to `None`; fields with defaults may be
    omitted; `stamped` and `server` fields are forbidden).
  - `update target(field: val, ...)` takes `target` (`Entity`, `Scope`, or
    `Id<T>`) followed by ≥1 named non-`id`, non-`scope`, non-`stamped`,
    non-`server` field assignment (a scoped entity's `.scope` is immutable).
  - `set Component on target(field: val, ...)` takes all required component
    fields by name.
  - Calls to `def`, `local def`, `predicate`, `derive`, `query`, `mutation`,
    `style`, and `view` accept positional arguments, named arguments
    (`param: expr`), or positional followed by named arguments (positional
    after named, duplicate, or missing arguments are compile errors).

**Constants and local variables:**
- Top-level `UPPER_CASE = <const_expr>` defines a compile-time constant
  (read-only, visible throughout the file).
- Inside `def`, `local def`, `derive`, `mutation`, and `view`, first assignment
  `x = expr` declares a `snake_case` local variable of the inferred type (or
  annotated `x: [Int] = []` when `expr` is `[]` or `None` with no contextual
  type). `tir.rs` tracks writes per local statically, emitting `const` in
  generated JS for single-assignment locals and `let` only when reassigned.
- Parameters and `each` loop variables are read-only.
- **No shadowing:** A local variable cannot reuse a name already in scope in an
  enclosing block of the same declaration.
- **Unused-local error:** Every local variable not starting with `_` must be
  read at least once; an unread local triggers error ``unused variable
  `name` `` with a caret hint (``did you mean `other`?`` when within edit
  distance 2 of a live local in scope).

### 3. Scoped Web-ECS data model & authorization

Every `.12pm` file contains top-level declarations only (no top-level
imperative statements).

#### Valid persistent column types & reserved names
- Persistent fields on `scope`, `synced entity`, `server entity`, `synced
  component`, and `server component` may have types: `Int`, `Float`, `Bool`,
  `String`, `Instant`, `OrderKey`, unit `enum` (≤256 variants), link to a
  declared `<Scope>` or `<Entity>` (targeting a `server entity` is allowed only
  from a `server entity`, `server component`, or `server` column), or
  single-level `Option<T>` over any of the above. (`Option<Option<T>>`, payload
  `enum`s, `struct`, `[T]`, `Result`, and tuples are compile errors as
  persistent columns.)
- Every `scope`, `synced entity`, and `server entity` automatically has an
  implicit primary key column `id: Id<Self>` (`TEXT PRIMARY KEY`); declaring a
  field named `id` or `_scope` is a compile error.
- Declaration names colliding case-insensitively with internal SQLite tables
  `noon_clients` or `noon_sessions` are reserved.
- `scope` and `server entity` are always top-level (cannot declare `in
  <Scope>`). Every `component` and `tag` targets **exactly one** declaration
  (`scope` or `synced entity`; `server component` may also target `server
  entity`).

#### Scopes, entities, components, tags & tiers
- **`scope Name ... end`**: Multi-tenant isolated "World" (e.g., `Screenplay`).
  Stored as SQLite table `Name(id TEXT PRIMARY KEY, ...) STRICT`. Must contain
  a default-deny `policy ... end` block.
- **`synced entity Name [in ScopeName] ... end`**:
  - Stored as SQLite table `Name(id TEXT PRIMARY KEY, [_scope TEXT NOT NULL
    REFERENCES ScopeName(id) ON DELETE CASCADE,] ...) STRICT` (with automatic
    index on `_scope` when scoped).
  - Global `synced entity` (no `in ScopeName`) **must** declare a `policy ...
    end` block.
  - Scoped `synced entity Name in ScopeName` inherits `ScopeName`'s policy
    (see Policy inheritance below) and may add an optional narrowing `policy
    ... end` block.
  - Direct entity links (`screenplay: Screenplay`, `user: User`) create a
    SQLite column with the **exact declared name** (`screenplay TEXT NOT NULL
    REFERENCES Screenplay(id)`, automatically indexed). 1:1 link traversal
    (`row.link.field`) is valid in `policy` / `predicate` (evaluated
    authoritatively via SQL join), in relational `derive` / `query` (lowered
    via `JOIN` with `Target.read` enforced), and in `mutation` (enforcing
    `Target.read` and aborting with `NotFound` if denied); in `view`s, traverse
    via `derive` or `get!`. Nullable links (`Option<Target>`) cannot be
    traversed with `.` directly (compile error).
  - Optional column modifiers:
    - `server col: Type [= default]` — **`ServerOnly`**. Stored in SQLite,
      erased from client types; referencing it in a `view`, client `derive`, or
      synced `mutation` is a compile error. Visibility propagates
      conservatively through expressions. `policy` and `predicate` blocks
      (server-side) **may** read `server` columns.
    - `stamped col: Instant` — valid only on non-optional `Instant`
      columns of `scope`, `synced entity`, or `synced component` (cannot
      combine with `server`, `Option<T>`, or a default; uses plain prefix
      modifier syntax with zero `@` sigils). Populated atomically
      from `Host.clock.now()` on server `spawn`/`update`/`set`; forbidden in
      `spawn`/`update`/`set` args and forbidden to read inside synced
      `mutation`s. Typed as `ServerField<Instant>` (`Pending |
      Confirmed(Instant)`) in `view`s and compute `derive`s, and as `Instant`
      in server `policy`/`predicate`/relational `derive` clauses (`Pending`
      rows sort last on client incremental indexes).
  - Indexes: `index name(col1, col2) [unique]` (when declared on a scoped
    entity, `_scope` is automatically prepended as the leading index prefix so
    per-scope ordered queries use the index directly).
- **`synced component Name on Target ... end`**:
  Attachable 1:1 component on a `scope` or `synced entity` `Target`. Stored as
  SQLite table `Name(entity TEXT PRIMARY KEY REFERENCES Target(id) ON DELETE
  CASCADE, ...) STRICT`. Inherits `Target`'s policy (see Policy inheritance)
  with optional narrowing `policy ... end`. Omitted completely from a route's
  SQL queries if no reachable view or derive reads it.
- **`server component Name on Target ... end`**:
  Strictly `ServerOnly` 1:1 component stored as `Name(entity TEXT PRIMARY KEY
  REFERENCES Target(id) ON DELETE CASCADE, ...) STRICT`. Readable in `policy` /
  `predicate`, forbidden in `view`, client `derive`, and synced `mutation`.
- **`synced tag Name on Target`** (or **`synced tag Name on Target ... end`**
  when declaring an optional narrowing `policy ... end` block):
  Zero-field marker attachable to `scope` or `synced entity` `Target`. Stored
  as SQLite table `Name(entity TEXT PRIMARY KEY REFERENCES Target(id) ON DELETE
  CASCADE) STRICT`. When no narrowing `policy` is present, no `end` is written;
  when a narrowing `policy ... end` block is present, the declaration closes
  with `end` (LL(1)-disambiguated by `policy` as the next token). Tested via
  `target.has?(Name)`.
- **`server entity Name ... end`**:
  Strictly `ServerOnly` table. Forbidden in `view`, client `derive`, and synced
  `mutation`.
- **`local tag Name on Target`**:
  Client-only reactive tag on a `scope` or `synced entity` `Target` (never
  stored in SQLite, never crosses wire; empty during SSR and fresh client
  sessions; persists across client-side `navigate(...)`, dropping entries for
  evicted entities). Tested via `target.has?(Name)` in `view`s and compute
  `derive`s; mutated only via `add Name to target`, `remove Name from target`,
  and `clear Name` inside `local def` or view event handlers.
- **`local resource Name ... end`**:
  Client-only reactive singleton state (`field: Type = const_default`, where
  `Type` is any client-visible value type). Never crosses wire; evaluates to
  declared `const_default` during SSR (matching fresh client hydration);
  supports `=` and compound assignment (`+=`, etc.) in `local def` or view
  event handlers; persists across client-side `navigate(...)` and resets on
  full page reload.
- **`auth UserEntity`**:
  At most one per program; `UserEntity` must be a global `synced entity`.
  Introduces built-in read-only `Viewer` (`user.id: Id<UserEntity>`,
  `user.session_id: String`) and emits `noon_sessions(id TEXT PRIMARY KEY,
  user_id TEXT NOT NULL REFERENCES <UserEntity>(id) ON DELETE CASCADE,
  created_at INTEGER NOT NULL, expires_at INTEGER NOT NULL) STRICT`. On every
  HTTP request, the server resolves `Cookie: noon_session=<id>` against
  `noon_sessions` where `expires_at > Host.clock.now()`. Program-callable
  `Session.create` / `Session.revoke` unlock with `server action` in Spec 0003;
  in Spec 0001, `noon drive` synthesizes sessions via `client connect ... as
  "<user_id>"` and `noon run` smoke tests authenticate via seeded
  `noon_sessions` rows.

#### Authorization policies & reusable predicates
- **`predicate name(params...) -> Bool ... end`**: Pure terminating relational
  predicate over explicit parameters (e.g., `user: Viewer`, `script:
  Screenplay`), restricted to boolean ops, comparisons, entity/scope link
  traversal, `.has?(Tag)`, `.get(Component)`, and `exists(from ... |> where
  ...)`. Recursion and cycles between predicates are compile errors.
- **`policy ... end`** (Cedar-inspired default-deny with forbid-dominance):
  - Exact four actions: `read`, `insert`, `update`, `delete` (comma-separated).
  - Rule forms:
    - `allow <actions> for user when <tame_bool_expr>` (requires authenticated
      session; binds `user: Viewer`)
    - `allow <actions> for public` / `allow <actions> for public when <tame_bool_expr>`
    - `forbid <actions> when <tame_bool_expr>` (applies to all requests,
      authenticated and unauthenticated)
    - `forbid <actions> for user when <tame_bool_expr>` (applies to
      authenticated requests; binds `user: Viewer`)
  - Using `for user` or `Viewer` in a program without `auth <UserEntity>` is a
    compile error.
  - **Semantics:** Default-deny. An action is allowed iff at least one matching
    `allow` rule evaluates to `true` AND **zero** matching `forbid` rules
    evaluate to `true` (order-independent forbid-dominance).
  - **Policy inheritance (member-mutation mapping):** Creating or destroying a
    `scope` itself evaluates `Scope.insert` / `Scope.delete`. Mutating contents
    *inside* an existing `scope` (any `insert`, `update`, or `delete` on a
    scoped `synced entity`, or on a `synced component` / `synced tag` attached
    to a `scope` or `synced entity`) modifies that target and therefore
    inherits **`Target.update`** (and transitively **`Scope.update`**):
    - `read` on a scoped entity, synced component, or synced tag inherits
      `Target.read` (and `Scope.read`).
    - `insert`, `update`, and `delete` on a scoped entity inherit
      `Scope.update`.
    - `insert`, `update`, and `delete` on a synced component or synced tag
      inherit `Target.update` (which for a scoped entity target inherits
      `Scope.update`).
    - When a scoped entity, synced component, or synced tag also declares an
      optional narrowing `policy ... end`, **both** the inherited check above
      and the narrowing policy's check for the specific action (`read`,
      `insert`, `update`, or `delete`) must allow the operation (with
      forbid-dominance across both).
  - **Authoritative non-recursive evaluation:** Lookups inside `policy` and
    `predicate` evaluate directly against authoritative server tables without
    recursively invoking queried tables' `read` policies.
  - **Explicit qualification:** Bare column names in `policy` are a compile
    error. Bound identifiers by declaration kind:
    - `scope`: `scope` (typed as `<Scope>`, supporting `scope.<col>`,
      `scope.id`, `scope.has?(Tag)`, `scope.get(Component)`).
    - `synced entity`: `row` (typed as `<Entity>`, supporting `row.<col>`,
      `row.id`, `row.scope` when scoped, `row.has?(Tag)`,
      `row.get(Component)`).
    - `synced component on Target`: `row` (component fields `row.<col>` plus
      `row.entity: <Target>`, with `row.entity.scope` when `Target` is scoped).
    - `synced tag on Target`: `scope: <Target>` when `Target` is a `scope`, or
      `row: <Target>` (with `row.scope` when scoped) when `Target` is a `synced
      entity`.
  - **Write guards:** `spawn` evaluates the applicable `insert` / inherited
    `Scope.update` policy against the proposed row **first** (any policy link
    traversal against a non-existent FK evaluates to `false` → `Denied`,
    preventing existence oracles), and then executes `INSERT` under SQLite
    `PRAGMA foreign_keys = ON` (missing FK targets or duplicate keys abort with
    `Conflict`); `update` evaluates `update` against **both** the pre-update
    existing row and the post-update row; `despawn` evaluates `delete` (or
    inherited `Scope.update`) against the existing row; `set` / `remove` /
    `add` on synced components and tags evaluate the inherited `Target.update`
    and any narrowing component/tag policy.

### 4. Derivations, queries, functions & mutations

- **`derive Name(params...) ... end`**: Top-level pure, acyclic reactive
  derivation shared across views (transitively read-only over synced state).
  Two forms:
  1. **Relational pipe derive:**
     `from <Entity | Scope | Derive(args)> as alias [in scope_expr] [, with: <TagOrComp | [TagOrComp, ...]>] [, without: <TagOrComp | [TagOrComp, ...]>] [|> join <Entity> as alias on <tame_bool>]* [|> where <tame_bool>]* [|> order by <expr asc|desc [nulls last|first], ...>] [|> limit <int_expr>] [|> select (k: expr, ...)] [|> first]`
     - Explicit `as <alias>` is **mandatory** on every `from` and `join`.
     - `in scope_expr` is shorthand for filtering a scoped entity by
       `alias.scope == scope_expr` (lowering to `_scope = ?` in SQL; required
       when querying a scoped entity inside a route unless an explicit `where
       alias.scope == ...` filter is present).
     - `with:` filters to rows carrying every listed `synced tag`, `synced
       component`, or `local tag` (compiling `synced component` / `synced tag`
       to an indexed `INNER JOIN` on the server; `local tag` runs on the client
       incremental filter). `without:` filters to rows lacking every listed
       tag/component (compiling to `NOT EXISTS` on the server).
     - `from OtherDerive(args) as alias` preserves `OtherDerive`'s sort order
       unless overridden by a subsequent `|> order by`.
     - Nullable `order by` expressions default to `nulls last` (emitted
       explicitly as `NULLS LAST` in SQL). Every table-backed relational derive
       or query automatically appends tie-breaker `id COLLATE BINARY ASC` when
       `id` is not already the final sort key.
     - `limit` requires a non-negative `Int` (traps with `InvalidLimit` if
       `< 0`).
     - `|> select (k: expr, ...)` projects a typed row record (≥1 named field);
       `|> first` changes `[Row]` to `Option<Row>`.
     - `exists(from ... |> where ...)` is valid in `policy`, `predicate`, and
       `where` clauses.
     - Relational derives compile to flat parameterized SQL on the server and
       **incremental delta operators** on the client store (inserting, moving,
       or updating 1 row performs O(log N) / O(1) work and triggers 0 updates
       on unaffected downstream derives/views).
  2. **Pure compute derive:** Pure expressions over other `derive`s, `local
     tag`s, and/or `local resource`s (e.g., `ScriptMetrics`). Cannot touch
     `server` declarations or mutate state.
  - The compiler checks the entire `derive` graph is a **DAG** (cycles are a
    compile error).
- **`query name(params...) ... end`**: Optional named relational pipe query
  (same tame pipe grammar; optional leading narrowing `policy ... end` block
  supporting only the `read` action, with query parameters and `user: Viewer`
  in scope), callable from `view`s and `derive`s (not `mutation`s, preserving
  Stage-3 bounded PK read footprints). Always enforces touched tables' `read`
  policies first.
- **Route-coalesced query shredding (`rir.rs`):** For every `route`, the
  compiler walks all reachable `view`s and `derive`s, collects the exact set of
  scopes, entities, components, tags, filter bounds, sort orders, and **minimal
  columns** actually read (rejecting any `ServerOnly` reference and omitting
  unused components), hoists shared route-invariant policy predicates to
  execute **once** per read snapshot transaction, and emits a finite,
  statically named set of k flat parameterized SQL statements (zero N+1).
- **`def name(params...) -> ReturnType ... end`**: Pure helper function shared
  between server and client. Supports `if / elsif / else / end`, `unless / else
  / end`, exhaustive `case / when / else / end`, `each collection do |item|
  ... end`, `while cond ... end`, `break`, `continue`, `return`. `unless` allows
  an optional `else` branch and rejects `elsif` with a compile error (hint: use
  `if / elsif / else`). The final
  expression of a `def`, `predicate`, compute `derive`, `if`/`unless`/`else`,
  or `case` arm is its return value; `return [expr]` exits early. Multi-line
  `if`/`unless` is valid in both statement and expression positions (`then` is
  used exclusively in the single-line forms `if cond then a else b end` and
  `unless cond then a else b end`); any `if` or `unless` yielding a non-`Unit`
  value must include an `else` branch. `case` patterns support `_`, literals
  (`Bool`, `Int`, `String`), unit variants (`Role.Owner`, `None`, `Pending`),
  built-in positional payloads (`Some(x)`, `Ok(v)`, `Err(e)`, `Confirmed(t)`),
  and named-field user payloads (`EnumName.Variant(field: binding, ...)`).
  `case` on `Int` or `String` requires an `else` arm; missing, duplicate, or
  unreachable arms are compile errors. No `until`, postfix `if`/`unless`, or
  ternary `? :`.
- **`local def name(params...) ... end`**: Client-only helper callable only
  from view event handlers and other `local def`s. May mutate `local tag`s
  (`add`, `remove`, `clear`) and `local resource` fields, call pure `def`s, and
  dispatch `run mutation(...)` / `navigate(...)`. Cannot be called from `view`
  render bodies, `derive`, `mutation`, `policy`, or `predicate`.
- **`mutation name(params...) [-> ReturnType] ... end`**:
  - Pure deterministic write operation over scopes, synced entities, synced
    components, and synced tags.
  - Parameters of type `<Entity>` or `<Scope>` arrive on the wire as `Id<T>`
    and are automatically resolved inside the transaction with `T.read` policy
    enforcement, aborting with `NotFound` (HTTP `404`) if absent or denied by
    `T.read` (including unauthenticated requests, preventing row-existence
    oracles). Write operations (`spawn`, `update`, `despawn`, `set`, `add`,
    `remove`) that fail their write policy abort with `Denied` (HTTP `403`).
  - Allowed DB statements/expressions (`spawn`, `update`, `despawn`, `set`,
    `remove`, and `add` all return `Unit`):
    - `get!(T, id)` — enforces `T.read`; returns client-visible row or aborts
      with `NotFound`.
    - `get(T, id)` — enforces `T.read`; returns `Some(row)` or `None`.
    - `spawn Entity(id: expr, field: val, ...) [in scope_expr]` — enforces
      `Scope.update` (plus any narrowing `Entity.insert`) for scoped entities,
      or `Entity.insert` for global entities.
    - `spawn Scope(id: expr, field: val, ...)` — enforces `Scope.insert`.
    - `update target(field: val, ...)` — enforces `T.update` (or `Scope.update`
      + narrowing `T.update`) on pre- and post-update row.
    - `despawn target` — enforces `T.delete` (or `Scope.update` + narrowing
      `T.delete`) on existing row and cascades attached components/tags.
    - `set Component on target(field: val, ...)` — enforces `Target.update`
      plus any narrowing `Component.insert` (if absent) or `Component.update`
      (if present, pre and post).
    - `remove Component from target` — enforces `Target.update` plus any
      narrowing `Component.delete`; idempotent no-op if absent.
    - `add Tag to target` / `remove Tag from target` — enforces `Target.update`
      plus any narrowing `Tag.insert` / `Tag.delete`; `add` is idempotent
      (`INSERT OR IGNORE` after policy check) and `remove` is an idempotent
      no-op if absent.
    - When `target` in `update`, `despawn`, `set`, `remove`, or `add` is passed
      as `Id<T>` (or references a row already despawned earlier in the
      transaction), the operation enforces `T.read` first (aborting with
      `NotFound` if missing or unreadable) before evaluating write policies.
  - Allowed control flow in `mutation`: local bindings, `if / elsif / else`,
    `unless / else`, exhaustive `case`, `each collection do |item| ... end`,
    `return`, and pure `def` calls. `while` loops are disallowed in `mutation`
    to keep transaction execution bounded.
  - **Stage 1→3 purity rules (enforced statically):** Cannot reference `server
    entity`, `server component`, `server` columns, `local tag`, `local
    resource`, `local def`, `Id.new()`, `Instant.now()`, or `stamped`
    columns.
  - **Idempotent transport envelope & `SAVEPOINT` recovery:** Every mutation
    call carries `(client_id: String, mutation_id: Int, schema_version: String)`
    where `mutation_id >= 1` and `schema_version` is the deterministic 16-char
    lowercase SHA-256 hex prefix of the compiled schema DDL.
    - Compiler emits `noon_clients(client_id TEXT PRIMARY KEY, last_mutation_id
      INTEGER NOT NULL, last_response_json TEXT NOT NULL) STRICT`.
    - Inside `BEGIN IMMEDIATE`:
      1. If `schema_version` mismatches the compiled server's `schema_version`,
         roll back immediately and return `SchemaMismatch` (HTTP `409`;
         `last_mutation_id` unchanged).
      2. Look up `last = last_mutation_id` for `client_id` (default `0`).
      3. If `mutation_id == last`, roll back and return cached
         `last_response_json` idempotently without re-executing.
      4. If `mutation_id < last`, roll back and return `{ "status": "ok",
         "already_applied": true }`.
      5. If `mutation_id > last + 1`, roll back and return `OutOfOrder` (HTTP
         `409`).
      6. Otherwise (`mutation_id == last + 1`), resolve entity/scope parameters
         (enforcing `read` policies) and execute the mutation body inside
         `SAVEPOINT mut_body`. On success, `RELEASE mut_body`, upsert
         `(client_id, mutation_id, response_json)` into `noon_clients`, and
         `COMMIT`. On domain failure (`Denied`, `NotFound`, `Conflict` from
         `PRIMARY KEY`/`UNIQUE`/`FOREIGN KEY`, or runtime trap), `ROLLBACK TO
         mut_body; RELEASE mut_body`, upsert `(client_id, mutation_id,
         error_response_json)` into `noon_clients`, and `COMMIT` — ensuring
         rejected mutations leave domain tables untouched without stalling
         subsequent queued `mutation_id`s in Stage 3.

### 5. Compiler-owned styling, layout & views

Noon has **zero external `.css` files** and **zero `class="..."` strings**.
Layout and visual styling are checked by the compiler (`src/style.rs`) and
emitted as globally deduplicated, deterministic atomic CSS with `@layer reset,
base, state, media, print;`.

#### `theme`, `page`, and `style`
- **`theme Name ... end`**: At most one per program in Spec 0001 (named to
  support future multi-theme switching without breaking syntax). Defines typed
  design tokens accessed in `style` and `view` via `color.<name>`,
  `space.<name>`, `radius.<name>`, and `font.<name>`, emitted as CSS custom
  properties (`:root` and `@media (prefers-color-scheme: dark)`).
  - `color ... end` and optional `dark ... end` map `snake_case` names to
    `#rgb`/`#rrggbb` literals; every key in `dark` must exist in `color`.
  - `space ... end` and `radius ... end` map `snake_case` names to dimension
    literals (one `name: <dim>` entry per line).
  - `font ... end` maps `snake_case` names to comma-separated lists of static
    quoted family names and/or built-in generic tokens (`system_sans`,
    `sans_serif`, `serif`, `monospace`).
  - Referencing an undefined token is a compile error.
- **`page Name ... end`**: At most one per program in Spec 0001 (named for
  future multi-page route binding; emits the global `@page { size: ...; margin:
  ...; }` rule in `app.css`). Accepts `size: letter | a4` and `pad: <dim |
  (top:, right:, bottom:, left:)>`.
- **`style Name[(params...)] ... end`**: Closed typed property set (with
  `<space_val>` defined as `<dim> | space.<tok>`):
  - Colors (`#hex`, `color.<tok>`, `transparent`, `inherit`): `bg`, `ink`.
  - Typography: `font` (`font.<tok>` | `inherit`), `size` (`<dim>` |
    `inherit`), `weight` (`normal | medium | semibold | bold | inherit`),
    `line_height` (`<Float | Int>`), `uppercase` (`Bool`), `align_text` (`left
    | center | right`).
  - Box/borders: `border`, `border_top`, `border_right`, `border_bottom`,
    `border_left`, `outline` (each accepts `none` or a 3-tuple `(<dim>, solid |
    dashed | dotted, <color>)`); `radius` (`<dim>` | `radius.<tok>`); `pad`
    (`<space_val>`, any non-empty subset of `(x:, y:)`, or any non-empty subset
    of `(top:, right:, bottom:, left:)` with omitted sides defaulting to `0px`;
    mixing `x`/`y` with `top`/`right`/`bottom`/`left` is a compile error);
    `width` / `height` (`fill | hug | <dim>`); `min_height` / `max_width`
    (`<dim>`); `opacity` (`<Float>` in `0.0..=1.0`); `hide` (`Bool`);
    `keep_with_next` (`Bool` → `break-after: avoid`).
  - Interactive & media sub-blocks: `hover ... end`, `focus ... end` (emits
    `:focus-visible`), `active ... end`, `disabled ... end`, `print ... end`.
    State sub-blocks contain flat property assignments (including inline
    `if`/`unless` `cond then <v1> else <v2> end`; no nested state sub-blocks).
  - Parameterized recipes over **unit `enum`** and `Bool` parameters support
    `if`/`unless` `cond then <val> else <val> end` on property values and
    exhaustive `case param / when Variant ... end` blocks contributing flat
    properties and/or state sub-blocks.
  - **Banned by construction:** `margin`, global `z-index`, arbitrary raw CSS
    strings, and `!important`.

#### Typed `route`s and transitively read-only `view`s
- **`route "/path/:param" -> ViewName(param: Type, ...) ... end`**:
  - Contains required `loading ... end` and `not_found ... end` static view
    blocks (rendered during client-side `navigate(...)` fetches and missing /
    unauthorized loads respectively; access only `theme`, `style`, `Routes.*`,
    and `local resource`s — no route entity/scope parameters or synced data
    reads).
  - Path parameters support `<Scope>`, `<Entity>` (resolved as `Id<T>` and
    checked against `T.read`), `Id<T>`, `String`, and `Int`. `:param` segments
    are RFC 3986 percent-encoded/decoded (invalid UTF-8 percent sequences
    trigger `not_found`).
  - At most one `route` may target a given `ViewName`; static path segments
    take precedence over `:param` segments, and structurally identical route
    patterns are a compile error.
  - Generates typed route constructors `Routes.ViewName(param: val, ...)` for
    `link(to: ...)` and `navigate(...)` (`<Entity>` / `<Scope>` parameters
    accept either a handle or `Id<T>`).
  - **Route `not_found` boundary semantics:** Before rendering the route's root
    view, the server executes hoisted route guards and prefetched slices in one
    read snapshot. The route renders `not_found` (HTTP `404` on SSR) iff: (a) a
    path parameter fails parsing, (b) a hoisted scope/policy guard evaluates to
    `false`, or (c) any reachable `<Scope>`/`<Entity>` route parameter or
    `get!(T, id)` returns no authorized row (missing and unauthorized are
    indistinguishable to prevent existence oracles).
- **`view Name(params...) ... end`**:
  - **Transitive read-only purity:** Evaluating a `view` body (including any
    `def` or `derive` it calls) is statically enforced to be strictly read-only
    over synced, server, and local state. Only event handlers may dispatch
    `mutation`s or update `local` tags and `local resource`s.
  - **View body statements & data reads:** Local `snake_case` bindings, child
    `View(args...)` calls (supporting optional `when: <Bool>` guard), semantic
    HTML5 / layout elements, string/interpolated text expressions, `if / elsif
    / else / end`, `unless / else / end`, exhaustive `case / when / else /
    end`, and `each
    <collection> do |item| ... end`.
    - Data reads: route/view entity/scope params, `get!(T, id)`, `get(T, id)`,
      top-level `derive` / `query` calls, `.has?(Tag)`, `.get(Component)`, and
      `local resource` fields.
    - **Fixed-shredding restriction (zero N+1):** Every `get!`, `get`, and
      relational `derive` / `query` call inside a `view` must receive arguments
      derived exclusively from route/view parameters (or constants) and may not
      appear inside an `each` loop; violating this is a compile error. Member
      reads `item.has?(Tag)` and `item.get(Component)` on an `each` loop
      variable are permitted and coalesced into the route's static shredded
      slices (zero N+1).
    - Declaring a local variable with the same name as a built-in HTML5/layout
      element inside a `view` is a compile error.
  - **Semantic HTML5 elements & layout primitives:**
    - **Container elements** (accepting `row`, `column`, `wrap`, `grid`,
      `columns: <positive Int>` [with `grid` only], `gap: <space_val>`, `align`
      [`start | center | end | stretch`], `justify` [`start | center | end |
      between`]; `align:` and `justify:` accept the `end` keyword in value
      position immediately following `:` inside element argument lists): `main`,
      `header`, `nav`, `section`, `article`, `aside`, `footer`, `form`,
      `label`, `button`, `link` (compiles to HTML5 `<a href="...">`), `column`,
      `row`, `wrap`, `grid`, `box`.
      - `button` and `link` accept either a direct positional `String` text
        argument (`button("New block", style: GhostButton, on_click: ...)`,
        no `do ... end`) or a `do ... end` body (for multi-child buttons/links),
        never both.
    - **Text elements** (`h1`..`h6`, `p`, `span`): reject container layout
      props (`row`, `column`, `wrap`, `grid`, `columns`, `gap`, `align`,
      `justify`). Accept either a direct positional `String` text argument
      (`h2("SCENES", size: 12px)`) or a `do ... end` body, never both.
    - **Void elements** (`input`, `textarea`, `spacer`): reject container
      layout props and forbid `do ... end` bodies.
    - **All elements** accept sizing (`width`, `height`, `min_height`,
      `max_width`, `grow: <non-negative Int>`, `align_self: start | center |
      end | stretch`), `pad`, lightweight typography overrides (`size`,
      `weight`, `ink`, `align_text`), `style: StyleName(...)`, and conditional
      guard **`when: <Bool>`** (omits mounting the element or child view when
      `false`; evaluated reactively without adding an `if ... end` block).
      Static call-site arguments override `style:` properties at compile time.
    - Semantic props: `value: String`, `placeholder: String`, `disabled: Bool`,
      `label: String` (required on `input`/`textarea` without a wrapping
      `label`, emitting `aria-label`), `to` (on `link`, requiring `Routes.*`),
      `submit` (on `button` inside `form`, emitting `<button type="submit">`;
      default `button` emits `<button type="button">`). `<textarea>` emits its
      `value` as escaped HTML text content during SSR and sets DOM `.value` on
      hydration (normalized as `value="..."` in `SimDOM` `dom` output for both
      `<input>` and `<textarea>`).
  - **Keyed iteration:** `each <collection> do |item| ... end` inside a `view`
    is automatically keyed by `item.id` when `<collection>` yields `scope` or
    `synced entity` rows; iterating a non-entity `[T]` list (including a
    `derive` ending in `|> select (...)`) in a `view` requires an explicit
    `key:` clause: `each <collection_expr>, key: |<ident>| <key_expr> do
    |<item>| ... end`, where `<key_expr>` is a pure non-block expression
    returning `Int`, `String`, `Id<T>`, `OrderKey`, or a unit `enum`
    (`|<ident>| <key_expr>` is valid exclusively inside `each ..., key:` and is
    not a general closure syntax; duplicate runtime keys trap in `noon drive`
    and warn in browser; `key:` is a compile error outside `view`). Containers
    whose sole child is a row-backed `each` over a synced entity or relational
    `derive` emit `content-visibility: auto; contain-intrinsic-size: auto
    48px;` (omitted inside `aside`, `nav`, `header`, `footer`).
  - **Event handlers:**
    - `on_click: <handler>`, `on_focus: <handler>`, `on_submit: <handler>` (on
      `form`; calls `preventDefault()` automatically), and `on_input: do
      |<param>| <handler_body> end` (on `input`/`textarea`; binds read-only
      `<param>: String`).
    - `<handler>` is either a single handler statement or `do <handler_stmt>+
      end`.
    - Allowed handler statements: local bindings, `if`/`unless`/`case`, `local
      def` calls, `local resource` assignment (`Resource.field = expr` or
      compound assignment), `local tag` operations (`add Tag to target`,
      `remove Tag from target`, `clear Tag`), `run mutation_name(arg: expr,
      ...)`
      (allocates next monotonic `(client_id, mutation_id)`, dispatches
      mutation, and refreshes route slices via snapshot-to-delta diff on `ok`),
      and `navigate(Routes.ViewName(...))`.
    - Event handlers are the only place where `Id.new()` and `Instant.now()`
      may be called.
  - **Compile-time safety checks (`src/check/view.rs`):**
    1. HTML5 content-model nesting check: rejects `p` inside `p`, `form` inside
       `form`, interactive elements (`button`, `link`, `input`, `textarea`)
       inside `button` or `link`, and block/layout elements (`main`, `header`,
       `nav`, `section`, `article`, `aside`, `footer`, `h1`..`h6`, `p`, `form`,
       `column`, `row`, `wrap`, `grid`, `box`) inside `span` or `p`.
    2. Display-mode check: rejects container layout props on text/void elements
       and `columns` outside `grid`.
    3. Accessibility check: rejects unlabeled `input`/`textarea` and `submit`
       outside `form`.
    4. Contextual auto-escaping: all string/interpolated children emit text
       nodes; `link(to: ...)` accepts only typed `Routes.*` values (guaranteed
       same-origin `/` paths); any future external URL attribute is restricted
       to `https:`, `http:`, and `mailto:` schemes.

---

## Compiler architecture, codegen & runtime

### Stage contracts

The compiler is zero-crate Rust (`Cargo.toml` has empty `[dependencies]`,
`#![forbid(unsafe_code)]`) with five explicit internal contract files:

- `src/ast.rs`: parser → checker.
- `src/tir.rs`: checker → planners/emitters. Every node carries `(tier,
  effect, visibility, capabilities)`, including per-local single-assignment
  flags and transitive read-only verdicts for `view`/`derive`. `noon plan` and
  emitters read verdicts from `tir.rs` and never re-derive semantics.
- `src/rir.rs`: Relational IR (SQLite∩PostgreSQL semantic intersection,
  hoisted scope/route policy guards, shredded SQL statements, index
  verification, separate read-revocation vs. write-policy dependency tables,
  and schema declaration indices `0..N-1` reserved for Spec 0004 field-bitmask
  patches).
- `src/vir.rs`: View IR (single template tree shared by SSR HTML emitter,
  client `<template>` binder, and `SimDOM` verifier — guaranteeing zero
  hydration mismatches by construction).
- `src/style.rs`: Closed typed token/page/style IR → deterministic sorted
  `@layer` atomic CSS emitter.

### SQLite lowering (`rir.rs`)

- Every persistent table emits `CREATE TABLE IF NOT EXISTS ... STRICT;` with
  `PRIMARY KEY`, `FOREIGN KEY`, `CHECK(col IN (0, 1))` for `Bool`, `CHECK(col
  BETWEEN -9007199254740991 AND 9007199254740991)` for `Int`/`Instant`,
  `CHECK(col BETWEEN 0 AND <N-1>)` for unit `enum`s, and `CREATE [UNIQUE] INDEX
  IF NOT EXISTS ...;` (applied automatically on `noon run` startup).
- Every SQLite connection runs `PRAGMA foreign_keys = ON; PRAGMA journal_mode
  = WAL; PRAGMA synchronous = NORMAL; PRAGMA busy_timeout = 5000;` (WAL skipped
  for `:memory:` in `noon drive`).
- Every `ORDER BY` emits explicit `COLLATE BINARY` on `String`/`OrderKey` and
  explicit `NULLS LAST` (or `NULLS FIRST`) on nullable columns.
- Relational equality against `None` lowers to `IS NULL` / `IS NOT NULL`;
  equality between two nullable expressions lowers to `IS` / `IS NOT`.
- Route reads run in a single `BEGIN DEFERRED` read snapshot (in WAL mode, the
  first `SELECT` pins one consistent snapshot across all remaining `SELECT`s in
  the transaction), evaluating each hoisted scope/route guard **once** before
  executing the shredded parameterized `SELECT` statements (prepared once at
  server startup).

### Wire encoding, SSR, HTTP contract & client runtime (`vir.rs`)

- **Positional tuple wire format:** For each route slice, rows serialize as
  positional JSON arrays containing the slice's minimal projected
  client-visible columns in declaration order (`id` at index `0`, `ServerOnly`
  columns omitted, unit enums as `u8` discriminants), followed by one `Bool`
  per `synced tag` read on that entity/scope in alphabetical tag-name order
  (e.g., `Screenplay + LEFT JOIN Archived` emits `[id, title, updated_at,
  has_archived]`). Any route-read `synced component` serializes as its own
  slice keyed by `entity` (`[entity_id, projected_cols...]`) and is omitted
  entirely when unused. `noon plan` prints every slice's exact projected column
  list and wire tuple schema; the compiler emits matching column-index maps for
  the client binder.
- **SSR + zero-mismatch hydration:** One `vir.rs` emits both the linear-buffer
  SSR HTML renderer (embedding `<script type="application/json"
  id="__noon_init">` with the exact `{ "schema_version", "route", "params",
  "slices" }` JSON object returned by `Accept: application/vnd.noon+json`) and
  the client binder using identical precompiled child-index paths and comment
  anchors (`<!--n:0-->` / `<!--/n:0-->`). Routes with zero client reactivity
  emit **0 bytes of client JS**.
- **Stage-1 web security invariants:**
  - Session cookies are issued with `HttpOnly; SameSite=Lax; Path=/` (plus
    `Secure` behind HTTPS).
  - `POST /_noon/mutate` enforces CSRF protection by requiring `Content-Type:
    application/json`, custom header `X-Noon-Request: 1`, and (when an `Origin`
    header is present) exact match against the request `Host` origin; failing
    requests return `403 Forbidden` before opening a transaction.
  - The SSR emitter escapes `<` (`\u003c`), `>` (`\u003e`), `&` (`\u0026`),
    U+2028 (`\u2028`), and U+2029 (`\u2029`) inside `<script
    type="application/json" id="__noon_init">` to prevent `</script>` breakout
    XSS.
- **Stage-1 HTTP server contract (`noon build` / `noon run`):**
  - `GET <route>`: returns `200 OK` (`text/html; charset=utf-8`) with SSR HTML
    + `__noon_init` snapshot, or `404 Not Found` rendering the route's
    `not_found` block when missing/unauthorized; unmatched paths return `404`.
  - `GET <route>` with header `Accept: application/vnd.noon+json`: executes the
    same single-snapshot hoisted route guards and shredded slices as SSR and
    returns `200 OK` (`application/json; charset=utf-8`) with `{
    "schema_version": "<16-char-hex>", "route": "<RouteName>", "params": { ...
    }, "slices": { "<SliceName>": [[...], ...] } }`, or `404 Not Found` (`{
    "status": "not_found" }`) when missing/unauthorized. Used by client-side
    `navigate(...)` and post-mutation route slice refresh.
  - `GET /_noon/app.css`: returns `200 OK` (`text/css; charset=utf-8`).
  - `GET /_noon/client.mjs`: returns `200 OK` (`text/javascript; charset=utf-8`;
    omitted on zero-JS routes).
  - `POST /_noon/mutate`: JSON body `{ "name": "<mutation>", "client_id":
    "<str>", "mutation_id": <int>, "schema_version": "<hash>", "args": { ... }
    }`, where `args` encodes `Id<T>`/`OrderKey`/`String` as JSON strings,
    `Int`/`Instant`/`Float`/`Bool` as JSON numbers/booleans, unit enums as `u8`
    discriminants, and `Option<T>` as value or `null`; untrusted `OrderKey`
    strings are validated as non-empty printable base-62 (`[0-9A-Za-z]`, not
    ending in `'0'`), returning `400 invalid_args` otherwise. Responses: `200
    OK` (`{ "status": "ok", "result": ... }`), `403 Forbidden` (`{ "status":
    "denied", "reason": ... }`), `404 Not Found` (`{ "status": "not_found" }`),
    `409 Conflict` (`{ "status": "out_of_order" | "schema_mismatch" |
    "conflict" }`), `400 Bad Request` (`{ "status": "invalid_args" }`).
  - On startup, `noon run` binds `127.0.0.1` (default port `3000`; `--port 0`
    picks an ephemeral port) and prints `listening http://127.0.0.1:<port>` on
    stdout once ready.
- **Client runtime (`runtime/noon_client.mjs`):** Push-pull fine-grained
  signals, `<template>` cloning, incremental client delta operators for
  relational `derive`s, keyed O(1) delta DOM patching, and Stage-1 HTTP `POST`
  mutation dispatch. On post-mutation refresh, the client fetches the active
  route's JSON snapshot and diffs each incoming slice against its in-memory
  `Map<id, row>` by primary key, emitting only per-row `insert`,
  `update(changed_columns)`, and `delete` deltas into the incremental `derive`
  engine (so editing `Block.text` on an `Action` row emits `update(id, {text})`
  and triggers `0` recomputations and `0` deltas in `Scenes`).
- **Host abstraction (6 interfaces):** Generated server and client code never
  calls `node:http`, `Date.now()`, `Math.random()`, or `window` directly; all
  external boundaries pass through `Host.{sql, clock, rng, net, crypto, dom}`
  (`runtime/noon_host_node.mjs` for Node 22+ `node:http` + `node:sqlite`,
  `runtime/noon_sim.mjs` for deterministic `noon drive`).

---

## CLI commands, `noon plan` & `noon drive`

```text
noon check FILE                                    report errors without generating code
noon plan FILE                                     print schema_version, tiers, policies, revocation/write deps, hoisted guards, SQL, derives, wire & CSS
noon build FILE [-o DIR]                           compile to DIR (default ./dist: server.mjs, client.mjs, app.css, schema.sql)
noon run FILE [--port P] [--db PATH]               build to temp dir and serve on Node 22+ (defaults: --port 3000, --db ./noon.db)
noon emit-sql FILE                                 print generated SQLite DDL and prepared queries
noon emit-js FILE                                  print generated server and client ESM JS (`// === server.mjs ===`, `// === client.mjs ===`)
noon emit-css FILE                                 print generated deduplicated atomic CSS
noon drive FILE DRIVE_FILE                         run FILE headlessly against DRIVE_FILE in one deterministic process
noon --version | --help
```

Exit codes: `0` on success, `1` on compile/runtime/drive error, `2` on CLI
usage error.

### Diagnostics

One line, lower case, backticks around source names, no trailing period, with
an actionable hint in the caret label:

```text
error: server-only column `User.password_hash` cannot cross into view `ScriptWorkspace`
  --> screenplay.12pm:241:6
   |
241|   p(user.password_hash)
   |     ^^^^^^^^^^^^^^^^^^ project only client-visible fields or remove this reference
```

Targeted one-step parser/checker hints are required for: `let`/`const`/`var`
(``bind directly as `x = ...` ``), `fn` (``use `def` ``), `else if` / `elif`
(``use `elsif` ``), `for` loop (``use `each collection do |item| ... end` ``),
`and`/`or`/`not` (``use `&&`/`||`/`!` ``), `===`/`!==` (``use `==`/`!=` ``),
`null`/`undefined` (``use `None` for `Option<T>` ``), trailing `;`, unexpected
`{` block (``use `do ... end` blocks``), `@` annotations (``use plain prefix
modifiers like `stamped` instead of `@` annotations``), `className=` / raw
`<tag>` in views, `margin` in `style`, `AUTO_INCREMENT`, `Ref<T>` (``write the
target entity type directly, e.g. `screenplay: Screenplay` ``), ambient
`now()`/`random()` outside event handlers, missing `policy` on a `scope` or
global `synced entity`, unaliased `from`, and bare column names inside `policy`
(``qualify with `row.` or `scope.` ``).

### Single-process deterministic `noon drive`

`noon drive FILE DRIVE_FILE` compiles `FILE` and launches one single-threaded
Node 22+ simulator process (`runtime/noon_sim.mjs`, exposing a reusable
`createSession()` / `step(command)` API so Spec 0002's interactive `noon
session` layers on top directly) holding `:memory:` SQLite, a seeded PRNG
(`xoshiro256**`), a discrete-event `VirtualClock` priority queue initialized to
`1_700_000_000_000` ms and keyed by `(timestamp_ms, seq)`, the compiled server,
and N simulated clients running the real compiled client JS against a
deterministic `SimDOM` (minimal deterministic DOM implementing the exact DOM
operations emitted by `vir.rs`).

Supported Stage-1 drive commands (blank lines and `#` comments ignored; value
literals support `String`, `Int`, `Float`, `Bool`, `None`, `Some(v)`,
`Enum.Variant`, and quoted strings for `Id<T>`, `<Entity>`/`<Scope>` args, and
`OrderKey`):

- `seed <int>` — set simulation PRNG seed (default `0`).
- `seed_row <Scope|Entity|Component|Tag>(field: val, ...)` — insert initial
  fixture row directly into SQLite (bypassing policies; `id:` required on
  scopes/entities; accepts `server` columns; `stamped` columns take
  virtual clock time; scoped entities accept `scope: "<id>"`, components/tags
  accept `entity: "<id>"`).
- `clock advance <N>ms | <N>s` — advance virtual clock and drain queued events.
- `client connect <name> [as "<user_id>"] route "<path>"` — mount a simulated
  client by fetching SSR HTML from the compiled server, parsing into `SimDOM`,
  and hydrating the compiled client JS.
- `as <name> click "<selector>"` — dispatch click on first matching `SimDOM`
  element (clicking `button(submit)` triggers its enclosing `form`'s
  `on_submit`) and flush local updates / server mutation round-trip.
- `as <name> input "<selector>" "<text>"` — dispatch input event.
- `as <name> focus "<selector>"` — dispatch focus event.
- `as <name> submit "<selector>"` — dispatch submit event on matching `form`.
- `as <name> navigate "<path>"` — client-side route navigation.
- `as <name> reload` — re-fetch SSR HTML and re-hydrate `<name>` at its current
  route.
- `as <name> call [--mutation-id <int>] [--schema-version <str>]
  <mutation>(arg: val, ...)` — invoke a mutation directly as `<name>`'s session
  (auto-incrementing `mutation_id` by default; accepts quoted ID strings for
  `<Entity>`/`<Scope>` params). Prints `ok`, `ok (idempotent)`, `denied:
  <reason>`, `not_found`, `out_of_order`, `schema_mismatch`, or `error:
  <reason>`.
- `dom <name> [--selector "<sel>"]` — print normalized `SimDOM` lines for root
  or every matching element in document order (`(empty)` if none), showing tag
  name, sorted semantic attributes (`aria-label`, `disabled`, `href`, `type`,
  `value`), and trimmed text content.
- `query <Scope|Entity|Component|Tag> [--order <col>]` — print authoritative
  SQLite rows deterministically (defaults to `id ASC` for scopes/entities and
  `entity ASC` for components/tags).
- `resource <name> <LocalResource>` — print `<name>`'s `local resource` fields.
- `tags <name> <LocalTag>` — print sorted entity IDs carrying `<LocalTag>` in
  `<name>`'s client store.
- `derive_stats <name> [DeriveName | --reset]` — print deterministic
  incremental counters (`<DeriveName>: recomputations=<N> deltas=<M>`) or reset
  counters to `0`.
- `assert ssr_parity <name>` — re-render SSR for `<name>`'s current route and
  verify identical `SimDOM` structure against `<name>`'s live hydrated DOM.
- `quit` — end simulation cleanly.

**`SimDOM` selector subset:** Supports tag (`button`), attribute
presence/equality (`[disabled]`, `[aria-label="..."]`, `[href="..."]`),
descendant (`aside button`), direct-child (`aside > button`), and
`:nth-of-type(N)` (1-based). `click`, `input`, `focus`, and `submit` select the
first matching element in document order and fail the command if zero elements
match.

Two identical `noon drive` invocations produce byte-for-byte identical output.

---

## Nix flake, repository layout & testing

`flake.nix` pins `inputs.nixpkgs.url = "github:NixOS/nixpkgs/nixos-26.05"` and
exposes outputs for `x86_64-linux`, `aarch64-linux`, `x86_64-darwin`, and
`aarch64-darwin`:

- `lib.fileset.toSource` minimal build inputs (`Cargo.toml`, `Cargo.lock`,
  `src`, `runtime`, `docs/language.md`, `tests`, `examples`) so editing prose
  docs or `specs/` does not invalidate the compiler build.
- `packages.default`: builds `noon` with `doCheck = false`, wrapped via
  `makeWrapper` with `--set-default NOON_NODE ${lib.getExe pkgs.nodejs_22}`
  (and `noon` strips `LD_LIBRARY_PATH` before spawning child processes).
- `apps.default`: runs `noon`.
- `devShells.default`: provides `cargo`, `rustc`, `clippy`, `rustfmt`,
  `rust-analyzer`, `nodejs_22`, `sqlite`, `nixfmt`, and sets `NOON_NODE`.
- `formatter`: `pkgs.nixfmt-tree`.
- `checks`:
  - `checks.package` (`doCheck = true`, `nativeCheckInputs = [ pkgs.nodejs_22 ]`,
    `NOON_NODE = lib.getExe pkgs.nodejs_22` — unit tests + all golden suites)
  - `checks.clippy` (`cargo clippy --offline --all-targets -- -D warnings`)
  - `checks.rustfmt` (`cargo fmt --check`)
  - `checks.nixfmt` (`nixfmt --check`)
  - `checks.sim` (exact-name guarded integration check running every
    `tests/drive/` and `examples/` program deterministically inside the Nix
    build sandbox with zero network access)
- `.envrc`: `use flake`.

### Test suites & `tests/COVERAGE.md`

- `tests/fail/NAME.12pm` + `NAME.err` (`# expect:` / `# at:` comments): exact
  `noon check` diagnostics (including every security-leak, HTML5-nesting,
  style-token, purity, cycle, and foreign-idiom hint error).
- `tests/plan/NAME.12pm` + `NAME.plan` (`# expect:`): exact `noon plan` output.
- `tests/drive/NAME.12pm` + `NAME.drive` + `NAME.out`: exact deterministic
  multi-client `noon drive` output (including auth denials, `ServerOnly`
  isolation, idempotent duplicate `mutation_id`, `OutOfOrder`,
  `SchemaMismatch`, `SAVEPOINT` non-stalling rejections, SSR parity,
  incremental `derive_stats`, and `local tag` / `local resource` peer-view
  coordination).
- `examples/screenplay.12pm` + `screenplay.plan` + `screenplay.drive` +
  `screenplay.out`: full Stage-1 screenplay workspace proving-ground example
  (using `OrderKey.between` when splitting non-final blocks and `OrderKey.after`
  on the last block).
- `tests/COVERAGE.md` maps every section of `docs/language.md` to the test
  files exercising it. `UPDATE_EXPECT=1 nix develop -c cargo test` rewrites
  expected files for review.

---

## Implementation slices

1. **Slice 1 — Flake, compiler scaffold, lexer, parser & AST (`src/ast.rs`):**
   `flake.nix`, `.envrc`, zero-crate `Cargo.toml`, CLI skeleton, hand-written
   lexer/parser for the complete `do [|...|] ... end` grammar, diagnostic
   renderer, foreign-idiom syntax hints, and parser/lexer unit tests. Gate:
   `nix develop -i` resolves every tool from `/nix/store`, and `nix flake
   check` passes.
2. **Slice 2 — Type, visibility, policy, derive & style checker (`src/tir.rs`, `src/style.rs`):**
   Type checking, 53-bit `Int` / `Option` / `Result` / `ServerField` / `Id<T>`
   / `OrderKey`, Scoped Web-ECS (`scope`, `entity`, `component`, `tag`, `local
   tag`, `local resource`), `ServerOnly` propagation, default-deny Cedar
   `policy` & `predicate` checking with member-mutation inheritance, `with:` /
   `without:` filters, `derive` DAG cycle checking, transitive read-only
   checking on `view`/`derive`, Stage-3 mutation purity rules, HTML5 nesting &
   display-mode validation, `theme`/`page`/`style` checking, and `tests/fail/`
   golden suite.
3. **Slice 3 — Relational IR, View IR & `noon plan` (`src/rir.rs`, `src/vir.rs`):**
   Route-coalesced query shredding, route-level scope/policy hoisting, unused
   component pruning, index usage analysis, separate read-revocation vs.
   write-policy dependency extraction, positional wire tuple schemas,
   deterministic `@layer` atomic CSS emitter, `noon plan`, `noon emit-sql`,
   `noon emit-css`, and `tests/plan/` golden suite.
4. **Slice 4 — ESM JS emitters, runtime hosts & `noon drive` (`runtime/`):**
   Server ESM + SQLite `STRICT`/WAL/`BEGIN IMMEDIATE`/`SAVEPOINT` +
   `noon_clients`/`noon_sessions` + CSRF/XSS-safe SSR & `Accept:
   application/vnd.noon+json` emitter; client ESM + `<template>` cloning +
   comment-anchor hydration + snapshot-to-delta incremental `derive` engine +
   `SimDOM` + `noon drive` + `noon build`/`run`; `tests/drive/` golden suite
   and `checks.sim`.
5. **Slice 5 — Proving-ground example, docs & verification:**
   `examples/screenplay.12pm` (multi-pane `SceneOutline` + `ScriptEditor` +
   `BlockRow` + `ScriptStats` + `ScriptPrint`), `docs/language.md` (`0.1`),
   `docs/building.md`, `docs/runtime.md`, `docs/testing.md`, `tests/COVERAGE.md`,
   `README.md` update, and full `nix flake check` verification.

---

## Acceptance criteria

1. **Zero-crate compiler & clean flake:** `Cargo.lock` lists only `noon`,
   `#![forbid(unsafe_code)]` holds across the compiler crate,
   `nix develop -i -k HOME -k TERM -c bash --norc --noprofile` resolves `cargo`,
   `rustc`, `node`, `sqlite3`, and `nixfmt` inside `/nix/store/`, and
   `nix flake check` passes (`package`, `clippy`, `rustfmt`, `nixfmt`, `sim`)
   with zero warnings.
2. **Trust-boundary enforcement:** Referencing a `server entity`, `server
   component`, or `server` column (directly or through any derived expression)
   in a `view`, client `derive`, or synced `mutation`, or omitting `policy` on
   a `scope` or global `synced entity`, is a compile error with a one-line
   teaching diagnostic; `tests/fail/` covers every leak path.
3. **Compiled authorization, scope inheritance & forbid-dominance:** In `noon
   drive`, a `Reader` is denied `update`/`spawn`/`despawn` on `Block` and
   `add Archived` on `Screenplay` (via inherited `Screenplay.update`), an
   `Owner` is allowed `despawn` on `Block` and `Screenplay` before archiving and
   denied `update`/`spawn`/`despawn` on `Screenplay` and its `Block`s once
   `Archived` is added via `forbid` dominance, a `mutation` calling `get`/`get!`
   or accepting an entity parameter enforces `read` policy, and an
   unauthenticated client receives `not_found` on protected routes and on
   mutations accepting a protected entity/scope parameter (hiding existence),
   and `denied` on mutations that reach an authenticated-only write guard (such
   as `spawn Screenplay`).
4. **Route-coalesced shredding, unused component pruning & policy hoisting:**
   `noon plan examples/screenplay.12pm` reports `schema_version`, 1 hoisted
   `is_member` scope guard, route read-revocation dependencies (`Membership`,
   `Screenplay`) and scope write-policy dependencies (`Membership`,
   `Screenplay`, `Archived`), exactly 2 flat parameterized SQL queries
   (`Screenplay + Archived` and `Block`, omitting unused `BeatNote`, zero N+1,
   zero `server` columns), positional tuple wire schemas, incremental `derive`
   modes, and 0 index warnings.
5. **Stage-1 sync & determinism invariants:** Ambient `now()`, `random()`,
   `Id.new()`, `Instant.now()` outside event handlers, missing `id:` on
   `spawn`, reading or writing `stamped` columns in a `mutation`, and
   touching `local tag`/`local resource` inside a `mutation` are compile
   errors. In `noon drive`, re-sending an identical `(client_id, mutation_id)`
   returns `ok (idempotent)` without duplicating rows, sending a skipped
   `mutation_id` returns `out_of_order`, sending a wrong `schema_version`
   returns `schema_mismatch`, and a rejected mutation (`denied`) leaves domain
   tables unchanged while advancing `last_mutation_id` so the next sequential
   `mutation_id` succeeds.
6. **Compiler-owned styling & HTML5 validation:** `examples/screenplay.12pm`
   uses zero `.css` files and zero `class="..."` strings, emits valid semantic
   HTML5 (`<main>`, `<header>`, `<aside>`, `<section>`, `<article>`, `<button>`,
   `<textarea>` with `aria-label`, `<a>` for `link`) and deterministic `@layer`
   atomic CSS including `@page` and `@media (prefers-color-scheme: dark)`.
   Invalid HTML5 nesting (`p` inside `p`, `form` inside `form`,
   `button`/`link`/`input`/`textarea` inside `button`/`link`, block or layout
   elements inside `p`/`span`), invalid display-mode props (`gap` on `p`),
   unlabeled `input`/`textarea`, unknown theme tokens, non-exhaustive unit-enum
   `style` matches, and `margin` are compile errors.
7. **Zero-mismatch SSR & incremental client reactivity:** In `noon drive`,
   `assert ssr_parity` passes after initial connect and after mutations;
   clicking a scene in `SceneOutline` toggles `local tag Selected` (verified
   via `tags alice Selected`) and highlights the matching block in
   `ScriptEditor`; splitting a `SceneHeading` updates `OrderedBlocks`,
   `ScriptEditor`, and `ScriptStats` in one step; and `derive_stats alice
   Scenes` confirms `recomputations=0 deltas=0` in `Scenes` when editing an
   `Action` block's text.
8. **Cross-target primitive exactness:** Tests verify 53-bit `Int` overflow
   trapping, negative `Int` `/` and `%` truncation toward zero, `-0.0`
   canonicalization, `NonFiniteFloat` traps, `(-0.5).round() == -1`, Unicode
   scalar-value `.len`/`.slice` with `OutOfBounds` traps on astral emoji,
   code-point `COLLATE BINARY` ordering, explicit `NULLS LAST` sorting, SQL
   `IS NULL` lowering, and strict `OrderKey.between` ordering (`a < k < b`,
   trapping on `a >= b`).
9. **Determinism:** Running `noon build` and `noon drive` twice on the same
   inputs produces byte-for-byte identical generated SQL, JS, CSS, `noon plan`,
   and drive output.
10. **Live Node 22+ HTTP server smoke test & CSRF/XSS:** Seed a temporary
    SQLite DB with `User`, `Screenplay`, `Membership`, `Block`, and
    `noon_sessions` rows (including a block containing `</script>`), start
    `noon run examples/screenplay.12pm --port 0 --db <tmp>`, wait for
    `listening http://127.0.0.1:<port>`, verify `GET /scripts/s1` (`200 OK`,
    escaped `\u003c/script\u003e` in `__noon_init`), `GET /scripts/s1` with
    `Accept: application/vnd.noon+json` (`200 OK`), and `GET /_noon/app.css`
    (`200 OK`), verify `POST /_noon/mutate` without `X-Noon-Request: 1` returns
    `403`, execute `POST /_noon/mutate` with `Cookie: noon_session=<token>`,
    `Content-Type: application/json`, and `X-Noon-Request: 1`, verify `200 OK`
    and SQLite persistence, and verify a subsequent `GET /scripts/s1` reflects
    the updated block text.
11. **Documentation & coverage:** `docs/language.md` (`0.1`),
    `docs/building.md`, `docs/runtime.md`, `docs/testing.md`, and
    `tests/COVERAGE.md` exist, use American spellings, and map every language
    construct and diagnostic in `docs/language.md` to at least one passing test.

---

## Outcome

Implemented Noon `0.1.0` as a zero-crate Rust compiler (`#![forbid(unsafe_code)]`)
targeting Node 22+ ESM (`node:sqlite`, `node:http`, `node:crypto`) and SQLite
`STRICT`/WAL, packaged in a pinned 4-system Nix flake (`flake.nix`,
`flake.lock`, `.envrc`):

- **Front-end & checker:** `src/lexer.rs`, `src/parser.rs`, `src/ast.rs`,
  `src/tir.rs`, `src/style.rs`, and `src/check/{mod,expr,view}.rs` enforce the
  complete `.12pm` grammar, identifier casing partition, checked 53-bit `Int`,
  `ServerOnly` trust boundaries, Cedar-style `policy` & scope inheritance,
  `derive` DAG acyclicity, Stage-3 mutation purity, compiler-owned styling, and
  HTML5 nesting/display/accessibility rules.
- **IR & introspection:** `src/rir.rs`, `src/vir.rs`, and `src/plan.rs` emit
  strict SQLite DDL with deterministic 16-char SHA-256 `schema_version`,
  route-coalesced shredded SQL slices with policy hoisting and unused component
  pruning, index usage checks, and deduplicated `@layer` atomic CSS (`noon
  plan`, `noon emit-sql`, `noon emit-css`).
- **Runtime & simulation:** `src/emit/{mod,js,view}.rs` and
  `runtime/{core,sim_dom,client_store,server_host,driver}.mjs` implement `noon
  build`, `noon run` (with CSRF protection, `noon_sessions`, XSS-escaped
  `__noon_init`, idempotent `noon_clients`, and `SAVEPOINT` recovery), and
  deterministic single-process `noon drive` with `SimDOM`, SSR parity checks,
  and incremental `derive_stats`.
- **Proving-ground example & docs:** `examples/screenplay.12pm` (`.plan`,
  `.drive`, `.out`), `docs/{language,building,runtime,testing}.md`,
  `tests/COVERAGE.md`, and `README.md`.
- **Verification:** All 11 acceptance criteria pass under `nix flake check`
  (`package`, `clippy`, `rustfmt`, `nixfmt`, `sim`), including 16 unit tests,
  18 `tests/fail/` goldens, 3 `tests/plan/` + `examples/` plan goldens, 4
  deterministic `noon drive` multi-client goldens, cross-target
  `primitive_exactness`, `build_determinism`, and `live_http_server_smoke`
  against `examples/screenplay.12pm`.
