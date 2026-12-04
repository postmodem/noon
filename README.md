# Noon

**A compiled full-stack web language.**

You write scopes, entities, components, tags, authorization policies,
derivations, mutations, visual styles, routes, and reactive views in one
language. Noon enforces the trust boundary between database, server, and
browser at compile time, prints every SQL statement, statement count, policy
dependency, wire tuple, and atomic CSS rule before you run, and simulates
server and multiple browser clients together deterministically.

[`docs/principles.md`](docs/principles.md) has the whole idea.

Source files end in `.noon`.

## A first look

```ruby
scope Screenplay
  title: String
  stamped updated_at: Instant
end

synced entity Block, in: Screenplay
  order_key: OrderKey
  text: String
  index by_script_order(order_key, id)
end

synced tag Archived, on: Screenplay

policy Screenplay
  allow Action::Read, for: Viewer do |user, s| is_member(user, s) end
  allow Action::Update, for: Viewer do |user, s| can_edit(user, s) end
  forbid Action::Update, Action::Delete do |s| s.has?(Archived) end
end

derive OrderedBlocks(script: Screenplay)
  Block.in(script)
    .order do |b| b.order_key end
    .then_order do |b| b.id end
end

mutation UpdateBlockText(block: Block, text: String)
  block.update(text: text)
end

route "/scripts/:script" -> ScriptWorkspace(script: Screenplay)
  loading
    P("Loading script...")
  end
  not_found
    P("Screenplay not found or access denied.")
  end
end

view ScriptWorkspace(script: Screenplay)
  Main(Layout::Column, width: Size::Fill) do
    H1(script.title, font_size: 18px, weight: Weight::Semibold)
    OrderedBlocks(script).each do |block|
      P(block.text)
    end
  end
end
```

Ask the compiler what a program will query, guard, and style before running it
(`noon plan examples/screenplay.noon`):

```
schema_version: 05cd4028eaaf7937
tables: 1 scopes, 4 entities, 2 components, 2 tags
auth: User (noon_sessions)
viewer wire: [id, email, display_name]
statement table: 48 statements

mutations (3):
  …
  mutation UpdateBlockText(block: Block, text: String)
    statements: 9 (viewer 1, envelope 6, body 2)
    body:
      1. SELECT t.id, t._scope, t.order_key, t.kind, t.text, t.updated_at, EXISTS (SELECT 1 FROM membership AS p1 WHERE p1.screenplay = t._scope AND p1.user = ? LIMIT 1) AS read_ok, (EXISTS (SELECT 1 FROM membership AS p2 WHERE p2.screenplay = t._scope AND p2.user = ? AND p2.role IN ('Owner', 'Writer') LIMIT 1) AND NOT EXISTS (SELECT 1 FROM archived AS p3 WHERE p3.entity_id = t._scope LIMIT 1)) AS update_ok FROM block AS t WHERE t.id = ?
      2. UPDATE block SET text = ?, updated_at = ? WHERE id = ?
    args wire: [block: Id<Block>, text: String]
    writes: Block (update: text, updated_at)
    routes:
      /scripts/:script slice 2 Block: keyed (_scope)
        frame wire: [id, order_key, kind, text]

route /scripts/:script -> ScriptWorkspace
  auth gate: unauthenticated -> /login
  statements: 6 (viewer 1, transaction 2, guards 1, slices 2)
  hoisted guards (1):
    - Screenplay.read (script) via is_member
      sql: SELECT EXISTS (SELECT 1 FROM screenplay AS t WHERE t.id = ? AND EXISTS (SELECT 1 FROM membership AS p1 WHERE p1.screenplay = t.id AND p1.user = ? LIMIT 1)) AS ok
  read-revocation deps: Membership, Screenplay
  write-policy deps: Archived, Membership, Screenplay
  pruned unused components: BeatNote
  slices (2):
    1. Screenplay + Archived
       sql: SELECT t.id, t.title, t.updated_at, (tag_archived.entity_id IS NOT NULL) AS has_Archived FROM screenplay AS t LEFT JOIN archived AS tag_archived ON tag_archived.entity_id = t.id WHERE t.id = ?
       wire: [id, title, updated_at, has_Archived]
       index: PRIMARY KEY (screenplay.id)
       maintenance: keyed (id)
    2. Block
       sql: SELECT t.id, t.order_key, t.kind, t.text FROM block AS t WHERE t._scope = ? ORDER BY t.order_key COLLATE BINARY ASC, t.id COLLATE BINARY ASC
       wire: [id, order_key, kind, text]
       index: INDEX idx_block_by_script_order (seek + ordered)
       maintenance: keyed (_scope)
  index warnings: 0

derives (4):
  - AllScreenplays: incremental (relational filter/sort)
  - OrderedBlocks: incremental (relational filter/sort)
  - Scenes: incremental (relational filter/sort) [deps: OrderedBlocks]
  - ScriptMetrics: incremental (compute over derives) [deps: OrderedBlocks, Scenes]

css: 91 atomic rules, 3277 bytes
```

Schemas, policies, queries, mutations, styles, and views are all part of the
language, not separate libraries, so the compiler sees the whole application at
once. That is what lets it do the rest of this page.

## What it does

### Explicit trust boundaries

Every table and column sits in an explicit tier: `synced`, `server`, or
`client`. Server-only tables, components, and columns (`server password_hash:
String`) cannot cross into client views, derives, or synced mutations. Server-assigned
`stamped` columns (`stamped updated_at: Instant`) cannot be written by
mutations and arrive in views as `Stamped<T>` (`Stamped::Pending |
Stamped::Confirmed(T)`).

### Default-deny policies, hoisted once

Every `scope` and global `synced entity` requires a top-level `policy Target`
block with default-deny semantics where `forbid` always dominates `allow`.
Scoped entities, components, and tags inherit their parent's policy and may
narrow it further. Policies compile into the SQL that reads or checks each
row (a join, or an `EXISTS … LIMIT 1` point check), so listing the
screenplays a user can open costs the same statements however many exist.
On route loads, read guards execute once at the route boundary inside a
single SQLite read transaction, returning `404` on both missing and
unauthorized rows so protected routes never leak existence.

### Route-coalesced queries and incremental derives

Applications split cleanly across `.noon` files with top-of-file `require
"rel/path"` while preserving byte-for-byte identical builds. Relational chains
(`Block.in(script).order ...`, `OrderedBlocks(script).where ...`, `.join`,
`.offset`, `.limit`, `.select`, `.first`, `.count`) and direct ECS view loops
(`every Block, BeatNote, in: script`) shred into flat parameterized SQL slices
per route with NULL-safe `WHERE` pushdown and exact column pruning. Unused
entity and component columns are pruned from the SQL and wire format, `.count`-only
tables transfer zero rows (`SELECT COUNT(*)`), N+1 queries inside loops are
compile errors, and the client propagates row-level deltas so unaffected
downstream derives do zero work. Canonical `Map<K, V>`, pure `.group_by` /
`.sort_by`, Unicode-scalar stdlib methods, and compile-time linear-time PikeVM
`Regex` work identically across server and client.

```ruby
view ScriptOutline(script: Screenplay)
  Aside(Layout::Column, gap: space.xs) do
    every Block, BeatNote, in: script, order: |b| b.order_key do |block, note|
      P("#{block.text} — #{note.summary}")
    end
  end
end
```

### Row deltas and surgical DOM updates

A mutation's reply carries the rows it changed on the writer's current route,
and the client applies them without refetching. On load the client adopts the
server-rendered HTML as it is; after that it updates only the DOM nodes whose
inputs changed, with no virtual DOM and no re-render, so focus, selection,
and text composition stay where they are. Every route load, mutation, and
server action has a statement count in `noon plan`, and `noon drive` checks
it: a keystroke in the screenplay editor runs 9 statements in 1 request,
receives 173 bytes, and touches no DOM node. The browser loads one
self-contained client module and one stylesheet from content-hashed URLs
cached as immutable, and responses are compressed with brotli or gzip.

### Compiler-owned styling and HTML5 checks

There are no `.css` files and no `class="..."` strings. Named `theme`, `page`,
and parameterized `style` declarations — with flat overlays (`theme Parchment,
when: Media::Dark`, `style GhostButton, when: State::Hover`, `when:
Media::Print`), typed `Color(...)` / `Color.hex(...)`, and built-in style
enums — compile to deduplicated `@layer reset, base, state, media, print;`
atomic CSS. Views use `PascalCase` HTML5 elements (`Main`, `Header`, `Button`,
`TextArea`, `H1`..`H6`) with compile-time nesting, layout-container, and
accessibility (`label:` on form controls) checks.

```ruby
theme Parchment
  color
    bg: Color.hex("#f6f4ef")
    ink: Color.hex("#1c1917")
    border: Color.hex("#e2ddd5")
  end
  space
    xs: 4px
    sm: 8px
  end
end

style OutlineItem(selected: Bool)
  pad: (y: space.xs, x: space.sm)
  bg: selected ? color.border : Color::Transparent
  ink: selected ? color.ink : color.muted
end

style OutlineItem, when: State::Hover
  bg: color.border
  ink: color.ink
end
```

### Safe migrations and deterministic seeding

Schema evolution and database seeding live inside the compiler rather than
external scripts:

- **Compiler-verified migrations (`migrations/`):** Versioned dialect-free
  `.noon` migration files (`0001_initial.noon`, …) are folded symbolically by
  `noon check` to prove they construct the declared schema. `noon migrate
  create` scaffolds unambiguous diffs without guessing destructive renames;
  `noon migrate up` runs SQLite's exact 12-step table rebuild with mandatory
  `PRAGMA foreign_key_check`, automatic `VACUUM INTO` backups, destructive
  gating (`--allow-destructive`), and live `PRAGMA` structural drift
  verification. `noon run` fails closed if a populated database has pending
  migrations or drift.
- **First-class seeding (`seed` and `bootstrap seed`):** Idempotent `ensure
  Table(by: unique_index | id, ...)` and deterministic table-scoped
  `Id.named("...")` replace raw SQL setup in dev, `noon seed`, and `noon
  drive`. Plain `seed` declarations are refused against `prod` databases;
  `bootstrap seed` declarations are production-eligible and statically forbid
  `Password.hash` and `.despawn`.

### Deterministic full-stack simulation

Every Noon program runs headless in a single deterministic process with
`noon drive`. A command script seeds the virtual clock and PRNG, runs compiled
migrations (`migrate_to`, `migrate_up`) and seeds (`run_seed ... as alias`),
connects authenticated and anonymous browser clients, dispatches DOM clicks and
inputs, inspects incremental `derive_stats`, checks per-step cost counters
(`stats`, `assert statements alice == 9`, `assert dom_ops alice == 0`),
verifies zero-mismatch SSR parity (`assert ssr_parity`), and prints canonical
DOM snapshots — producing byte-for-byte identical output on every run.

## Try it

Everything runs through [Nix](https://nixos.org) with flakes enabled. Nothing
else needs to be installed.

```sh
# Check types, policies, migrations, styles, and HTML5 nesting
nix run . -- check examples/screenplay.noon

# Inspect statement counts, policy SQL, slices, wire columns, seeds, and CSS budget
nix run . -- plan examples/screenplay.noon

# Run the deterministic multi-client screenplay simulation
nix run . -- drive examples/screenplay.noon examples/screenplay.drive

# Seed a local SQLite database deterministically
nix run . -- seed examples/screenplay.noon DemoScreenplay --db screenplay.db --json

# Inspect generated SQLite DDL + route queries, or @layer atomic CSS
nix run . -- emit-sql examples/screenplay.noon
nix run . -- emit-css examples/screenplay.noon

# Build a self-contained Node 22.16+ ESM bundle into ./dist
nix run . -- build examples/screenplay.noon -o dist

# Serve locally with SQLite persistence
nix run . -- run examples/screenplay.noon --port 3000 --db screenplay.db --seed DemoScreenplay
```

[`examples/screenplay.noon`](examples/screenplay.noon) is the full multi-pane
collaborative screenplay workspace, paired with
[`examples/screenplay.plan`](examples/screenplay.plan),
[`examples/screenplay.drive`](examples/screenplay.drive), and
[`examples/screenplay.out`](examples/screenplay.out).

## The compiler

```
noon check FILE [--migrations DIR]                  report errors without generating code
noon plan FILE [--migrations DIR]                   print statement counts, SQL, wire columns, migrations, seeds, and CSS budget
noon emit-sql FILE                                  print generated SQLite DDL and route slice SQL
noon emit-css FILE                                  print generated @layer atomic CSS
noon build FILE [-o DIR] [--migrations DIR]         emit a self-contained Node 22.16+ ESM bundle
noon run FILE [--port N] [--db PATH] [--seed Name]  compile and serve locally (fails closed on pending migrations/drift)
noon seed FILE <SeedName> --db PATH [--json]        run a compiled seed deterministically
noon migrate create|plan|up|status|verify|baseline  scaffold, inspect, apply, verify, and adopt safe migrations
noon drive FILE [SCRIPT | -] [--migrations DIR]     run a deterministic multi-client simulation
noon --version | --help
```

The compiler exits 0 on success, 1 when the program has errors, and 2 on a
usage error.

Errors point to the exact source line with a fix hint where possible:

```
error: cannot read `server` column `User.password_hash` in this context
  --> app.noon:13:7
   |
13 |   P(u.password_hash)
   |       ^^^^^^^^^^^^^ `server` columns cannot cross into client views, derives, or synced mutations
```

The compiler is Rust with zero external crate dependencies. It emits
self-contained ESM targeting Node 22.16+ (using built-in `node:sqlite`,
`node:http`, and `node:crypto` with zero npm packages) and modern browsers.

## Documentation

| Read this | For |
| --- | --- |
| [`docs/language.md`](docs/language.md) | The `0.7` language reference |
| [`docs/principles.md`](docs/principles.md) | What Noon is for, and the design principles behind it |
| [`docs/building.md`](docs/building.md) | Building, the Nix flake, and CLI usage |
| [`docs/runtime.md`](docs/runtime.md) | Node 22.16+ SQLite runtime, wire format, replies, client views, and `SimDOM` |
| [`docs/testing.md`](docs/testing.md) | Golden test suites and `noon drive` commands |
| [`tests/COVERAGE.md`](tests/COVERAGE.md) | Section-by-section coverage map |
| [`specs/`](specs/) | One spec per change, with acceptance criteria and outcome |

## Status

Noon is at `0.7` and young. Until `1.0`, a cleaner syntax is worth a breaking
change, and every spec that changes the language raises the minor version.

It is tested on `x86_64-linux`. The flake also offers `aarch64-linux`,
`x86_64-darwin`, and `aarch64-darwin`.

## License

MIT.
