# Noon

**A full-stack web language that proves what it can about your app, and says
plainly what it can't.**

> **Experimental — work in progress.** Noon is actively being built out and
> should **not** be used for anything besides experimentation at this point.
> Any goldens, certificates, or proof reports currently in this repository are
> part of work in progress and should **not** be trusted until we explicitly
> announce that Noon has reached that point.

You write the whole application in one language: tables, authorization
policies, queries, mutations, server actions, styles, routes, and reactive
views. Because the compiler sees all of it at once, it can prove properties of
your program, show you every query and its cost before you run, and replay the
full stack deterministically.

Source files end in `.noon`. Everything happens in broad daylight.

## Proven, then checked

For every program, Noon emits a [Lean](https://lean-lang.org) certificate, and
a pinned Lean kernel checks it. You never write a proof.

```text
$ nix run .#prove -- examples/screenplay.noon
certificate screenplay.noon
  noon 0.11.1, Lean 4.35.0, SQLite 3.54.0
  schema_version df5869ad4d9de24f, statements 47, stmt_table_sha256 dcacc75187cc…
proved (kernel-checked; re-checked in a separate process):
  policy SQL equals the policy rules: 5 questions at 8 statement positions
  …
  every policy position is checked: 0 decided row by row
  route loads send server data only through reveal points: 4 of 4 routes
  statement texts and DDL are the printed forms of the proved terms: 47 statements
  OrderKey, SafeUrl, KeyBind, and QueryCodec models: invariants proved in Lean
tested:
  server actions send server data only through reveal points: 5 actions (tests/fail/v08_*, v08_confinement_*)
  …
```

What that means:

- **Your authorization rules are the SQL that runs.** Noon compiles policies
  into tuned SQL (joins, `EXISTS` point checks, `NULL`-safe comparisons). The
  certificate proves that SQL gives the same answer as your rules for every
  database the schema allows and every viewer, signed in or not.
- **Server secrets stay on the server.** A `server` column reaches a browser
  only through a point you declare (`reveals [User.banned]`) or a built-in
  one such as `Password.verify?`. Anything else is a compile error, and
  `noon plan` lists every reveal point. For route loads this is proved; for
  server actions it is a compile-time check that the tests exercise.
- **Every claim says how it is known.** Next to the certificate, `noon prove`
  lists what is *proved*, what is *tested*, what is *assumed* (SQLite, Node,
  the Lean kernel), and what is *not claimed*.
  [`docs/guarantees.md`](docs/guarantees.md) explains each line.

## Agents write, people review

Noon is designed for code that agents write and people review.

- **Flat rules you can read in order.** A policy, a mutation, or a route says
  what it does, in the order it happens: no lifecycle hooks, implicit fetches,
  or re-render cascades.
- **One way to say each thing.** Two spellings for one meaning are two things
  to learn and two things to check. Noon keeps one.
- **The documentation is the interface.** An agent learns Noon from its docs
  in every session, so the docs are written for that reader: rules to follow,
  when to use each construct, and complete examples.
- **Tools instead of training data.** No model has seen much Noon, so the
  tools give exact feedback to iterate against:
  - `noon check` errors say what is wrong in one line and what to write instead
  - `noon plan` prints every query, policy, reveal point, keyboard binding,
    wire payload, and statement count
  - `noon drive` runs the database, server, and several browsers in one
    deterministic process
  - `noon prove` checks the claims

## Reproducible with Nix

Everything runs through one [Nix](https://nixos.org) flake:

- **One command, nothing to install.** `nix run . -- check app.noon` on a
  clean machine fetches the exact compiler, Node, and SQLite;
  `nix run .#prove -- app.noon` adds the exact Lean.
- **Pinned to the byte.** Every tool, including Lean, is locked in
  `flake.lock`. Builds and certificates are byte-identical across machines.
- **The whole suite in a sandbox.** `nix flake check` runs the compiler tests,
  the simulations, and the proofs offline.
- **Four platforms.** The flake offers outputs for Linux and macOS on x86-64
  and ARM; the suite is checked on `x86_64-linux`.

## A first look

```
scope Screenplay {
  title: String
  stamped updated_at: Instant
}

synced entity Block in Screenplay {
  order_key: OrderKey
  text: String
  index [order_key, id]
}

synced tag Archived on Screenplay

policy Screenplay {
  allow [Action::Read] for Viewer { user, s => member?(user, s) }
  allow [Action::Update] for Viewer { user, s => can_edit?(user, s) }
  forbid [Action::Update, Action::Delete] for Any { s => s.has?(Archived) }
}

query OrderedBlocks(script: Screenplay) {
  Block.in(script)
    .order { b => b.order_key }
    .then_order { b => b.id }
}

mutation UpdateBlockText(block: Block, text: String) {
  block.update!(text: text)
}

style PageTitle {
  font_size: 18px
  weight: Weight::Semibold
}

route "/scripts/:script" to ScriptWorkspace(script: Screenplay) {
  when Route::Loading {
    P("Loading script...")
  }
  when Route::NotFound {
    P("Screenplay not found or access denied.")
  }
}

view ScriptWorkspace(script: Screenplay) {
  Main(layout: Layout::Column, width: Size::Fill) {
    H1(script.title, style: PageTitle)
    OrderedBlocks(script: script).each { block =>
      P(block.text)
    }
  }
}
```

Ask the compiler what a route will query and guard before running it
(`noon plan examples/screenplay.noon`):

```
route /scripts/:script -> ScriptWorkspace
  auth gate: unauthenticated -> /login
  statements: 6 (viewer 1, transaction 2, guards 1, slices 2)
  hoisted guards (1):
    - Screenplay.read (script) via member?
      sql: SELECT EXISTS (SELECT 1 FROM "screenplay" AS t WHERE t."id" = ? AND EXISTS (SELECT 1 FROM "membership" AS p1 WHERE p1."screenplay" = t."id" AND p1."user" = ? LIMIT 1)) AS ok
  …
  slices (2):
    1. Screenplay + Archived
       sql: SELECT t."id", t."title", t."updated_at", (tag_archived."entity_id" IS NOT NULL) AS has_Archived FROM "screenplay" AS t LEFT JOIN "archived" AS tag_archived ON tag_archived."entity_id" = t."id" WHERE t."id" = ?
       wire: [id, title, updated_at, has_Archived]
    2. Block
       sql: SELECT t."id", t."order_key", t."kind", t."text" FROM "block" AS t WHERE t."_scope" = ? ORDER BY t."order_key" COLLATE BINARY ASC, t."id" COLLATE BINARY ASC
       wire: [id, order_key, kind, text]
       index: INDEX idx_block_order_key__id (seek + ordered)
```

## What it does

### Explicit trust boundaries

Every table and column sits in a tier: `synced`, `server`, or `client`.
`server` tables and columns (`server password_hash: String`) cannot reach
client views, derives, or synced mutations. A server action may return or
write data derived from `server` data only when its head says so:

```
server action CheckHandle(handle: String) -> Bool reveals [User.banned] {
  match User.all().where { u => u.handle == handle }.first() {
    Some(u) { !u.banned }
    None { false }
  }
}
```

Explicit and implicit flows both count (a branch on `server` data decides what
the branch writes or returns). Policy reads of `server` data and the hash
argument of `Password.verify?` are built-in reveal points, and `noon plan`
lists every reveal point.

### Default-deny policies, compiled to SQL

Every `scope` and global `synced entity` has a `policy` block: default deny,
with `forbid` dominating `allow`. Scoped entities, components, and tags ask
their parent first. Policies compile into the SQL that reads or checks each
row, so listing the screenplays a user can open costs the same statements
however many exist, and route loads return `404` for both missing and
unauthorized rows.

### Route-coalesced queries and incremental derives

`query` declarations compile into flat parameterized SQL slices per route,
with exact column pruning and `NULL`-safe filters; N+1 queries are compile
errors, and `derive` computations update incrementally from row-level deltas.
Routes declare typed path and query parameters with defaults
(`route "/tag/:tag?page"`), and a paginated, deduplicated, or `EXISTS`-filtered
query loads only the requested page in SQL, or fails to compile and says why.

### Row deltas and surgical DOM updates

A mutation's reply carries the rows it changed, and the client updates only
the DOM nodes whose inputs changed: no virtual DOM and no re-render. Every
route load, mutation, and server action has a statement count in `noon plan`,
and `noon drive` checks it.

### Compiler-owned styling, HTML5 checks, and keyboard shortcuts

No `.css` files and no `class="..."` strings: `theme`, `page`, and `style`
declarations compile to deduplicated atomic CSS, views use `PascalCase` HTML5
elements (including images, external links, selects, tables, lists, and modal
dialogs) with content-model, safe-URL, and accessibility checks, and
declarative `on_key` directives bind page and dialog shortcuts safely.

### Safe migrations and deterministic seeding

Versioned `.noon` migrations are folded by `noon check` to prove they build
the declared schema, applied with SQLite's 12-step rebuild and automatic
backups, and `noon run` fails closed on pending migrations or drift. `seed`
declarations replace raw SQL setup.

### Deterministic full-stack simulation

`noon drive` runs migrations, seeds, the server, and several browser clients
in one process with a virtual clock, and prints byte-identical output on every
run.

## Try it

Everything runs through [Nix](https://nixos.org) with flakes enabled. Nothing
else needs to be installed.

```sh
# Check types, policies, confinement, migrations, styles, and HTML5 nesting
nix run . -- check examples/screenplay.noon

# Inspect statement counts, policy SQL, slices, wire columns, reveal points, and CSS budget
nix run . -- plan examples/screenplay.noon

# Check the program's certificate with Lean and print the guarantees report
nix run .#prove -- examples/screenplay.noon

# Print the certificate itself
nix run . -- emit-lean examples/screenplay.noon

# Run the deterministic multi-client screenplay simulation
nix run . -- drive examples/screenplay.noon examples/screenplay.drive

# Build a self-contained Node 22.16+ ESM bundle into ./dist, and serve locally
nix run . -- build examples/screenplay.noon -o dist
nix run . -- run examples/screenplay.noon --port 3000 --db screenplay.db --seed DemoScreenplay
```

[`examples/screenplay.noon`](examples/screenplay.noon) is a collaborative
screenplay workspace, paired with its plan, drive script, certificate
([`examples/screenplay.lean`](examples/screenplay.lean)), and report
([`examples/screenplay.prove`](examples/screenplay.prove)).

## The compiler

```
noon check FILE [--migrations DIR]                  report errors without generating code
noon plan FILE [--migrations DIR]                   print statement counts, SQL, wire columns, reveal points, and CSS budget
noon emit-sql FILE                                  print generated SQLite DDL and route slice SQL
noon emit-css FILE                                  print generated @layer atomic CSS
noon emit-lean FILE [--migrations DIR]              print the program's Lean certificate
noon prove FILE [--migrations DIR] [--json]         check the certificate with Lean and print the guarantees report
noon build FILE [-o DIR] [--migrations DIR]         emit a self-contained Node 22.16+ ESM bundle
noon run FILE [--port N] [--db PATH] [--seed Name]  compile and serve locally (fails closed on pending migrations/drift)
noon seed FILE <SeedName> --db PATH [--json]        run a compiled seed deterministically
noon migrate create|plan|up|status|verify|baseline  scaffold, inspect, apply, verify, and adopt safe migrations
noon drive FILE [SCRIPT | -] [--migrations DIR]     run a deterministic multi-client simulation
noon --version | --help
```

The compiler exits 0 on success, 1 when the program has errors (or, for
`noon prove`, when a check fails), and 2 on a usage error (or a missing Lean
toolchain).

Errors point to the exact source line with a fix hint:

```
error: `User.banned` decides the result of server action `CheckHandle`
  --> app.noon:5:8
   |
 5 |     if u.banned { false } else { true }
   |        ^^^^^^^^ declare it with `reveals [User.banned]` on `CheckHandle`, or remove the flow
```

The compiler is Rust with no external crates. It emits self-contained ESM for
Node 22.16+ (built-in `node:sqlite`, `node:http`, and `node:crypto`, no npm
packages) and modern browsers. The Lean prelude in [`proofs/`](proofs/) uses
Lean's core library only.

## Documentation

| Read this | For |
| --- | --- |
| [`docs/guarantees.md`](docs/guarantees.md) | What is proved, tested, assumed, and not claimed, and how to check a certificate by hand |
| [`docs/language.md`](docs/language.md) | The `0.11` language reference |
| [`docs/principles.md`](docs/principles.md) | What Noon is for, and the design principles behind it |
| [`docs/building.md`](docs/building.md) | Building, the Nix flake, and CLI usage |
| [`docs/runtime.md`](docs/runtime.md) | Node 22.16+ SQLite runtime, wire format, replies, client views, and `SimDOM` |
| [`docs/testing.md`](docs/testing.md) | Test suites, certificate goldens, proof checks, and `noon drive` commands |
| [`tests/COVERAGE.md`](tests/COVERAGE.md) | Section-by-section coverage map |
| [`specs/`](specs/) | One spec per change, with acceptance criteria and outcome |

## Status

Noon is experimental and under active development. Do not use it for anything
other than experimentation right now, and do not trust the goldens or
certificates in this repository as production guarantees until we explicitly
announce readiness. Until `1.0`, a cleaner syntax is worth a breaking change,
and every spec that changes the language raises the minor version.

It is tested on `x86_64-linux`. The flake also offers `aarch64-linux`,
`x86_64-darwin`, and `aarch64-darwin`.

## License

MIT; see [`LICENSE`](LICENSE).
