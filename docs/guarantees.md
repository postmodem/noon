# Guarantees

> **Experimental — work in progress.** Noon is actively being built out and
> should not be used for anything besides experimentation yet. Certificates
> and goldens in this repository are work in progress and should not be
> trusted until readiness is announced.

What Noon claims about a program, how each claim is known, and what it rests
on. `noon prove FILE` prints the same four groups for one program; this page
explains each line.

Every claim has one status:

- **proved**: a machine-checked certificate. The compiler emits a Lean module
  for the program (`noon emit-lean`); the Lean 4.35.0 kernel evaluates
  `certify cert = true`, and `certify_sound` (proved once in `proofs/`) turns
  that into the semantic claim.
- **tested**: named tests or `noon drive` assertions, run by `cargo test` and
  `nix flake check`.
- **assumed**: a stated dependency on the environment.
- **not claimed**: outside what Noon says.

## Where each claim sits on a request

```text
  browser ──HTTP──▶ Node server (emitted JavaScript)  ──SQL──▶ SQLite file
                    │                                        │
  ┌─ proved ────────┴──────────────────────────────┐   ┌─ assumed ──────────────────┐
  │ policy SQL in every statement = the rules       │   │ SQLite enforces STRICT,     │
  │ JavaScript policy checks = the rules            │   │ NOT NULL, UNIQUE, keys, FKs │
  │ every policy position checked or listed         │   │ node:sqlite binds numbers   │
  │ route loads reveal server data only through     │   │ as REAL                     │
  │   the reveal points the certificate computes    │   │ browser <dialog>, <select>, │
  │ statement text and DDL print from the terms     │   │ <pre>, modifier clicks      │
  │ OrderKey model: valid, ordered, traps as stated │   │ Lean kernel, Node, V8, OS   │
  │ SafeUrl model: grammar, controls, userinfo      │   │ exec/signals, hardware,     │
  │ KeyBind model: scope, dialog/IME/field/control  │   │ disk                        │
  │ QueryCodec model: round trip, canonical, total  │   │ SQLite EXISTS, DISTINCT,    │
  │ EXISTS checks the inner table's read policy     │   │ LIMIT/OFFSET; Node req.url  │
  │ LIMIT/OFFSET pages: bounded, sorted, readable   │   │                             │
  │ auth gates reveal nothing past the bare load    │   │                             │
  └─────────────────────────────────────────────────┘   └─────────────────────────────┘
  ┌─ tested ────────────────────────────────────────────────────────────────────────┐
  │ certificate texts = the bundle's __STMTS and schema; JavaScript decisions sit    │
  │ at their sites; binds passed as the terms say; route loads run their listed      │
  │ statements, skipping only slices of untaken branches, with binds from route      │
  │ parameters, the viewer, constants, or route bind expressions; page requests,     │
  │ envelopes, and replies share one request-target check, and route requests and    │
  │ replies run the auth gate before any route statement; server actions reveal      │
  │ only through `reveals` and roll back on `Error(...)` unless marked `return       │
  │ commit Error(...)`; row-by-row questions and mixed atoms agree with the general  │
  │ definition; Lean models (`SQL`, `Js`, `OrderKey`, `SafeUrl`, `KeyBind`,          │
  │ `QueryCodec`) agree with SQLite, Node, Rust, and the oracle                      │
  └──────────────────────────────────────────────────────────────────────────────────┘
```

## Claims

| Claim | Status |
|---|---|
| For every policy question whose Lean lowering is SQL, the boolean at every statement position labeled with it equals the rules' row-at-a-time meaning, for every database satisfying the program's DDL and every viewer, signed in or not (a signed-in viewer is a row of the `auth` entity with an id) | proved |
| A question asked of a row known by id (a scope asked of an entity's `_scope`, or an image's `id`) equals the meaning on the stored row with that id | proved |
| For every policy question decided by a JavaScript expression over a row the server holds (no statement), the expression evaluates, under the model of the printed fragment, to the rules' meaning on that row, for every viewer | proved |
| Every policy position in every statement, and every JavaScript decision site, is labeled with a question that is checked, or is an atom or policy statement of a question listed as decided row by row; every listed question lowers to `residual` | proved |
| A join slice keeps exactly the rows (as a bag) of the filter form, given a unique index over the join and viewer columns; its order needs the order keys to tell rows apart | proved |
| On any two databases that agree outside the `server` data a route's reveal points list, a route load observes the same results, for the same request (viewer, constants, bind lists). It observes each statement's wire columns and every policy column, whole guard, image, and policy-statement results, and the viewer's wire columns, session columns, and policy columns | proved |
| A route load holds no write (sliding `SessionRenew` runs outside the read transaction), its `auth` entity and id are not `server`, and its stated reveal points equal those the certificate computes (as sets) | proved |
| Each statement's text and each JavaScript decision's text is the printed form of its term, every term is well-typed against the schema (comparisons stay within one storage-class family: numbers with numbers, text with text), and the schema prints to the program's DDL | proved |
| `OrderKey` model: results of `first`, `between`, `after`, and `before` are valid keys, ordered as specified, and the operations trap exactly on the documented inputs | proved |
| `SafeUrl` model (`Noon.SafeUrl`): every accepted string is non-empty, free of ASCII C0 controls, space, and `U+007F`, matches the exact `"image"` or `"link"` grammar, rejects `javascript:`, `data:`, `vbscript:`, `file:`, `blob:`, `about:`, `//`, `/\`, and HTTP(S) userinfo `@`, and separates `"image"` and `"link"` forms (6 theorems in `proofs/Noon/SafeUrlProps.lean`) | proved |
| `KeyBind` model (`Noon.KeyBind`): `dispatchKey` never matches when `defaultPrevented` or during IME composition (`isComposing` / `keyCode = 229`), never matches `Escape` while a dialog is open, isolates matches to the topmost open dialog (or page when none is open), requires `ctrl`/`alt`/`meta` in text fields, skips unmodified `Enter`/`Space` on focused `button`/`a[href]`, and returns the first eligible match in document order (8 theorems in `proofs/Noon/KeyBindProps.lean`) | proved |
| `QueryCodec` model (`Noon.QueryCodec`): percent-decoding inverts percent-encoding and encoding emits only safe bytes, `parseQuery (formatQuery v) = v` over all valid typed values, formatting a parse is a canonical fixed point, a missing or malformed value parses to its default, and a formatted query string holds no `#`, second `?`, `/`, `\`, space, or C0/DEL control (`percent_decode_encode_roundtrip`, `percent_encode_safe_bytes`, `parse_format_roundtrip`, `format_parse_canonical`, `parse_default_on_missing_or_invalid`, `format_query_no_injection` in `proofs/Noon/QueryCodecProps.lean`) | proved |
| A page of one result list (`LIMIT`/`OFFSET` over one database state) has at most `limit` rows, all from the list, in the list's order, and fixed-size pages concatenate to a prefix of it; every row of a paginated policy-checked slice passes its read policy (`window_length_le`, `window_subset`, `window_sorted`, `window_pages_partition`, `filter_slice_window_policy`) | proved |
| A policy-checked relational `EXISTS` means "some inner row passes the predicate and the inner table's read question" (`exists_bridge`); route loads use no `EXISTS` without its inner policy, and route loads with `EXISTS` and `SELECT DISTINCT` reveal `server` data only through their reveal points, counting inner policy reads | proved |
| A route's auth gates reveal nothing beyond the unguarded load, and a request a gate blocks runs no route statement (`route_guard_blocked_no_load`, `route_guard_confinement`); each route's gate term, including its redirect targets, prints to the guard text the certificate lists | proved |
| The certificate's statement texts and DDL are the bundle's `__STMTS` and schema, byte for byte, and each JavaScript decision text appears in the server module | tested (`v08_certificate_matches_bundle`) |
| Every statement of every golden program has a certificate term | tested (`v08_statement_shapes`) |
| Route loads run a subset of the statements their certificate entry lists, in listed order, skipping only `Query` and `Count` slices whose branch condition (a function of route parameters and viewer presence) is false; they snapshot only wire-projected columns, start with the viewer statement, and bind only route parameters, constants, the viewer id or observed viewer columns, or route bind expressions computed from route parameters and constants (the confinement theorem assumes the same bind lists on both databases) | tested (`v08_route_statements_match_plan`, `tests/drive/v11_*`) |
| Every gate's guard text occurs in the body of `checkRouteAuthGate` in `server.mjs`; the server calls it before `loadRouteSnapshot` on every route request and `__replyFrames` calls it before any `__reply_<View>`; a blocked request runs `0` route statements; certificates with a tampered gate condition, gate target, or `EXISTS` policy are rejected | tested (`v08_certificate_matches_bundle`, `v08_route_statements_match_plan`, `v08_certificate_mutants`, `tools/cert-mutants.sh`, `v11_conditional_gate_http`, `tests/drive/v11_conditional_gates`) |
| `matchRoute` is the one request-target check for page requests, mutation and server-action envelopes, and reply frames: `400` for targets starting with `//`, dot segments (raw or percent-encoded), and malformed segments, decided before a route is selected and, for an envelope, before the write runs; `404` for the reserved `/_noon/` prefix beside `:param` routes | tested (`tests/drive/v11_query_params`, `tests/fail/v11_route_reserved_prefix`, `v11_request_targets`) |
| Route query parameters parse and format canonically with defaults omitted; typed path parameters answer `404` without trying another route; `Option` parameters set to `None` adopt; conditional gates redirect with `302`; `init.path` is canonical; `Query` slices apply `.offset`/`.limit` once; the Following, Tag, Author, and Favorited feeds (`EXISTS`, including a scoped inner table) and the `SELECT DISTINCT` tag list load in SQL; page boundaries move in the writer's reply (including after a write only to a `server` table a slice's read policy reads); slices of untaken branches run `0` statements and get no reply frames; derive keys are injective; a `refresh` keeps subscribed derives; the client's `Query` slice derives equal the server's after every drive step | tested (`tests/drive/v11_*`, `assert ssr_parity`, oracle drive run, `v11_paginated_snapshot`, `v11_derive_keys_and_eviction`) |
| A server action's `Viewer.required().id` and non-`server` `Viewer.required()` columns bind in its SQL (`WHERE`, `EXISTS`) to the caller's session record | tested (`tests/drive/v11_conduit_feeds`) |
| Compile-time diagnostics for malformed route templates, missing or forbidden defaults, disallowed query and path types, enum wire-name collisions, crossed route overlaps, routes under the reserved `/_noon/` prefix, gate combinations and conditions, `.distinct()` placement, projection, and root, `Routes::*` calls, and every reason a route query call cannot load as a route slice | tested (`tests/fail/v11_*`) |
| `noon plan` prints query parameters, conditional auth gates, branch-guarded `Query` and `Count` slices with `at most N` statement counts, `requery on [...]` maintenance and `(+1 statement on write)` costs, and no `Rows` slice for a paginated table, byte for byte on every run | tested (`tests/plan/v11_*`, `tests/drive/v11_*.plan`) |
| Every policy decision the server module makes comes from a labeled statement position, a labeled JavaScript decision site, a listed row-by-row question, or an audited deny-by-default `server action` `call` policy checked at entry and re-checked inside `ensureTx` after `await` | tested (`v08_question_coverage`, `v08_http_security_and_runtime_hardening`, oracle drive run) |
| Each statement's binds are passed in the order and with the meaning its term gives them | tested (oracle drive run) |
| Policy questions decided row by row, and atoms of mixed questions, agree with the general definition | tested (oracle drive run) |
| The Lean `meaning` of every question agrees with the general definition the oracle runs, on generated databases satisfying the DDL (1,000 per golden program, 10,000 for the screenplay) | tested (meaning differential) |
| The Lean SQL model agrees with SQLite on the modeled fragment, including `INTEGER` columns compared with `REAL` binds, `EXISTS`, `NOT EXISTS`, nested `EXISTS`, column-to-column comparisons, `SELECT DISTINCT`, and `LIMIT`/`OFFSET` | tested (SQLite differential, 100,000 cases) |
| The Rust (`src/query_codec.rs`) and JavaScript (`runtime/core.mjs`) query codecs agree with the Lean `Noon.QueryCodec` model | tested (`querycodec-diff` 3-way differential, 60,643 inputs from the edge-case table and seeded cases) |
| The Lean model of the printed JavaScript fragment (`===`, `!==`, `includes`, `idOf`, `&&`, `\|\|`, `!`, `null`) agrees with Node | tested (JavaScript differential, 100,000 cases) |
| The Rust and JavaScript `OrderKey` agree with the Lean model | tested (`OrderKey` differential, 1,485,300 key pairs / 8,911,800 results) |
| The Rust (`src/safe_url.rs`) and JavaScript (`runtime/core.mjs::safeUrl`) URL validators agree with the Lean `Noon.SafeUrl` model | tested (`safeurl-diff` 3-way differential, 50,247 URLs / 100,494 checks) |
| The JavaScript keyboard shortcut dispatcher (`runtime/client_view.mjs::matchKeyBind`) agrees with the Lean `Noon.KeyBind` model | tested (`keybind-diff` 2-way differential, 5,780 cases) |
| Server actions send `server` data to client-visible output only through `reveals` entries and built-in reveal points, including flows through `server function` and `Viewer.required()` | tested (`tests/fail/v08_*`, `v08_confinement_*` drive programs, `v09_server_function_confinement`, `v09_viewer_required`) |
| Returning `Error(...)` from a `server action` rolls back all SQLite writes and discards pending `Session.*!` cookie headers and client row deltas; returning `commit Error(...)` commits writes, streams deltas, and emits session headers; traps and policy denials always roll back | tested (`v09_action_tx_rollback_and_commit`) |
| `Viewer.required()` compiles only in `server action`s whose policy allows `for Viewer` and has no `for Public` rule, and evaluates to the authenticated `User` row | tested (`tests/fail/v09_viewer_required_*`, `v09_viewer_required`) |
| `stamped` columns cannot silently unwrap to `T` when passed through `function` or `client function` | tested (`tests/fail/v09_stamped_boundary`) |
| The reveal points `noon plan` prints are those the certificate computes | tested (`v08_reveal_points_match_certificate`) |
| Emitted JavaScript runs the statements the plan prints, checks policies before writes, and matches NIR | tested (Spec 0007 oracle and drive suites) |
| Runtime-owned tables (`noon_sessions`, `noon_clients`, `noon_meta`, `noon_migrations`) are read only by fixed runtime statements | tested (`v08_runtime_tables_fixed`) |
| A certificate holds no path beyond the entry file's base name, no clock value, environment variable, seed, or database content | tested (`v08_certificate_is_source_only`) |
| Every mutated certificate of §5.2 of Spec 0008 is rejected, each at the check meant for it | tested (`checks.proofs` mutants) |
| SQLite (the version in `node:sqlite`) enforces `STRICT`, `NOT NULL`, `UNIQUE`, primary keys, and foreign keys, evaluates `EXISTS`, `SELECT DISTINCT`, and `LIMIT`/`OFFSET` as the model says, and parses statement text as the model prints it | assumed (`noon run` checks the tables, columns, indexes, foreign keys, and `PRAGMA foreign_keys = ON` at start-up) |
| `node:sqlite` binds `Int`, `Bool`, and `Instant` arguments as `REAL` values equal to the integer | assumed (exercised by the SQLite differential) |
| The Lean 4.35.0 kernel is sound (`leanchecker` runs the same kernel) | assumed |
| A prebuilt prelude, when `noon prove` uses one, was built from the embedded sources | assumed (its recorded source hash is checked) |
| Real browsers implement WHATWG `<dialog>` top-layer stacking, inertness, and user activation, `<pre>` leading-LF stripping, `<select>` selection, and modifier-click defaults | assumed |
| Node, V8, the operating system (including Unix `exec` and signal delivery), hardware, and disk durability; Node's HTTP server hands the request target to `matchRoute` as received (`req.url`) | assumed |
| Timing, statement counts, and traps as channels for `server` data | not claimed |
| Confinement of mutations and server actions as a theorem (it is a compile-time check), and a Lean proof of server-action transaction rollback/commit (tested, not proved) | not claimed |
| `server` data published by a migration that changes a tier, or by a backfill or seed writing synced columns | not claimed |
| Deployments other than one local SQLite file | not claimed |
| Signed provenance from certificate to bundle, and attestation of a running server | not claimed |
| `SimDOM` deviations from real browsers (`Tab` focus navigation, native `<select>` picker, scrolling and layout, platform click-focus differences, simulated network timing; Spec 0009 §7.6), and Unix `exec` process replacement on non-Unix OSes | not claimed |
| Repeated query keys as a list (`?tag=a&tag=b`), loading only the per-row rows a page references (authors, favorites, and tags of a paginated page load table-wide), `COUNT(DISTINCT ...)`, and pages loaded by separate requests partitioning a table that changes between them | not claimed |
| A bound on a `.distinct()` list such as a tag list: it grows with the distinct values any writer creates | not claimed |
| Passing RealWorld's official Playwright suite, which selects elements by CSS class and `name` attribute that Noon views do not emit (the behaviors it covers are tested through `noon drive` and HTTP-level tests) | not claimed |

A certificate covers the program it was emitted from: `noon prove` exits 1
and claims nothing proved when the certificate does not check.

## The trusted base

What must be right for a proved line to mean what it says:

- the Lean 4.35.0 kernel (and `leanchecker`, which runs the same kernel)
- the statement structure in `src/sqlterm.rs`, which prints both each
  statement's SQL text and its Lean term, and each JavaScript decision's text
  and term
- the printer from the checked program to the certificate's schema and rules
  (`src/emit/lean.rs`)
- the Lean `meaning` in `proofs/Noon/Policy.lean`: the statement of what a
  policy means
- the Lean models of SQL (`Stmt.lean`, `Select.lean`), the printed JavaScript
  fragment and `idOf` (`Js.lean`), route loads and auth gates (`Route.lean`),
  safe URLs (`SafeUrl.lean`), keyboard dispatch (`KeyBind.lean`), and the
  route query codec (`QueryCodec.lean`)
- a prebuilt prelude, when `noon prove` uses one
- SQLite, Node, the operating system, and hardware

## Deployments

Certificates are about one SQLite database file on a local filesystem, with
serializable transactions, policy checks and the writes they guard in one
transaction, one instant per transaction, synchronous `Host.sql`, and no I/O
inside a transaction. A server action reads and checks parameter policies
before its write transaction opens; nothing beyond the compile-time flow check
and the policy SQL equalities is claimed for server actions.

| Setup | Fit |
|---|---|
| Local SQLite file, optionally replicated by Litestream | Fits; the default. |
| LiteFS, Turso embedded replicas | One writer kept; replica lag delays other clients' reads; remote writes need an asynchronous host. Not claimed. |
| D1, remote libSQL, rqlite, dqlite | A network round trip per statement; needs an asynchronous host; the model changes. Not claimed. |
| Multi-writer CRDT replication (cr-sqlite) | Breaks server authority. Not claimed. |

Network filesystems, disk durability, and processes writing the database
outside Noon are assumed away and stated.

## From source to running server

1. **Source to certificate:** `noon emit-lean FILE` prints the certificate, a
   byte-deterministic function of the source (and migrations) and the compiler
   version. `noon prove FILE` checks it.
2. **Certificate to bundle:** `noon build` writes `manifest.json` with
   `noon`, `schema_version`, and `stmt_table_sha256` (the SHA-256 of the
   statement texts in id order, each followed by `\n`). The certificate's
   header and the report carry the same values. Matching hashes bind the
   statements, not the JavaScript that decides how they are used.
3. **Bundle to running server:** `noon run` prints `schema_version` and
   `stmt_table_sha256` as its first line.

## Checking a certificate by hand

With the pinned toolchain (`nix develop .#proofs`):

```sh
noon emit-lean app.noon > Cert.lean
mkdir check && cp -r proofs/lakefile.toml proofs/Noon.lean proofs/Noon check/
cp Cert.lean check/
printf '\n[[lean_lib]]\nname = "Cert"\n' >> check/lakefile.toml
cd check
lake build Noon Cert          # the kernel evaluates `certify cert = true`
lake env leanchecker Cert     # re-checks every declaration in a separate process
printf 'import Cert\n#print axioms guarantees\n' > Axioms.lean
lake env lean Axioms.lean     # only propext, Classical.choice, Quot.sound
```

When `certified` fails, this prints the first failing item, statement, and
question:

```sh
grep -v '^theorem ' Cert.lean > Explain.lean
echo '#eval IO.println (Noon.explainLine cert)' >> Explain.lean
lake env lean Explain.lean
```

`noon prove` does all of this in a temporary project and prints the report.
