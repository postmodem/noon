# 0008 — Proofs: certificates for policies and confinement

- **Status:** implemented
- **Depends on:** `0007-nir-deltas-and-surgical-dom.md`

## Goal

Make machine-checked proof the first thing Noon offers. For every program,
the compiler emits a Lean certificate of the guarantees it can prove, a pinned
Lean kernel checks it, and a guarantees report sorts every claim into proved,
tested, assumed, and not claimed. The program's author never writes Lean.

1. **Confinement in the language.** Data from `server` columns and `server`
   tables reaches client-visible output only through a declared point. A
   server action declares what it reveals with one clause,
   `reveals: [User.banned]`; policy reads of `server` data and the hash
   argument of `Password.verify` are built-in reveal points. Any other flow,
   explicit or through a branch, is a compile error. `noon plan` lists every
   reveal point.
2. **A Lean prelude in the repository.** `proofs/` is a core-only Lean 4
   project holding the SQL model, the policy semantics, the reference
   lowering from policies to SQL with its soundness proof, the statement and
   route-load model with its confinement proof, the `OrderKey` model with its
   proofs, and the definition of what a certificate establishes. Every
   statement of what is proved lives here.
3. **Per-app certificates.** `noon emit-lean FILE` prints a Lean module that
   holds the program's schema, rules, and every statement of its statement
   table as data, plus one theorem closed by kernel evaluation. `noon prove
   FILE` checks it with the pinned Lean toolchain, re-checks it in a separate
   process with `leanchecker`, audits its axioms, and prints the guarantees
   report. Proved for every program:
   - every policy question the server answers with SQL has SQL equal to its
     rules' meaning, at every position that asks it, for every database
     satisfying the program's DDL and every viewer, signed in or not
   - every policy question the server answers with a JavaScript expression
     over a row it holds (no statement) has an expression equal to its
     rules' meaning on that row, for every viewer
   - every policy position in every statement is checked or explicitly
     listed as decided row by row
   - every route load sends `server` data to clients only through reveal
     points the certificate computes
   - every statement's text and the program's DDL are the printed forms of
     the terms the theorems are about
4. **Guards on the proofs.** An axiom audit, mutants that must fail, a
   re-check in a separate process, and differential tests that tie the Lean
   models to SQLite, to the compiler's test oracle, to Rust, and to
   JavaScript.
5. **A pinned, reproducible toolchain.** The flake moves to `nixos-26.11`
   (Lean 4.35.0). `devShells.proofs`, `checks.proofs`, `apps.prove`, and
   `packages.proofs` carry Lean; the default shell does not.
6. **Documentation that leads with proof.** The README opens with what is
   proved, then how Noon is built for agents to write and people to review
   (documentation and tools as the agent's teacher), then what Nix gives a
   clone. `docs/principles.md` gains its first principle, and
   `docs/guarantees.md` holds the trust document.
7. **`.noon` source files.** Source files end in `.noon`, the name of the
   command that reads them.

After this spec:

```text
$ nix run .#prove -- examples/screenplay.noon
certificate screenplay.noon
  noon 0.8.0, Lean 4.35.0, SQLite 3.53.3
  schema_version 05cd4028eaaf7937, statements 48, stmt_table_sha256 3b1f…
proved (kernel-checked; re-checked in a separate process):
  policy SQL equals the policy rules: 5 questions at 6 statement positions
  JavaScript policy checks equal the policy rules: N questions at N sites
  every policy position is checked: 0 decided row by row
  route loads send server data only through reveal points: 4 of 4 routes
  statement texts and DDL are the printed forms of the proved terms: 48 statements
  OrderKey model: results are valid and ordered; traps exactly as documented
tested:
  server actions send server data only through reveal points: 5 actions
  the Rust and JavaScript OrderKey agree with the model: 1,485,156 key pairs
  ...
assumed:
  SQLite enforces STRICT, NOT NULL, UNIQUE, and foreign keys (checked at start-up)
  ...
not claimed:
  timing, statement counts, and traps as channels
  ...
reveal points (2):
  - server action ChangePassword: Password.verify hash (User.password_hash)
  - server action Login: Password.verify hash (User.password_hash)
```

The counts above illustrate the format; the implemented report is the golden
`examples/screenplay.prove`.

---

## How this serves `docs/principles.md`

- **Built in broad daylight.** "Server-only data cannot leak into client
  views or wire payloads; the compiler rejects it" becomes true for server
  actions as well as views, and the exceptions are listed by `noon plan`
  rather than implied. Each certificate states its assumptions next to its
  claims.
- **Agents write, people review.** A reviewer reads a server action's head
  and knows which secrets it may reveal. The proofs answer the questions a
  reviewer cannot settle by reading: that hand-optimized policy SQL means
  what the rules say for every database, `NULL`s included. The author
  writes no proof. The source extension names the command that reads it.
- **Observable and repeatable.** A certificate is a byte-deterministic
  function of the source and the compiler version, checked as a golden like
  `noon plan` output, and its check is a kernel evaluation that gives the
  same answer every time.
- **Errors teach.** A confinement error names the `server` source and the
  output it reaches and says which `reveals:` entry would declare it.
- **Built through agentic engineering.** The Guarantees section every spec
  now carries is the per-change form of the guarantees report: proved,
  tested, assumed, not claimed.

This spec breaks programs in two ways. It adds one clause to the language
(`reveals:`) and rejects programs 0.7 accepted: a server action that returns
or writes data derived from `server` data without declaring it. And every
source file is renamed from its old extension to `.noon`. The first restores
a principle that was already stated; the second makes the name of every file
say what reads it.

---

## Guarantees

| Claim | Status |
|---|---|
| For every policy question whose Lean lowering is SQL, the boolean at every statement position labeled with it equals the rules' general row-at-a-time meaning, for every database satisfying the program's DDL and every viewer, signed in or not | proved |
| For every policy question decided by a JavaScript expression over a held row (no statement), the expression evaluates, under the model of the JavaScript it prints, to the rules' meaning on the row the expression reads, for every viewer | proved |
| Every policy position in every statement, and every JavaScript decision site, is labeled with a question whose Lean lowering is SQL and is checked, or is a labeled atom of a question listed as decided row by row; every question listed as decided row by row has a Lean lowering of `residual` | proved |
| The wire-projected results of every route load are equal on any two databases that agree outside the `server` data the certificate lists as that route's reveal points | proved |
| Each statement's text and each JavaScript decision's text is the printed form of its certificate term, and the certificate's schema prints to the program's DDL | proved |
| `OrderKey` model: results of `first`, `between`, `after`, and `before` are valid keys, ordered as specified, and the operations trap exactly on the documented inputs | proved |
| The certificate's statement texts and DDL are the bundle's `__STMTS` and schema, byte for byte, and each JavaScript decision text appears at its decision site in the bundle's server module | tested (`v08_certificate_matches_bundle`) |
| The Lean model of the printed JavaScript fragment (`===`, `!==`, `includes`, `idOf`, `&&`, `\|\|`, `!`, `null`) agrees with Node | tested (JavaScript differential, §5.4) |
| Every statement of every golden program has a certificate term (statement texts and terms are printed from one structure) | tested (`v08_statement_shapes`) |
| The Lean SQL model agrees with SQLite on the modeled fragment, including `INTEGER` columns compared with `REAL` binds | tested (SQLite differential, §5.4) |
| The Lean `meaning` of each question agrees with the general definition the oracle runs, and the certificate's rules are the program's rules | tested (meaning differential, §5.4) |
| The Rust and JavaScript `OrderKey` agree with the Lean model | tested (`OrderKey` differential, §5.4) |
| Server actions send `server` data to client-visible output only through `reveals:` entries and built-in reveal points | tested (`tests/fail/v08_*`, `v08_confinement_*` drive programs) |
| Every policy decision the emitted server makes is read from the labeled position of a checked statement or the labeled site of a checked JavaScript decision for that question and subject, or is a listed row-by-row decision | tested (oracle drive run, `v08_question_coverage`) |
| Each statement's binds are passed in the order and with the meaning its certificate term gives them | tested (oracle drive run) |
| A route load runs exactly the statements its certificate entry lists and builds the snapshot only from their wire-projected columns | tested (`v08_route_statements_match_plan`) |
| The reveal points `noon plan` and the report print are those the certificate computes for routes, plus the server-action points the compiler records | tested (`v08_reveal_points_match_certificate`) |
| Policy questions decided row by row and atoms of mixed questions agree with the general definition | tested (oracle drive run) |
| Emitted JavaScript runs the statements the plan prints, checks policies before writes, and matches NIR | tested (Spec 0007 oracle and drive suites) |
| Runtime-owned tables (`noon_sessions`, `noon_clients`, `noon_meta`, the migration ledger) are read only by fixed runtime statements | tested (`v08_runtime_tables_fixed`) |
| A certificate holds no path beyond the entry file's base name, no clock value, environment variable, seed, or database content | tested (`v08_certificate_is_source_only`) |
| Source, required, and migration files end in `.noon` | tested (`v08_require_resolves_noon`, `v08_migrate_create_writes_noon`) |
| SQLite (the version bundled with `node:sqlite`) enforces `STRICT`, `NOT NULL`, `UNIQUE`, primary keys, and foreign keys, and parses statement text as the model prints it | assumed (the configuration is checked at `noon run` start-up; §7) |
| `node:sqlite` binds `Int`, `Bool`, and `Instant` arguments as `REAL` values equal to the integer | assumed (and exercised by the SQLite differential) |
| The Lean 4.35.0 kernel is sound (`leanchecker` runs the same kernel) | assumed |
| A prebuilt prelude, when `noon prove` uses one, was built from the embedded sources | assumed (its recorded source hash is checked) |
| Node, V8, the operating system, hardware, and disk durability | assumed |
| Timing, statement counts, and traps as channels for `server` data | not claimed |
| Confinement of mutations and server actions as a theorem (it is a compile-time check here), and the transaction model of server actions (§7) | not claimed |
| `server` data published by a migration that changes a tier, or by a backfill or seed writing synced columns | not claimed |
| Deployments other than one local SQLite file (§7) | not claimed |
| Signed provenance from certificate to bundle, and attestation of a running server | not claimed |

---

## 1. Confinement in the language

### 1.1 Secrets and observations

- **Secret data** is every value of a `server` column, every row of a
  `server` entity or `server` component (whether it exists, how many there
  are, their order, and every column), and anything computed from them.
- **Client-visible output** is everything a client can observe from a
  request: a route load's status and slice rows, the viewer wire, a
  mutation's or server action's status and reply frames, a server action's
  result (which variant and its payload), and session cookies.
- Writes to synced tables, tags, and components are client-visible, since
  later loads and frames carry them. A write to a `server` column of a
  synced row is client-visible when the row's table has a `stamped` column,
  because the stamp changes. Otherwise writes to `server` columns and tables
  are not client-visible.

Mutations, views, derives, queries, and client code cannot read secret data
(unchanged). Server actions and policies are where secret data meets
client-visible output, and §1.2–§1.5 govern them. Seeds, migration
backfills, and migrations that change a tier can move `server` data into
synced columns; the certificates are about one schema and do not claim
anything about data a migration moved (§Guarantees).

### 1.2 The `reveals:` clause

A server action declares the secret sources it may reveal as the last clause
of its head, after the return type, or after the name or parameter list when
it has no return type:

```ruby
server action CheckHandle(handle: String) -> Bool, reveals: [User.banned]
  found = User.where do |u| u.handle == handle end.first
  case found
  when Some(u)
    if u.banned then false else true end
  when None then false
  end
end

server action RedeemInvite(code: String) -> Result<Unit, InviteError>, reveals: [Invite]
  ...
end

server action Ping, reveals: [Heartbeat]
  ...
end
```

- The value is always a list literal, even with one entry.
- An entry is `Table.column` for a `server` column of a synced table or any
  column of a `server` entity or component, or `Table` for a `server` entity
  or component. A `Table.column` entry covers that column's values. Whether
  rows exist, how many there are, and their order are revealed only by an
  entry naming the table, which also covers every column.
- Entries keep the order they are written in and must be unique.
- It is a compile error for an entry to name a synced column or table or an
  unknown name, to name a table together with one of its columns, or to be
  used by no flow in the action, so a clause states exactly what the action
  reveals.
- `reveals:` is valid only on a `server action`.

### 1.3 Flow rules

`noon check` tracks, through each server action, which values and which
control decisions depend on secret data.

**Labels.** A value is secret or public. A row value carries a label per
field: its id and its synced columns carry the label of how the row was
obtained, and its `server` columns are secret. A row of a `server` entity or
component is secret as a whole. Reading `row.col` gives that field's label.
Returning a synced row strips its `server` columns (`docs/language.md` §4),
so only its other fields reach the result; `Session.create` and
`Session.revoke_all` observe only the row's id.

**Sources.**
- Reading a `server` column, including through `Viewer.current`.
- Any read of the rows of a `server` entity or component (`.get`, `.get!`,
  `.first`, `.count`, `.length`, `.each`, `.get(Component)`, a relational
  chain rooted in it).
- A relational chain whose `where`, `order`, `join`, `offset`, or `limit`
  reads secret data: its rows, their order, and its count are secret, and
  rows obtained from it carry that label.

**Propagation.**
- A value computed from a secret value is secret (explicit flow).
- Everything a branch decides is secret when its condition is: both arms of
  `if`/`unless`/`case`/ternary, and loop bodies whose bound or condition is
  secret (implicit flow).
- Everything that runs after a `return` under a secret condition, to the end
  of the server action or `def` that contains it (and that `def`'s result),
  runs under a secret condition. Everything after a `break` or `next` under a
  secret condition, to the end of the loop and in every later iteration,
  does too.
- A `def` called from a server action is analyzed per call with the labels
  of its arguments, memoized per argument-label signature, to a fixpoint for
  recursive calls.

**Sinks.** Each is an error when what reaches it is secret, unless every
secret source involved is named by the action's `reveals:` list or passes
through a built-in reveal point:
- the action's result: its value, and which `Ok`/`Err` variant it is
- `spawn`, `update`, `despawn`, `add(Tag)`, `add(Component(…))`, and
  `remove` on a synced table, tag, or component: the values written, and
  whether the operation runs
- an `update` of only `server` columns of a synced row whose table has a
  `stamped` column: whether it runs
- `Session.create`, `Session.revoke`, and `Session.revoke_all`: the row id
  they are given, and whether they run

**Built-in reveal points.**
- `Password.verify(plaintext, hash)`: secret data in `hash` does not make
  the result secret. Secret data in `plaintext` needs a `reveals:` entry. The
  result carries the label of the control context of the call.
- Policy rules may read `server` columns and `server` tables. The
  certificate treats every `server` column and table a policy reads as
  revealed to each route whose statements ask that policy, and `noon plan`
  lists each such policy question.

**Not tracked.** Timing, statement counts, and traps. A trap under a secret
condition rolls the request back and reports a trap; that bit is not
claimed (§Guarantees).

The rules are stated over the language, not over an IR, so a later Lean
checker over NIR can mirror them.

### 1.4 Diagnostics

One line, lower case, with the hint in the label:

```text
error: `User.password_hash` reaches the result of server action `Peek`
  --> app.noon:41:6
   |
41 |   Ok(u.password_hash)
   |      ^^^^^^^^^^^^^^^ declare it with `reveals: [User.password_hash]` on `Peek`, or remove the flow
```

```text
error: `User.banned` decides the result of server action `CheckHandle`
  --> app.noon:5:8
   |
 5 |     if u.banned then false else true end
   |        ^^^^^^^^ declare it with `reveals: [User.banned]` on `CheckHandle`, or remove the flow
```

The other messages:
- ``error: `User.banned` reaches a write to `Post` in server action `X` ``
- ``error: `User.banned` decides whether server action `X` writes `Post` ``
- ``error: `User.banned` decides whether server action `X` calls `Session.create` ``
- ``error: `User.secret` reaches the plaintext of `Password.verify` in server action `X` ``
- ``error: `reveals:` entry `User.flag` is not used by server action `X` ``
- ``error: `reveals:` entry `Post.title` is not a `server` column or table ``
- ``error: unknown `reveals:` entry `Usr.banned` ``
- ``error: duplicate `reveals:` entry `User.banned` ``
- ``error: `reveals:` entry `Invite` also names `Invite.code` ``
- ``error: `reveals:` is only valid on a `server action` ``

For each server action, each secret source produces at most one error, at
the first sink it reaches in source order.

### 1.5 `noon plan`

Each server action with a `reveals:` clause prints it on the line after its
signature, and a new section after `server actions` lists every reveal
point:

```text
reveal points (3):
  - server action ChangePassword: Password.verify hash (User.password_hash)
  - server action CheckHandle: reveals [User.banned]
  - policy Post.read: reads Post.hidden, Flag
```

Order: server actions by name; within one action its `reveals:` entry first,
then its `Password.verify` call sites in source order; then policy questions
by table and action. A policy line lists columns as `Table.column` and
tables by name, sorted. The section prints `reveal points: none` when there
are none.

---

## 2. The Lean prelude (`proofs/`)

### 2.1 Layout and rules

```text
proofs/
  lakefile.toml          core only; default target `Noon` only
  lean-toolchain         the pinned version (informational; Nix provides Lean)
  Noon.lean              imports every module under Noon/
  Noon/Bytes.lean        UTF-8 byte strings and interned names for kernel evaluation
  Noon/Value.lean        SQL values, 3VL, comparison
  Noon/Stmt.lean         statement terms, `render`, `renderDDL`, read sets, wire projections
  Noon/Select.lean       SELECT evaluation (rows, joins, filters, order, limit, count)
  Noon/Policy.lean       schema, rules, the general row-at-a-time meaning, `WF`
  Noon/Lower.lean        the reference lowering from rules to SQL booleans
  Noon/LowerSound.lean   soundness of the lowering and the bridge theorems
  Noon/Join.lean         join form equals EXISTS form under uniqueness
  Noon/Js.lean           the printed JavaScript decision fragment, `renderJs`, its bridge
  Noon/Route.lean        route loads, erasure, `revealedBy`, the confinement theorem
  Noon/OrderKey.lean     the OrderKey model
  Noon/OrderKeyProps.lean  OrderKey properties
  Noon/Cert.lean         `Certificate`, `certify`, `Guarantees`, `certify_sound`
  Noon/Explain.lean      `explain`: the first failing item, for diagnostics only
  Audit.lean             `#print axioms` for every exported prelude theorem
  Mutants/               files that must fail (§5.2); not built by default
  Diff/                  executables for the differential tests (§5.4); not built by default
```

Rules for every file in `proofs/` and every per-app module:
- No `sorry`, `axiom`, `native_decide`, or `unsafe`; no declaration carries
  `implemented_by` or `@[extern]`.
- Every exported theorem depends only on a subset of `propext`,
  `Classical.choice`, and `Quot.sound`.
- `maxHeartbeats` and `maxRecDepth` are set explicitly where raised.
- Prelude proofs may use any core tactic. A per-app module contains only
  `def`s of data, `set_option maxHeartbeats` and `set_option maxRecDepth`,
  and the two theorems of §3.1, so no change in tactic behavior between Lean
  releases can break a certificate. It has no other `set_option`, `macro`,
  `elab`, `syntax`, `initialize`, or `run_cmd`.
- Kernel evaluation in a per-app module touches no Lean `String`: names are
  interned as `Nat`, and statement texts, DDL text, and literals are UTF-8
  byte lists (`Noon/Bytes.lean`). The semantic model may use `String`; the
  generic proofs relate the two encodings once.

### 2.2 Values and comparison

The model covers the values Noon stores in `STRICT` tables and passes as
binds:
- `NULL`, `INTEGER` (`Int`, `Bool` as 0/1, `Instant` as milliseconds),
  `TEXT` (`String`, `Id<T>`, `OrderKey`, enum variants), and `REAL`
  (`Float`).
- `REAL` values are exact dyadic rationals (a mantissa times a power of two)
  with one zero, so `-0.0 = 0.0` as in SQLite. `NaN` is not a stored value
  (SQLite stores it as `NULL`). Lean's `Float` is not used, since the kernel
  cannot evaluate it.
- Order follows SQLite: `NULL` < `INTEGER` and `REAL` (compared
  numerically with each other) < `TEXT`. `node:sqlite` binds every
  JavaScript number as `REAL`, so `Int`, `Bool`, and `Instant` binds reach
  SQLite as `REAL` values equal to the integer and compare numerically with
  `INTEGER` columns; the model's bind semantics says so.
- `TEXT` compares with the `BINARY` collation: byte order of UTF-8, which is
  code point order.
- Comparison is three-valued: `=`, `!=`, `<`, `<=`, `>`, `>=` with a `NULL`
  side are unknown; `IS` and `IS NOT` are two-valued. `IN` is true if any
  element equals, else unknown if any comparison is unknown, else false.

### 2.3 Statement terms and the printer

The compiler builds every statement of the statement table from one
structure and prints it twice: as SQL text into the bundle and as a term
into the certificate. Every statement is one of these shapes:

- **Transaction control:** `BEGIN IMMEDIATE`, `BEGIN DEFERRED`, `COMMIT`,
  `ROLLBACK`, `SAVEPOINT name`, `RELEASE name`, `ROLLBACK TO name`.
- **SELECT:** an optional `FROM` table and alias (a SELECT with no `FROM`
  evaluates booleans over binds, such as `SELECT EXISTS (…) AS ok` and
  image point checks); `JOIN` and `LEFT JOIN` on tag, component, and joined
  tables; a `WHERE` boolean; a projection of columns, component columns
  under `LEFT JOIN` (`comp_x.col AS x_col`), presence columns
  (`(… IS NOT NULL …) AS has_T`), named booleans (`read_ok`, `update_ok`,
  `ok`, `ok_k`, `read_atom`), and `COUNT(*) AS count`; `ORDER BY` keys with
  `COLLATE BINARY`, `ASC`/`DESC`, and `NULLS FIRST`/`NULLS LAST`; `LIMIT`
  and `OFFSET` as literals or binds.
- **INSERT:** plain, `INSERT OR IGNORE`, and `INSERT … ON CONFLICT(col) DO
  UPDATE SET c = excluded.c`.
- **UPDATE** and **DELETE** with their column lists and `WHERE`.
- **Viewer:** the session-joined viewer statement.
- **Runtime:** the fixed statements of the runtime over its own tables
  (`noon_sessions`, `noon_clients`, `noon_meta`, the ledger) and the
  `sqlite_schema` probe for `noon_meta`, a closed family defined in the
  prelude and parameterized only by the user table's name.

Booleans are the policy forms of Spec 0007 §3.3 (`SqlB`: `TRUE`/`FALSE`,
comparisons of columns, the viewer id, viewer columns, literals, and named
constants as binds, `IN` with literals or binds, truthiness of a `Bool`
term, `IS NULL`/`IS NOT NULL`, correlated `EXISTS (SELECT 1 … LIMIT 1)`,
`? IS NOT NULL` on the viewer, `AND`, `OR`, `NOT`) and the relational filter
forms (`SqlPred`: `1 = 1`, `0 = 1`, `col IS ?`, `col IS NOT ?`, comparisons
with binds, `tag_x.entity_id IS NOT NULL`, and their combinations).

**JavaScript decisions.** A policy question decided without a statement,
over a row image the server holds (`render_js` in `src/policy_sql.rs`), is
a JavaScript decision site. The compiler prints its expression from the same
structure as its certificate term. The fragment is closed: `true`, `false`,
`(idOf(a) === idOf(b))` and `!==`, `[x, …].includes(a)`, `(t === true)`,
`(t === null)` and `!== null`, `(__viewer !== null)`, `&&`, `||`, and `!`,
over image fields, the viewer id and viewer columns (`null` when public),
literals, and named constants. Ordered comparisons and `EXISTS` never
appear in it.

`render` prints a term as SQL text, `renderJs` prints a JavaScript decision
as its expression text, and `renderDDL` prints a schema as the program's
DDL, all as byte lists. Each statement term records its wire
projection: the result columns that reach the snapshot, frames, or the
viewer wire.

### 2.4 Policy meaning and the lowering

- `Policy.lean` defines the schema (tables, columns with type and
  nullability, tiers, primary keys, `_scope` foreign keys, `REFERENCES`
  columns, unique indexes, tags, components, `stamped` columns) and the
  rules (`allow`/`forbid`, actions, audience, bodies over `==`, `!=`,
  ordered comparisons, `&&`, `||`, `!`, `Option` and `Bool` tests, `has?`,
  `get` presence, viewer columns, constants, and predicate calls with
  relational `.any?` chains).
- `WF schema db`: `NOT NULL` columns hold no `NULL`; primary keys are unique
  and not `NULL`; rows agreeing on every column of a unique index, with none
  of those columns `NULL`, are the same row; every non-`NULL` `_scope` and
  `REFERENCES` value is the id of an existing row.
- `meaning schema rules db viewer q row` is the general row-at-a-time answer
  to question `q` (a target and an action), including scope inheritance
  (`read` for `read`, `update` otherwise) and `forbid` dominance. It is the
  general definition the compiler's test oracle runs, written in Lean, and
  the meaning differential (§5.4) tests that they agree.
- `lower schema rules q` is the reference lowering: a Lean function returning
  either a SQL boolean or `residual`, mirroring `src/policy_sql.rs` (guard
  elision, `IS`/`IS NOT` for nullable sides, inlined predicates, the
  `EXISTS`-wrapped scope question, tags and components as subjects, viewer
  columns, ordered comparisons, truthiness and `IS NULL` atoms).
- `check (lower schema rules q) emitted` compares a lowered boolean with an
  emitted one up to a normal form proved meaning-preserving (`AND`/`OR`
  association, identity elimination, `IN` as an `OR` chain, `IS NULL` as
  `IS` with `NULL`).

**Soundness (proved once).** For every schema, rules, question, database
`db` with `WF schema db`, every viewer (present or absent), and every
subject row, if `lower` returns a boolean `b` then `b` evaluates under SQL's
semantics to a definite true or false (never unknown) equal to `meaning`.

**Policy positions and their bridges (proved once).** Each statement shape
that holds a policy boolean has a bridge theorem from soundness to what the
statement returns:
- **guard:** returns `ok = 1` exactly when the subject row exists and the
  meaning is true
- **fused point check** (`read_ok`, `update_ok`) and **standalone point
  check** (`ok`): the named column equals the meaning for the row it reads
- **image point check** (a SELECT with no `FROM` over subject binds): equals
  the meaning on the row the binds describe
- **filter slice:** returns exactly the rows whose meaning is true, in order
- **join slice:** returns the same rows as the filter form when there is a
  unique index whose columns are all among the join column and the viewer
  column (`Join.lean`)
- **count slice:** returns the number of rows whose meaning is true
- **tag or component presence column:** true exactly when the attached row
  exists and its read meaning is true
- **viewer `read_ok`:** equals the meaning of `User.read` for the viewer's
  own row
- **JavaScript decision site:** `Js.lean` models the values an image holds
  (`null`, booleans, numbers, strings, and row handles), strict equality,
  `includes` (SameValueZero), and the runtime helper `idOf` by its
  definition in `runtime/core.mjs`. Proved once: for every boolean `b` that
  `lower` returns and that has a JavaScript form, the JavaScript evaluation
  of that form on an image equals `meaning` on the row the image describes,
  for every viewer. The two-valued `===` agrees with the meaning because the
  lowering uses `=` only where neither side can be `NULL` (soundness above);
  the theorem states it, not the code

Two other kinds of position are labeled but not compared:
- **atom positions of mixed questions** (`ok_k`, `read_atom`,
  `update_atom`): labeled `atom q k`; the question is listed as decided row
  by row
- **policy statements:** statements a route load or a write runs to decide
  a row-by-row question (the general definition reading the subject row and
  the rows its rules use), labeled with the question

### 2.5 Route loads and confinement

- A route load is its statement list (indices into the statement table, the
  viewer statement first) with their binds, plus each statement's wire
  projection. The session-renewal `UPDATE noon_sessions` is outside the
  load and touches only a runtime table.
- `erase R db` replaces every `server` column not in `R` with `NULL` and
  empties every `server` table not in `R`.
- `revealedBy load` is computed in Lean from the statement terms: the
  `server` columns and the `server` tables that the policy booleans and
  policy statements of the load read.
- `Route.low load` is a syntactic check: outside policy booleans and policy
  statements, no statement of the load reads a `server` column or table in
  `FROM`, `JOIN`, `WHERE`, or `ORDER BY`, and no wire-projected column is a
  `server` column.

**Confinement (proved once).** If `Route.low load`, then for all databases
`db₁`, `db₂` satisfying `WF` with `erase (revealedBy load) db₁ = erase
(revealedBy load) db₂`, every viewer, and every bind list, the load's
wire-projected results on `db₁` and `db₂` are equal. Views are functions of
the load's wire-projected results and the request's public inputs, so the
SSR HTML and every client DOM derived from a load are covered with no model
of views.

### 2.6 `OrderKey`

`OrderKey.lean` models keys as strings over the documented alphabet with the
variable-length integer head of Spec 0007 §2.3, compared by code point.
Proved:
- every result of `first`, `between`, `after`, and `before` is a valid key
- `between a b` lies strictly between `a` and `b`; `after k > k`;
  `before k < k`
- every fraction `between` generates is non-empty and ends in a non-zero
  digit; `between` returns either the bare successor of `a`'s integer part
  or a key whose last character is not `0`
- when both arguments are valid keys, `between a b` traps with
  `InvalidOrderKeyRange` exactly when `a >= b` or `b` is `a` followed by one
  or more `0`s (no key without a trailing `0` lies strictly between them);
  it traps with `InvalidOrderKey` exactly when an argument is not a valid
  key; `after` traps only on an invalid key; `before` range-traps exactly on
  the key `0`; the inner `InvalidOrderKey` trap of the fraction midpoint is
  unreachable

These are theorems about the model. The Rust and JavaScript implementations
are tied to it by the differential test (§5.4).

### 2.7 What a certificate establishes

`Cert.lean` defines `Certificate` (the per-app data: schema, DDL bytes,
rules, statement terms and texts, position labels, JavaScript decision terms
and texts with their question labels, route loads, the list of questions
decided row by row, and each route's stated reveal points) and
`certify : Certificate → Bool`, the conjunction of:
1. every statement text is `render` of its term, every JavaScript decision
   text is `renderJs` of its term, and the DDL bytes are `renderDDL` of the
   schema
2. every statement term and JavaScript decision term is well-typed against
   the schema
3. every policy position in every statement names a question `q`; either
   `lower schema rules q` is a SQL boolean and `check` accepts the
   position's boolean against it, or the position is an atom or policy
   statement of a question listed as decided row by row; and every
   JavaScript decision names a question `q` whose `lower` is a SQL boolean
   with a JavaScript form that the decision's term equals up to the same
   normal form
4. every question listed as decided row by row has `lower schema rules q =
   residual`
5. every route load satisfies `Route.low`, and its stated reveal points
   equal `revealedBy` of the load

`Guarantees c` states the semantic claims of §2.4 and §2.5 for that program,
and `certify_sound : certify c = true → Guarantees c` is proved once. A
guard theorem in the prelude shows `Guarantees` is not trivially true: it
refutes a fixed counterexample database for a fixed small program.

---

## 3. Per-app certificates

### 3.1 `noon emit-lean FILE [--migrations DIR]`

Prints one Lean module to standard output, like `emit-sql` and `emit-css`:

```lean
-- noon 0.8.0 certificate for screenplay.noon
-- schema_version 05cd4028eaaf7937, statements 48, stmt_table_sha256 3b1f…
import Noon
open Noon

set_option maxRecDepth 4096
set_option maxHeartbeats 0

def names : Names := …
def schema : Schema := …
def rules : Rules := …
def s0 : Stmt := …
…
def cert : Certificate := …

theorem certified : certify cert = true := by decide +kernel
theorem guarantees : Guarantees cert := certify_sound certified
```

- **Encoding.** Names are interned as `Nat` indices with a name table; texts
  and literals are UTF-8 byte lists; each statement is its own `def`; lists
  longer than 64 elements are chunked; the compiler computes `maxRecDepth`
  from the term size. The encoding is byte-deterministic.
- **Source only.** The module is a function of the program source (all
  `require`d files), the migration directory when given, and the compiler
  version. The header names the entry file by its base name. It holds no
  other path, no user or host name, no clock value, no environment
  variable, no seed data, and no database content. Literals that appear in
  policies and statements appear in the module, as they appear in the
  bundle.
- **Local.** Emitting and checking a certificate happen on the machine that
  runs the compiler; no Noon command sends a certificate anywhere, and
  `noon build` does not put one in the bundle. Publishing a certificate, its
  report, or its SHA-256 is the author's choice; the report alone shows
  counts, assumptions, and reveal points without the schema or statements.
- **Versioned with the compiler.** The Lean data format carries no
  compatibility promise across compiler versions; a certificate is checked
  with the prelude of the compiler that emitted it.
- `noon emit-lean` exits 1 with the program's errors when `noon check`
  fails.

### 3.2 `noon prove FILE [--migrations DIR] [--json]`

1. Compiles `FILE` and emits its certificate.
2. Writes, in a new temporary directory, a Lake project with the embedded
   prelude and the certificate as `Cert.lean`. When `NOON_LEAN_PRELUDE`
   names a prebuilt prelude whose recorded source hash equals the embedded
   prelude's, it uses that; on a mismatch it builds from the embedded
   sources and prints one line to standard error saying so.
3. Runs `lake build` and then `leanchecker` on the certificate module, with
   the toolchain from `NOON_LEAN` (a directory holding `lean`, `lake`, and
   `leanchecker`) or else `PATH`.
4. Checks that `guarantees` depends only on a subset of `propext`,
   `Classical.choice`, and `Quot.sound`.
5. Removes the temporary directory and prints the guarantees report (§4).

When `certified` fails, `noon prove` runs `explain cert` (an ordinary,
untrusted Lean function that returns the first failing item: the part of
§2.7, the statement index, and the question) and prints it with Lean's
first error, with paths relative to the temporary project. `explain` is for
diagnostics only and is not part of the trusted base.

Exit codes: `0` when every check passes; `1` when the program has errors or
a check fails; `2` on a usage error, a missing toolchain, or a toolchain
whose `lean`, `lake`, or `leanchecker` version is not the pinned one:

```text
noon: `noon prove` needs Lean 4.35.0: run `nix run .#prove -- FILE` or use `nix develop .#proofs`
```

A pure-SQL policy form that the Lean lowering does not cover makes `lower`
return `residual` for a question whose positions hold SQL, so item 3 of
§2.7 fails and `explain` names the question.

**The embedded prelude.** `build.rs` lists `proofs/lakefile.toml`,
`proofs/Noon.lean`, and every file under `proofs/Noon/`, and the compiler
embeds exactly those; a cargo test checks the embedded set equals the files
on disk. The prelude's source hash is the SHA-256 of, for each embedded file
in path order, its path, a NUL byte, its length in decimal, a NUL byte, and
its bytes.

### 3.3 Determinism

Two runs of `noon emit-lean` on the same source produce identical bytes on
every supported system, from any working directory, and under any
environment. `noon prove`'s report is byte-deterministic given the
toolchain: it names the entry file by its base name, and Lean errors use
paths relative to the temporary project.

### 3.4 Row-by-row policies in `noon plan`

A route or write that decides a policy question row by row runs policy
statements once per row it considers. `noon plan` counts them: a route whose
slice runs policy statements per row prints its count as `unbounded
(row-by-row policy on slice <n>)`, and lists the policy statements under the
slice.

---

## 4. The guarantees report

`noon prove` prints a header, four sections, then the reveal points:

- **header:** the entry file's base name; the `noon`, Lean, and SQLite
  (`sqlite_version()` of `node:sqlite`) versions; `schema_version`; the
  statement count; and `stmt_table_sha256`.
- **proved:** each claim of §2.7 with counts (questions answered with SQL
  and the positions that ask them, questions answered in JavaScript and
  their sites, row-by-row questions, routes, statements)
  and the `OrderKey` model properties when the program uses `OrderKey`.
- **tested:** the server-action confinement check with the number of
  actions; the `OrderKey` differential; the number of questions decided row
  by row, each named; and the claims
  `docs/guarantees.md` marks tested for every program.
- **assumed:** the environment the proofs rely on (§7), with which items
  `noon run` checks at start-up.
- **not claimed:** covert channels (timing, statement counts, traps),
  mutation and server-action confinement as a theorem, data moved by
  migrations, the deployments of §7 that break the model, and provenance and
  attestation.
- **reveal points:** route reveal points as the certificate computes them
  and server-action reveal points as the compiler records them, in the
  order and form of §1.5.

`--json` prints the same content as one JSON object with keys `certificate`,
`proved`, `tested`, `assumed`, `not_claimed`, and `reveal_points`.
`docs/guarantees.md` explains each line, the trusted base, and how to re-run
the check by hand.

---

## 5. Guards on the proofs

### 5.1 Axiom audit

`proofs/Audit.lean` prints the axioms of every exported prelude theorem;
`checks.proofs` runs the same audit on `guarantees` of every certificate
golden. It fails on any axiom outside `propext`, `Classical.choice`, and
`Quot.sound`, including `sorryAx`, `Lean.ofReduceBool`, and
`Lean.trustCompiler`.

### 5.2 Mutants that must fail

`checks.proofs` takes the screenplay certificate and each mutant below and
fails unless Lean, `leanchecker`, or the axiom audit rejects it:
- `IS NOT` replaced by `!=` in a `forbid` with a nullable column
- a `forbid` clause dropped from one statement
- a viewer comparison moved to another column
- a join slice whose unique index is widened to a superset of columns
- a statement text edited by one byte
- a JavaScript decision with `===` replaced by `!==`, and one whose text
  drops a `(__viewer !== null) &&` guard
- a DDL text with a `UNIQUE` index the schema lacks
- a route that projects a `server` column to the wire
- a route whose stated reveal points omit a `server` column a policy reads
- `certified` proved with `sorry`, and with `native_decide`
- a certificate that sets `debug.skipKernelTC`
- a prelude where `meaning` ignores `forbid`, with the soundness proof left
  unchanged
- a prelude where `Guarantees` is weakened to `True`, caught by the guard
  theorem of §2.7

### 5.3 Re-check in a separate process

Every certificate, and the prelude, is re-checked by `leanchecker` in a
separate process with no tactics or metaprograms running. It detects
declarations added without kernel checking; it runs the same kernel, so
kernel soundness stays assumed.

### 5.4 Differential tests

Each runs in `checks.proofs`, from executables compiled from `proofs/Diff/`
(compiled Lean runs Lean's runtime implementations, not the kernel's
definitions, so these test the model, not the proofs).
- **SQL model against SQLite.** At least 100,000 cases from seed
  `0x9e3779b9`: a small database (at most 4 tables, at most 6 rows each) and
  a boolean or SELECT term covering every constructor of §2.3, `NULL` in
  every position, every comparison over each storage class, `INTEGER`
  columns against `REAL` binds, non-ASCII and surrogate-adjacent `TEXT`,
  `REAL` edge values (`-0.0`, subnormals, `2^53 ± 1`), duplicate `NULL`s
  under a unique index, and a `NULL` primary key in a `STRICT` table. The
  executable prints the rendered SQL, the database, and its result; a Node
  script runs the same SQL in `node:sqlite` and compares.
- **JavaScript model against Node.** At least 100,000 cases from the same
  seed: a generated image and viewer (including `null` fields, the public
  viewer, row handles, `-0`, and non-ASCII strings) and a term covering
  every construct of the fragment in §2.3. The executable prints the
  rendered expression, the inputs, and its result; a Node script evaluates
  the expression with the runtime's `idOf` and compares.
- **Meaning against the oracle.** For every golden program, the Lean
  `meaning` (from the certificate's rules) and the oracle's general
  definition (from NIR) decide every question on at least 1,000 generated
  databases satisfying `WF` (10,000 for the screenplay), for every viewer in
  them and for no viewer. Any difference fails.
- **`OrderKey`.** The Lean model, the Rust implementation, and the
  JavaScript runtime compute `first`, `between a b`, `between b a`,
  `after a`, `before a`, and `before b` on 1,485,156 key pairs (the suite
  seed `0x9e3779b9` and ten further seeds, every pair of keys of length 1–3
  over `019AYZaz`, and every pair of strings of length 1–2 over the edge
  alphabet), 8,910,936 results; outputs must be byte-identical.

### 5.5 Certificates as goldens

- `examples/screenplay.lean` and `examples/screenplay.prove` are goldens;
  every program under `tests/drive/`, `tests/plan/`, and `tests/wire/` has a
  certificate golden under `tests/lean/` (one `.lean` per program). `cargo
  test` compares them byte for byte and needs no Lean.
- `v08_certificate_matches_bundle`: each certificate's statement texts equal
  the bundle's `__STMTS`, its DDL bytes equal the bundle's schema, byte for
  byte, and each JavaScript decision text appears at its labeled site in
  the bundle's server module.
- `v08_statement_shapes`: `noon emit-lean` succeeds for every golden
  program, so every statement has a term.
- `v08_question_coverage`: every policy decision the emitted server makes,
  across the oracle drive run, comes from a labeled statement position, a
  labeled JavaScript decision site, or a listed row-by-row question.
- `v08_route_statements_match_plan`: for every route of every golden
  program, the statements a drive run executes for a load are the
  certificate's list, and the snapshot holds only wire-projected columns.
- `v08_reveal_points_match_certificate`: `noon plan`'s route reveal points
  are those the certificate states.
- `v08_runtime_tables_fixed`: no statement outside the runtime family reads
  `noon_sessions`, `noon_clients`, `noon_meta`, or the ledger.
- `v08_certificate_is_source_only`: emitting the screenplay certificate from
  two working directories with different `HOME`, `USER`, and `TMPDIR` values
  gives identical bytes, and neither output contains the absolute path of
  either working directory or of `HOME`.
- `v08_form_coverage`: lists which golden program uses each `SqlB` and
  `SqlPred` constructor, each `CmpOp`, each statement shape, each policy
  position kind of §2.4, and each construct of the JavaScript fragment, and
  fails if any is unused.
- `tests/drive/v08_policy_forms.noon` exercises every lowering form and
  every policy position kind, including ordered comparisons, `IS NULL`
  atoms, viewer columns, count slices with a policy, image checks, presence
  columns, a mixed question, and a route slice with a row-by-row question
  that reads a `server` column.
- The proves-every-golden step of `checks.proofs` checks every certificate
  golden with Lean and `leanchecker`.

### 5.6 Confinement checker tests

`tests/fail/v08_*.noon`, each with its expected diagnostic:
- a returned `server` column; a `Viewer.current` `server` column in the
  result; an `Err` payload carrying a secret value
- an `Err` chosen by a `server` column; a `case` arm chosen by a secret,
  with a write
- a synced write of a `server` value; a synced write under a `server`
  condition; `despawn`, `add(Tag)`, and `remove` under a secret condition
- a loop whose bound is secret, with a synced write in its body; `break`
  and `next` under a secret condition
- `Session.create` under a `server` condition; a secret argument to
  `Session.revoke_all`
- a returned query filtered by a `server` column; the count of a `server`
  table
- a secret reaching the result through a `def`
- an early `return` under a secret condition followed by a write
- an update of a `server` column of a stamped table under a secret
  condition
- a secret `Password.verify` plaintext
- each `reveals:` error of §1.4

`v08_confinement_*` drive programs show the same flows accepted with
`reveals:` and their reveal points in `noon plan`.
`tests/drive/v04_auth_and_actions.noon` gains `reveals: [AuditLog]` on
`AdminSummary`.

---

## 6. Toolchain and flake

- `inputs.nixpkgs` moves to `github:NixOS/nixpkgs/nixos-26.11`: `lean4`
  4.35.0, `rustc` 1.99.1, `nodejs_22` 22.23.5 (unchanged). Code changes the
  newer `clippy` asks for are part of this spec. All four systems keep their
  outputs.
- `crateFiles` in `flake.nix` gains `./proofs`, so Nix builds embed the
  prelude.
- `packages.proofs`: the prelude built with `lake build`, with its source
  hash (§3.2) recorded.
- `devShells.proofs`: the default shell's tools plus `lean4`, with
  `NOON_LEAN` set. `devShells.default` does not contain Lean.
- `apps.prove`: `noon prove` with `NOON_LEAN` and `NOON_LEAN_PRELUDE` set, so
  `nix run .#prove -- FILE` works on a clean machine with flakes enabled.
- `checks.proofs`, run by `nix flake check`: the prelude build, the axiom
  audit, `leanchecker`, the proves-every-golden step, the mutants, and the
  differential tests, offline in the sandbox. `nix flake check` now fetches
  the Lean toolchain (about 0.8 GB on `x86_64-linux`, a 3.2 GB closure); the
  default shell stays Lean-free.
- The isolation check in `docs/building.md` gains
  `nix develop .#proofs -i … -c bash --norc --noprofile -c 'command -v lean lake leanchecker'`.
- **Kernel budget.** The screenplay certificate checks in at most 10 s of
  kernel time and 4 GB of memory, and the largest golden in at most 30 s.
  Missing a budget is a deviation the Outcome reports, and the principle of
  §10 waits for it.

---

## 7. Deployment assumptions

Certificates are about Noon's semantics given this database model, for route
loads and mutations: one SQLite database file on a local filesystem,
serializable transactions, policy checks and the writes they guard in one
transaction, one instant per transaction, synchronous `Host.sql`, and no I/O
inside a transaction. A server action reads and checks parameter policies
before its write transaction opens (Spec 0007 §3.7); this spec claims nothing
about server actions beyond the compile-time flow check and the policy SQL
equalities.

| Setup | Fit |
|---|---|
| Local SQLite file, optionally replicated by Litestream | Fits; the default. |
| LiteFS, Turso embedded replicas | One writer kept; replica lag delays other clients' reads; remote writes need an asynchronous host. Not claimed in 0.8. |
| D1, remote libSQL, rqlite, dqlite | A network round trip per statement; needs an asynchronous host; the model changes. Not claimed. |
| Multi-writer CRDT replication (cr-sqlite) | Breaks server authority. Not claimed. |

What the theorems assume about the database is enforced at `noon run`
start-up already: every table `STRICT`, the columns, indexes, and foreign
keys the program declares (drift check), and `PRAGMA foreign_keys = ON` on
every connection. The report lists these as assumed and checked, with the
SQLite version. Network filesystems, disk durability, and processes writing
the database outside Noon are assumed and stated.

## 8. The chain of evidence

1. **Source to certificate:** this spec.
2. **Certificate to bundle:** `noon build` writes `manifest.json` to the
   bundle: one JSON object with keys `noon`, `schema_version`, and
   `stmt_table_sha256`, in that order, followed by a newline.
   `stmt_table_sha256` is the SHA-256 of the statement texts in id order,
   each followed by `\n`, as UTF-8. The certificate header and the report
   carry the same values. Matching hashes bind the statements, not the
   emitted JavaScript that decides how they are used. Signed provenance
   (SLSA/in-toto) is not claimed.
3. **Bundle to running server:** `noon run` prints `schema_version` and
   `stmt_table_sha256` at start-up, so an operator can match a running
   server to a certificate. Remote attestation is not claimed.

---

## 9. Source files end in `.noon`

Noon source files, required files, and migration files use the extension
`.noon`, matching the `noon` command (`noon check app.noon`). `require
"rel/path"` resolves to `rel/path.noon`. Migration files are
`migrations/0001_initial.noon`, and `noon migrate create` writes that name.
The compiler has no other source extension and no special handling for any
other. The loader's diagnostics name `.noon`:

```text
error: omit `.noon` from `require` path
  --> app.noon:1:9
   |
 1 | require "lib/auth.noon"
   |         ^^^^^^^^^^^^^^^ write `require "lib/auth"`
```

Every tracked file with the old extension is renamed to `.noon`, and every
mention in code, tests, goldens, docs, the README, and `AGENTS.md` changes
with it, including `.gitattributes`, `bench/run.mjs`, the extension filters
in `src/emit/harness.rs` and `src/emit/oracle.rs`, the migration directory
scan in `src/migrate/mod.rs`, the loader's messages in `src/loader.rs`, the
diagnostic fixture in `src/diag.rs`, and every `tests/fail/*.err` golden.
Implemented specs `0001`–`0007` keep their old mentions.

---

## 10. Documentation changes

- **`README.md`** opens, in this order, with:
  1. **Proven, then checked.** What every program gets proved, one short
     `noon prove` excerpt, and one sentence on what is tested, assumed, and
     not claimed, linking `docs/guarantees.md`.
  2. **Agents write, people review.** Flat rules that compose as you read
     them; one way to say each thing; nothing hidden (no lifecycle hooks,
     implicit fetches, or re-render cascades). Agents learn Noon from its
     documentation every session, and the tools take the place of training
     data: `noon check` errors say what to write instead, `noon plan` shows
     every query, policy, reveal point, and cost, `noon drive` replays the
     whole stack deterministically, and `noon prove` checks the claims. An
     agent iterates against exact output, not memory.
  3. **Reproducible with Nix.** One command on a clean machine runs the
     compiler, the simulator, and the prover; every tool, including Lean, is
     pinned in `flake.lock`; builds and certificates are byte-identical
     across machines; `nix flake check` runs the whole suite in a sandbox.
  4. Then the existing first look, plan excerpt, and feature sections, made
     shorter (detail moves to `docs/`), with "Explicit trust boundaries"
     describing `reveals:`, and every example using `.noon`.
  The README makes no claim the Guarantees table marks other than proved
  as proved.
- **`docs/principles.md`** gains a first principle, "Proven where it can be,
  checked everywhere else": for every program the compiler emits a Lean
  certificate of the guarantees it can prove and states, next to it, what is
  tested, what is assumed, and what is not claimed. "Built in broad daylight"
  names reveal points; the `noon session` reference becomes `noon drive`.
- **`docs/guarantees.md`** (new): the trust document: each claim and its
  status; the trusted base (the Lean kernel, the compiler's structure that
  prints both statement text and terms, the TIR-to-Lean printer for schema
  and rules, the Lean `meaning`, the Lean model of the printed JavaScript
  fragment and of `idOf`, a prebuilt prelude when used, SQLite, Node, the
  OS); the deployment table of §7; the chain of evidence; and how to
  check a certificate by hand with `lake build` and `leanchecker`.
- **`docs/language.md`**: §3 states that policy reads of `server` data are
  reveal points; §4 adds `reveals:`, the labels, and the flow rules to server
  actions; §8 adds `noon emit-lean`, `noon prove`, and the reveal points and
  row-by-row counts in `noon plan`; the header becomes `0.8`; every example
  uses `.noon`.
- **`docs/runtime.md`**: `node:sqlite` binds integral numbers as `REAL`;
  `manifest.json`; the start-up hash line.
- **`docs/building.md`**: `nixos-26.11`, `devShells.proofs`, `apps.prove`,
  `packages.proofs`, `checks.proofs` and its download, and the proofs
  isolation check.
- **`docs/testing.md`**: certificate goldens, `UPDATE_EXPECT` for them, the
  proof checks, mutants, and differential tests.
- **`AGENTS.md`**: `proofs/` is part of "What defines what": a change to a
  form the compiler proves changes the Lean prelude in the same commit.
- **`specs/0007-nir-deltas-and-surgical-dom.md`**: §3.3 describes `IS`/`IS
  NOT` for nullable sides (not `COALESCE`), and that a row-by-row question
  runs policy statements per row; §2.3's trap rationale reads "when no key
  without a trailing `0` lies strictly between them", and its claim about
  trailing `0` speaks of fractions.
- **`tests/COVERAGE.md`**: rows for every new test.

---

## 11. Foundational choices vs. deferrable features

### Foundational choices (locked in by Spec 0008)

1. **Certifying compiler, verified checker.** Per-app certificates are data
   plus kernel evaluation; every statement of what is proved lives in the
   prelude, proved once.
2. **Confinement with declared release, not non-interference.** `server`
   data reaches clients only through `reveals:` entries and the built-in
   reveal points, and the claim is stated relative to that list.
3. **`reveals:` is the one form of declassification**, at the head of a
   server action, naming columns and tables; no expression form or comment
   directive exists beside it.
4. **Explicit and implicit flows both count, with per-field labels on
   rows**; covert channels are stated as not claimed.
5. **Every policy position and JavaScript decision site is checked or
   listed;** a pure-SQL form without a Lean counterpart fails the check.
6. **Statement text, JavaScript decision text, and certificate terms come
   from one structure.**
7. **Core Lean only**, pinned through the flake, with no Mathlib.
8. **Every claim has a status** (proved, tested, assumed, not claimed), in
   each certificate's report and in each spec.
9. **Certificates are versioned with the compiler**, with no format promise
   across versions.
10. **`.noon` is the one source extension.**

### Deferrable features (not in Spec 0008)

- Confinement of mutations and server actions as a theorem, via a Lean
  semantics of NIR statements and a Lean checker over NIR.
- Proofs for row-by-row questions and atoms of mixed questions (needs NIR
  expression semantics).
- Statement-count and termination theorems.
- Author-declared invariants proved per app.
- Signed provenance and remote attestation.
- A `noon migrate plan` listing of steps that publish `server` data.
- Proofs that `OrderKey`'s `pred` inverts `succ`, and its growth bound.
- Lean semantics of the emitted JavaScript and of SQLite.

---

## 12. What this must not preclude

1. **NIR-level confinement proofs.** The flow rules of §1.3 are stated over
   language constructs with explicit sources, sinks, labels, and reveal
   points, so a Lean taint checker over NIR, proved once, can mirror them,
   rejecting only programs the §1.3 rules already reject, and turn the
   tested row of the Guarantees table into a proved one.
2. **Typed ports and AI components (later specs).** A port call is a sink
   when its request leaves the machine: `server` data entering a prompt
   needs a `reveals:` entry, and the same report lists it. Model outputs are
   ordinary untrusted inputs: they reach SQL only as binds of the closed
   statement table, trigger writes only through policies, and reach HTML
   only escaped, which certificates can quantify over.
3. **Stage 2 live sync (Spec 0013).** Frames pushed to other viewers carry
   only columns the frame wire lists; route-load confinement can extend to
   them once routing functions are modeled.
4. **Asynchronous hosts and replicated databases.** The model's assumptions
   are listed in one place (§7), so a host with remote writes changes that
   list and the report rather than the certificates' form.
5. **Faster checks at scale.** Certificates use interned names, byte lists,
   one `def` per statement, and chunked lists, so per-route or per-statement
   certificates for incremental checking and a cached prelude stay possible
   without changing what is proved.
6. **An independent second kernel.** A separately implemented checker can
   re-check certificates without changing their form.

---

## 13. Implementation slices

1. **Toolchain and rename.** `nixos-26.11`, `clippy` fixes, the `.noon`
   rename (§9) so every later slice works on `.noon` files, the `proofs/`
   skeleton with the spike's `OrderKey` and policy proofs ported to Lean
   4.35.0, a measured kernel time for a screenplay-sized certificate against
   the §6 budget, `devShells.proofs`, `packages.proofs`, `checks.proofs`
   with the axiom audit, and the Spec 0007 text corrections.
2. **Confinement.** `reveals:` parsing and checks, labels and the flow
   analysis, diagnostics, `noon plan` reveal points and row-by-row counts,
   `tests/fail/v08_*`, the `v08_confinement_*` drive programs, the edit to
   `v04_auth_and_actions` and any other program the check rejects (listed in
   the Outcome), and `docs/language.md`.
3. **SQL model and lowering.** `Bytes`, `Value`, `Stmt`, `Select`, `Policy`,
   `Lower`, `LowerSound`, `Join`, `Js`; the one structure behind statement
   text, JavaScript decision text, and terms; the SQLite and JavaScript
   differentials.
4. **Certificates.** `noon emit-lean`, `Cert.lean`, `Route.lean`, the
   goldens, `v08_policy_forms`, and the `v08_certificate_*`,
   `v08_statement_shapes`, `v08_form_coverage`, `v08_question_coverage`,
   `v08_route_statements_match_plan`, `v08_reveal_points_match_certificate`,
   and `v08_runtime_tables_fixed` tests; the meaning differential.
5. **`noon prove`.** The command, `explain`, the report and `--json`,
   `apps.prove`, `leanchecker`, the mutants, `manifest.json`, and the
   start-up hash line.
6. **`OrderKey`.** Model, proofs, and the three-way differential (can run
   alongside slices 2–5).
7. **Documentation and release.** README, principles, `docs/guarantees.md`,
   runtime, building, testing, coverage; measurements; `0.8.0`.

---

## 14. Acceptance criteria

1. `nix flake check -L` passes on `x86_64-linux` with `nixos-26.11`,
   including `checks.proofs` (prelude build, axiom audit, `leanchecker`,
   the proves-every-golden step, mutants, and differential tests), offline
   in the sandbox.
2. `devShells.default` contains no `lean`; `devShells.proofs` resolves
   `lean`, `lake`, and `leanchecker` inside `/nix/store` under
   `nix develop .#proofs -i`.
3. `nix run .#prove -- examples/screenplay.noon` exits 0 and prints
   `examples/screenplay.prove` byte for byte.
4. `proofs/` and every certificate golden contain no `sorry`, `axiom`,
   `native_decide`, `unsafe`, `implemented_by`, or `@[extern]`, and no
   per-app module contains a command outside §2.1's list; the axiom audit
   shows only a subset of `propext`, `Classical.choice`, and `Quot.sound`
   for every exported theorem and every golden's `guarantees`.
5. Every mutant in §5.2 is rejected by Lean, `leanchecker`, or the axiom
   audit.
6. Every certificate golden is accepted by Lean and by `leanchecker`.
7. Every program under `tests/drive/`, `tests/plan/`, `tests/wire/`, and
   `examples/` passes `noon check` (after the edits slice 2 lists) and has a
   certificate that checks; questions decided row by row, if any, are named
   in its report.
8. `v08_form_coverage` passes: the goldens together use every constructor of
   `SqlB` other than `Residual`, every constructor of `SqlPred`, every
   `CmpOp`, every statement shape of §2.3, every policy position kind of
   §2.4, and every construct of the JavaScript fragment.
9. The SQLite differential and the JavaScript differential (at least
   100,000 cases each), the meaning differential, and the `OrderKey`
   differential (8,910,936 results) show no difference.
10. `noon check` rejects each `tests/fail/v08_*.noon` with its expected
    diagnostic, and accepts `examples/screenplay.noon` without a `reveals:`
    clause.
11. `noon plan` prints `reveal points` for every program; the screenplay
    plan golden lists the two `Password.verify` call sites; a route with a
    row-by-row question prints `unbounded (row-by-row policy on slice <n>)`.
12. `v08_certificate_matches_bundle`, `v08_statement_shapes`,
    `v08_question_coverage`, `v08_route_statements_match_plan`,
    `v08_reveal_points_match_certificate`, `v08_runtime_tables_fixed`, and
    `v08_certificate_is_source_only` pass.
13. The screenplay certificate's route loads include the viewer statement,
    and the screenplay report lists no route reveal points.
14. `noon prove` exits 2 with the message of §3.2 when Lean is missing or a
    tool's version differs, and 1 when a certificate fails, printing the
    failing part, statement index, and question from `explain`.
15. A prebuilt prelude whose source hash differs from the embedded prelude
    is not used, and the cargo test of §3.2 shows the embedded set equals
    the files on disk.
16. `noon build` writes `manifest.json` as §8 defines it, and `noon run`
    prints `schema_version` and `stmt_table_sha256` at start-up.
17. The README opens with the three sections of §10 in order, and every
    claim it makes appears in `docs/guarantees.md` with the status it
    implies.
18. `docs/principles.md` opens with "Proven where it can be, checked
    everywhere else".
19. The Outcome records: prelude size in lines, `lake build` time of the
    prelude, `noon prove` time and peak memory for the screenplay example
    (prelude prebuilt and not), certificate size, kernel time and memory per
    certificate golden against the §6 budget, the largest statement count
    among the golden programs, and `checks.proofs` wall time, taken on an
    idle machine.
20. `cargo test`, `cargo clippy --all-targets -- -D warnings`, `cargo fmt
    --check`, and `nixfmt --check` pass; `cargo test` runs without Lean.
21. `noon --version` prints `noon 0.8.0`.
22. No tracked file ends in `.12pm`, and `git grep -n 12pm` matches only
    `specs/0001`–`0008`; `v08_require_resolves_noon` and
    `v08_migrate_create_writes_noon` pass.

---

## Outcome

Implemented in `0.8.0`:

- **Toolchain and rename (`flake.nix`, `flake.lock`, `src/loader.rs`, `src/migrate/`):**
  `nixos-26.11` (Lean 4.35.0, Rust 1.99.1, Node 22.23.5, SQLite 3.54.0);
  `devShells.proofs` with `NOON_LEAN`; every source, required, and
  migration file renamed to `.noon` with the loader's diagnostics, the
  migration scan, and `noon migrate create` following.
- **Confinement (`src/check/confine.rs`, `src/parser.rs`, `src/plan.rs`):**
  `reveals:` on server actions; per-field labels on rows; explicit and
  implicit flows through `if`/`case`/loops, early `return`, `break`, and
  `next`; `def`s analyzed per call with memoized argument labels; the sinks
  and built-in reveal points of §1.3; the diagnostics of §1.4; `reveal
  points` in `noon plan`. `tests/drive/v04_auth_and_actions.noon` gains
  `reveals: [AuditLog]` on `AdminSummary`; no other program needed an edit.
- **Reference columns (`src/check/expr.rs`):** reading any member but `id`
  (a column, `scope`, `has?`, `get`) through a reference column value, a
  local bound to one, `Some` of one, or a `when Some(x)` binding over one is
  a compile error that names the fetch to write (`User.get!(n.author.id)`).
  It used to compile and read `null` in server code and `undefined` in views.
- **Plan counts of row-by-row decisions (`src/emit/server.rs`, `src/plan.rs`):**
  routes print `unbounded (row-by-row policy on slice <n>)`; mutations,
  server actions, route guards, and the viewer load add the general
  definition's statements as `at most N` and list them under `policy
  statements (row by row)`.
- **One statement structure (`src/sqlterm.rs`):** every statement of
  `__STMTS` (route slices and guards, fetches, point checks, images, the
  viewer statement, writes, cascades, `ensure`, transaction control, and the
  runtime's fixed statements) and every JavaScript policy decision is built
  from one Rust mirror of the prelude's `Stmt`, `SqlB`, `SqlPred`, and
  decision types, with each policy boolean's label beside it, and printed as
  SQL, JavaScript, and Lean. Every golden bundle kept its bytes except two
  (component writes, below).
- **The Lean prelude (`proofs/`, 15 modules under `proofs/Noon/`, 9,874 lines
  with `Noon.lean`):** values and three-valued comparison over exact dyadic
  `REAL`s, statement terms with `render`, `renderDDL`, binds, typing, read
  sets, and wire columns, `SELECT` evaluation, the schema, rules, `WF`, and
  `meaning`, the reference lowering with `check` up to a proved normal form,
  soundness and the bridges for every position kind, join slices, the
  JavaScript fragment and `js_bridge`, route confinement, the `OrderKey`
  model and its properties, `Certificate`, `certify`, `Guarantees`,
  `certify_sound`, the guard theorem, and `explain`. `proofs/Audit.lean`
  audits 82 theorems.
- **Certificates (`src/emit/lean.rs`, `noon emit-lean`):** the name table,
  schema, DDL, rules (a printer from the checked program), statements with
  labels, `policyOf`, join labels, decisions, route loads with their
  computed reveal points, and the questions decided row by row; goldens
  `examples/screenplay.lean` and 34 under `tests/lean/` (every program
  under `tests/drive/` and `tests/plan/`; `tests/wire/` holds no program).
  New drive programs: `v08_policy_forms` (every lowering form and position
  kind), `v08_nullable_forbid`, and `v08_cascades_and_joins` (a two-level
  cascade, a join slice with a tag join, `LIMIT -1 OFFSET ?`).
- **`noon prove` (`src/prove.rs`, `build.rs`):** the embedded prelude and its
  source hash, the temporary Lake project, `lake build`, `leanchecker`, the
  axiom audit of `guarantees`, `explain` on failure, the report and
  `--json`, exit codes 0/1/2; `packages.proofs` records the hash;
  `apps.prove`; golden `examples/screenplay.prove`.
- **Chain of evidence (`src/emit/mod.rs`):** `manifest.json` in every bundle
  and the `schema_version, stmt_table_sha256` line `noon run` prints first.
- **Guards (`checks.proofs`):** the forbidden-construct scan, `lake build
  --wfail`, the axiom audit, `leanchecker`, every certificate golden proved,
  audited, and re-checked, the Lean mutants, ten text-level certificate
  mutants, the `OrderKey`, SQL, JavaScript, and meaning differentials, and
  `noon prove` through the prove app.
- **Documentation:** `README.md` opens with "Proven, then checked", "Agents
  write, people review", and "Reproducible with Nix"; `docs/principles.md`
  opens with "Proven where it can be, checked everywhere else";
  `docs/guarantees.md` is the trust document; `docs/language.md` (`0.8`),
  `docs/runtime.md`, `docs/building.md`, `docs/testing.md`,
  `tests/COVERAGE.md`, and `AGENTS.md` follow.

**Measurements** (idle machine, x86_64-linux, each command alone under the
heavy-command lock):

- Prelude: 9,874 lines (`wc -l proofs/Noon.lean proofs/Noon/*.lean`).
- Clean `lake build Noon` of the embedded files in an empty directory:
  7.7 s wall, 0.68 GB peak.
- `noon prove examples/screenplay.noon` (release binary, pinned toolchain):
  3.0 s wall and 0.96 GB peak with the prebuilt prelude; 10.6 s and 0.96 GB
  building the embedded prelude.
- Screenplay certificate: 52,183 bytes, 48 statements.
- Kernel time of `certified` (`set_option profiler true`, "type checking")
  and peak memory of `lake env lean` per golden: the screenplay 584 ms and
  0.92 GB (budget 10 s, 4 GB); the largest golden, `v08_policy_forms` with 53
  statements (the largest statement count), 663 ms and 0.94 GB (budget
  30 s); every other golden at most 483 ms and 0.86 GB.
- `nix build .#checks.x86_64-linux.proofs --rebuild`: 144 s wall.
- `cargo test` (built): 26 s wall, 65 unit and 56 suite tests.
- `nix flake check -L` after the version change: 168 s wall.
- Differentials: SQL 100,000 statements and JavaScript 100,000 expressions
  agree with Node (seed `0x9e3779b9`); `OrderKey` 8,910,936 results agree;
  the meaning differential agrees on every answered decision of all 35
  certificates (1,000 databases each, 10,000 for the screenplay: 1,340,936
  screenplay decisions).

**Acceptance criteria:**

1. `nix flake check -L` passes on `x86_64-linux`, `checks.proofs` included,
   offline in the sandbox.
2. The default shell resolves no `lean`; the proofs shell resolves `lean`,
   `lake`, and `leanchecker` in `/nix/store` under `nix develop .#proofs -i`.
3. `nix run .#prove -- examples/screenplay.noon` exits 0 and prints
   `examples/screenplay.prove`; `checks.proofs` compares them.
4. The forbidden-construct scan passes on `proofs/` and every golden; per-app
   modules hold only data, the two `set_option`s, and the two theorems; the
   audit of 82 prelude theorems and of every golden's `guarantees` shows a
   subset of `propext`, `Classical.choice`, `Quot.sound`.
5. Every mutant of §5.2 is rejected: the Lean mutants by their guards (audit,
   `leanchecker`, prelude build), the text-level ones by the `certify` item
   meant for each (items 1, 3, and 5).
6. Every certificate golden builds with `certified` and passes
   `leanchecker`.
7. Every program under `tests/drive/`, `tests/plan/`, and `examples/` passes
   `noon check` and has a certificate that checks.
8. `v08_form_coverage` passes (every `SqlB` constructor but `Residual`,
   every `SqlPred` constructor but `tt`, which the compiler never prints,
   every `CmpOp`, statement shape, position kind, and JavaScript construct).
9. The SQL, JavaScript, meaning, and `OrderKey` differentials show no
   difference.
10. `noon check` rejects each `tests/fail/v08_*.noon` with its golden and
    accepts the screenplay without `reveals:`.
11. `noon plan` prints `reveal points` for every program; the screenplay plan
    lists the two `Password.verify` sites; `tests/drive/v08_confinement_results.plan`
    prints `unbounded (row-by-row policy on slice 1)`.
12. The `v08_certificate_*`, `v08_statement_shapes`, `v08_question_coverage`,
    `v08_route_statements_match_plan`, `v08_reveal_points_match_certificate`,
    `v08_runtime_tables_fixed`, and `v08_certificate_is_source_only` tests pass.
13. Every route load of the screenplay certificate starts with the viewer
    statement (`v08_route_statements_match_plan`), and the screenplay report
    lists no route reveal point.
14. `v08_prove_toolchain_and_failures`: exit 2 with the §3.2 message for a
    missing toolchain and for another Lean version, exit 1 with the `explain`
    line and Lean's first error for a certificate that does not check.
15. `checks.proofs` runs `noon prove` with a prebuilt prelude whose recorded
    hash differs: one line on standard error, the embedded prelude built, the
    same report; `v08_embedded_prelude_matches_disk` checks the embedded set.
16. `noon build` writes `manifest.json`; `live_http_server_smoke` checks that
    `noon run`'s first line carries its values.
17. The README opens with the three sections; its claims carry the statuses
    of `docs/guarantees.md`.
18. `docs/principles.md` opens with "Proven where it can be, checked
    everywhere else".
19. The measurements above.
20. `cargo test`, `cargo clippy --all-targets -- -D warnings`, `cargo fmt
    --check`, and `nixfmt --check` pass; `cargo test` runs without Lean.
21. `noon --version` prints `noon 0.8.0`.
22. No tracked file ends in `.12pm`; `git grep -n 12pm` matches only
    `specs/0001`–`0008`; both tests pass.

**Deviations from the text above:**

- **Confinement:** `reveals: []` is a parse error (an empty clause states
  nothing). `.get!` on a `server` table does not label the row's existence
  (only a trap shows it, a channel not claimed), so a `Table.column` entry is
  usable. `Unit` actions have no result sink. A secret in a `Session.*`
  argument prints "`X` reaches the argument of `Session.revoke_all` in server
  action `A`". A scoped entity's inherited scope question is listed on the
  scope's reveal-point line.
- **Observations of a route load** are wider than wire-projected columns: a
  `SELECT`'s wire columns and every policy column, whole guard, image, and
  policy-statement results, and the viewer statement's wire columns, session
  columns, and policy columns. `Route.low` also requires that a load holds no
  write and that the `auth` entity and its `id` are not `server`; a program
  with a `server` auth entity fails `certify` at item 5. Confinement holds
  without a `WF` hypothesis. Stated reveal points are compared with
  `revealedBy` as sets.
- **Binds:** the confinement theorem takes the same request (viewer,
  constants, bind lists) on both databases; a bind computed from a result
  column the load does not observe is outside it.
  `v08_route_statements_match_plan` tests that route-load binds come only from
  route parameters, the viewer id, constants, or observed viewer columns (a
  tested row in `docs/guarantees.md`).
- **Typing:** comparisons stay within one storage-class family (numbers with
  numbers, text with text); `certify` requires every term well-typed. A
  signed-in viewer is a row of the `auth` entity with an id.
- **Questions by id:** a fused fetch or point check of a scoped entity asks
  its scope's question of `t._scope` in its own column, labeled `byId` with
  the `_scope` column implied by the position; the Lean lowering by id
  substitutes the id when the normalized question reads only it, as the
  compiler's `simplify` does. A scoped entity without its own policy labels
  that column with its own question.
- **Join slices:** the claim is bag equality with the filter form; the
  ordered form assumes the keys tell rows apart. Member joins after the
  policy join are accepted.
- **Statement terms:** `LIMIT -1 OFFSET ?` is a negative literal limit;
  cascade selects at depth two or more are `SqlPred.inSelect`. A point check
  of several SQL questions prints one column per question (`ok`, `ok_2`)
  rather than one `AND`ed column; no golden has one.
- **Component writes in mutations** check the component's SQL question on the
  image (`true` in `every_and_combinators` and `v03_cleanup`, whose
  `server.mjs` changed) instead of the general definition.
- **Axioms:** Lean 4.35 names the axiom `native_decide` adds after the
  theorem; the audit checks the allow-list rather than §5.1's names.
- **Meaning differential:** certificates reach the Lean executable through a
  dump of their names, schema, and rules; decisions about `server` tables,
  which the oracle has no general definition for, are counted and not
  compared; constants are generated unless given (no golden's policies read
  one).
- **Coverage tests:** `v08_question_coverage` and
  `v08_route_statements_match_plan` check the statement terms, count trees,
  and server module statically, with the oracle drive run, rather than a
  trace of executed statements.
- **Text-level mutants** use the screenplay certificate where it has the
  form, and `v08_nullable_forbid`, `v08_confinement_results`, and
  `v08_or_precedence` for a nullable `forbid`, a route reveal point, and
  JavaScript decisions, which the screenplay lacks.
- **`apps.prove`** also pins `NOON_NODE`, so the report's SQLite version is
  the flake's (3.54.0).

**Guarantees statuses changed during implementation:** two proved claims
were added (a question asked by id equals the meaning on the stored row; a
join slice keeps the filter form's rows as a bag); the confinement claim
names what a load observes; two tested claims were added (route-load binds,
and the rejection of every certificate mutant); `v08_question_coverage` is a
static check with the oracle drive run. No claim moved between proved,
tested, assumed, and not claimed.

**Changed goldens.** Every golden under `tests/fail/v08_*`,
`tests/drive/v08_*`, `tests/lean/`, `examples/screenplay.lean`, and
`examples/screenplay.prove` is new. Existing goldens changed only by the
`.noon` rename (file names, `tests/fail/*.err` paths, and the loop location
in `tests/plan/v07_statement_bounds.plan`) and the `reveal points` section in
every plan golden; no `.out` golden changed. Of the bundles, only the two
`server.mjs` files above changed.
