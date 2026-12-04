# 0007 — NIR, plan-driven server, row deltas, and surgical DOM

- **Status:** implemented
- **Depends on:** `0006-modules-queries-and-stdlib.md`

## Goal

Make Noon programs fast by carrying the compiler's static knowledge past the
SQL boundary and into the client, and make every cost an agent can reason
about a deterministic number that `noon plan` prints and `noon drive` checks.
No `.12pm` syntax changes.

1. **NIR and a reference interpreter:** A lowered, typed, first-order Noon IR
   (NIR) sits after TIR, RIR, and VIR and defines run-time behavior. Every JS
   emitter prints NIR. A reference interpreter of NIR, written in the Rust
   compiler, is the only path for compile-time folding of user expressions,
   formats numbers exactly as ECMAScript `Number::toString` does, and is the
   oracle that emitted code is tested against. Emission uses type-specialized
   primitives (no `BigInt` in `Int` arithmetic, `===` for scalar equality,
   allocation-free code-point string comparison, single-pass escaping).
2. **Plan-driven server emission:** A compile-time statement table whose
   statements are each prepared once per connection; rows read by
   compiler-known position; policies lowered
   to SQL joins, semi-joins, and `EXISTS … LIMIT 1` point checks; a
   transaction never re-reads a row it holds and evaluates each policy
   question once; mutations run a fixed, plan-printed statement sequence; SSR
   renders from slice rows through static HTML chunks with escapes folded at
   compile time.
3. **Row deltas in mutation and action replies:** Compile-time write routing
   maps every changed row's `(old, new)` images to the `(slice, scope key)`
   instances of the writer's current route. The reply carries those changes;
   the client applies them and never refetches. Only count slices and
   policy-filtered slices whose policy inputs changed are re-queried, by a
   rule `noon plan` prints per slice.
4. **Schema-addressed wire:** Snapshots, the SSR init payload, and reply
   frames use columnar JSON in the column order `noon plan` prints, ids once,
   no per-row table tag. Responses are compressed by `Accept-Encoding`; assets
   are served at content-hashed URLs with immutable caching, as one client
   module.
5. **Surgical client:** The client adopts the SSR DOM on load, dispatches
   events through one delegated listener per event type, and updates only the
   DOM nodes whose inputs changed, driven by row deltas, with keyed lists and
   incrementally maintained sorted derives. There is no route re-render and no
   focus restore: node identity preserves focus, selection, and composition.
   `SimDOM` keeps node identity across updates.
6. **Deterministic cost counters:** `noon plan` prints statement counts (or
   bounds in the size of list arguments) per route load, mutation, and server
   action, the wire columns of every route slice, mutation, and action, the
   policy SQL, the maintenance class of every slice, and correct
   read-revocation dependencies. `noon drive` gains `stats`, assertions on
   statements, requests, wire bytes, DOM operations, and renders per step, and
   `hold`/`release` for in-flight replies. Wall-clock benchmarks are a
   non-gating script.
7. **Correctness and parity fixes:** One instant per server transaction and
   per client handler run; derives built on derives keep upstream order;
   `OrderKey` keys grow logarithmically; `NoonMap` copies only when actually
   shared and never re-sorts on iteration; migration `fill:`/`using:`
   arithmetic traps like Noon; case mapping and `trim` use Noon-owned tables
   at Unicode 17.0; lone surrogates are rejected at the trust boundary;
   `noon plan` prints every statement a route runs.

After this spec, `noon plan` on `examples/screenplay.12pm` reports the real
cost of a keystroke, and a drive script checks it:

```text
mutation UpdateBlockText(block: Block, text: String)
  statements: 9 (viewer 1, envelope 6, body 2)
  body:
    1. SELECT t.id, t._scope, t.order_key, t.kind, t.text, t.updated_at, EXISTS (SELECT 1 FROM membership AS p1 WHERE p1.screenplay = t._scope AND p1.user = ?) AS read_ok, (EXISTS (SELECT 1 FROM membership AS p2 WHERE p2.screenplay = t._scope AND p2.user = ? AND p2.role IN ('Owner', 'Writer')) AND NOT EXISTS (SELECT 1 FROM archived AS p3 WHERE p3.entity_id = t._scope)) AS update_ok FROM block AS t WHERE t.id = ?
    2. UPDATE block SET text = ?, updated_at = ? WHERE id = ?
  args wire: [block: Id<Block>, text: String]
  writes: Block (update: text, updated_at)
  routes:
    /scripts/:script slice 2 Block: keyed (_scope)
      frame wire: [id, order_key, kind, text]
```

```text
# from the tests/drive/v07/ scripts
input alice textarea[aria-label="Block $demo.b2"] "Sunlight hits the counter."
assert statements alice == 9
assert requests alice == 1
assert renders alice == 0
assert dom_ops alice == 0
```

---

## How this serves `docs/principles.md`

- **Agents write, people review:** Nothing new to write. Programs keep their
  syntax, and `run` keeps one meaning: it queues the mutation and the handler
  continues (Section 6.6), so no program can come to depend on post-reply
  state. Views have no invisible re-render cascade, because there is no
  re-render: a reviewer reads a handler and knows which DOM nodes it can
  touch.
- **The domain is in the language:** Every optimization here exists because
  the compiler sees schema, policies, slices, mutations, and views together:
  a closed statement table, policies compiled into the slice SQL, write
  routing computed per table at compile time, and slot-level DOM updates from
  column read sets.
- **Built in broad daylight:** Statements that ran unseen behind list routes
  and mutations become SQL printed in `noon plan`, with a statement count per
  route load, mutation, and server action. The access-control matrix is
  visible as the SQL that enforces it. Each slice prints how it is maintained
  after a write. The wire is the columnar shape `noon plan` prints.
- **Local-first where it fits, server-authoritative where it must:** The
  mutation reply's row changes, the client outbox, and the write routing are
  the machinery that Stage 2 push and Stage 3 optimistic apply reuse
  unchanged (Section 10). Views keep compiling from one definition to initial
  HTML and to surgical DOM updates, with no virtual DOM diffing.
- **Observable and repeatable:** One clock read per transaction makes
  production match simulation. NIR plus its interpreter is one definition of
  behavior, so compile-time folding, the JS emitters, and any later backend
  agree byte for byte. `noon drive` turns performance into exact counts an
  agent compares like any other output.
- **Errors teach:** New diagnostics are one line with a fix in the label:
  constants that always trap, migration expressions that cannot lower
  exactly, policy joins without a supporting index. Run-time rejections name
  the reason (`bad_request` for malformed strings, the trap name for an
  aborted migration).
- **Grown by building things in it:** Every item serves the screenplay editor
  at 3,000 blocks: a click touches only the elements whose classes change, a
  keystroke sends one row, the list of screenplays costs the same statements
  however many screenplays exist, and the outline follows script order.
- **Built through agentic engineering:** Acceptance criteria are counts and
  exact outputs, not timings, so each is a golden test.

---

## 1. NIR and the reference interpreter

### 1.1 Pipeline

```text
source → lexer → parser → AST → check → TIR ─┬→ RIR (DDL, slices, policy SQL, routing)
                                             ├→ VIR (atomic CSS)
                                             └→ NIR (lowered program) → interpreter (fold, reference)
                                                                      → JS server emitter
                                                                      → JS client emitter
```

- A new module `src/nir.rs` defines NIR; `src/nir_lower.rs` lowers TIR, RIR,
  and VIR into it; `src/nir_interp.rs` is the reference interpreter. All three
  are zero-crate Rust, and every pass is a pure function of its inputs.
- `src/emit/js.rs` and `src/emit/view.rs` print NIR. Expression type
  inference at emit time (`JsEmitter::infer_expr_ty_with_env` and its
  callers) is removed; every NIR node carries its type from lowering.
- `noon plan` reads statement counts, statement text, and slice maintenance
  classes from NIR and RIR, never from emitted code.

### 1.2 What NIR expresses

NIR is a program of typed, monomorphic functions and static tables:

1. **Types.** `Unit`, `Int`, `Float`, `Bool`, `String`, `Instant`, `Id(T)`,
   `OrderKey`, `Option(T)`, `Result(T, E)`, `Stamped(T)`, `List(T)`,
   `Map(K, V)`, named tuples, structs, enums, `Regex`, `RegexMatch`, and row
   types. A row type names its table and the ordered column list of the
   statement that produced it, so a row is a positional record.
2. **Functions.** One NIR function per `def`, `client def`, predicate residual,
   compute derive, relational derive evaluator, mutation body, server action
   body, seed, migration backfill, event handler, route loader, and view
   (Section 1.2 item 7). Block arguments to built-in combinators (`.map`,
   `.filter`, `.each`, `.any?`, `.sort_by`, `.group_by`, `.where` residuals)
   lower to loops or to non-escaping local functions; NIR has no closure
   values.
3. **Statements and control.** Bindings (single-assignment and mutable
   locals), assignment, `if`, tagged `switch` for `case` and pattern
   matching, bounded `for` over lists and map entries, `while`, `break`,
   `next`, `return`, and an explicit `trap(name)` statement.
4. **Operations.** Each operation names its exact semantics:
   `IntAdd`/`IntSub`/`IntMul`/`IntDiv`/`IntRem` (checked 53-bit),
   `FloatAdd`/`FloatSub`/`FloatMul`/`FloatDiv` (canonical `-0.0`, non-finite
   traps), `IntToString`, `FloatToString`, `StrConcat`, `StrCmp` (code
   point), `StrLen`/`StrSlice`/`StrIndexOf` (Unicode scalar), `StrLower`/
   `StrUpper`/`StrTrim` (Noon tables, Section 2.6), equality per type
   (`EqScalar`, `EqStruct(name)`, `EqEnum(name)`, `EqList(T)`, `EqMap`,
   `EqRegexMatch`), constructors, field and variant access, list and map
   operations (`MapSet { owned: bool }`, Section 2.4), `OrderKey`
   operations, and regex execution by compiled program id.
5. **Effects.** Every effect is an explicit node with a static operand:
   `Sql { stmt: StmtId, binds }` returning positional rows; `Now` reading the
   transaction or handler instant (Section 2.1); `NextId` (UUIDv7 from the
   instant and the host RNG); `NamedId`; `PasswordHash`/`PasswordVerify`
   (suspension points); `SessionOp`; `RowWrite { table, kind, image }`
   recording a change for routing (Section 4.1); client-only `StoreRead`,
   `TagWrite`, `ResourceWrite`, `Enqueue` (`run`), `Call` (`call`), and
   `Navigate`.
6. **Static tables.** The statement table (Section 3.1), the wire schema of
   every slice and reply frame (Section 5), routing functions (Section 4.3),
   compiled regex programs, case-mapping tables when used, folded constants,
   and style class tables.
7. **Views.** A view lowers to a template: a sequence of static chunks and
   dynamic holes, plus slots (text, attribute, class, `value`, `disabled`,
   region, list, child instance) each with its dependency set of
   `(source, columns)` pairs (Section 6.1). The SSR emitter prints the
   template as string concatenation; the client emitter prints adopt, create,
   and update functions from the same template.

### 1.3 Invariants

NIR defines behavior, so it must not depend on any property of JavaScript or
of Rust:

- No JS object identity, `undefined`, prototype lookup, property enumeration
  order, UTF-16 indexing, or JS number formatting. Strings are sequences of
  Unicode scalar values; numbers are checked 53-bit `Int` or canonical
  binary64 `Float`.
- No dynamic dispatch on run-time type: every operation is monomorphic.
- Every SQL access names a statement in the static table; NIR cannot build
  SQL.
- Every iteration order is defined: lists by position, maps by canonical key
  order, rows by the statement's `ORDER BY` with the `id` tie-breaker.
- Every operation is total: it produces a value of its type or a named trap.
- No value outlives its request on the server except compiler-generated
  caches with explicit invalidation: prepared statement handles (Section
  3.1) and precompressed assets (Section 5.5).
- NIR is first-order and has no reference cells, so ownership and copy
  decisions (Section 2.4) are exact.

### 1.4 Type-specialized primitives

The JS emitters print the cheapest exact operation for each NIR operation:

| NIR operation | Emitted JS |
|---|---|
| `IntMul` | `p = a * b`, trap `IntOverflow` when `p > 9007199254740991 \|\| p < -9007199254740991`, then `p === 0 ? 0 : p` (`0 * -5` is `-0` in JS). Exact: for operands within ±(2⁵³−1) the IEEE product is exact whenever the true product is in range, and has magnitude ≥ 2⁵³ otherwise |
| `IntAdd`, `IntSub` | raw operation plus the same range check; the check is omitted when lowering proves the range (loop indices bounded by a list length, constant operands) |
| `IntDiv`, `IntRem` | `Math.trunc`/`%` with `DivByZero` check (unchanged semantics, no `BigInt`) |
| `EqScalar` on `Int`, `Float`, `Bool`, `String`, unit enums, `Id`, `Instant`, `OrderKey` | `===` |
| `EqStruct`, `EqEnum` (payload), `EqList`, named tuples | one generated comparator per type |
| `EqMap`, `EqRegexMatch` | runtime structural comparison |
| `StrCmp` | UTF-16 code-unit comparison with a surrogate fix-up, equal to code-point order, no allocation |
| `StrLen`, `StrSlice`, `StrIndexOf` | UTF-16 operations when the string has no surrogates (one regex test), scalar-array path otherwise |
| `FloatAdd` etc. | raw operation, finiteness check, `-0.0` canonicalization omitted where lowering proves the result cannot be `-0.0` |
| HTML escaping | one pass with a `/[&<>"']/` pre-test; no call for holes of type `Int`, `Float`, `Bool`, `Instant`, unit enum, or `OrderKey` |
| Snapshot and frame rows | per-slice encoders writing columns by position (Section 5), no spread, no per-row tag |
| Relational derive sort | omitted when the derive's sort keys, collation, `NULLS` rule, and `id` tie-breaker equal the slice statement's `ORDER BY` |

Each fast path has a differential property test against the general
definition (Section 1.7).

### 1.5 Reference interpreter and static folding

- `nir_interp` executes pure NIR: constants, `def` and compute-derive bodies,
  style functions, view templates over constant inputs, and relational derive
  evaluators over given rows. It has no SQL, clock, RNG, crypto, or DOM; an
  effect node in a folded expression stops folding.
- **Static folding goes through the interpreter only.** The compiler folds
  an expression when all its inputs are compile-time constants: top-level
  `UPPER_CASE` constants, interpolations over them, zero-parameter style
  class strings, the finite class tables of parameterized styles (parameters
  are `Bool` and unit enums), escaped literal text and attributes in view
  templates, and pure `def` calls on constant arguments. Folding has a budget
  of 100,000 interpreter steps per expression (a step is one NIR operation or
  statement evaluated); an expression over budget is
  emitted unfolded.
- A trap while folding a top-level constant is a compile error:

  ```text
  error: constant `MAX_PAGES` traps with `DivByZero`
    --> app.12pm:3:13
     |
   3 | MAX_PAGES = 10 / 0
     |             ^^^^^^ make the divisor nonzero
  ```

  A trap while folding any other expression leaves it unfolded, so the trap
  happens at run time on the paths that reach it, as before.
- Folded values are printed into emitted code through the interpreter's own
  value printers: strings as JSON string literals, numbers by Section 1.6.

### 1.6 Number formatting

`Int.to_s`, `Float.to_s`, and string interpolation of numbers produce
ECMAScript `Number::toString(x)` in radix 10: the shortest digit string that
round-trips to `x`, laid out in decimal for 1e−6 ≤ |x| < 1e21 and as
`d.ddde±n` otherwise (`1e-7`, `1.5e-7`, `1e+21`), with `-0.0` already canonical. The
interpreter implements digit generation itself, with exact integer
arithmetic over the binary64 significand and exponent, and implements the
ECMAScript layout rules; it never calls Rust's float formatting. Source float
literals are parsed with Rust's correctly rounded `str::parse::<f64>`, as
today.

### 1.7 Differential testing

- **Interpreter vs emitted JS.** For every `def`, compute derive, and style in
  the test corpus, a generated harness evaluates seeded random inputs (5,000
  per function, seed fixed in the test) in both and compares results,
  including trap names.
- **Number formatting.** 200,000 seeded random finite binary64 values plus the edge
  set (powers of ten from 1e−7 to 1e21 and their neighbors, subnormals,
  `Number.MAX_VALUE`, `Number.MIN_VALUE`, 2⁵³ ± 1) format identically in the
  interpreter and in Node's `String(x)`.
- **Primitive fast paths.** Each row of the table in Section 1.4 is compared
  with the general definition on 200,000 seeded random inputs, with string
  inputs drawn from ASCII, BMP, astral, and private-use code points.
- **Policy SQL vs the general definition.** Under the oracle drive run
  (Section 3.3, Oracle), every SQL policy decision is checked against the general definition of the
  same policy (Section 3.3, Oracle) and any disagreement fails the step. The
  interpreter and the general definition are compared by the
  interpreter-vs-JS harness above.
- **Relational derives.** For every relational derive in the corpus, the SQL
  slice plus derive evaluator, the client full evaluation, and the client
  incremental maintenance produce identical rows after each step of every
  drive test under the oracle drive run.

---

## 2. Correctness and parity fixes

### 2.1 One instant per transaction and per handler run

- **Server.** Each request reads `Host.clock` once, on entry, giving the
  request instant. Session resolution (expiry, renewal), every
  `Instant.now`, every `stamped` column value (on insert, update, and in the
  policy-check image), every `Id.new` timestamp, and session creation and
  expiry timestamps in that request use it. A request opens at most one
  transaction, so for route loads, mutations, and server actions that do not
  suspend, the request instant is the transaction instant.
- **Suspended server actions.** A server action that suspends (`Password.hash`,
  `Password.verify`) before opening its write transaction reads `Host.clock`
  a second time when the transaction opens; that instant is the transaction
  instant, used by every `Instant.now`, `stamped` value, `Id.new`, and session
  timestamp from then on. Values computed before the transaction keep the
  request instant. So `stamped` values follow commit order.
- **Client.** Each event-handler dispatch reads `Host.clock` once, on entry;
  every `Instant.now` and `Id.new` in that handler run and in `client def`s
  it calls use it.
- **Seeds, backfills, and migrations** read the clock once per run.
- `Now` in NIR reads the instant; only `handleRequest` (request entry),
  the server action transaction opener, `__runHandler` (handler entry),
  `executeSeed`, and `migrateUp` call `Host.clock.now()`.
- Test hosts may supply a clock that advances on every read; the instant
  rule makes results independent of it.

### 2.2 Derive order inheritance

A relational derive's row order is a static property of its chain:

- A chain rooted in a table (`Table.all`, `Table.in`, `Table.where`) with no
  `.order` is ordered by `id COLLATE BINARY ASC` (unchanged).
- A chain rooted in another relational derive inherits that derive's order.
- `.where`, `.offset`, `.limit`, `.select`, and `.first` keep the order of
  their input. `.join` orders by its left input's order, then by the right
  row's `id COLLATE BINARY ASC`.
- `.order` replaces the order; `.then_order` extends the `.order` before it.
  Every order ends with tie-breakers that make it total: the row's `id`, or,
  for a joined tuple, each joined row's `id` in join order.
- List combinators (`.filter`, `.map`, `.sort_by`, and the rest) keep their
  existing list semantics.

In the screenplay example, `Scenes` (rooted in `OrderedBlocks`) lists scenes
by `order_key`, then `id`, on the server, in SSR, and on the client. The SQL
slice order, the server derive evaluator, and the client incremental
maintenance all use the inherited keys, so sort elision (Section 1.4)
applies to `Scenes`. Derives whose order was previously unspecified (a
derive over a derive, a join with several right rows per left row) change
output order to these rules.

### 2.3 `OrderKey` with logarithmic growth

`OrderKey` values stay non-empty base-62 ASCII strings (`0-9A-Za-z`) compared
by code point, in SQL with `COLLATE BINARY`. Existing stored keys stay valid
inputs; no data migration runs.

- **Key shape.** A key reads as an integer part followed by a fraction. The
  integer part is a head character and the digits it announces: head
  `a`..`z` announces 1..26 digits (`a5`, `b07`), head `Z`..`A` announces
  1..26 digits on the negative side, ordered below every positive head, and
  a head `0`..`9` is an integer part of its own with no digits, ordered below
  every letter head. The fraction is any remaining digits.
- **Short keys.** A key with fewer characters than its head announces reads
  as its integer part right-padded with `0` digits and an empty fraction.
  This keeps every existing key a valid input.
- **Integer arithmetic.** Integer parts are totally ordered as strings by
  code point. The successor of an integer part increments its last digit
  with carry. On carry out of the first digit, a positive head moves to the
  next head and gains a digit (`az` → `b00`), and a negative head moves to
  the next head and loses a digit (`Yzz` → `Z0`); `Zz` steps to `a0`. Digit
  heads step `0` → `1` → … → `9` → `A` followed by 26 `0`. The predecessor is
  the exact inverse.
- **`OrderKey.first`** returns `a0`.
- **`OrderKey.after(a)`** returns the successor of `a`'s integer part and no
  fraction, except when `a`'s integer part is `z` followed by 26 `z` (no
  successor exists), where it returns `a` followed by `V`.
- **`OrderKey.before(b)`** returns `b`'s integer part when `b` has a non-empty
  fraction and its integer part is not padded, and the predecessor of `b`'s
  integer part otherwise. It traps `InvalidOrderKeyRange` when `b`'s integer
  part is `0` and its fraction is empty (no base-62 string sorts below it).
- **`OrderKey.between(a, b)`** traps `InvalidOrderKeyRange` when `a >= b` or
  when no key without a trailing `0` lies strictly between them (`b` is `a`
  followed by one or more `0`). Otherwise: when the integer parts differ and
  the successor of `a`'s integer part is below `b`, it returns that
  successor; when they differ but the successor is not below `b`, it returns
  `a`'s integer part followed by the shortest fraction above `a`'s fraction
  (`between("a0", "a1")` is `a0V`); when they are equal, it returns the
  integer part followed by the shortest fraction strictly between the two
  fractions. Fractions are formed digit by digit at the midpoint, and every
  fraction a result carries ends in a non-zero digit; a key with no fraction
  can end in `0` (`after("az")` is `b00`).
- **Guarantees,** checked by property tests over 100,000 seeded random
  pairs of existing-format and new-format keys: every result lies strictly
  inside its interval, and `n` successive `after` calls from `first` produce
  keys of length `2 + ⌈log₆₂(n / 62 + 1)⌉` at most (2,400 appends end at
  length 3).
- The runtime implementation lives in `runtime/core.mjs`; the interpreter
  implements the same functions, and the two are compared by the
  differential tests.

### 2.4 `NoonMap`: exact copy-on-write and sorted storage

- **Storage.** A `NoonMap` is a B-tree of order 32 ordered by the canonical
  key comparator. `.get`, `.has?`, `.set`, and `.remove` cost O(log n)
  comparisons; `.keys`, `.values`, `.entries`, `==`, and wire encoding walk
  the leaves in key order without sorting. Copying a map costs O(n).
- **Copies.** NIR lowering runs an ownership pass. A `.set` or `.remove` on a
  mutable local mutates in place (`MapSet { owned: true }`) unless the map
  value is, at that point, also reachable from another binding, list element,
  struct or tuple field, or map value that is used later on some path, or
  from the caller's argument. Passing a map to a `def` parameter that the
  `def` neither returns nor stores (inferred interprocedurally) does not
  share it. Otherwise the operation copies once and the local owns the copy.
- The sticky `_shared` flag and `shareMap` are removed.
- The runtime counts copies and key comparisons (`NoonMap.copies`,
  `NoonMap.comparisons`, read only by tests).

### 2.5 Migration arithmetic that traps like Noon

`fill:` and `using:` expressions keep lowering to SQL, with guards that
reproduce Noon's traps:

- Before each statement that evaluates a `fill:` or `using:` expression over
  existing rows, the migrator runs one guard query:

  ```sql
  SELECT t.id, CASE WHEN <c1> THEN 'DivByZero' WHEN <c2> THEN 'IntOverflow' … END AS trap
  FROM <table> AS t WHERE <c1> OR <c2> OR … ORDER BY t.id COLLATE BINARY ASC LIMIT 1
  ```

  The conditions `cᵢ` list, in Noon evaluation order (operands left to
  right, inner before outer): divisor `= 0` for each `Int` `/`
  (`DivByZero`); `(x > 9007199254740991 OR x < -9007199254740991)` for the
  result `x` of each `Int` `+`, `-`, `*`, and unary `-` (`IntOverflow`);
  `x IS NULL OR x > 1.7976931348623157e308 OR x < -1.7976931348623157e308`
  for the result `x` of each `Float` operation, including `/` by zero, which
  SQLite returns as `NULL` (`NonFiniteFloat`). Guards never call `abs()`,
  which raises an SQLite error on the most negative 64-bit integer.
- A returned row aborts the migration, rolls it back, and reports the trap:

  ```text
  error: migration `0003_add_ratio` aborted: `DivByZero` in `fill:` for `Item.ratio` (row `0193…`)
  ```

  `noon drive` prints `migrate_to <v> -> aborted (DivByZero in fill: for Item.ratio)`
  and `migrate_up -> aborted (…)` and continues with the next line.
- Every `Float` result in lowered SQL is written as `(<expr> + 0.0)`, which
  turns `-0.0` into `0.0`.
- Interpolating a `Float` into a string in `fill:`/`using:` is a compile
  error, because SQLite's text conversion of reals differs from Noon's:

  ```text
  error: expression in `fill:` cannot lower to SQL
    --> migrations/0003_add_label.12pm:4:22
     |
   4 |   fill: "#{row.ratio}"
     |          ^^^^^^^^^^^^ `Float` text differs in SQL; compute it in a `backfill ... end` block
  ```

- `noon migrate plan` prints each guard query before the statement it
  protects.

### 2.6 Case mapping and `trim`

- `.to_lower` and `.to_upper` are Unicode default full case conversion at
  Unicode 17.0 (`UnicodeData.txt` simple mappings plus the unconditional
  mappings of `SpecialCasing.txt` and the `Final_Sigma` context rule), with no
  locale tailoring. This equals ECMAScript `toLowerCase`/`toUpperCase` in an
  engine at Unicode 17.0.
- `.trim` removes leading and trailing characters from the fixed set
  U+0009–U+000D, U+0020, U+00A0, U+1680, U+2000–U+200A, U+2028, U+2029,
  U+202F, U+205F, U+3000, and U+FEFF.
- The tables are Noon-owned data, generated once by `tools/gen_case_tables.rs`
  (run by hand, output committed) into `src/case_tables.rs` for the
  interpreter and into a runtime table emitted into each module that reaches
  a `.to_lower` or `.to_upper` call, as compiled regex programs are (the
  screenplay example calls `.to_lower` only in server actions, so its
  `client.mjs` has no table). No emitted code calls `toLowerCase`,
  `toUpperCase`, or `trim`.
- NFKC normalization stays inside `Password.hash` and `Password.verify` on
  the server.

### 2.7 The trust boundary: strings and arguments

- A request body that is not valid UTF-8 returns `400` with
  `{"status":"bad_request"}`; bodies are decoded fatally, never repaired.
- Every `String` reaching the server from a client — in mutation arguments,
  server action arguments (at any depth: lists, maps, structs, enum
  payloads, options), and decoded route parameters — must be well-formed
  UTF-16 when parsed (no unpaired surrogate). A violation returns HTTP `400`
  with `{"status":"bad_request"}` for `POST /_noon/mutate`,
  `POST /_noon/action`, and snapshot requests, and `400 Bad Request` as
  `text/plain` for HTML route requests.
- Route matching decodes parameters before the auth gate. A malformed
  percent-escape, a decoding that is not valid UTF-8, or a lone surrogate
  returns `400` as above, for public and signed-in requests alike.
  `noon drive`'s `connect` and `refresh` print `bad_request` for a `400`
  response.
- Mutation and server action arguments of every type are checked by
  generated per-type validators:

  | Type | Accepted JSON |
  |---|---|
  | `Int`, `Instant` | a number that is an integer within ±9007199254740991 (`3`, `3.0`, and `1e2` parse to integers and pass; `-0` is read as `0`) |
  | `Float` | any finite number; `-0` is read as `0` |
  | `Bool` | `true` or `false` |
  | `String` | a well-formed string |
  | `OrderKey` | a non-empty string of `0-9A-Za-z` |
  | `Id<T>`, entity and scope parameters | any well-formed string; existence and read access resolve later (`not_found`) |
  | unit enum | a declared variant name |
  | `Option<T>` | `null` or a valid `T` |
  | `[T]`, `Map<K, V>`, structs, tuples, payload enums | their 0.6 encodings, recursively valid |

  The `args` object must have exactly the declared parameter names; a
  missing or extra key is `bad_request`. Envelope fields are checked the same
  way (`client_id` a non-empty string, `mutation_id` a positive integer,
  `path` per Section 5.4).
- Every malformed request answer is `{"status":"bad_request"}` with HTTP
  `400`; the 0.6 bodies `{"status":"error","message":"invalid json"}`,
  `"invalid envelope"`, and `"invalid argument"` are replaced by it.
- A mutation rejected for its arguments runs no body: the envelope still
  advances `last_mutation_id` and stores the `bad_request` reply, exactly as
  for a `denied` mutation, so the client's next `mutation_id` is accepted. A
  request whose envelope itself is malformed changes nothing.

---

## 3. Plan-driven server emission

### 3.1 The statement table and `Host.sql`

- Every SQL statement a program can run against its own schema is a
  compile-time constant: route slices and guards, policy statements,
  mutation and action reads and writes, query and derive statements, seed
  statements, the viewer statement, session statements, transaction control,
  and the mutation envelope's `noon_clients` statements. NIR collects them
  into one table in canonical order (by owning declaration kind, then name,
  then position) and gives each distinct statement text one `StmtId`;
  identical texts share an entry, and `statement table: <n> statements`
  counts distinct texts. `server.mjs` exports the table as `__STMTS`.
- Migration and backfill statements run against intermediate schemas and
  stay out of the program's table; each migration step carries its own
  statements.
- `Host.sql` changes from text-taking calls to a prepared interface:

  | Call | Meaning |
  |---|---|
  | `all(id, binds)` | rows as positional arrays in the statement's column order |
  | `get(id, binds)` | first row as a positional array, or `null` |
  | `run(id, binds)` | executes; returns `{ changes }` |
  | `exec(id)` | runs a transaction-control statement (`BEGIN DEFERRED`, `BEGIN IMMEDIATE`, `SAVEPOINT m_body`, `RELEASE m_body`, `ROLLBACK TO m_body`, `COMMIT`, `ROLLBACK`) |

  The host prepares each statement on its first use and keeps the handle
  for the life of the connection, so a fresh or partly migrated database
  never prepares statements it does not run.
- A raw-text path (`Host.sql.raw.exec(text)` and
  `Host.sql.raw.get/all/run(text, binds)`) serves migrations, the migrator's
  guard queries, and `noon drive` internals (its `sql` command and session
  seeding). Compiled programs never use it, and the drive counters ignore it.
- The Node host prepares with `DatabaseSync.prepare` and enables
  `StatementSync.setReturnArrays(true)`, so the minimum Node version becomes
  22.16. Every CLI command that starts Node, and each bundle entry module
  (`run.mjs`, `drive_entry.mjs`, `seed_entry.mjs`, `migrate_entry.mjs`),
  checks `process.versions.node` first and refuses older versions:

  ```text
  error: Node 22.16 or newer is required (found `v22.12.0`); set `NOON_NODE` to a newer `node`
  ```

- `Host.sql` stays per-connection and synchronous, and no transaction awaits
  external I/O.

### 3.2 Positional rows

Emitted code reads every column by its compiler-known index (`r[3]`). Where a
row becomes a value (an entity handle passed to a `def`, a row in the client
store), it is built in one step with fixed fields in declaration order by a
per-table constructor. No emitted code spreads a driver row, attaches a table
tag to a row, or reads a column by name from a driver object. The slice key
(Section 5) tells receivers which table a row belongs to.

### 3.3 Policies as SQL

Every policy question a program asks — a route slice's row read policy, a
hoisted route guard, a mutation's read and write checks, a server action's
parameter resolution, a query's read policy — lowers through one translation
from the policy's rules to `SqlPred`:

- **Rule combination.** `(allow₁ OR allow₂ OR …) AND NOT (forbid₁ OR …)`,
  with rules filtered by action at compile time. Equality and inequality
  with a nullable side lower to `IS` and `IS NOT`, so no rule body is
  `NULL`. The viewer id binds as a
  parameter that is `NULL` for a public request, and every `for: Viewer`
  rule is guarded with `? IS NOT NULL` on it, so one statement serves public
  and signed-in requests.
- **Atoms.** Column comparisons, `Option` and `Bool` tests, `has?(Tag)`, and
  `get(Component)` presence use the existing `SqlPred` lowering. `user.id`
  and viewer columns bind as parameters. A predicate call inlines its
  relational `.any?` chain as
  `EXISTS (SELECT 1 FROM <t> AS pN WHERE <all pushable conjuncts> LIMIT 1)`
  correlated to the policy row; every conjunct of the chain is pushed,
  including comparisons with `user.id`. Scoped-entity inheritance
  (`Block` → `Screenplay.read`/`Screenplay.update`) inlines the scope's
  policy over `_scope`.
- **Slices.** A route slice whose rows need a read policy adds it to its
  `WHERE`. When the policy is a single `.any?` chain whose source has a
  unique index containing both the column that references the slice row and
  the column compared with `user.id`, the slice uses the join form driven
  from the policy table (`FROM membership AS p1 JOIN screenplay AS t ON t.id =
  p1.screenplay WHERE p1.user = ?`), which the unique index proves
  duplicate-free; otherwise it uses the correlated `EXISTS` form.
- **Index check.** For every policy join or `EXISTS` used as a slice filter,
  `noon plan` expects an index whose leading columns are the bound equality
  columns of the policy table and warns otherwise:

  ```text
  index warnings: 1
    - route / slice 1 Screenplay: policy join on `Membership` scans; add `index by_user(user)` to `Membership`
  ```

- **Point checks.** A guard or a mutation check for one known row is a
  `SELECT` returning one boolean per question (`read_ok`, `update_ok`, …),
  fused into the statement that fetches the row when the row is fetched
  (Section 3.5), or a standalone `SELECT EXISTS (…) AS ok` otherwise.
- **Residuals.** A rule atom that `SqlPred` cannot express (a call to a
  `def`, string functions) is evaluated in JS over columns the same statement
  returns: the slice or point statement selects every column the residual
  reads plus each pushable `.any?` atom as a boolean column, and the rule
  combination is evaluated per row with NIR's semantics. A residual never
  issues a statement.
- **Row-by-row questions.** A question with a rule that neither SQL nor a
  residual over the subject row expresses is decided row by row: the route
  load or write runs policy statements for each row it considers, the
  general definition reading the subject row and the rows its rules use.
- **Oracle.** The oracle is part of the compiler's test suite, not of the
  `noon` CLI: only a test build of the compiler (`#[cfg(test)]`) has the
  emission path that writes `oracle.mjs`, and the in-crate oracle drive run
  builds every drive program with it and runs its script. `oracle.mjs` holds
  every policy question printed from the same NIR rule
  functions as row-at-a-time code with no SQL pushdown (the general
  definition). After each SQL policy decision, the runtime fetches the rows
  that code needs through the same connection, inside the same transaction,
  with the counters suspended, and fails the step on any disagreement:
  `` oracle: policy `Screenplay.read` disagrees for row `ac52…` (sql true, general false) ``.

### 3.4 Transaction memory

Within one transaction, emitted code keeps:

- **Held rows.** Every row image the transaction has fetched or written, keyed
  by `(table, id)`. A later read of the same row uses the held image. A write
  through the program updates the held image to the exact new image (assigned
  columns, defaults, and the transaction instant for `stamped` columns), so
  no write is followed by a re-read.
- **Cascades.** A `.despawn` of a row whose table is the target of
  `ON DELETE CASCADE` foreign keys records the cascaded deletes too. Before
  the `DELETE`, the body runs one `SELECT` per cascading child table
  (statically known from the schema, recursively, selecting by the parent
  key) to collect the child rows' images for routing. Those statements count
  in `noon plan`, and the child rows leave transaction memory.
- **Policy results.** Each answer to `(policy target, action, row id)` is
  computed once and reused until the transaction writes a table in that
  question's dependency set: the tables read by the rules for that action and
  the predicates they call (so a write to `archived` does not invalidate
  `Screenplay.read`, whose rules read only `membership`), the target's own
  table when the rules read a column of the target row, and the auth table
  when the rules read a viewer column other than `id`. Scoped children
  inherit the scope's question, so `Block.read(b)` reuses
  `Screenplay.read(b._scope)`. After a write to the viewer's own row, later
  statements bind the new viewer values.
- **Post-image checks.** An update re-checks write policies on the new image
  only when the policy reads a column the update assigns; `UpdateBlockText`
  writes `text` and `updated_at`, which no `Block` policy reads, so it skips
  the post-image check.
- Transaction memory is dropped at `COMMIT` or `ROLLBACK`. Nothing outlives
  the request.

### 3.5 Mutation statement sequence

A mutation request runs exactly this sequence, which `noon plan` prints and
counts:

1. `BEGIN IMMEDIATE`.
2. Viewer statement, when the request carries a session cookie and the
   program has `auth` (one statement joining `noon_sessions` and the user
   table, selecting the viewer columns the program reads; plus one `UPDATE`
   when sliding renewal is due). It runs under the write lock, so session
   revocation and viewer columns are read in the writing transaction.
3. The `noon_clients` row for the client id.
4. `SAVEPOINT m_body`.
5. The body: one fused fetch per entity or scope parameter (the row, its
   read check, and every write check the body applies to it); one statement
   per write (`INSERT`, `UPDATE`, `DELETE`, tag and component writes); one
   `SELECT` per cascading child table of each `.despawn` (Section 3.4); one
   point check per write policy question not already answered; one
   statement per `Table.get`/`get!` of a row not held.
6. `RELEASE m_body` (or `ROLLBACK TO m_body` and `RELEASE m_body` on a
   domain failure).
7. The `noon_clients` upsert.
8. `COMMIT`.

Reply construction (Section 4.4) runs between steps 5 and 6, inside the
transaction: zero statements for keyed slices, and the bounded guard,
point-check, and re-query statements Section 4.4 lists otherwise.

Envelope statements (1, 3, 4, 6, 7, and 8) count as six. For the screenplay
example:

| Mutation | Body statements | Total (signed in, no renewal) |
|---|---|---|
| `UpdateBlockText` | 2 (fused fetch, `UPDATE`) | 9 |
| `SplitBlock` | 3 (fused fetch, `UPDATE`, `INSERT`; the insert check reuses `Screenplay.update(_scope)`) | 10 |
| `ArchiveScreenplay` | 2 (fused fetch, tag `INSERT`) | 9 |

`SplitBlock`'s `next_block_kind(block.kind)` is evaluated once.

### 3.6 Route loads

- A route load runs: the viewer statement (as in Section 3.5); then, only when
  the route has at least one guard or slice, `BEGIN DEFERRED`, one point
  check per hoisted guard, one statement per slice, and `COMMIT`. Routes with
  no guards and no slices open no transaction.
- Session renewal is the one write a route load can make; it runs on the
  writer connection, outside the read transaction, so the load itself stays
  read-only.
- Screenplay example: `GET /scripts/:script` runs 6 statements; `GET /` runs
  4 (viewer, `BEGIN DEFERRED`, the policy-joined `Screenplay` slice,
  `COMMIT`), independent of how many screenplays exist; `GET /login` and
  `GET /signup` run 1 for a signed-in request (the viewer statement, then the
  `authenticated:` redirect) and 0 for a request without a session cookie.

### 3.7 Server actions

- Parameter resolution fuses each entity or scope parameter's fetch with its
  read check (one statement each); the `Action::Call` policy is a point check
  only when it has a condition.
- Statements inside the body follow the mutation rules (Sections 3.3 and
  3.4). The write transaction still opens lazily at the first write or
  `Session.*` call, and crypto still completes before it.
- Transaction memory starts at the action's `BEGIN IMMEDIATE`. Rows read
  before it are not held: the first write to such a row fetches its current
  image inside the transaction (one statement, counted). Policy answers made
  before the transaction (parameter resolution, `Action::Call`) are not
  reused after a suspension.
- Reply construction (Section 4.4) runs before `COMMIT`, inside the write
  transaction, or inside a `BEGIN DEFERRED` read transaction when the action
  wrote nothing and the reply needs a statement. An action that returns
  `Err(…)` still carries frames for the writes it committed.
- Statement counts follow Section 7.1's bound forms; a `while` loop or a loop
  over a query result that issues statements makes the count `unbounded`,
  printed with its location.

### 3.8 SSR from slice rows

- `renderRouteSSR` renders from the slice rows the route load returned. It
  builds no `ClientStore`: relational derives run as derive evaluators over
  the slice arrays (sort elided where Section 1.4 allows), compute derives
  run as plain functions, client tags are empty, and client resources hold
  their defaults.
- SSR output is the view template printed as static string chunks and holes.
  Static chunks — tags, folded class strings, literal text and attributes,
  escaped at compile time — merge into one string constant per run of static
  content. Holes are escaped at run time by the single-pass escaper only when
  their type can contain `&`, `<`, `>`, `"`, or `'`.
- Parameterized styles resolve to a precomputed class table indexed by their
  `Bool` and unit-enum arguments; zero-parameter styles fold into their
  chunk.
- A `TextArea` value is written after `<textarea…>` with one extra line feed
  first whenever the value starts with a line feed, and every CR is written
  as `&#13;`, so the HTML parser yields exactly the value.
- The SSR markup is byte-identical to 0.6 except for the region markers of
  Section 6.1, the `TextArea` rule above, and the document shell of Section
  5.6.

---

## 4. Write routing and row deltas

### 4.1 Internal change form

- Every write a mutation or server action makes to a synced table records a
  change through NIR's `RowWrite`: the full old image (from transaction
  memory) and the full new image, including `_scope` on scoped entities.
  Cascaded deletes (Section 3.4) record their collected images.
- Internally a change is a pair of weighted rows: an insert is `(new, +1)`, a
  delete is `(old, −1)`, and an update is `(old, −1)` and `(new, +1)`. A
  change that moves a row to another scope is therefore a leave from the old
  scope and an enter into the new one.
- Tag and component writes record the owning entity's change: its image with
  the presence flag and component columns before and after.
- Changes to `server` tables and `server` columns never enter the change list.
  Every image is projected through the fail-closed wire projector before it
  reaches a frame.
- Changes are folded per `(table, id)` in write order, so a row written twice
  in one transaction yields one old image and one final image.

### 4.2 Slice maintenance classes

RIR assigns every route slice one maintenance class, printed by `noon plan`
on its `maintenance:` line:

| Printed class | Applies to | After a write |
|---|---|---|
| `keyed (<key column>)` or `keyed` | Row slices whose rows need no per-row read decision after the hoisted guards: scoped rows under a guarded scope with no narrowing read policy, `id = :p` rows covered by a guard, and unbound slices whose table's read policy has no condition for this viewer kind. Bound slices print their key column | Route each change by key and pushed predicate on the old and new image; zero statements |
| `keyed[ (<key column>)], policy point check; requery on write to <T>, …` | Every other row slice | Route changes to the slice's own table by key and predicate, with one point check of the read policy per routed image whose read decision is not already in transaction memory; after a write to another table the policy reads (each `<T>`), re-run the slice instead |
| `requery` | Count slices | Re-run the count statement once after a write to the counted table, its joined tag or component tables, or a table its policy reads |

Route slices carry no `LIMIT`, `OFFSET`, or cross-entity join: windows and
joins apply in derive evaluators over slice rows on both tiers. So the
classes above are complete, and a slice's class depends only on the program.
When a slice's tag or component columns change and the transaction does not
hold the owning row's current image, routing reads it with the slice's
statement restricted to `t.id = ?` (one statement per such row).

### 4.3 Routing functions

- For each synced table, RIR emits one routing function per route that
  reads the table: `(old image | null, new image | null) → [(slice number,
  instance key, effect)]`, where the effect is `enter`, `leave`, `update`, or
  `requery`.
- The instance key is the slice's scope key: the `_scope` value for scoped
  slices, the parameter value for `id = :p` slices, and `null` for unbound
  slices. Every effect names its key, including leaves computed from old
  images.
- The membership test on each image is the slice's pushed `SqlPred`
  evaluated by NIR with SQL's semantics (three-valued, `COLLATE BINARY`,
  NULL-safe), plus the key match. `matches(old)` and `matches(new)` give
  `leave`, `enter`, or `update`.
- Routing functions are pure, depend only on the program, and are the same
  functions Stage 2 push uses for every connected viewer (Section 10).

### 4.4 Reply construction

Inside the transaction — after the body succeeds and before
`RELEASE m_body` for mutations, before `COMMIT` for server actions (Section
3.7) — the server builds the reply's frames for the writer's current route,
named by the `path` field of the request (Section 5.4):

1. Match `path` to a route and its parameters. If it matches no route, or the
   route has an auth gate the viewer fails, the reply carries no frames.
2. If the change list is empty, the reply carries no frames.
3. If the transaction wrote a table in the route's read-revocation
   dependencies, or the route has guards that have not been answered in this
   transaction, evaluate the route's hoisted guards (one point check each,
   memoized per Section 3.4). If any fails, the reply carries
   `"route":"not_found"` and no frames.
4. Route every change through the route's routing functions and re-run each
   `requery` slice once. In a policy slice, every routed image gets the
   viewer's read decision (from transaction memory or one point check): an
   `enter` or `update` whose new image is not readable becomes a `leave`, and
   a `leave` is emitted only when the old image was readable before the
   write; when that is not known, the slice re-queries once (`all` frame)
   instead. So an id appears in `r` only if the viewer could read that row
   before the write. An `update` whose old and new images are equal after
   projection to the slice's `wire:` columns has no effect (a `stamped`
   column the slice does not send changes nothing on the wire).
5. Encode frames per Section 5.3, ordered by slice number; within a frame,
   upserted rows ordered by `id COLLATE BINARY ASC` and removed ids likewise.
6. If the viewer's own user row changed, add the `viewer` tuple.

A trap during reply construction (in a residual policy or a routing
predicate) aborts the whole request exactly as a trap in the body does. The
writer receives changes only for its current route's slices; other routes
and other clients see the write when they next load (Stage 2 delivers it to
them).

### 4.5 Sessions, replays, and failures

- A server action that sets `session_changed` carries no frames; the client
  resets its store and loads a fresh snapshot of its route, as in 0.6.
- `noon_clients` stores each mutation reply without `frames`, `viewer`, and
  `route`. An idempotent replay (`mutation_id` equal to the last) returns
  that stored reply (keeping `result`) with `"idempotent":true` and
  `"resync":true`; an already-applied reply is
  `{"status":"ok","already_applied":true,"resync":true}`. The client loads a
  fresh snapshot of its route after either.
- A non-ok reply (`denied`, `not_found`, `conflict`, `bad_request`,
  `out_of_order`, `schema_mismatch`) carries no frames.
- Replies no longer include the result of a refetch, and a successful
  mutation or action never triggers a snapshot request.

---

## 5. Wire

### 5.1 Value encoding

Every value on the wire is JSON written byte-exactly: numbers as ECMAScript
`Number::toString` writes them (Section 1.6); strings in double quotes with
`"` and `\` escaped as `\"` and `\\`, U+0008, U+0009, U+000A, U+000C, and
U+000D as `\b`, `\t`, `\n`, `\f`, and `\r`, other U+0000–U+001F as `\u00xx`
with lowercase hex, and nothing else escaped (no `/`, no non-ASCII; strings
are well-formed, so no surrogate escapes occur); no whitespace between
tokens; object keys in the order this section gives. Column values:

| Column type | JSON |
|---|---|
| `Int`, `Instant`, `Float` | number |
| `Bool`, tag and component presence flags | `true` / `false` |
| `String`, `OrderKey`, `Id<T>`, entity and scope references | string |
| unit enum | variant name string |
| `Option<T>` | `null` or the value |
| `Stamped<T>` | the value (rows on the wire are confirmed) |

Values that are not columns (server action arguments and results, mutation
arguments and results, `Map`, structs, payload enums) keep their 0.6
encodings.

### 5.2 Snapshots and the init payload

`GET <route>` with `Accept: application/vnd.noon+json`, and the
`__noon_init` script of an SSR page, carry the same object:

```json
{"status":"ok","schema_version":"…","route":"ScriptWorkspace","path":"/scripts/ac52…","params":{"script":"ac52…"},"viewer":["…","alice@example.com","Alice"],"slices":[[["ac52…"],["High Noon"],[1700000000000],[false]],[["9218…","59fa…"],["a0","a1"],["SceneHeading","Action"],["INT. CAFE - DAY","Rain taps the window."]]]}
```

- `slices` has one entry per slice, in `noon plan` order (entry 0 is plan
  slice 1). A row slice is an array of columns in its `wire:` order, each
  column an array with one value per row, in the slice statement's order; the
  `id` column comes first and appears once. A count slice is a number.
- `viewer` is the viewer tuple in the order `noon plan` prints after `auth:`,
  or `null`.
- No row carries a table tag; the slice number identifies the table.
- A snapshot request for a route that is not found returns
  `{"status":"not_found"}`; a redirect returns
  `{"status":"redirect","location":"/login"}` as in 0.6. The init payload of
  an SSR not-found page is
  `{"status":"not_found","schema_version":"…","route":"ScriptWorkspace","path":"/scripts/…","params":{"script":"…"}}`,
  with no slices and no viewer, so the client can adopt that route's
  `not_found` block.

### 5.3 Reply frames

A mutation reply is `{"status":"ok"[,"result":…][,"frames":[…]][,"viewer":…][,"route":"not_found"][,"idempotent":true][,"resync":true]}`;
a server action reply is
`{"status":"ok","value":…[,"session_changed":true][,"frames":[…]][,"viewer":…][,"route":"not_found"]}`.
Each frame names one slice instance:

| Frame | Meaning |
|---|---|
| `{"s":2,"k":"ac52…","u":[[…],[…],…],"r":["…"]}` | rows entering or updated (`u`, columnar in the slice's `wire:` order) and ids leaving (`r`); either key is omitted when empty |
| `{"s":1,"k":null,"all":[[…],[…]]}` | the whole instance after a re-query |
| `{"s":3,"k":"ac52…","n":4}` | a count slice's new value |

`s` is the plan slice number and `k` the instance key (Section 4.3). Receivers
recompute order from the slice's declared sort keys; frames carry no
positions or ranks.

A frame is the receiver-relative encoding of the `(old image, new image,
scope key)` changes the transaction made. The receiver holds every old image
it is owed, because replies apply in commit order (Section 6.6): `u` carries
each new image in full, `r` each leave, and `k` the scope key shared by every
row in the frame. No information about the rows the viewer can see is lost.

The `UpdateBlockText` reply in the screenplay drive test is exactly these
173 bytes:

```json
{"status":"ok","frames":[{"s":2,"k":"ac5252e2-d818-5f84-9a77-c21b5d0513e4","u":[["59fa3ea6-12ed-54ee-964f-e113731ca7fe"],["a1"],["Action"],["Sunlight hits the counter."]]}]}
```

### 5.4 Requests

- The mutation envelope gains `path`, the client's current route path:
  `{"client_id":…,"mutation_id":…,"schema_version":…,"path":"/scripts/…","mutation":…,"args":{…}}`.
- The server action envelope gains `path` the same way.
- `path` is `null` or a string that starts with `/`, contains no `?`, `#`,
  or control characters, and is at most 2,048 bytes; anything else is
  `bad_request`. `null` yields no frames.
- `noon drive`'s `mutate` and `action` commands go through the client's
  request queue (Section 6.6), so they respect `hold`, send the client's
  current path (or `null` before any `connect`), and apply their frames like
  replies to handler requests.

### 5.5 Compression and caching

- Responses of at least 1,024 bytes are compressed when the request's
  `Accept-Encoding` allows it: `br` when it lists `br` or `*` with a q-value
  above 0, otherwise `gzip` when it lists `gzip` or `*` with a q-value above
  0, otherwise identity (identity is used even when `identity;q=0` is sent).
  Dynamic responses use brotli quality 5 or gzip level 6 from `node:zlib`;
  static assets are compressed once at server start (brotli quality 11, gzip
  level 9) and kept in memory. Compressible responses carry
  `Vary: Accept-Encoding` (joined with `Cookie` where present).
- Compressing authenticated pages and snapshots is safe because of these
  properties, which stay fixed: bodies never contain the session token or
  any other per-session secret (the cookie is `HttpOnly`); the session
  cookie stays `SameSite=Lax`, so a cross-site page cannot make credentialed
  subresource requests; snapshots require `Accept: application/vnd.noon+json`,
  which a navigation cannot set; and not-found responses carry no slices or
  viewer. A change to any of these properties revisits compression.
- `noon drive` sends no `Accept-Encoding`, so its byte counts and outputs are
  identity bytes.
- Hashed assets (Section 5.6) carry
  `Cache-Control: public, max-age=31536000, immutable`. HTML and JSON
  responses keep `Cache-Control: private, no-store`.

### 5.6 Assets and the document shell

- `noon build` writes one self-contained client module, `client.mjs`,
  containing the compiled client program and only the runtime parts it
  reaches (client store, DOM runtime, `NoonMap`, regex VM, case tables), and
  `app.css`.
- The server serves them at `/_noon/client.<h>.mjs` and `/_noon/app.<h>.css`,
  where `<h>` is the first 16 hex characters of the SHA-256 of the file's
  bytes, computed by the compiler and embedded in `server.mjs`. Other `GET`
  `/_noon/` paths, including the 0.6 paths `/_noon/app.css` and
  `/_noon/client.mjs`, return `404`.
- The SSR document shell is:

  ```html
  <!doctype html><html><head><meta charset="utf-8"><link rel="stylesheet" href="/_noon/app.<h>.css"><script type="module" src="/_noon/client.<h>.mjs"></script></head><body>…markup…<script id="__noon_init" type="application/json">…</script></body></html>
  ```

  The module script is deferred by the browser, so it runs after the init
  payload is parsed, and no second module request follows it.
- The init payload is escaped in one pass (`<`, `>`, `&`, U+2028, U+2029 as
  `\uXXXX`).

---

## 6. Surgical client

### 6.1 View templates, slots, and regions

Each view lowers (Section 1.2 item 7) to a template with these slot kinds:

| Slot | Bound to | Update |
|---|---|---|
| text | one text node | set `data` when the string changes |
| attribute | one attribute | `setAttribute`/`removeAttribute` when the value changes |
| class | `class` | set `className` when the folded class string changes |
| `value` | `Input`/`TextArea` value | set `.value` only when the element's current `.value` differs from the new value |
| `disabled` | the property and attribute | set when the boolean changes |
| region | a conditional range (`when:`, `if`/`elsif`/`else`, `unless`, `case`, postfix `if`/`unless`, a child view with `when:`) | remove the old branch's nodes, create the new branch |
| list | `.each` and `every` | keyed maintenance (Section 6.5) |
| child | a child view call | update the child instance's parameters |
| local | a view-body binding (`blocks = OrderedBlocks(script)`) | recompute; dependents update |

- Every slot records its dependency set: pairs of a source (a table, a derive
  instance, a client tag, a client resource field, the viewer, an action's
  pending state, a view parameter, a local) and the columns or fields it
  reads, from the type-directed read tracking that column pruning uses.
- **Region markers.** In SSR markup, every region and list ends with an empty
  comment `<!---->`, unless it always renders exactly one element. A text
  hole whose previous or next sibling in the template is text (static text
  or another hole) is separated from it by an empty comment. A string with
  interpolation (`"#{a} of #{b}"`) is one text slot. `serializeSimDOM` omits
  comments, so `dom` output and `ssr_parity` are unchanged by markers.
- Static subtrees (no slots, no handlers) get no client code at all.

### 6.2 Adopting the SSR DOM

- On load the client builds its store from the init payload and walks the
  SSR DOM in template order with `firstChild`/`nextSibling`, binding each
  slot to its node and each region and list to its range. It creates no
  elements and changes no attributes; the only writes adoption makes are
  empty text nodes for text holes whose SSR value was empty (the HTML parser
  produces no node for them), and they count in `dom_ops`.
- A structural mismatch (a node of the wrong type or tag where the template
  expects one) means SSR and client disagree, which is a compiler bug. The
  browser client discards the mismatched view instance's nodes and creates
  them; `noon drive` fails the step with
  `` adopt mismatch in `ScriptEditor` at body > main > div:nth-of-type(2) ``.
- `noon drive`'s `connect` parses the SSR body into `SimDOM` and the client
  adopts it, as a browser does. `SimDOM`'s parser follows the HTML parser
  where it changes text: it drops one line feed right after `<textarea>` and
  `<pre>` and turns CR and CRLF into LF in text, so adoption in `noon drive`
  sees what a browser sees (Section 3.8's `TextArea` rule makes the value
  survive).

### 6.3 Delegated events

- `mountRoute` adds one listener per event type to the route root: `click`,
  `input`, `submit`, and `focusin` (which carries `on_focus:`). Adoption and
  creation record each element that has a handler in a node-to-handler map;
  no attribute, id, or per-element listener is added.
- A delegated listener walks from the event target to the root and runs the
  handler of each recorded element on that path for the event type,
  innermost first, as bubbling would. `on_focus:` runs only when the focused
  element is the recorded element itself.
- A handler evaluates against its view instance's current parameters, loop
  row, and locals at dispatch time. Handlers capture only values recoverable
  from the store: view parameters, loop rows (by id), literals, and locals
  computed from those.
- `Form` `on_submit:` prevents the browser's default submission, as in 0.6.

### 6.4 Update protocol

- `ClientStore` publishes changes per source: table row changes
  (`insert`/`update`/`delete` with old and new rows and the changed columns),
  relational derive row changes, compute derive value changes, client tag
  membership changes per id, client resource field changes, viewer changes,
  and pending-action changes. There is no global subscriber.
- Changes accumulate during a batch and are flushed once at the end of the
  batch. A batch is: the synchronous part of one handler run (up to its first
  `await`, and each later synchronous part), the application of one drained
  set of reply frames (Section 6.6), or the application of one snapshot. A
  handler that clears and re-adds a client tag (`select_only`) therefore
  updates each affected element once.
- On flush, each change is dispatched to the slots whose dependency sets it
  intersects, for the affected row instances only (a list row bound to the
  changed id, or the instance-level slot). An update to a column no slot
  reads touches nothing.
- Child instances receive parameter changes the same way: a child slot
  re-evaluates its argument expressions when their dependencies change, and
  the child's dependent slots update. A parameter that only handlers read
  (as `BlockRow`'s `blocks`) is not stored in the child: the handler
  evaluates the parent's argument expression at dispatch, so a change to it
  costs nothing.
- A region whose condition or `case` branch changes removes its old nodes and
  creates the new branch; creating a view instance counts as one render.

### 6.5 Keyed lists and sorted derives

- A list over a relational derive or table rows is keyed by entity id. An
  `insert` change creates one row instance and inserts it before the node of
  its successor in the derive's order; a `delete` removes the row instance's
  nodes; an `update` that changes sort keys moves the existing nodes with one
  `insertBefore` per top-level node of the row instance; an update that does
  not changes only the row's slots.
- Relational derive nodes keep their rows in a sorted array maintained by
  binary search on the derive's total order (sort keys, then `id`): one
  search and one splice per row change, never a full re-sort. Scalar count
  derives keep running counts as in 0.6.
- A list over a computed `[T]` (a compute derive, `.map`, `.filter`,
  `.sort_by`) is keyed by entity id or its `key:` and reconciled against the
  previous keys with the minimum number of moves (longest increasing
  subsequence); unchanged keys keep their nodes.
- Compute derives recompute only when a source they read changes; the
  compiler records their exact sources, so a client tag change does not
  recompute a derive that reads no client tag.

### 6.6 Requests, `run`, `call`, and `navigate`

- Each client has one request queue. Mutations (`run`), server actions
  (`call`), snapshot loads, and navigations go through it in the order
  handlers issue them; at most one request is in flight at a time, so
  replies arrive in the order the server committed them.
- **`run`** enqueues the mutation and returns at once; the handler continues
  without waiting. `run` has no result in handlers, and no handler code
  observes the server's reply.
- **`call`** enqueues the server action and awaits it. It resolves only after
  its reply's frames have been applied: at once when the queue is otherwise
  empty, otherwise when the queue drains (Frames, below). Code after a
  `call` therefore always sees the action's confirmed writes.
  `Name.pending?` is true from enqueue until then.
- **`navigate`** is a queue item: it runs after every request queued before
  it has received its reply, and it discards held frames. In the browser, an
  internal `Link` click is handled by the delegated `click` listener and
  becomes a `navigate` when the queue is not empty. Requests still queued
  when the page unloads for any other reason are lost; persisting them is
  the offline outbox of Spec 0014.
- **Frames.** A reply's frames are applied when the reply arrives if the
  queue is otherwise empty; if more requests are queued, its frames are held
  and every held frame set is applied, in arrival order, in one batch when
  the queue drains. While a mutation is in flight, therefore, the store
  keeps its last confirmed state and the DOM keeps what the user typed; when
  the queue drains, the store reaches the server's state, and `value` slots
  whose element already shows that text write nothing.
- **Frame application.** `u` and `r` apply to the slice instance's row set:
  `u` upserts rows by id, `r` removes ids. `all` replaces the instance's
  rows. The store keeps a row in its table while any slice instance holds
  it, and table and derive changes are computed from the resulting rows. `n`
  sets a count; `viewer` replaces the viewer. `route: "not_found"` mounts the
  route's `not_found` block. `resync` and `session_changed` (after
  `resetAll`) enqueue a snapshot load.
- A snapshot load (connect, `resync`, `session_changed`) diffs per slice into
  changes and flushes once.

### 6.7 Focus, selection, and containment

- No update calls `focus()` or reads `activeElement`, and no update
  rebuilds a node that still exists in the next state, so focus, selection,
  caret position, and IME composition stay on the same node across updates.
  An update that removes the focused element (its row was deleted) lets the
  browser move focus as it does for any removed node.
- The compiler emits no containment properties (`contain`,
  `content-visibility`): paint containment clips overflowing descendants such
  as focus outlines, so placing it would change what is visible.

### 6.8 `SimDOM`

- Nodes keep their identity across updates; `insertBefore` of a connected
  node moves it.
- Every DOM mutation the client runtime performs is counted: element, text,
  and comment creation; insertion and moves; removal; attribute set and
  removal (including `className` and `disabled`); `.value` sets; and text
  `data` sets. Changes the driver makes to simulate the user (`input` setting
  `.value`) are not counted.
- `dispatchEvent` walks the target and its ancestors up to `body` for
  bubbling types (`click`, `input`, `submit`, `focusin`), setting
  `currentTarget` per node; `focus` is dispatched at the target only. The
  drive `focus` command dispatches `focus` and then `focusin`. This walk is
  the minimum delegation needs; capture, `stopPropagation`, microtask
  checkpoints between listeners, `activeElement`, and focusability rules are
  Spec 0009's.
- A drive input command (`click`, `input`, `focus`, `submit`) runs the
  dispatch until every handler has either finished or is suspended on a
  `call` reply. The client's queue is served whenever every handler is
  finished or suspended, and the step ends when the queue is empty and no
  handler can make progress. Under `hold` (Section 7.2), a handler suspended
  on a held reply stays suspended into later steps and resumes at `release`;
  its batches count toward the `release` step.

---

## 7. Deterministic cost counters

### 7.1 `noon plan` additions

- **Header.** After `auth:`, a line `viewer wire: [id, email, display_name]`
  (when `auth` is declared) and `statement table: <n> statements`.
- **Routes.** Each route gains a `statements:` line after its auth gate, and
  each hoisted guard prints its point-check SQL. `read-revocation deps` lists
  the guarded parameter's table plus every table read by guard rules and by
  slice read-policy rules other than the slice's own table (for the
  screenplay example, `/` prints `Membership` and `/scripts/:script` keeps
  `Membership, Screenplay`). Each slice prints `maintenance:` with its class
  (Section 4.2), and policy-filtered slices print the policy join in their
  `sql:` line.

  ```text
  route / -> WorkspaceHome
    auth gate: unauthenticated -> /login
    statements: 4 (viewer 1, transaction 2, slices 1)
    hoisted guards (0):
    read-revocation deps: Membership
    write-policy deps: none
    slices (1):
      1. Screenplay
         sql: SELECT t.id, t.title FROM membership AS p1 JOIN screenplay AS t ON t.id = p1.screenplay WHERE p1.user = ? ORDER BY t.id COLLATE BINARY ASC
         wire: [id, title]
         index: INDEX idx_membership_by_user (seek) + PRIMARY KEY (screenplay.id)
         maintenance: keyed, policy point check; requery on write to Membership
    index warnings: 0
  ```

- **Mutations.** A new `mutations (<n>):` section, sorted by name, lists for
  each mutation its signature, `statements:`, the numbered body statements
  (including cascade `SELECT`s), `args wire:` (each parameter with its wire
  type), `writes:` (tables with the operation and assigned columns), and
  `routes:` (every route slice its writes route to, with the slice's class
  and, on the next line, `frame wire:` with the columns its frames carry), as
  in the Goal's example.
- **Server actions.** Each action entry gains `statements:`, its body
  statements, `args wire:`, `writes:`, and `routes:` lines in the same form.
- **Statement counts.** A count is one of:

  | Form | When |
  |---|---|
  | `9 (viewer 1, envelope 6, body 2)` | every path runs the same statements |
  | `at most 12 (…)` | paths differ and no loop issues statements |
  | `at most 7 + 2*len(items) (…)` | a `.each` over a list parameter issues statements; one term per such loop |
  | `unbounded (loop at app.12pm:41:5)` | a `while` loop, or a loop over a query result, issues statements |

  Counts assume a signed-in request with no session renewal; renewal adds one
  statement, and a public request drops the viewer statement. A route with
  an `authenticated:` gate prints the signed-in redirect cost
  (`statements: 1 (viewer 1)`). Reply construction adds the guard,
  point-check, and re-query statements Section 4.4 lists; `routes:` prints
  each re-query as `+1 statement on write`.
- The plan stays byte-for-byte deterministic and file-split invariant.

### 7.2 `noon drive` counters and assertions

Each drive step (one script line) records, per client:

| Counter | Counts |
|---|---|
| `statements` | statements executed through `Host.sql` while serving this client's requests in the step, including transaction control and the viewer statement |
| `requests` | HTTP requests the client sent in the step |
| `wire_up` / `wire_down` | UTF-8 bytes of request and response bodies (identity encoding) |
| `dom_ops` | `SimDOM` mutations by the client runtime (Section 6.8) |
| `renders` | view instances created or adopted |

New commands:

| Command | Effect |
|---|---|
| `stats <name>` | prints `stats <name>: statements=<n> requests=<n> wire_up=<n> wire_down=<n> dom_ops=<n> renders=<n>` for the previous step |
| `assert <counter> <name> == <n>` / `assert <counter> <name> <= <n>` | checks a counter of the previous step; prints `assert dom_ops alice == 0 -> ok`, or fails the script with `` assert dom_ops alice == 0 failed: dom_ops=3 `` |
| `hold <name>` | holds the replies to the client's requests: the request is served, its reply is not delivered, and later requests wait in the client's queue |
| `release <name>` | delivers held replies in order, ends the hold, and drains the queue |

- `stats` and `assert` read the counters of the most recent step that was not
  itself a `stats`, `assert`, `dom`, `tags`, or `derive_stats` line. The
  `GET` that `assert ssr_parity` makes counts in no step.
- `connect`, `refresh`, `mutate`, and `action` steps count every request
  they make, including followed redirects, so
  `connect alice /scripts/$demo.script` followed by
  `assert statements alice == 6` checks a route load.
- The oracle drive run (Section 3.3) does not change counters.
- A drive script line whose first non-blank character is `#` is a comment,
  as in `.12pm` source; `#` is the only comment form. A line starting with
  `//` fails the script with
  `` line 3: `//` is not a comment: use `#` for line comments ``.

### 7.3 Benchmarks

`bench/run.mjs` (run with `nix develop -c node bench/run.mjs`) builds the
screenplay example, generates a database with 1,000 users, 2,000
screenplays, and one 3,000-block script, and measures SSR and snapshot
requests per second, `GET /` latency, mutation throughput, first-load bytes
(identity, gzip, brotli), and drive steps per second on a keystroke script.
It prints one JSON object. It is not part of `cargo test` or
`nix flake check`, and its numbers are recorded in this spec's Outcome.

---

## 8. Documentation changes

- `docs/language.md`:
  - §1: the comment rule reads exactly "A `#` starts a comment that runs to
    the end of the line." with no mention of other comment forms (the lexer's
    diagnostics for `//` and `/* */` are unchanged).
  - §2: `OrderKey` (key shape, growth, `first`, traps), `Map<K, V>` (copies
    only when shared), `.to_lower`/`.to_upper`/`.trim` (Unicode 17.0
    tables), and `Float.to_s` (ECMAScript number text).
  - §4: derive order inheritance, including join tie-breakers; `run` queues
    and returns; `call` resolves after its frames apply; `navigate` waits for
    earlier requests; one instant per server transaction and per handler run
    for `Instant.now`, `Id.new`, and `stamped` columns.
  - §7: guarded `fill:`/`using:` arithmetic and the `Float` interpolation
    rule.
  - §8: `noon plan` statement counts, wire lines, and maintenance classes;
    Node 22.16 minimum.
- `docs/runtime.md`: Node 22.16 (replacing "Node 22+"); the statement table
  and prepared `Host.sql`; policies as SQL; transaction memory and cascades;
  the mutation statement sequence; argument validation and `bad_request`;
  write routing and reply frames; the wire format; compression, its safety
  properties, hashed assets, and the document shell; adoption, delegated
  events, the request queue, and slot updates; `SimDOM` identity and
  counters; the instant rules.
- `docs/testing.md`: the new drive commands (`stats`, `assert <counter>`,
  `hold`, `release`), `#`-only comment lines in drive scripts, the oracle
  drive run, the differential tests, the `v07_*` suites
  and `tests/drive/v07/`, `bench/run.mjs`, and `primitive_exactness` "in
  Node 22.16+".
- `docs/building.md`: Node 22.16 minimum and the benchmark command.
- `README.md`: claims about surgical DOM updates, statement counts in
  `noon plan`, and compressed, cached assets match what ships; its `noon plan`
  excerpt is regenerated from the current example (the `Membership` index
  changes `schema_version`).
- `tests/COVERAGE.md`: rows for every new test.

---

## 9. Foundational choices vs. deferrable features

### Foundational choices (locked in by Spec 0007)

1. **NIR plus the reference interpreter defines run-time behavior.** Every
   JS emitter prints NIR, compile-time folding of user expressions runs only
   through the interpreter, and number text is ECMAScript
   `Number::toString` as Noon's own definition.
2. **`run` queues and returns; `call` resolves after its frames apply;
   `navigate` waits for earlier requests.** Handler code never observes a
   mutation's reply; a client sends one request at a time, in issue order.
3. **The wire is schema-addressed**: columnar slices and frames in `noon plan`
   column order, byte-exact JSON, ids once, no table tag, no positions or
   ranks; the instance key on every frame.
4. **Write routing is compile-time** and changes are `(row, ±1)` internally;
   every slice has a printed maintenance class, and frames never name a row
   the viewer could not read.
5. **One instant per server transaction and per handler run.**
6. **Derives built on derives inherit upstream order;** `.order` replaces it;
   every order ends with `id` tie-breakers (one per joined row).
7. **`OrderKey` keys use the variable-length integer head**, with `first`
   = `a0`; existing keys remain valid inputs.
8. **Unicode 17.0 Noon-owned case tables and a fixed `trim` set.**
9. **Malformed strings and ill-typed arguments are `400 bad_request`** at the
   trust boundary.
10. **Views have no re-render semantics:** node identity holds across
    updates, handlers evaluate against current instance state, and no update
    moves focus.
11. **`#` is the only comment form;** there are no doc-comment or directive
    comment forms, so `noon drive` cost assertions and any future tooling
    never rely on special comments.

### Deferrable features (not in Spec 0007)

- Stage 2 push of frames to other viewers, shared slice instances, and keyed
  read revocation (Spec 0013).
- Optimistic local apply and rebase, IndexedDB persistence, and offline
  queues (Spec 0014).
- Windowed route slices with `LIMIT`/`OFFSET` pushed into route SQL and window
  maintenance (Spec 0013).
- N reader workers and a group-commit writer; a native server backend
  (Spec 0016+).
- An explicit style property for containment (`content-visibility`).
- Per-route client modules, route-level omission of the client module for
  routes with no handlers, streaming SSR, Early Hints, and compression
  dictionaries.
- Budgets that fail a build when a statement count exceeds a declared limit.
- `noon drive` long-lived daemon, world snapshot and fork, and multi-seed
  runs (Spec 0012).

---

## 10. What this must not preclude

1. **Stage 2 live sync (Spec 0013).** The routing functions are pure,
   per-table, and keyed by instance key, so the same functions route a
   committed change to every subscribed `(slice, key)` instance; frames are
   viewer-independent for `keyed` slices, so one encoding serves N sockets.
   Slices whose contents depend on the viewer are exactly those with a
   policy point check or a policy-filtered re-query, and `noon plan` already
   prints them. `read-revocation deps` lists the tables whose writes can
   revoke access, ready to refine into key paths. Frames rely on the receiver
   holding every earlier frame, so a subscriber that missed frames loads a
   snapshot; per-instance sequence numbers for resuming belong to Spec 0013.
   `hold`/`release` is the start of a steppable delivery queue. Transport
   stays behind `Host.net`.
2. **Stage 3 local-first (Spec 0014).** The client request queue is the
   outbox an offline queue persists; frames are the confirmed changes a
   rebase applies to the confirmed base; mutation bodies are NIR functions a
   client can run against its store with the handler instant; mutation
   footprints are static, so rebase can skip disjoint pending mutations; and
   because `run` never exposed its reply, local apply changes no program's
   meaning.
3. **Multi-core readers.** `Host.sql` stays per-connection and synchronous,
   statements are prepared per connection, transaction memory dies with its
   transaction, mutations read the viewer under the write lock, and route
   loads are read-only transactions that any reader connection can serve;
   session renewal, the one write a route load makes, runs on the writer.
   Nothing assumes one process or one global connection.
4. **A native server backend (Spec 0016+).** NIR names exact operations with
   no JS semantics; rows are positional; the wire bytes, number text, case
   tables, argument validation, and HTML escaping are defined independently
   of Node; SQL is static; and the interpreter, the general policy
   definition, and `noon drive`'s byte outputs are the parity oracle a
   second emitter is tested against. `noon drive` talks to the server
   through the same request handler shape, so it can target an external
   server over HTTP.
5. **Spec 0009's DOM event and focus model.** `SimDOM` keeps node identity
   and a bubbling walk with `currentTarget`, onto which Spec 0009 adds
   capture, `stopPropagation`, microtask checkpoints, `activeElement`, and
   focusability; delegated listeners on the route root are compatible with
   WHATWG dispatch order. With no render-then-restore, focus behavior in
   0009 is defined by the focus model alone. The drive step rule of Section
   6.8 (dispatch runs until every handler finishes or waits on a `call`
   reply, and the queue is served in between) is the rule 0009's request
   FIFO builds on. Element behaviors that move focus on purpose, such as a
   modal dialog opening and returning focus on close, stay free to call
   `focus()`; only updates never do.
6. **Retained server state** (Stage 2 registries, encoded-row caches) stays
   droppable: nothing in 0007 keeps server state beyond a request except
   prepared statement handles and precompressed assets.
7. **Later wire encodings.** Programs, `SimDOM`, and drive outputs never
   depend on the JSON shape of rows, so the frame encoding can change behind
   `schema_version` without a language change.

---

## 11. Implementation slices

Each slice leaves `nix flake check` green, with golden files regenerated and
reviewed in the same slice.

1. **Slice 1 — Counters and correctness batch.**
   - `noon drive` counters, `stats`, and `assert <counter>` over the 0.6
     architecture (statements counted in `Host.sql`, requests and bytes in
     the driver, DOM operations in `SimDOM`, renders as view mount calls);
     the `v07_screenplay_drives` suite test and `tests/drive/v07/`; `#`-only
     comment lines in drive scripts.
   - The instant rules (Section 2.1).
   - Derive order inheritance and join tie-breakers (Section 2.2).
   - `OrderKey` (Section 2.3) in `runtime/core.mjs`, with property tests.
   - Guarded migration arithmetic and the `Float` interpolation diagnostic
     (Section 2.5).
   - Unicode 17.0 case tables, `trim` set, and the table generator
     (Section 2.6).
   - Fatal UTF-8 decoding, route-parameter decoding before the auth gate,
     argument validation, `bad_request` bodies, and lone-surrogate rejection
     (Section 2.7).
   - `noon plan` read-revocation dependencies (Section 7.1).
2. **Slice 2 — NIR and the interpreter.**
   - `src/nir.rs`, `src/nir_lower.rs`, `src/nir_interp.rs`; number
     formatting (Section 1.6); constant folding and the constant-trap
     diagnostic.
   - Pure code (`def`, `client def`, compute and relational derive
     evaluators, constants, styles, mutation and action bodies) emitted from
     NIR with the primitives of Section 1.4; emit-time type inference
     removed.
   - `NoonMap` B-tree storage and the ownership pass (Section 2.4).
   - Differential tests (Section 1.7) except the policy oracle.
3. **Slice 3 — Plan-driven server.**
   - Statement table, prepare-on-first-use positional `Host.sql`, the raw
     path, and the Node 22.16 check in every entry point.
   - Policies as SQL with the nullable viewer bind, residuals, index
     warnings for policy joins, and the test-only oracle drive run with
     `oracle.mjs`.
   - Transaction memory with cascades, the mutation statement sequence with
     the viewer statement under the write lock, route loads with renewal on
     the writer, and server actions (Sections 3.4–3.7).
   - Views lowered to NIR templates; SSR from slice rows with static chunks
     and folded escapes; region markers; the `TextArea` rule and `SimDOM`'s
     parser changes (Sections 3.8, 6.2).
   - `noon plan` statement counts, guard SQL, and mutation and action
     sections with `args wire:`; the screenplay example gains
     `index by_user(user)` on `Membership`.
4. **Slice 4 — Wire.**
   - Byte-exact columnar snapshots and init payloads, including not-found
     payloads (Sections 5.1–5.2); client store decoding by slice number.
   - Compression, hashed asset URLs, one client module, and the document
     shell (Sections 5.5–5.6).
5. **Slice 5 — Write routing and replies.**
   - Change recording, maintenance classes, routing functions with policy
     leave rules, reply frames, stored replies and replays (Section 4);
     `path` in envelopes.
   - Client request queue, non-blocking `run`, `call` resolution, queued
     `navigate`, held frame application per slice instance, and the removal
     of post-mutation and post-action refetches (Section 6.6).
   - `hold`/`release`, the drive input step rule, and `mutate`/`action`
     through the queue; `noon plan` `routes:`, `frame wire:`, and
     `maintenance:` lines.
6. **Slice 6 — Surgical client.**
   - Client adopt, create, and update functions from NIR templates; slot
     dependency dispatch; batching; regions; keyed lists; sorted derive
     arrays; LIS reconciliation; handler-only parameters evaluated at
     dispatch (Sections 6.1–6.5).
   - Delegated events; removal of `__render` and focus restore (Sections
     6.3, 6.7).
   - `SimDOM` identity, bubbling walk, `focusin`, adoption on `connect`, and
     DOM operation counting (Section 6.8); renders counted per instance.
7. **Slice 7 — Benchmarks, docs, and release.**
   - `bench/run.mjs` (Section 7.3).
   - Documentation (Section 8), `tests/COVERAGE.md`, `README.md`.
   - Version `0.7.0` in `Cargo.toml`, `Cargo.lock`, and `noon --version`.

---

## 12. Acceptance criteria

Drive criteria marked `v07/` are `.drive` scripts in `tests/drive/v07/`, run
against `examples/screenplay.12pm` by a new suite test
(`v07_screenplay_drives`), each with its own golden `.out` recording every
printed line. Each starts with the setup lines of `examples/screenplay.drive`
(seed 12, clock 1700000000000, `run_seed DemoScreenplay as demo`, clients
`alice`, `bob`, `anon`). Criteria that need another program name a
`tests/drive/v07_*.12pm` program with its own `.drive` and `.out`, run by
`sim_programs`.

1. **NIR and the interpreter**
   - Number text: the 200,000-value seeded corpus and the edge set format
     identically in the interpreter and in Node's `String(x)`; a program with
     `BIG = "n=#{1e21}"`, `TINY = "#{1e-7}"`, `SMALL = "#{1.5e-7}"`, and
     `MICRO = "#{1e-6}"` emits the string literals `"n=1e+21"`, `"1e-7"`,
     `"1.5e-7"`, and `"0.000001"` in `server.mjs` and `client.mjs`.
   - `tests/fail/v07_const_trap.12pm` (`MAX_PAGES = 10 / 0`) fails
     `noon check` with exactly the diagnostic of Section 1.5.
   - The interpreter-vs-JS differential harness passes on every `def`,
     compute derive, style, and policy rule function in `examples/` and
     `tests/drive/` (5,000 seeded inputs each), and the primitive fast-path
     tests of Section 1.7 pass; the `IntMul` test includes `0 * -5`, whose
     result is `0` under `Object.is`.
   - In the built screenplay bundle: the body of `intMul` in `core.mjs`
     contains no `BigInt`; `server.mjs` and `client.mjs` contain no `deepEq(`
     and no `Array.from` inside `strCmp`; `escapeHtml` contains one
     `replace` call.
2. **Instants**
   - A suite test (`v07_slice1_instants`) runs `UpdateBlockText`,
     `SplitBlock`, and `SignUp` against a host whose clock advances 1 ms on
     every read. `UpdateBlockText` and `SplitBlock` call `Host.clock.now()`
     exactly once per request, and the stored `updated_at` equals the instant
     the update policy image carried. `SignUp`, which suspends for
     `Password.hash` before writing, calls it exactly twice, and the
     session's `created_at`, the `AuditLog.created_at`, and the timestamp
     field of the new `User` id are equal to the second reading.
   - In the built screenplay bundle, `clock.now(` occurs only inside
     `handleRequest`, the server action transaction opener, `__runHandler`,
     `executeSeed`, and `migrateUp`.
3. **Derive order**
   - `v07/derive_order.drive` inserts (with `sql`) three `SceneHeading` blocks
     whose ids sort in the reverse of their `order_key` order; `dom` lists the
     `SceneOutline` buttons in `order_key` order and `assert ssr_parity`
     passes.
   - `noon plan` shows the `Block` slice ordered by `order_key, id`, and the
     built bundle has no sort call in the `Scenes` evaluator.
   - `tests/drive/v07_join_order.12pm` has a `.join` derive with two right
     rows per left row, inserted so that right ids sort opposite to insertion
     order; SSR, the client after `connect`, and the client after a mutation
     that adds a third right row list the tuples by left order, then right
     `id`, and `assert ssr_parity` passes.
4. **`OrderKey`**
   - `OrderKey.first` returns `a0`; the next 61 `after` calls return `a1` …
     `az` (length 2); the 62nd returns `b00`; 2,400 successive calls produce
     strictly increasing keys and end at length 3.
   - The successor of `Zz` is `a0`, of `Yzz` is `Z0`, and of `9` is `A`
     followed by 26 `0`; `before("a0") == "Zz"`; `before("0")` traps
     `InvalidOrderKeyRange`; `after` of `z` followed by 26 `z` returns that key
     followed by `V`; `between("a0", "a1") == "a0V"`.
   - The 100,000-pair property test passes: `between(a, b)` lies strictly
     between `a` and `b` for existing-format and new-format keys,
     `before(b) < b`, `after(a) > a`, and `between` traps
     `InvalidOrderKeyRange` exactly for `a >= b` and for `b` equal to `a`
     followed by `0`s.
   - The interpreter and `runtime/core.mjs` return identical keys on the same
     corpus.
5. **`NoonMap`**
   - A `def` that builds a 1,000-entry map in a loop, passing the map to a
     `def` that only reads it on every iteration, performs 0 copies
     (`NoonMap.copies`); `m2 = m1` then `m2.set(k, v)` with `m1` used later
     performs exactly 1 copy and leaves `m1` unchanged.
   - Inserting 100,000 keys in seeded random order makes at most
     `100,000 × 2 × ⌈log₂ 100,000⌉` comparisons (`NoonMap.comparisons`), and
     `.keys`, `.values`, `.entries`, and wire encoding of the result make none.
6. **Migration arithmetic**
   - In `v07_slice1_migration_guards`, a migration with
     `add_column Item, ratio: Int, fill: row.a / row.b` over rows where one
     row has `b = 0` makes `noon migrate up` exit 1 with
     `` error: migration `0002_add_ratio` aborted: `DivByZero` in `fill:` for `Item.ratio` (row `<id>`) ``,
     leaves `noon migrate status` showing `0002` pending, and leaves the table
     unchanged; `noon drive`'s `migrate_to 0002` prints
     `migrate_to 0002 -> aborted (DivByZero in fill: for Item.ratio)`.
   - The same test aborts with `IntOverflow` for `fill: row.a * row.a` with
     `a = 9007199254740991` and for `fill: row.a * row.b` with
     `a = 4503599627370496` and `b = -2048` (product −2⁶³, where the guard
     itself must not raise an SQLite error); with `NonFiniteFloat` for a
     `Float` product that overflows and for `fill: row.x / row.y` with
     `y = 0.0`; and stores `0.0` (not `-0.0`) for `fill: row.x * -1.0` with
     `x = 0.0`.
   - `tests/fail/v07_migration_float_text.12pm` fails with the diagnostic of
     Section 2.5.
7. **Case mapping and `trim`**
   - In both the interpreter and the runtime: `"ǅ".to_lower == "ǆ"`,
     `"ß".to_upper == "SS"`, `"ΑΣ".to_lower == "ας"`, `"Σ".to_lower == "σ"`,
     `"ΑΣ.".to_lower == "ας."`, `"ΑΣΑ".to_lower == "ασα"`, and U+16EA0
     lowercases to U+16EBB (assigned in Unicode 17.0). `.trim` removes
     U+FEFF, U+3000, and U+2028 from both ends of a string read from a seeded
     row and keeps U+0085.
   - An exhaustive test over every Unicode scalar value finds
     `.to_lower`/`.to_upper` equal in the interpreter, the runtime table, and
     the pinned Node (`process.versions.unicode` is `17.0`; the test fails if
     it is not).
   - A program that never calls `.to_lower` or `.to_upper` emits no case
     table, and the screenplay `client.mjs` has none; no emitted module
     contains `toLowerCase`, `toUpperCase`, or `.trim()`.
8. **Trust boundary**
   - `v07/boundary.drive`:
     `mutate alice UpdateBlockText {"block":"$demo.b2","text":"\ud800"}`
     prints `mutate alice UpdateBlockText -> bad_request`, and the next
     `mutate alice UpdateBlockText {"block":"$demo.b2","text":"ok"}` (the
     next `mutation_id`) prints `-> ok`;
     `action anon SignUp {"email":"\udc00@x.com","display_name":"x","password":"long-enough"}`
     prints `-> bad_request`; `connect anon /scripts/%ED%A0%80` and
     `connect anon /scripts/%zz` print `-> bad_request` (not a redirect to
     `/login`).
   - Suite test (`v07_slice1_boundary`): a request body containing the raw
     bytes `ED A0 80` inside a JSON string returns `400`
     `{"status":"bad_request"}`; `"offset":"3"` for an `Int`, an extra
     argument key, a missing argument key, and `"path":"scripts"` each return
     `400` `{"status":"bad_request"}`; invalid JSON returns the same body.
9. **Policies as SQL and statement counts**
   - `examples/screenplay.plan` (golden) shows: `statements: 4` for `/`,
     `statements: 6` for `/scripts/:script`, `statements: 1 (viewer 1)` for
     `/login` and `/signup`; `read-revocation deps: Membership` for `/` and
     `Membership, Screenplay` for `/scripts/:script`; the policy-joined
     `Screenplay` slice SQL; guard SQL; `statement table:`; and a
     `mutations (3):` section with `UpdateBlockText` 9, `SplitBlock` 10, and
     `ArchiveScreenplay` 9 statements, their numbered body statements,
     `args wire:` lines (`[block: Id<Block>, text: String]` for
     `UpdateBlockText`), and `frame wire:` lines
     (`[id, order_key, kind, text]` for slice 2 of `/scripts/:script`).
   - `v07/counts.drive`: `connect alice /scripts/$demo.script` then
     `assert statements alice == 6`; the `UpdateBlockText` keystroke step
     `assert statements alice == 9`; the `SplitBlock` click
     `assert statements alice == 10`; the archive click
     `assert statements alice == 9`; `advance 1296000001` (past the renewal
     threshold) then `connect alice /` and `assert statements alice == 5`.
   - A suite test records the statement log of one `UpdateBlockText`
     request: it begins with `BEGIN IMMEDIATE`, then the viewer statement.
   - `tests/drive/v07_policy_join.12pm` loads `/` for a viewer who belongs
     to 2 screenplays, with 3 and then 200 screenplays in the database
     (added with `sql`): `assert statements alice == 4` both times, and the
     same two screenplays are listed; a public client's route load uses the
     same `StmtId` for the slice as the signed-in one (one entry in
     `statement table:`).
   - `tests/drive/v07_cascade.12pm`: a mutation despawns a scope with three
     child rows while the writer is on a route with a policy-filtered slice
     of the child table; `noon plan` prints the cascade `SELECT` among its
     body statements and its count; the reply's frame for that slice has `r`
     with the three ids; `assert statements` matches the plan.
   - Every drive test passes under the oracle drive run with output
     identical to its golden file; `noon drive --oracle` is rejected as an
     unknown option, and a release build's `noon` binary contains no
     `oracle.mjs` emitter.
   - A policy join with no supporting index prints the `index warnings`
     entry of Section 3.3 (`tests/plan/v07_policy_index.12pm`).
   - The built `server.mjs` contains no `sql.raw`, and a counting host shows
     each statement prepared on first use and once per connection, including
     after `migrate_to` to an intermediate version.
10. **Wire**
    - The snapshot body of `/scripts/$demo.script` for `alice` matches the
      golden `tests/wire/screenplay_script.json`, has no `__noon_table`, and
      lists each id once; the SSR init payload of a not-found
      `/scripts/<unknown id>` matches `tests/wire/screenplay_not_found.json`.
    - The `UpdateBlockText` keystroke step's response body is exactly the
      JSON of Section 5.3, and `assert wire_down alice == 173` passes.
    - A wire test encodes a string containing U+0000, U+0008, U+001F, `"`,
      `\`, `/`, and `é` to exactly
      `"\u0000\b\u001f\"\\/é"`.
    - In `live_http_server_smoke`: an SSR response requested with
      `Accept-Encoding: br` has `Content-Encoding: br` and decompresses to the
      identity body; `gzip` likewise; `*` selects `br`; a request without
      `Accept-Encoding` gets identity bytes; responses under 1,024 bytes are
      uncompressed; the HTML references `/_noon/client.<16 hex>.mjs` and
      `/_noon/app.<16 hex>.css` once each and has exactly one module script;
      both assets return `Cache-Control: public, max-age=31536000, immutable`;
      `GET /_noon/client.mjs` and `GET /_noon/app.css` return `404`.
11. **Row deltas, no refetch**
    - `v07/replies.drive`: the keystroke step `assert requests alice == 1`;
      the archive click `assert requests alice == 1`, and `dom alice` shows
      the `Archived` badge, the disabled `Archive` button, disabled
      textareas, and no `Split` buttons, with `assert ssr_parity alice`
      passing.
    - A suite test captures the `CreateScreenplay` reply for a writer on `/`:
      it carries `{"s":1,"k":null,"all":[…]}` with the new screenplay, and
      the client sends no snapshot request for it.
    - Routing-function unit tests: an image pair with different `_scope`
      values yields `leave` for the old key and `enter` for the new key; a
      pair whose new image fails the slice's pushed predicate yields
      `leave`; a delete yields `leave` carrying the old image's key.
    - The `SplitBlock` reply carries only the new block in `u` (the split
      block's projected columns are unchanged when the split is at the end
      of its text).
    - `tests/drive/v07_policy_frames.12pm`: a server action deletes, under
      server authority, a screenplay the viewer cannot read while the viewer
      is on the policy-filtered list route; the reply carries no `r` entry
      with that id. An action that writes a synced row and returns `Err(…)`
      carries that row's frame. A mutation whose routed row makes a residual
      read policy trap returns the trap's error reply and commits nothing.
      A mutation that updates the viewer's own row, then writes a row whose
      policy reads that viewer column, is allowed or denied by the new value.
    - `v07/replies.drive`: `mutate alice UpdateBlockText … mutation_id=<last>`
      prints `ok (idempotent)`, `assert requests alice == 2` (the replay and
      one snapshot request), and the stored reply's `result` is kept.
    - `action alice Logout` resets the store and loads a snapshot, as in 0.6.
    - A client-store unit test: two slice instances of one table holding the
      same row; an `r` frame for one instance keeps the row in the table and
      in the other instance.
12. **Surgical client and focus**
    - `v07/client.drive`: `connect alice /scripts/$demo.script`:
      `assert dom_ops alice == 0` and `assert renders alice == 6`.
    - `focus alice textarea[aria-label="Block $demo.b2"]` with nothing
      selected: `assert renders alice == 0`, `assert dom_ops alice == 1`.
      Then `focus alice textarea[aria-label="Block $demo.b1"]`:
      `assert renders alice == 0`, `assert dom_ops alice == 3` (b2's article
      class, b1's article class, b1's outline button class), and
      `tags alice Selected` prints b1's id only.
    - The built `client.mjs` contains no `.focus(` and no `activeElement`.
    - The keystroke step: `assert renders alice == 0`,
      `assert dom_ops alice == 0`.
    - The `SplitBlock` click: `assert renders alice == 1`; its golden `stats`
      line shows exactly the new row's creation plus one text update in
      `ScriptStats`.
    - `derive_stats alice OrderedBlocks` after the keystroke prints
      `recomputations=1 deltas=1`, and `Scenes` prints
      `recomputations=0 deltas=0`.
    - `v07/textarea.drive`: after `sql` sets a block's text to
      `"\nINT. NIGHT"`, `connect alice /scripts/$demo.script` gives
      `assert dom_ops alice == 0`, `dom alice` shows the value with its
      leading line feed, and a keystroke step's request carries the full text
      with the line feed.
    - `tests/drive/v07_adopt_text.12pm`: a view with static text next to a
      text hole and two adjacent text holes in one element adopts with
      `assert dom_ops c == 0`, and changing the hole's source updates only
      its text node (`assert dom_ops c == 1`).
    - Every existing drive test passes with its `dom` and `ssr_parity`
      outputs unchanged except for `OrderKey` values, orders changed by
      Section 2.2, and lines this spec adds; the Outcome lists every changed
      golden line.
13. **Requests during in-flight replies**
    - `v07/hold.drive`:

      ```text
      hold alice
      input alice textarea[aria-label="Block $demo.b2"] "S"
      assert requests alice == 1
      input alice textarea[aria-label="Block $demo.b2"] "Su"
      assert requests alice == 0
      input alice textarea[aria-label="Block $demo.b2"] "Sun"
      release alice
      assert requests alice == 2
      assert dom_ops alice == 0
      dom alice
      assert ssr_parity alice
      ```

      `dom alice` shows the textarea with `value="Sun"`, and a fresh SSR of
      the route shows the same text.
    - `v07/hold_call.drive`: `connect anon /login`, fill the form,
      `hold anon`, `click anon button[type="submit"]`,
      `assert requests anon == 1`, `release anon`; `dom anon` shows
      `WorkspaceHome` and the `release` step's `stats` line is golden.
    - `tests/drive/v07_queue.12pm`: under `hold`, a keystroke mutation, then
      a click on a handler that does `run` then `navigate`, then `release`:
      the database holds both writes, and the new route's snapshot request
      is the last request of the step. A handler that does `call` and then
      copies a derive's count into a client resource, while a keystroke
      mutation is queued behind it, shows the count including the action's
      write after `release`.
14. **Comments**
    - `docs/language.md` describes comments with exactly the sentence "A `#`
      starts a comment that runs to the end of the line." and mentions no
      other comment form; `tests/fail/lex_slash_comment.12pm` still produces
      its golden diagnostic unchanged.
    - `docs/testing.md` states that drive scripts take `#` comment lines
      only; `tests/drive/v07_drive_slash_comment.12pm`, whose `.drive` has a
      `// note` line 3, fails with exactly
      `` line 3: `//` is not a comment: use `#` for line comments ``.
15. **Determinism and release**
    - `build_determinism` passes on the new outputs; file-split invariance
      (`v06_slice1_*`) still holds for `noon plan` with the new sections.
    - A unit test of the Node version check rejects `v22.12.0` with exactly
      the diagnostic of Section 3.1 and accepts `v22.16.0`; each of `run.mjs`,
      `drive_entry.mjs`, `seed_entry.mjs`, and `migrate_entry.mjs` calls it
      before any other work.
    - `nix develop -c node bench/run.mjs` completes and prints one JSON
      object with keys `ssr_rps`, `snapshot_rps`, `home_ms`, `mutation_rps`,
      `first_load_bytes`, and `drive_steps_per_s`; it is not run by
      `cargo test` or `nix flake check`.
    - `noon --version` prints `noon 0.7.0`, and the documentation changes of
      Section 8 are present.

---

## Outcome

Implemented in `0.7.0`:

- **NIR, the interpreter, and number text (`src/nir.rs`, `src/nir_lower.rs`, `src/nir_interp.rs`, `src/nir_own.rs`, `src/num_fmt.rs`, `src/emit/nir_js.rs`, `src/emit/harness.rs`):**
  The checker records every expression's type (`TirProgram::expr_types`) and
  emit-time inference is gone. `def`s, `client def`s, compute and relational
  derive evaluators, constants, styles, mutation, action, seed, query, and
  predicate bodies, policy rules, routing functions, and view templates are
  NIR, folded by the interpreter (100,000-step budget, constant-trap
  diagnostic) and printed with the type-specialized primitives of Section
  1.4; ECMAScript number text is generated in Rust; the ownership pass
  covers maps and lists; the test-only harness compares the interpreter with
  the emitted JS on 114 functions × 5,000 inputs.
- **Correctness fixes (`src/rir.rs`, `src/order_key.rs`, `src/case_map.rs`, `src/case_tables.rs`, `tools/gen_case_tables.rs`, `src/migrate/fold.rs`, `runtime/core.mjs`, `runtime/migrator.mjs`):**
  One instant per transaction and per handler run; derive order inheritance
  and join tie-breakers; logarithmic `OrderKey`; `NoonMap` as an order-32
  B-tree with copy and comparison counters; guarded migration arithmetic and
  the `Float` interpolation diagnostic; Unicode 17.0 case tables and the
  fixed `.trim` set; fatal UTF-8 decoding, typed argument validation, and
  `bad_request` at the trust boundary.
- **Plan-driven server (`src/emit/server.rs`, `src/emit/stmts.rs`, `src/policy_sql.rs`, `src/emit/ssr.rs`, `src/nir_view.rs`, `src/emit/oracle.rs`, `src/plan.rs`, `runtime/server_host.mjs`):**
  The statement table (`__STMTS`, 48 statements for the screenplay),
  prepare-on-first-use positional `Host.sql` with a raw path, the Node 22.16
  check in every entry module, policies as SQL with joins, point checks,
  and residuals, transaction memory with cascades, the fixed mutation
  sequence with the viewer statement under the write lock, SSR from slice
  rows through static chunks, the test-only oracle drive run (every SQL
  policy decision against the general definition, and every relational
  derive's incremental rows against a full re-evaluation and the server's
  slice plus evaluator after each step), and `noon plan` statement counts, guard SQL, and mutation and action sections. The
  screenplay example gains `index by_user(user)` on `Membership`.
- **Wire, routing, and replies (`src/emit/wire.rs`, `src/routing.rs`, `src/emit/reply.rs`, `src/emit/reply.js`, `src/emit/link.rs`):**
  Columnar snapshots and init payloads, maintenance classes, NIR routing
  functions, reply frames with stored replies and replays, `path` in
  envelopes, `Accept-Encoding` compression, content-hashed immutable assets,
  one linked self-contained `client.mjs`, and the document shell.
- **Surgical client (`src/emit/view.rs`, `runtime/client_view.mjs`, `runtime/client_store.mjs`, `runtime/sim_dom.mjs`, `runtime/driver.mjs`):**
  Adoption of the SSR DOM, per-batch slot dispatch, regions, keyed lists
  with LIS moves, binary-search sorted derive arrays, delegated events, the
  client request queue with `run`/`call`/`navigate` and held frames, `SimDOM`
  identity, bubbling, and `focusin`, and the `noon drive` counters, `stats`,
  `assert <counter>`, `hold`, `release`, `reply`, and `#`-only comments.

**Measured counts** (`examples/screenplay.plan`, `tests/drive/v07/`):

- Route loads: `/` 4 statements, `/scripts/:script` 6, `/login` and
  `/signup` 1 signed in (0 without a session), and 5 for a load past the
  renewal threshold.
- Mutations: `UpdateBlockText` 9, `SplitBlock` 10, `ArchiveScreenplay` 9.
- Server actions: `SignUp` at most 9, `Login` at most 8, `ChangePassword` at
  most 9, `CreateScreenplay` at most 6, `Logout` 4 (each driven path runs
  within its bound).
- The `UpdateBlockText` keystroke: 9 statements, 1 request, 256 bytes up, 173
  bytes down, 0 renders, 0 DOM operations; `OrderedBlocks`
  `recomputations=1 deltas=1`, `Scenes` `recomputations=0 deltas=0`.
- `connect alice /scripts/$demo.script`: 0 DOM operations, 6 renders. Focus
  with nothing selected: 1 DOM operation; focus on another block: 3. The
  `SplitBlock` click: 1 render, 17 DOM operations (the new row's 16 plus one
  `ScriptStats` text). The archive click: 1 request, 10 DOM operations.
- Clock reads: `UpdateBlockText` and `SplitBlock` 1 per request, `SignUp` 2.

**Deviations from the text above:**

- **Strings never contain U+0000.** `node:sqlite` reads a `TEXT` value only
  up to its first NUL (the stored bytes stay intact), and SQLite's text
  functions stop there too, so a string with a NUL would not round-trip
  through the database. The trust boundary rejects U+0000 in every argument
  string at any depth, in `client_id`, and in decoded route parameters
  (`bad_request`), and a NUL byte in source is a compile error
  (`` source contains a NUL character ``, `tests/fail/v07_nul_in_source`).
  `docs/language.md` states that a `String` never contains U+0000; the wire
  test encodes U+0000 through the encoder directly.
- **Instants.** A server action that suspends reads the clock a second time
  at its first use of the instant after the suspension, and at the latest
  when its transaction opens. `SignUp` computes `Id.new` after
  `Password.hash` and before its first write, and criterion 2 requires that
  id to carry the second reading; the read count stays two. `noon migrate
  baseline` reads the clock once in its own entry point.
- **Migration case mapping and `trim`.** `.to_lower`, `.to_upper`, and
  `.trim` in `fill:`/`using:` lower to `noon_lower(x)`, `noon_upper(x)`, and
  `noon_trim(x)`, deterministic direct-only SQLite functions that `migrateUp`
  registers from the Noon case table and `.trim` set (SQLite's `lower()` and
  `trim()` map ASCII and spaces only). The table travels in `server.mjs` as
  `migrationCaseTable`, only when a migration calls case mapping, because
  `noon run`, `seed`, `drive`, and `migrate` all apply migrations through it.
- **Migration guards** also cover `Float.to_i` (`IntOverflow`) and carry the
  branch and short-circuit conditions of the row's path, so an operation
  Noon would not evaluate does not trap. Components and tags key the guard
  query by `entity_id`. The trap line uses the `error:` prefix while other
  migrate errors keep `noon:`. `noon drive`'s `migrate_to` also runs after an
  earlier `migrate_to` (forward only), so a script can insert rows at `0001`
  and then abort `0002`. SQLite already stores a whole-number `REAL` `-0.0`
  as `0` in a `STRICT` column, so criterion 6's stored-`0.0` check passes
  with or without the `+ 0.0` wrap; the wrap still matters for a value read
  back within the same expression.
- **Case tables** read `DerivedCoreProperties.txt` (`Cased`,
  `Case_Ignorable`) as a third input for `Final_Sigma`, which treats a
  character that is both cased and case-ignorable as ignorable, as ICU and
  Node do.
- **Argument validation** is one emitted `__checkVal` over per-parameter
  type descriptors instead of a generated validator per type, with the
  behavior of Section 2.7. Structs and payload enum variants require exact
  key sets like `args`; an unknown mutation name is `400 bad_request`; a
  server action envelope requires `args`.
- **NIR fragments.** View holes and bindings, event handlers, relational
  stage closures, route-load residuals, seed parameter defaults, and
  backfill bodies lower to NIR at their emission site from the emitter's
  variables in scope, rather than being stored as program functions. The
  client's incremental derive maintenance (`matches`, `compare`, counts) is
  runtime template code with NIR-printed closures; full recomputation and
  server evaluation run the NIR evaluator.
- **Primitives.** `IntAdd` and `IntSub` always carry the range check.
  Folding inlines scalar constants; a composite constant stays a reference
  to its folded value. Parameterized style class tables fold up to 4,096
  entries; a larger parameter product keeps the style function.
- **Ownership** works per allocation site with shallow copies: it can copy
  where no copy is needed, never the reverse. Row-write arguments are
  evaluated once, `[T]` aliasing has value semantics in JS as in the
  interpreter, and `Float` arithmetic traps `NonFiniteFloat` in every module.
- **Policy answers** are reused by static subject (a parameter, a `get!`
  local, an inserted id, or the scope of one); a write to another row
  fetches it with one fused statement. A rule atom outside SQL is a residual
  when it reads only the subject row, the viewer, literals, value methods,
  and `def`s that read no table, for scope, entity, and tag own rules;
  component own rules, policy-filtered count slices, tag and component
  presence with such rules, and residuals that read another row use the
  general row-at-a-time definition. Component writes in mutations check the
  general component policy. `query` and `derive` calls evaluated inside
  server actions keep the 0.6 behavior and apply no read policy.
- **Viewer columns** come from a type-directed read analysis, so a column
  read from any user row is selected by the viewer statement; when a
  mutation or action result can carry a user row, every non-`server` column
  is selected.
- **Replays.** `idempotent`, `already_applied`, and `out_of_order` replies
  `COMMIT` the envelope transaction, keeping a session renewal. A trap in a
  body or in reply construction rolls back everything and answers HTTP `500`
  `{"status":"error","message":"<trap>"}`. Action replies omit
  `session_changed` unless it is `true`.
- **Statement counts** charge a transaction opened inside a loop per
  iteration, ignore failure exits (`denied`, `not_found`), and exclude reply
  construction, whose re-queries `routes:` prints as `+1 statement on
  write`. The fused-fetch SQL has `LIMIT 1` inside each `EXISTS`, the
  Section 3.3 form that the Goal's example omits, and `/scripts/:script`
  prints the breakdown `(viewer 1, transaction 2, guards 1, slices 2)`.
- **Routing and replies.** A re-query caused by a write to another table
  carries key `null` (every instance of the slice). Routing functions take
  the route's parameter values when a pushed predicate reads them; a
  predicate atom routing cannot evaluate (a query parameter, a non-scalar
  constant) counts as true. Reply guards are re-checked when a table their
  memoized answer reads was written since, instead of on any write to a
  read-revocation dependency. An old-image presence flag the transaction
  does not know makes routing re-read the row with the slice's statement
  restricted to `t.id = ?`. Cascade `SELECT`s of `server` child tables run
  and are counted but record no change. `tests/drive/v07_cascade` uses a card
  read policy over the card's own columns, so its frame is the `r` of
  criterion 9 rather than the re-query a policy reading `Board` gets.
- **Wire.** The `wire:` tuple lists `has_<Component>` before each joined
  component's columns, and component columns are `null` when the component
  is absent (the 0.6 snapshot sent hidden component values).
- **`Accept-Encoding` `*`** covers only codings the header does not list
  (RFC 9110), so `br;q=0, *` selects `gzip`. `Vary: Accept-Encoding` is sent
  on every response of at least 1,024 bytes, compressed or not.
- **SSR** separates a text hole from a region, list, or child that may start
  or end with text, and repeats the separator in a list whose body starts
  and ends with text, so no two text slots merge (a superset of Section
  6.1's rule). SSR folds only client tags and pending actions; resource
  defaults are read at run time. Derive sort elision is decided per derive
  across all routes.
- **View template emission.** Each view prints as a template table
  (`__V.<View>`: static markup runs, slots with an evaluation function and
  dependency list, ranges with subtree summaries) that one runtime walker in
  `runtime/client_view.mjs` adopts, creates, and updates, instead of three
  printed functions per view; static subtrees are markup data only.
- **Client.** An adoption mismatch in the browser recreates the whole route,
  since the mismatched instance's extent is unknown. The store publishes
  per-source change keys, client tag ids, and in-place-changed derive
  arrays, and changed columns are computed where a binding, child
  parameter, or list row receives a new image. A list of non-row values
  without `key:` is keyed by position. `Name.pending?` publishes a change
  only when it turns on or off. Slice instances are keyed by slice number (a
  client holds one route). Relational derive arrays change in place, so a
  value a handler read before `call` holds the current rows after it. A
  queued snapshot load is skipped when a navigation is queued behind it, and
  `call` resolves at once when nothing else is queued at its reply's
  arrival. The drive host queues `navigate` for every internal `Link` click.
- **Containment removal** (Section 6.7) drops one atomic class from each
  program that had a list, which renumbers the classes after it (see
  below); the screenplay stylesheet goes from 92 rules and 3,339 bytes to 91
  and 3,277.
- **`noon drive`** prints the `//` comment error after the CLI prefix every
  runtime error carries: `` noon: line 3: `//` is not a comment: use `#` for
  line comments ``. It adds `reply <client>`, an inspection line that
  `stats` and `assert` skip like `dom`. `v07/counts.drive` checks the
  mutation counts on the route (the keystroke 9, the `SplitBlock` click 10,
  the archive click 9) and also through `mutate` from a second client of
  the same user, `writer`, which is on no route (`UpdateBlockText` 9,
  `SplitBlock` 10).
- **`noon run` server lifetime.** The Node server that `noon run` starts
  watches its parent and exits within half a second of `noon` ending, however
  it ends, removing its temporary bundle, so no server outlives the command
  (`v07_noon_run_leaves_no_orphan_server`).

**Changed goldens.** Every golden under `tests/drive/v07/`,
`tests/drive/v07_*`, `tests/plan/v07_*`, `tests/fail/v07_*`, and
`tests/wire/` is new. The goldens that existed before changed only as
follows:

- **`OrderKey` values:** no golden line. `tests/drive/v03_cleanup.drive`
  seeds its key as `'b'` instead of `'W'`, so it still sorts after
  `OrderKey.first` (`a0`) and its golden is unchanged.
- **Derive order (Section 2.2):** no golden line.
- **Classes** (containment removal, Section 6.7): 60 `dom` lines in six
  goldens change only in their `class` attribute. In each, class `n<k>`, the
  `content-visibility` rule, is dropped where a list container carried it,
  and every `n<i>` with `i > k` becomes `n<i-1>`; a `class` attribute left
  empty is omitted (`<main class="n0">` becomes `<main>`):
  `examples/screenplay.out` (23 lines, k = 23),
  `tests/drive/every_and_combinators.out` (18, k = 3),
  `tests/drive/idempotency_and_savepoint.out` (1, k = 1),
  `tests/drive/reactivity_and_ssr.out` (5, k = 4),
  `tests/drive/v04_auth_and_actions.out` (10, k = 0), and
  `tests/drive/v06_def_component_reads.out` (3, k = 0). Text, attributes
  other than `class`, element structure, and every `ssr_parity` line are
  unchanged.
- **CSS budget lines** (containment removal): `examples/screenplay.plan`
  `css: 92 atomic rules, 3339 bytes` → `91, 3277`;
  `tests/plan/index_warning.plan` `2, 301` → `1, 240`;
  `tests/plan/screenplay_plan.plan` `27, 1349` → `26, 1287`.
- **Lines this spec adds to `noon plan`:** `viewer wire:`, `statement table:`,
  `statements:`, guard `sql:`, `maintenance:`, and the server action
  `statements:`/`body:`/`args wire:`/`writes:`/`routes:` and `mutations (3):`
  sections, in `examples/screenplay.plan`, `tests/plan/index_warning.plan`,
  `tests/plan/screenplay_plan.plan`, and
  `tests/plan/v06_pushdown_pruning_and_count.plan`.
- **Other changed lines:**
  - `examples/screenplay.plan` `schema_version: a2c9ad12bcb610fc` →
    `05cd4028eaaf7937` (the `Membership` index).
  - `examples/screenplay.plan` `/` `read-revocation deps: none` →
    `Membership` (Section 7.1).
  - `examples/screenplay.plan` `/` slice `sql:` → the policy join form and
    `index: PRIMARY KEY (screenplay.id)` →
    `INDEX idx_membership_by_user (seek) + PRIMARY KEY (screenplay.id)`.
  - `tests/plan/v06_pushdown_pruning_and_count.plan` slice 2 `sql: SELECT
    t.id FROM private_note AS t` → `SELECT COUNT(*) AS count FROM
    private_note AS t WHERE ? IS NOT NULL AND t.owner = ?` (the
    policy-filtered count as one statement).
  - `tests/plan/v06_pushdown_pruning_and_count.plan` slice `Task + Details +
    Flagged` `wire:` gains `has_Details` before `Details.summary`.

**Benchmarks:** `nix develop -c node bench/run.mjs` on an idle machine,
with 1,000 users, 2,000 screenplays, and one 3,000-block script; medians of
three 3-second rounds with 8 keep-alive clients:

```json
{"ssr_rps":387.8,"snapshot_rps":738.2,"home_ms":0.16,"mutation_rps":19846.2,"first_load_bytes":{"identity":{"html":1262263,"client":112241,"css":3277,"total":1377781},"gzip":{"html":210778,"client":25664,"css":1219,"total":237661},"brotli":{"html":142545,"client":22429,"css":1018,"total":165992}},"drive_steps_per_s":908.3}
```

**Acceptance criteria:** criteria 1–15 hold, each checked by the tests
`tests/COVERAGE.md` maps to it, with the deviations listed above. In
particular: the replay of a mutation that returns a value keeps its `result`
(`tests/drive/v07_replay_result`); public and signed-in loads of a
policy-joined route share one statement-table entry
(`v07_policy_join_one_statement`); `build_determinism` compares every file
of two builds; a count is exact only when every path runs the same
statements (otherwise `at most`); and a release `noon` binary contains no
oracle code.
