# Testing Noon

Noon verifies the compiler and runtime through unit tests and golden program
suites run via `cargo test` and `nix flake check`.

## Suites

- **Unit tests (`src/`):** Lexer casing/effect suffixes, parser grammar,
  parser-level newline handling, and foreign-idiom hints, diagnostic rendering,
  SHA-256, linear-time PikeVM regex
  compilation, full screenplay semantic checking, and NIR constant folding,
  constant traps, and strict number parsing in the interpreter. Two unit tests
  compare the compiler's Rust implementations with Node in one `node` run each:
  number text (`num_fmt`) against `String(x)` on the edge set (powers of ten
  from 1e-7 to 1e21 and their neighbors, subnormals, `Number.MAX_VALUE`,
  `Number.MIN_VALUE`, 2^53 ± 1, and their negations) and 200,000 seeded random
  finite values, passed as hex bit patterns; and `OrderKey` (`order_key`)
  against `runtime/core.mjs` on the 100,000 seeded key pairs of
  `v07_order_key`, comparing `after`, `before`, and `between` in both orders,
  including trap names.
- **`tests/fail/` (`NAME.noon` + `NAME.err`):** Exact `noon check` diagnostic
  output for trust-boundary leaks, server-action confinement and `reveals`
  errors, missing policies, mutation purity rules, query/derive cycles, N+1
  checks, HTML5 nesting, display modes, styling errors, constants that always
  trap, migration `fill`/`using` text that cannot lower exactly, a NUL byte in
  source, removed `0.8` syntax teaching hints (`tests/fail/v09_*`), and type
  errors. A `NAME/migrations/` directory, when present, is passed as
  `--migrations`.
- **`tests/plan/` & `examples/` (`NAME.noon` + `NAME.plan`):** Exact `noon plan`
  output and byte-for-byte determinism checks. A drive program with a
  `NAME.plan` under `tests/drive/` has its plan checked the same way.
- **`tests/drive/` & `examples/` (`NAME.noon` + `NAME.drive` + `NAME.out`):**
  Deterministic single-process multi-client simulations (also run by
  `checks.sim` inside the Nix build sandbox). A program with a `NAME.err`
  instead of a `NAME.out` is an expected failure: `noon drive` must exit
  nonzero with exactly that stderr.
- **`v07_screenplay_drives` (`tests/drive/v07/NAME.drive` + `NAME.out`):**
  Runs every script in `tests/drive/v07/` against `examples/screenplay.noon`
  and compares stdout to its `NAME.out`. Each script starts with the setup
  lines of `examples/screenplay.drive`.
- **`v07_wire_snapshots` (`tests/wire/NAME.json`):** Against
  `examples/screenplay.noon` with the `DemoScreenplay` seed,
  `screenplay_script.json` is the exact snapshot body of
  `/scripts/$demo.script` for `alice` and `screenplay_not_found.json` the
  exact SSR init payload of `/scripts/00000000-0000-0000-0000-000000000000`.
  The test also checks that the snapshot has no `__noon_table` and lists
  each row id once, that the SSR init payload of the same route equals the
  snapshot body, that `ClientStore.applyWireSnapshot` builds the stored rows
  and viewer from the columns, that a not-found snapshot is
  `{"status":"not_found"}`, that every UTF-16 code unit outside the
  surrogates encodes as the wire's string rule says, and that a string with
  U+0000, U+0008, U+001F, `"`, `\`, `/`, and `é` encodes to exactly
  `"\u0000\b\u001f\"\\/é"`.
- **`primitive_exactness`:** Verifies 53-bit `Int` overflow/division/remainder,
  `-0.0` canonicalization, `NonFiniteFloat`, half-away-from-zero `.round()`,
  Unicode scalar-value `.length()`/`.slice`, `COLLATE BINARY` string comparison,
  and `OrderKey.between` invariants in Node 22.16+.
- **`v07_primitive_fast_paths`:** Compares each fast path in
  `runtime/core.mjs` with its general definition on 200,000 seeded random
  inputs, results under `Object.is` and trap names included: `Int`
  `+ - * / %` against exact `BigInt` arithmetic (`0 * -5` is `0`), `Float`
  `+ - * / %` and their variants without `-0.0` canonicalization, `strCmp`
  against code-point order, `strLen` / `strSlice` / `strIndexOf` against
  scalar arrays, and `escapeHtml`. Strings mix ASCII, BMP, astral, and
  private-use code points (and lone surrogates outside `strCmp`). It also
  checks that in the built screenplay `core.mjs` the `Int` operations use no
  `BigInt`, `strCmp` has no `Array.from`, and `escapeHtml` makes one
  `replace` call.
- **`v02_color_and_overlay_determinism`:** Verifies canonical `Color.rgb(...)` /
  `Color.rgba(...)` / `Color.hex(...)` deduplication and declaration-order
  independence of `theme` and `style` overlays.
- **`v03_query_and_css_checks`:** Verifies zero-parameter `query` checking and
  canonical CSS emission for `Color::Transparent`, `Color::Inherit`,
  `text_align:`, `font_size:`, `FontSize::Inherit`, `Size::Fill`/`Hug`, and
  `Paper::Letter`.
- **Certificate goldens (`examples/screenplay.lean`, `tests/lean/NAME.lean`):**
  `v08_certificate_goldens` compares `noon emit-lean` of every example, drive,
  and plan program byte for byte (`UPDATE_EXPECT=1` rewrites them; `cargo test`
  needs no Lean). `v08_certificate_is_source_only` emits the screenplay
  certificate from two working directories with different `HOME`, `USER`, and
  `TMPDIR`. Unit tests in `src/emit/lean.rs` tie each certificate to its
  bundle (`v08_certificate_matches_bundle`, `v08_statement_shapes`), its route
  loads (`v08_route_statements_match_plan`), `noon plan`'s reveal points
  (`v08_reveal_points_match_certificate`), the runtime tables
  (`v08_runtime_tables_fixed`), its row-by-row questions
  (`v08_question_coverage`), and list which golden uses each form
  (`v08_form_coverage`). `emit::oracle::tests::v08_meaning_differential`
  compares the Lean `meaning` (the JSON Lines of `meaning-diff` in
  `NOON_MEANING_DIR`) with the oracle's general definition; `checks.proofs`
  runs it on every certificate golden.
- **`noon prove` (`examples/screenplay.prove`):** `checks.proofs` runs
  `nix run .#prove`'s program on the screenplay and compares the report byte
  for byte, checks `--json` is one object with the six keys, and checks that a
  prebuilt prelude whose recorded source hash differs is not used (one line on
  standard error, same report). `v08_prove_toolchain_and_failures` (no Lean)
  checks exit 2 and the version message for a missing toolchain and for
  another Lean version, and exit 1 with the `explain` line and Lean's first
  error, paths relative to the temporary project, which is removed, for a
  certificate that does not check (a fake toolchain).
  `v08_embedded_prelude_matches_disk` checks the embedded prelude equals
  `proofs/lakefile.toml`, `proofs/Noon.lean`, and `proofs/Noon/`.
- **Certificate mutants:** `emit::lean::tests::v08_certificate_mutants` writes
  the text-level mutants of §5.2 (to `NOON_MUTANTS_DIR`) and
  `tools/cert-mutants.sh` checks in `checks.proofs` that Lean rejects each,
  at the `certify` item meant for it: `IS NOT` as `!=` in a nullable `forbid`,
  a dropped `forbid`, a viewer comparison on another column, a widened join
  index, a one-byte text edit, a DDL with an extra `UNIQUE`, a route
  projecting a `server` column, a route omitting a revealed column, a
  JavaScript decision with `===` as `!==` or without its viewer guard, a
  route whose gate condition or gate target is tampered
  (`route_guard_tampered`, `route_guard_target_tampered`), and a route
  statement whose `EXISTS` inner policy is relabeled as plain or replaced by
  true (`exists_policy_plain`, `exists_policy_dropped`).
- **Proof checks (`checks.proofs`, with Lean):** the prelude builds with
  `--wfail` and holds no `sorry`, `axiom`, `native_decide`, `unsafe`,
  `implemented_by`, or `@[extern]`; `proofs/Audit.lean` prints the axioms of
  every exported theorem (only `propext`, `Classical.choice`, `Quot.sound`);
  `leanchecker` re-checks the prelude; `proofs/Mutants/run.sh` checks that a
  certificate proved with `sorry` or `native_decide` fails the audit, one with
  the kernel turned off fails `leanchecker`, and a prelude whose `meaning`
  ignores `forbid` or whose `Guarantees` is `True` fails to build.
  Differentials, each from compiled Lean executables in `proofs/Diff/`: the SQL
  model against `node:sqlite` and the printed JavaScript fragment against Node
  (100,000 cases each from seed `0x9e3779b9`), `OrderKey` against Rust and
  `runtime/core.mjs` (8,910,936 results), `safeurl-diff` 3-way comparing
  `Noon.SafeUrl.safeUrl`, `src/safe_url.rs`, and `runtime/core.mjs::safeUrl`
  (50,247 URLs / 100,494 checks from the edge/control table plus seed
  `0x5afe0123`), `keybind-diff` 2-way comparing `Noon.KeyBind.dispatchKey` and
  `runtime/client_view.mjs::matchKeyBind` (5,780 cases across dialog stacks,
  active element kinds, modifiers, suppression flags, and seed `0x6b657942`),
  `querycodec-diff` 3-way comparing `Noon.QueryCodec`, `src/query_codec.rs`,
  and `runtime/core.mjs` (percent-encoding, query parsing and formatting,
  and kebab-case wire names over 60,643 inputs from the edge-case table and
  a seeded generator), and the meaning differential above. The SQL
  differential covers `EXISTS`, `NOT EXISTS`, nested `EXISTS`,
  column-to-column comparisons, `SELECT DISTINCT`, and `LIMIT`/`OFFSET`.
- **`build_determinism`:** Verifies two `noon build` runs produce byte-for-byte
  identical `schema.sql`, `app.css`, `server.mjs`, `client.mjs`,
  `migrator.mjs`, `migrate_entry.mjs`, and `seed_entry.mjs` on both
  `tests/drive/reactivity_and_ssr.noon` and `examples/screenplay.noon`.
- **`live_http_server_smoke`:** Seeds `examples/screenplay.noon` via
  `noon seed --json`, launches `noon run examples/screenplay.noon --port 0
  --db <tmp>`, authenticates seeded Alice via `Login`, and verifies XSS-safe
  SSR HTML escaping, JSON snapshot, CSS, `Cache-Control: private, no-store` +
  `Vary: Cookie`, anonymous `302` and JSON redirects, CSRF `403` on
  `/_noon/mutate` and `/_noon/action`, live `SignUp` (real RFC 7914 `scrypt` +
  `Set-Cookie` + zero `password_hash` leak), `CreateScreenplay`,
  `ChangePassword` (session rotation), `Logout` (`Max-Age=0`), `Login`, and
  authenticated mutation persistence. It then checks compression and assets
  over raw `node:http` requests: `Accept-Encoding: br`, `gzip`, and `*`
  return `br`, `gzip`, and `br` bodies that decompress to the identity body;
  no header and `identity;q=0` return identity; responses under 1,024 bytes
  are uncompressed; the document shell references `/_noon/client.<h>.mjs` and
  `/_noon/app.<h>.css` once each with one module script; both assets carry
  immutable `Cache-Control`, name the hash of their bytes, and serve
  precompressed bodies; and `/_noon/client.mjs` and `/_noon/app.css` return
  `404`.
- **`v07_accept_encoding_selection`:** Checks `selectEncoding` in
  `runtime/server_host.mjs` on listed codings, `*`, qvalues (including `0`,
  `0.001`, and malformed values), and `identity;q=0`, and the one-pass
  escape of the init payload.
- **`v05_slice1..4_*`:** Verifies unit `enum` `TEXT` storage and semantic
  `schema_version`, `noon seed` CLI and `prod` refusal, static migration
  folding and `noon migrate create` ambiguity refusal, multi-version 12-step
  SQLite rebuilds in `noon drive` and `noon migrate up`, parameterized `VACUUM
  INTO ?` backups (including paths with apostrophes), destructive gating,
  checksum tampering, live `PRAGMA` drift detection, fail-closed `noon run`,
  and `noon migrate baseline`.
- **`v06_slice1..4_*`:** Verifies multi-file `require` loading, path/cycle/case/
  symlink diagnostics, byte-for-byte file-split and `require`-order build
  invariance, multi-file `noon migrate create`, exact entity+component column
  pruning, NULL-safe `SqlPredicate` pushdown, zero-residual-filter SQL lowering,
  scalar `.count()` slices and $O(\Delta)$ client counters, `.offset(n)` /
  `InvalidOffset`, canonical value-semantics `Map<K, V>` wire round-tripping and
  `server`-column stripping, `[T].group_by`, pure stable
  `[T].sort_by`, Unicode-scalar `String` / `[T]` / `Int` / `Float` / lazy
  `Option.unwrap_or` stdlib, and linear-time PikeVM `Regex` / `RegexMatch`.
- **`v07_slice1_instants`:** Runs `UpdateBlockText`, `SplitBlock`, and
  `SignUp` against a host whose clock advances 1 ms on every read and checks
  one clock reading per request (two for `SignUp`, which suspends for
  `Password.hash`), equal `stamped`, session, and `Id.new()` timestamps, and
  that the built screenplay bundle reads the clock only in its entry points.
- **`v07_slice1_boundary`:** Sends malformed requests over HTTP (raw invalid
  UTF-8, an ill-typed, extra, or missing argument, a malformed `path`, invalid
  JSON, undecodable route parameters) and checks each `400`
  `{"status":"bad_request"}` (or `text/plain` `Bad Request` for HTML routes),
  that argument rejections advance `last_mutation_id`, and that envelope
  rejections change nothing.
- **`v07/boundary.drive`:** A lone surrogate or a U+0000 in a mutation or
  server action argument prints `-> bad_request` and the next mutation id is
  accepted; undecodable route parameters (`%ED%A0%80`, `%zz`, `%00`) print
  `bad_request` for a public client instead of the `/login` redirect.
- **`v07/counters.drive`:** Every counter on the screenplay route: the
  `connect` (6 statements, 1 request, 0 DOM operations, 6 renders), the
  keystroke (9 statements, 1 request, 173 bytes down, nothing rendered or
  written), the `SplitBlock` click (10 statements, 1 render), and a public
  client's redirect to `/login`.
- **`v07/derive_order.drive` / `v07_join_order`:** `Scenes`, a query over
  `OrderedBlocks`, lists three headings inserted with ids opposite to their
  `order_key` order in `order_key` order; a `.join` with two right rows per
  left row lists tuples by left order, then right `id`, in SSR, after
  `connect`, and after a mutation adds a third right row, with SSR parity.
  `v07_slice1_derive_order_bundle` checks that the built `Scenes` evaluators
  compare by the inherited `order_key` and do not sort.
- **`v07_slice1_migration_guards`:** A `fill` dividing by a zero column makes
  `noon migrate up` exit 1 with the `DivByZero` abort line, leaves the
  migration pending and the table unchanged, and `noon migrate plan` prints
  the guard query before the statement; `noon drive` prints `migrate_to 0002
  -> aborted (DivByZero in fill for Item.ratio)`. Products past ±(2⁵³−1)
  (including one equal to −2⁶³) abort with `IntOverflow`, an overflowing
  `Float` product and a division by `0.0` with `NonFiniteFloat`, a guarded
  branch does not trap, and `row.x * -1.0` over `0.0` stores `0`.
- **`v07_case_and_trim`:** The Unicode 17.0 case examples (`ǅ`, `ß`, `ΑΣ`,
  `Σ`, `ΑΣ.`, `ΑΣΑ`, U+16EA0) through compiled code in SSR, the client, and
  a mutation, and `.trim()` on a seeded row removing U+FEFF, U+3000, and U+2028
  and keeping U+0085, with SSR parity.
- **`v07_sim_dom_events` & `v10_sim_dom_events`:** `SimDOM`'s WHATWG event
  walk: bubbling innermost first through `document` with `currentTarget`,
  `eventPhase`, `cancelable`, `stopPropagation()`, and snapshotted paths on node
  removal; inter-listener microtask checkpoints and the
  `{ event, defaultPrevented, handlersSettled }` dispatch result; uppercase
  `tagName`; `focus()` no-op when already focused, `focus` (non-bubbling) then
  `focusin` (bubbling), and `activeElement` falling back to `body` when an
  element disconnects, becomes disabled, becomes inert, or (`<a>`) loses `href`;
  `preventDefault` on `submit` and on a submit button's `click` (ignored when
  `cancelable` is false); a throwing listener not stopping the others; and
  `insertBefore` moving a node as one operation.
- **`v07_noon_run_leaves_no_orphan_server` & `v10_process_lifetime`:** Every
  bundle-launching `noon` test child (`run`, `drive`, `seed`, `migrate`) runs
  with `TMPDIR` set to a per-test directory and verifies that `TMPDIR` is empty
  after the child exits (including the `NODE_CHECK_JS` old-Node failure branch).
  On Linux/Unix, `v07_noon_run_leaves_no_orphan_server` sends `SIGTERM` and
  `SIGKILL` directly to the `exec`'d `noon run` PID and checks that the server
  exits and `TMPDIR` is empty, while `v10_process_lifetime` also verifies that
  running a `noon build -o dir` bundle via `node dir/run.mjs` leaves `dir`
  intact.
- **`v07_drive_slash_comment`:** A drive script with a `// note` line 3
  fails with exactly
  ``noon: line 3: `//` is not a comment: use `#` for line comments``.
- **`v07_order_key`:** Verifies the exact `OrderKey.first()` / `.after` /
  `.before` / `.between` values, a 100,000-pair seeded property test over
  existing-format and new-format keys, and the append length bound.
- **`v07_noonmap_btree`:** Inserts 100,000 keys in seeded random order within
  `100,000 × 2 × ⌈log₂ 100,000⌉` key comparisons and checks that `.keys()`,
  `.values()`, `.entries()`, `==`, copying, and wire encoding compare no keys;
  runs a seeded 200,000-operation model test (set, remove, get, has, copy, and
  updates of a copy) over `Int`, `String`, and `Bool` keys against a sorted-array
  reference, checking contents, order, and `==` after every operation; and
  fills and drains B-trees of up to four levels in five orders, checking node
  fill, separators, and leaf depth.
- **`v07_case_table_matches_node_on_every_scalar`:** Compares the generated
  Unicode 17.0 case table with Node's `toLowerCase` / `toUpperCase` on every
  scalar value (alone and in `Final_Sigma` contexts) and checks the fixed
  `.trim()` set; the `case_map` unit tests compare `src/case_tables.rs` with the
  runtime table the same way.
- **`v07_case_table_emission`:** Verifies the case table is embedded only in
  modules that call `.to_lower()` / `.to_upper()` at run time (calls on constant
  strings fold to literals) and that no `noon build` output file contains
  `toLowerCase`, `toUpperCase`, or `.trim()`.
- **`v07_migration_case_mapping`:** Runs a migration whose `fill`s are
  `row.name.to_lower()`, `.to_upper()`, and `.trim()` and whose `using` is
  `v.trim().to_lower()` over seeded rows containing `ǅ`, `ß`, `ΑΣ`, `ΑΣ.`, `İ`,
  and leading/trailing U+3000, U+FEFF, and U+2028 around a kept U+0085,
  through `noon migrate up` and `noon drive`'s `migrate_to`, and checks every
  stored string against `runtime/core.mjs` and the expected literals. It also
  checks the `noon_lower` / `noon_upper` / `noon_trim` calls in `noon migrate
  plan`, that a migration calling only `.trim()` ships no case table, and that
  neither build contains `toLowerCase`, `toUpperCase`, or `.trim()`.
- **`v07_number_text_literals`:** Builds `tests/drive/v07_number_text.noon`
  and checks that the constants `BIG`, `TINY`, `SMALL`, `MICRO`, and `SUM`
  fold to the literals `"n=1e+21"`, `"1e-7"`, `"1.5e-7"`, `"0.000001"`, and
  `0.30000000000000004` in both `server.mjs` and `client.mjs`.
- **`v07_interp_vs_js`** (in-crate, `src/emit/harness.rs`): Compiles every
  program in `examples/` and `tests/drive/` with the test-only harness
  emission path and runs each harness in Node: every `function`,
  `client function`, `derive`, `style`, `query` evaluator (its
  stages over seeded random source rows), and policy rule function (a rule's
  condition over a random viewer, target row, and server action arguments) is
  evaluated on 5,000 seeded random inputs by the NIR interpreter and by the
  emitted JS, and results, trap names, and effect logs (store reads, predicate
  calls, and server tag and component reads answered from a scripted world;
  tag and resource writes, `run`, `call`, `goto`) must agree. The harness is
  emitted only by a test build of the compiler; `v07_no_emit_harness_command`
  checks that the `noon` CLI rejects `emit-harness` as an unknown command.
- **`v07_ownership_copies`:** Builds a program whose constants the
  interpreter folds (`m2 <- m1; m2.set!(...)`, a map passed through a `function`
  that returns it, `ys <- xs; ys.push!(...)`) and calls the same `function`s in
  the emitted JS: both leave the original unchanged; building a 1,000-entry map
  in a loop while passing it to a read-only `function` makes 0 copies
  (`NoonMap.copies`), and each aliased update makes exactly 1.
- **`v07_sort_elision`:** Builds queries whose residual `.where` runs in JS:
  when the chain's `.order` lowers to SQL, the server statement carries the
  `ORDER BY` (keys, collation, `NULLS` rule, and `id` tie-breaker) and the
  evaluator emits no sort; a key SQL cannot order by is sorted by the
  evaluator.
- **`v07_modules_use_typed_equality`:** Builds the screenplay bundle and
  checks that `server.mjs` and `client.mjs`, printed from NIR, call no
  `deepEq` or `toS` (equality and text conversion are typed per operand).
- **`v07_ssr_templates`:** Builds the screenplay bundle and checks that SSR
  builds no `ClientStore` (`renderRouteSSR` reads a `SliceReader`), that the
  `OrderedBlocks` and `AllScreenplays` evaluators do not sort, that every
  view's static markup runs are single string literals, that no `Int` hole or
  class-table lookup is escaped (`ScriptStats` calls no `escapeHtml`), that
  `TextArea` values go through `escapeTextarea`, and that regions and lists
  end with `<!---->`. The `nir_view` unit tests check text separators, region
  markers, and slot dependency sets on a small view.
- **`v07/client.drive`:** The surgical client on the screenplay route:
  `connect` adopts six view instances with no DOM operation; focusing a block
  with nothing selected changes one class, and focusing another changes
  three (the two articles and the outline button); a keystroke renders
  nothing and writes nothing (`OrderedBlocks` takes one delta, `Scenes`
  none); the `SplitBlock` click renders one view instance, and its `stats`
  line shows the new row's creation plus one text update in `ScriptStats`.
- **`v07_adopt_text`:** Static text next to a text hole and two adjacent
  holes in one element adopt with no DOM operation, and a change to one
  hole's source writes only its text node.
- **`v07_keyed_lists`:** A list over a sorted `query` and a list
  over a computed `.sort_by` of it: a column update writes one text node per
  list, a sort-key update moves one row per list, reversing the computed
  list moves three of four rows, an insert lands before its successor, and a
  delete removes one row per list.
- **`v07_surgical_client`:** The built screenplay `client.mjs` has no
  `.focus(`, `activeElement`, or route re-render, and one `addEventListener`
  call (the route root's delegated listeners); markup whose `aside` arrives
  as a `nav` fails adoption with
  `` adopt mismatch in `SceneOutline` at body > main > div > nav `` under a
  strict host and is recreated otherwise.
- **`v07/textarea.drive`:** A block whose text starts with a line feed and one
  containing CR LF render through SSR and parse back exactly
  (`assert ssr_parity`), and the client adopts them with no DOM operation; a
  keystroke's request carries the leading line feed,
  and a second viewer's SSR shows the stored text.
- **`v07/counts.drive`:** Route loads (`/scripts/:script` 6 statements, `/` 4,
  the 1-statement signed-in redirect of `/login`, 0 for a request without a
  session), mutations from a writer on the route (the keystroke's
  `UpdateBlockText` 9, the `SplitBlock` click 10, the archive click 9) and
  from a client on no route (`UpdateBlockText` 9, `SplitBlock` 10), and a
  route load past the renewal threshold (5).
- **`v07_client_store_frames`:** Reply frames applied to a hand-built store:
  two slice instances of one table hold the same row, and an `r` frame for
  one keeps the row in the table and in the other; `u` upserts, `all`
  replaces an instance, `n` sets a count, `viewer` replaces the viewer, and a
  batch of frame sets flushes once.
- **`v07_client_request_queue`:** The client request queue with hand-built
  replies: one request in flight in issue order with the current path, `run`
  returning at once, frame sets held while requests are queued and applied
  in one batch when the queue drains, `call` resolving at once or at the
  drain (seeing its own writes), a failed `call` canceled, `goto`
  discarding held frames and canceling the calls waiting on them, `resync`
  queueing a snapshot load, and `session_changed` resetting the store with
  its snapshot load skipped when a navigation is queued behind it.
- **`v07/replies.drive`:** A keystroke and the archive click each send one
  request, and the archive reply's frames show the `Archived` badge, the
  disabled controls, and no `Split` buttons with SSR parity; replaying the
  last mutation id prints `ok (idempotent)` and loads one snapshot; `action
  alice Logout` resets the store and loads a snapshot that redirects to
  `/login`.
- **`v07/hold.drive` / `v07/hold_call.drive` / `v07_queue`:** Under `hold`,
  keystrokes queue behind a held reply and `release` sends the rest and
  applies every frame set at once (the textarea keeps `Sun` with no DOM
  operation, with SSR parity); a held `call Login` keeps its submit handler
  suspended until `release`, which navigates to `WorkspaceHome`; a click
  that runs a mutation and navigates sends both writes before the new
  route's load, and a handler that copies a derive's count after `call`,
  with a keystroke queued behind it, sees the action's write.
- **`v07_policy_join` / `v07_cascade`:** `/` lists the same two projects in 4
  statements with 3 and 200 projects, and in 3 for a public request with no
  rows; a `.despawn!()` of a board runs its fused fetch, one `SELECT` of the
  cascaded cards, and the `DELETE`, and the reply to a writer on the
  policy-filtered card list removes the three cascaded cards (`r`) with no
  further statement. `tests/plan/v07_policy_index` shows the
  `index warnings` entry of a policy join without a supporting index.
- **`tests/drive/v07_policy_frames`:** on the policy-filtered list, a server
  action deleting a document the viewer cannot read under server authority
  replies with a re-query that never names it; an action that writes a row
  and returns `commit Error(…)` carries the row's frame; a mutation whose routed
  row makes the residual read policy trap returns the trap's error and commits
  nothing; a mutation that updates the viewer's row and then inserts a row
  whose insert rule reads that viewer column is allowed or denied by the new
  value (the reply carries `viewer`); and a write revoking the guard of the
  writer's route replies with `"route":"not_found"`.
- **`v07_reply_frames`:** against the screenplay, the `UpdateBlockText`
  keystroke reply is exactly the 173-byte JSON of the wire format, the
  `SplitBlock` reply at the end of a block carries only the new block in
  `u`, the archive reply carries the screenplay row with `has_Archived`, and
  `CreateScreenplay` for a writer on `/` carries `{"s":1,"k":null,"all":[…]}`
  with the new screenplay.
- **`v07_routing_*`** (in-crate, `src/routing.rs`): routing functions run in
  the NIR interpreter: a row moving between scopes leaves the old key and
  enters the new one, a delete leaves with the old image's key, a new image
  failing the pushed predicate leaves, a count re-runs when a row enters or
  leaves it, and a write to the policy table re-runs the policy-joined slice
  of `/`. `tests/plan/v07_routing` prints the `maintenance:` classes and
  `routes:` lines of keyed and count slices.
- **`v07_plan_statements`:** `noon plan` lists the cascade `SELECT` among
  `DeleteBoard`'s body statements with its count, `writes:`, and `routes:`,
  and every screenplay server action driven through success and failure
  paths runs no more statements than its plan bound.
  `tests/plan/v07_statement_bounds` shows the `+ k*len(p)` and `unbounded`
  count forms and a mutation whose branches run the same number of
  statements.
- **`v07_screenplay_statement_counts` / `v07_cascade_statements`** (in-crate,
  `src/emit/mod.rs`): the statement table and count trees of the screenplay and
  cascade programs give the counts above and the statements of each body.
  `v07_action_counts_follow_paths` checks that a `return` ends its path and
  that a server action's transaction and session statements follow each path
  (`Login` at most 8, `ChangePassword` at most 9 with the viewer statement);
  `v07_unbounded_loop_location` prints a `while` and an `.each` over a query
  result as `unbounded (loop at app.noon:11:3)`;
  `v07_residual_counts_and_viewer_columns` checks the residual program's
  counts (route 4, mutation 9) and the viewer columns.
- **`tests/drive/v07_policy_residual`:** read and update rules mix a
  membership `.any?()` with a `function` call; the route load runs 4 statements
  and each `SetCode` request 9 (allowed, denied by the update residual, hidden
  by the read residual, not a member), also under the oracle drive run.
- **`v07_statement_table_and_prepared_host`:** `server.mjs` exports `__STMTS`
  and never uses `sql.raw`; one `UpdateBlockText` request's statement log
  starts with `BEGIN IMMEDIATE`, then the viewer statement, and has 9
  entries; with `DatabaseSync.prototype.prepare` counted, every statement is
  prepared once, on first use. `v07_prepared_after_intermediate_migration`
  shows no program statement prepared at an intermediate migration and each
  prepared once after `migrate_to` the latest.
- **`v07_node_version_check`:** `nodeVersionError` rejects `v22.12.0` with the
  exact diagnostic and accepts `v22.16.0`; each entry module calls it before
  any other import.
- **`v07_oracle_drive_run`** (in-crate, `src/emit/oracle.rs`): builds every
  drive program with a test-only emission path that writes `oracle.mjs` (every
  policy question as row-at-a-time code from the NIR rule functions, with no
  SQL pushdown) and runs each script; after each SQL policy decision the
  runtime checks the general definition through the same connection and
  transaction via `Host.sql.raw`, which no counter sees. Output must equal the
  golden; `v07_oracle_reports_disagreement` breaks the general
  `Screenplay.read` and expects
  `` noon: oracle: policy `Screenplay.read` disagrees for row `…` (sql true, general false) ``.
  The checks cover whole questions, each question of a fused fetch or point
  check on its own, own-rule checks on row images, and slice rows' tag and
  component presence columns; `v07_oracle_reports_tag_rule_disagreement`,
  `v07_oracle_reports_component_rule_disagreement`,
  `v07_oracle_reports_tag_write_disagreement`, and
  `v07_oracle_reports_residual_disagreement` break a tag's read and insert
  rules, a component's read rule, and a residual read rule
  (`tests/drive/v07_oracle_members`, `tests/drive/v07_policy_residual`).
  After each step the run also checks every `query` of every
  client: the incrementally maintained rows must equal a full re-evaluation,
  and, while the client is in sync with the database, the server's SQL slice
  plus query evaluator, order included;
  `v07_oracle_reports_incremental_derive_disagreement` and
  `v07_oracle_reports_server_derive_disagreement` break each side.
  `v07_no_oracle_in_cli` checks that `noon drive --oracle` is an unknown option
  and that the `noon` binary contains no oracle emitter.
- **`v09_*` syntax unification suites:** `v09_lexer_parser_edge_cases`
  (parser-level newlines, `?`/`!` suffixes, `%` dimension vs. modulo,
  `_`-stripped dimensions, `vw`/`em`/`ch`, foreign-idiom local safety),
  `v09_call_conventions` (positional `snake_case` argument ordering and named
  `PascalCase` arguments), `v09_action_tx_rollback_and_commit` (default
  rollback on `Error(...)` vs. `return commit Error(...)`),
  `v09_viewer_required` and `v09_server_function_confinement`, `v09_mutability`
  (`<-` bindings and statement-only `.push!`/`.set!`/`.remove!`),
  `v09_view_namespace_isolation`, `v09_css_layer_and_layout`
  (`@layer reset, layout, base, inline, state, print;`, `hide: true`, inline
  layout boundary), `v09_doc_surface_parity` (`docs/language.md` parity with
  compiler tables: 24 hard keywords, 44 HTML view elements, 25 compile-time
  built-ins, 27 style properties, and migration operators), and
  `tests/fail/v09_*`.
- **`v10_*` media, forms, dialogs, tables, and keyboard suites:**
  `tests/fail/v10_*` (safe-URL literals, `Img`/`Link` props and `on_click:`/
  `on_focus:` restrictions, `Select`/`SelectOption` and `Dialog` placement and
  props, table/list/phrasing rules, unknown view elements and casing hints,
  `style`-only additions, and `on_key` / `Key` / `KeyMod` diagnostics),
  `tests/plan/v10_*` (`noon plan` `keys:` output by page and dialog scope),
  `tests/drive/v10_*` (dynamic safe-URL omission/removal and SSR parity,
  `Link` modifier clicks and drive outputs, `Img`/`Table`/`Ul`/`Ol`/`Pre`
  leading-LF parity and style tuple ternaries, `Select` static/dynamic `.each`
  sync and controlled snap-back, `Dialog` surgical mount/SSR adoption/top-layer
  stacking/cancelable & non-cancelable Escape/focus handoff/inertness, and
  `on_key` dispatch/scopes/suppression/default actions), and
  `v10_select_and_dialog_errors` in `tests/suite.rs`.
- **`v11_*` route query, gate, and relational slice suites:**
  `tests/fail/v11_*` (route templates, parameter defaults and types, enum
  wire-name collisions, crossed overlaps, the reserved `/_noon/` prefix,
  `Routes::*` calls, gate kinds, conditions, targets, and cycles,
  `.distinct()` rules, the replaced block diagnostics, and one case per
  reason a route query call cannot load as a route slice);
  `tests/plan/v11_*` and the `.plan` goldens of `tests/drive/v11_exists`,
  `v11_distinct`, and `v11_conduit_feeds` (query params, `auth gate:` lines,
  `when:` branch conditions, `at most N` counts, `EXISTS`, `SELECT
  DISTINCT`, and `LIMIT ? OFFSET ?` SQL, `requery on [...]`, and
  `(+1 statement on write)`); and `tests/drive/v11_*`:
  `v11_query_params` (canonical paths through links, `goto`, unknown,
  duplicate, and malformed keys, typed path segments, `400` and `404`
  targets), `v11_conditional_gates`, `v11_exists` (inner policies, a scoped
  inner table, a `server` table write re-running a count),
  `v11_distinct`, `v11_paginated_feed` (pagination, clamping, page
  boundaries in the writer's reply, inactive-slice replies),
  `v11_derive_retention`, and `v11_conduit_feeds` (the Global, Following,
  Tag, Author, and Favorited feeds of a Conduit-shaped app with pagination,
  the tag list, gates, writer-reply page boundaries, statement counts, and
  server actions binding `Viewer.required()` in SQL, with
  `assert ssr_parity` after every navigation). In `tests/suite.rs`,
  `v11_request_targets` sends envelopes and page requests with `//`, dot
  segments, and `/_noon/` paths straight to `handleRequest`;
  `v11_conditional_gate_http` checks a `302` with `0` statements and the
  signed-in Following load running no Global slice statement;
  `v11_paginated_snapshot` checks a 10-row page and the `500` on an
  overflowing page; and `v11_derive_keys_and_eviction` checks injective keys
  and eviction under `maxDerives`.

To regenerate expected golden files for review:

```sh
UPDATE_EXPECT=1 nix develop -c cargo test
```

`bench/run.mjs` is a benchmark, not a test: neither `cargo test` nor
`nix flake check` runs it, and it gates nothing. `nix develop -c node
bench/run.mjs` prints one JSON object (`ssr_rps`, `snapshot_rps`, `home_ms`,
`mutation_rps`, `first_load_bytes`, `drive_steps_per_s`) for the screenplay
example over a generated database; `docs/building.md` describes the run.

## `noon drive` script commands

| Command | Effect |
|---|---|
| `seed <u64>` | Seed virtual PRNG |
| `clock <ms>` / `advance <ms>` | Set or advance virtual clock (epoch ms) |
| `migrate_to <version>` | Initialize DB lazily and apply pending migrations up to `<version>` (prints `-> aborted (...)` on a `fill`/`using` trap) |
| `migrate_up [--allow-destructive]` | Apply remaining pending migrations (prints `-> aborted (...)` on a `fill`/`using` trap) |
| `run_seed <SeedName> [<json>] [as <alias>]` | Run compiled seed through `Host`, optionally binding primitive `$alias.field` values (`$$` escapes literal `$`) |
| `sql <SQL>` | Execute raw SQL against the in-memory SQLite DB |
| `client <name> as <user_id \| public>` | Create a simulated browser client with per-client cookie jar and session |
| `connect <name> <path>` | Fetch SSR HTML (following `302` redirects), parse its body into `SimDOM`, have the client adopt it (an adoption mismatch fails the step), print chain (`bad_request` for a `400`) |
| `click <name> <selector> [with <Mods>]` | Focus target if focusable, grant user activation, and dispatch `click` on first matching non-inert element (`<Mods>` is `Ctrl`, `Alt`, `Shift`, `Meta`, joined by `+`; trailing `with <Mods>` is recognized only outside `[...]` brackets and quoted strings). Submits enclosing `Form` for enabled `submit` buttons; prints `click <name> <selector> -> external <url>`, `-> new tab <url>`, or `-> browser default <url>` when an unprevented `<a>` click leaves the app (silent for normal internal `Link(to:)`, placeholder `<a>`, and `Button`) |
| `input <name> <selector> "<text>"` | Focus target if not already focused, grant user activation, set `.value`, and dispatch bubbling `input` (fails on disabled or inert elements) |
| `select <name> <selector> "<value>"` | Fail unless target is an enabled, non-inert `<select>` with an enabled `<option>` of exactly `<value>`; focus `<select>`, grant user activation, select the option, and dispatch bubbling `input` then `change` |
| `focus <name> <selector>` | Call `focus()` on a focusable, non-inert element (no-op if already `activeElement`, else updates `activeElement` and dispatches `focus` then `focusin`; fails on non-focusable or inert elements) |
| `submit <name> <selector>` | Dispatch `submit` on a non-inert form |
| `key <name> [composing] <spec>` | Dispatch bubbling `keydown` on `activeElement` (`<spec>` is `[Ctrl+][Alt+][Shift+][Meta+]<Key>`, where `<Key>` is a `Key` unit variant name or single printable char such as `j`, `J`, `?`, `+`; `composing` sets `isComposing`; non-`Escape` keys grant user activation). If not prevented and unmodified, runs default action (`Enter` on `button`/`a[href]` or `Space` on `button` -> `click`; `Enter` in `input` inside `Form` -> `submit`; `Escape` with open dialog -> close request). Prints `key <name> [composing ]<spec> -> handled \| canceled dialog \| closed dialog \| default <click\|submit> \| unhandled` |
| `mutate <name> <mut> <json> [client_id=...] [mutation_id=...] [schema_version=...]` | Queue the mutation on the client (sent with its current path, or `null` before any `connect`), drain the queue, and print the reply status (`held` when the reply is not delivered in the step) |
| `action <name> <ActionName> [<json>]` | Queue the server action on the client the same way; `session_changed` resets the store and queues a snapshot load |
| `refresh <name>` | Queue a snapshot load of the current route (following redirects), drain the queue, and print the status (`bad_request` for a `400`) |
| `hold <name>` | Hold the replies to the client's requests: a request is served, its reply is not delivered, and later requests wait in the client's queue |
| `release <name>` | Deliver held replies in order, end the hold, and drain the queue |
| `dom <name>` | Print canonical `SimDOM` snapshot |
| `path <name>` | Print `path <name> -> <path>`, the client's canonical route path and query |
| `tags <name> <ClientTag>` | Print sorted entity IDs holding `<ClientTag>` |
| `derive_stats <name> <Derive>` | Print `recomputations=<N> deltas=<M>` from last step |
| `reply <name>` | Print `reply <name>: <body>`, the client's last mutation or server action response body |
| `assert ssr_parity <name>` | Verify fresh SSR HTML matches live `SimDOM` |
| `stats <name>` | Print `stats <name>: statements=<n> requests=<n> wire_up=<n> wire_down=<n> dom_ops=<n> renders=<n>` for the previous step |
| `assert <counter> <name> == <n>` / `assert <counter> <name> <= <n>` | Check a counter of the previous step; print `assert dom_ops alice == 0 -> ok`, or fail the script with `assert dom_ops alice == 0 failed: dom_ops=3` |
| `quit` | End simulation |

The input commands (`click`, `input`, `select`, `focus`, `submit`, `key`)
dispatch through `SimDOM`'s WHATWG event walk (snapshotted path from target
through `body` to `document`, inter-listener microtask checkpoints,
`stopPropagation()`, `cancelable`/`preventDefault()`, and default actions; see
`docs/runtime.md`). Commands targeting an element outside the topmost open
`<dialog>` fail with `` element `<selector>` is inert behind an open dialog ``.
No queued `ClientSession` request starts until propagation and the default
action finish; `driver.mjs` then drains the client's FIFO queue in order
(preserving `hold`/`release`) and settles handler continuations as replies
arrive, ending the step when the queue is empty and no handler can make
progress. Under `hold`, a handler suspended on a held reply stays suspended
into later steps and resumes at `release`, whose step counts its work. A held
request and its statements count in the step that sends it; its response bytes
count in the step that delivers it. `connect` (like `navigate` and redirects)
calls `unmount()` on the previous route and creates a fresh simulated document
(clearing `activeElement`, listeners, open dialogs, and user activation);
`connect` loads outside the queue, drops queued requests, and its own requests
are not held.

`SimDOM` deviations from real browsers (Spec 0009 §7.6): `SimDOM` focuses every
clicked focusable element (some platforms do not focus buttons or links on
click); `Tab` / `Shift+Tab` do not move focus (use `focus`); each `Escape`
requests close on the topmost dialog only; `<select>` has no picker (`select`
sets the value directly); there is no scrolling or layout; and queued requests
start after propagation and default actions finish rather than on real network
timing.

Drive scripts take `#` comment lines only: a line whose first non-blank
character is `#` is a comment. A line starting with `//` fails the script with
``line 3: `//` is not a comment: use `#` for line comments``.

Each script line is a step, and the driver counts per client and per step:

| Counter | Counts |
|---|---|
| `statements` | statement-table statements executed through `Host.sql` while serving the client's requests, including transaction control and the viewer statement (`Host.sql.raw`, which the drive's own `sql` command uses, is not counted) |
| `requests` | HTTP requests the client sent, including followed redirects |
| `wire_up` / `wire_down` | UTF-8 bytes of request and response bodies |
| `dom_ops` | `SimDOM` mutations by the client runtime: element, text, and comment creation; insertion and moves; removal; attribute set and removal (including `className` and `disabled`); `.value` sets; text `data` sets. The `.value` that `input` sets is not counted |
| `renders` | view instances created or adopted |

`stats` and `assert` read the counters of the most recent step that was not
itself a `stats`, `assert`, `dom`, `path`, `tags`, `derive_stats`, or `reply`
line.
The request that `assert ssr_parity` makes counts in no step.

Supported `SimDOM` selectors: tag (`button`), attribute presence/equality
(`[disabled]`, `[aria-label="..."]`, `[href="..."]`), descendant (`aside
button`), direct child (`aside > button`), and `:nth-of-type(N)` (1-based).
