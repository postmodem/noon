# Testing Noon

Noon verifies the compiler and runtime through unit tests and golden program
suites run via `cargo test` and `nix flake check`.

## Suites

- **Unit tests (`src/`):** Lexer casing/newline stack, parser grammar and
  foreign-idiom hints, diagnostic rendering, SHA-256, linear-time PikeVM regex
  compilation, full screenplay semantic checking, and NIR constant folding,
  constant traps, and strict number parsing in the interpreter. Two unit tests
  compare the compiler's Rust implementations with Node in one `node` run each:
  number
  text (`num_fmt`) against `String(x)` on the edge set (powers of ten from
  1e-7 to 1e21 and their neighbors, subnormals, `Number.MAX_VALUE`,
  `Number.MIN_VALUE`, 2^53 ± 1, and their negations) and 200,000 seeded random
  finite values, passed as hex bit patterns; and `OrderKey` (`order_key`)
  against `runtime/core.mjs` on the 100,000 seeded key pairs of
  `v07_order_key`, comparing `after`, `before`, and `between` in both orders,
  including trap names.
- **`tests/fail/` (`NAME.12pm` + `NAME.err`):** Exact `noon check` diagnostic
  output for trust-boundary leaks, missing policies, mutation purity rules,
  derive cycles, N+1 checks, HTML5 nesting, display modes, styling errors,
  constants that always trap, and type errors. A `NAME/migrations/` directory, when present, is passed as
  `--migrations`.
- **`tests/plan/` & `examples/` (`NAME.12pm` + `NAME.plan`):** Exact `noon plan`
  output and byte-for-byte determinism checks.
- **`tests/drive/` & `examples/` (`NAME.12pm` + `NAME.drive` + `NAME.out`):**
  Deterministic single-process multi-client simulations (also run by
  `checks.sim` inside the Nix build sandbox). A program with a `NAME.err`
  instead of a `NAME.out` is an expected failure: `noon drive` must exit
  nonzero with exactly that stderr.
- **`v07_screenplay_drives` (`tests/drive/v07/NAME.drive` + `NAME.out`):**
  Runs every script in `tests/drive/v07/` against `examples/screenplay.12pm`
  and compares stdout to its `NAME.out`. Each script starts with the setup
  lines of `examples/screenplay.drive`.
- **`primitive_exactness`:** Verifies 53-bit `Int` overflow/division/remainder,
  `-0.0` canonicalization, `NonFiniteFloat`, half-away-from-zero `.round`,
  Unicode scalar-value `.length`/`.slice`, `COLLATE BINARY` string comparison,
  and `OrderKey.between` invariants in Node 22+.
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
- **`v02_color_and_overlay_determinism`:** Verifies canonical `Color(...)` /
  `Color.hex(...)` deduplication and declaration-order independence of `theme`
  and `style` overlays.
- **`v03_query_and_css_checks`:** Verifies zero-parameter `query` checking and
  canonical CSS emission for `Color::Transparent`, `Color::Inherit`,
  `text_align:`, `font_size:`, `FontSize::Inherit`, `Size::Fill`/`Hug`, and
  `Paper::Letter`.
- **`build_determinism`:** Verifies two `noon build` runs produce byte-for-byte
  identical `schema.sql`, `app.css`, `server.mjs`, `client.mjs`,
  `migrator.mjs`, `migrate_entry.mjs`, and `seed_entry.mjs` on both
  `tests/drive/reactivity_and_ssr.12pm` and `examples/screenplay.12pm`.
- **`live_http_server_smoke`:** Seeds `examples/screenplay.12pm` via
  `noon seed --json`, launches `noon run examples/screenplay.12pm --port 0
  --db <tmp>`, authenticates seeded Alice via `Login`, and verifies XSS-safe
  SSR HTML escaping, JSON snapshot, CSS, `Cache-Control: private, no-store` +
  `Vary: Cookie`, anonymous `302` and JSON redirects, CSRF `403` on
  `/_noon/mutate` and `/_noon/action`, live `SignUp` (real RFC 7914 `scrypt` +
  `Set-Cookie` + zero `password_hash` leak), `CreateScreenplay`,
  `ChangePassword` (session rotation), `Logout` (`Max-Age=0`), `Login`, and
  authenticated mutation persistence.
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
  pruning, NULL-safe `SqlPred` pushdown, zero-residual-filter SQL lowering,
  scalar `.count` slices and $O(\Delta)$ client counters, `.offset(n)` /
  `InvalidOffset`, canonical value-semantics `Map<K, V>` wire round-tripping and
  `server`-column stripping, `[T].group_by` (including FK `.id`), pure stable
  `[T].sort_by`, Unicode-scalar `String` / `[T]` / `Int` / `Float` / lazy
  `Option.unwrap_or` stdlib, and linear-time PikeVM `Regex` / `RegexMatch`.
- **`v07_slice1_instants`:** Runs `UpdateBlockText`, `SplitBlock`, and
  `SignUp` against a host whose clock advances 1 ms on every read and checks
  one clock reading per request (two for `SignUp`, which suspends for
  `Password.hash`), equal `stamped`, session, and `Id.new` timestamps, and
  that the built screenplay bundle reads the clock only in its entry points.
- **`v07_slice1_boundary`:** Sends malformed requests over HTTP (raw invalid
  UTF-8, an ill-typed, extra, or missing argument, a malformed `path`, invalid
  JSON, undecodable route parameters) and checks each `400`
  `{"status":"bad_request"}` (or `text/plain` `Bad Request` for HTML routes),
  that argument rejections advance `last_mutation_id`, and that envelope
  rejections change nothing.
- **`v07_order_key`:** Verifies the exact `OrderKey.first` / `.after` /
  `.before` / `.between` values, a 100,000-pair seeded property test over
  existing-format and new-format keys, and the append length bound.
- **`v07_noonmap_btree`:** Inserts 100,000 keys in seeded random order within
  `100,000 × 2 × ⌈log₂ 100,000⌉` key comparisons and checks that `.keys`,
  `.values`, `.entries`, `==`, copying, and wire encoding compare no keys; runs
  a seeded 200,000-operation model test (set, remove, get, has, copy, and
  updates of a copy) over `Int`, `String`, and `Bool` keys against a sorted-array
  reference, checking contents, order, and `==` after every operation; and
  fills and drains B-trees of up to four levels in five orders, checking node
  fill, separators, and leaf depth.
- **`v07_case_table_matches_node_on_every_scalar`:** Compares the generated
  Unicode 17.0 case table with Node's `toLowerCase` / `toUpperCase` on every
  scalar value (alone and in `Final_Sigma` contexts) and checks the fixed
  `.trim` set; the `case_map` unit tests compare `src/case_tables.rs` with the
  runtime table the same way.
- **`v07_case_table_emission`:** Verifies the case table is embedded only in
  modules that call `.to_lower` / `.to_upper` at run time (calls on constant
  strings fold to literals) and that no `noon build` output file contains
  `toLowerCase`, `toUpperCase`, or `.trim()`.
- **`v07_migration_case_mapping`:** Runs a migration whose `fill:`s are
  `row.name.to_lower`, `.to_upper`, and `.trim` and whose `using:` is
  `v.trim.to_lower` over seeded rows containing `ǅ`, `ß`, `ΑΣ`, `ΑΣ.`, `İ`,
  and leading/trailing U+3000, U+FEFF, and U+2028 around a kept U+0085,
  through `noon migrate up` and `noon drive`'s `migrate_to`, and checks every
  stored string against `runtime/core.mjs` and the expected literals. It also
  checks the `noon_lower` / `noon_upper` / `noon_trim` calls in `noon migrate
  plan`, that a migration calling only `.trim` ships no case table, and that
  neither build contains `toLowerCase`, `toUpperCase`, or `.trim()`.
- **`v07_number_text_literals`:** Builds `tests/drive/v07_number_text.12pm`
  and checks that the constants `BIG`, `TINY`, `SMALL`, `MICRO`, and `SUM`
  fold to the literals `"n=1e+21"`, `"1e-7"`, `"1.5e-7"`, `"0.000001"`, and
  `0.30000000000000004` in both `server.mjs` and `client.mjs`.
- **`v07_interp_vs_js`** (in-crate, `src/emit/harness.rs`): Compiles every
  program in `examples/` and `tests/drive/` with the test-only harness
  emission path and runs each harness in Node: every `def`,
  `client def`, compute derive, style, relational derive evaluator (its
  stages over seeded random source rows), and policy rule function (a rule's
  condition over a random viewer, target row, and server action arguments) is
  evaluated on 5,000 seeded random inputs by the NIR interpreter and by the
  emitted JS, and results, trap names, and effect logs (store reads, predicate
  calls, and server tag and component reads answered from a scripted world;
  tag and resource writes, `run`, `call`, `navigate`) must agree. The harness is
  emitted only by a test build of the compiler; `v07_no_emit_harness_command`
  checks that the `noon` CLI rejects `emit-harness` as an unknown command.
- **`v07_ownership_copies`:** Builds a program whose constants the
  interpreter folds (`m2 = m1; m2.set(...)`, a map passed through a `def`
  that returns it, `ys = xs; ys.push(...)`) and calls the same `def`s in the
  emitted JS: both leave the original unchanged; building a 1,000-entry map
  in a loop while passing it to a read-only `def` makes 0 copies
  (`NoonMap.copies`), and each aliased update makes exactly 1.
- **`v07_sort_elision`:** Builds derives whose residual `.where` runs in JS:
  when the chain's `.order` lowers to SQL, the server statement carries the
  `ORDER BY` (keys, collation, `NULLS` rule, and `id` tie-breaker) and the
  evaluator emits no sort; a key SQL cannot order by is sorted by the
  evaluator.
- **`v07_modules_use_typed_equality`:** Builds the screenplay bundle and
  checks that `server.mjs` and `client.mjs`, printed from NIR, call no
  `deepEq` or `toS` (equality and text conversion are typed per operand).

To regenerate expected golden files for review:

```sh
UPDATE_EXPECT=1 nix develop -c cargo test
```

## `noon drive` script commands

| Command | Effect |
|---|---|
| `seed <u64>` | Seed virtual PRNG |
| `clock <ms>` / `advance <ms>` | Set or advance virtual clock (epoch ms) |
| `migrate_to <version>` | Initialize DB lazily and apply pending migrations up to `<version>` (prints `-> aborted (...)` on a `fill:`/`using:` trap) |
| `migrate_up [--allow-destructive]` | Apply remaining pending migrations (prints `-> aborted (...)` on a `fill:`/`using:` trap) |
| `run_seed <SeedName> [<json>] [as <alias>]` | Run compiled seed through `Host`, optionally binding primitive `$alias.field` values (`$$` escapes literal `$`) |
| `sql <SQL>` | Execute raw SQL against the in-memory SQLite DB |
| `client <name> as <user_id \| public>` | Create a simulated browser client with per-client cookie jar and session |
| `connect <name> <path>` | Fetch SSR HTML (following `302` redirects), hydrate `SimDOM`, print chain (`bad_request` for a `400`) |
| `click <name> <selector>` | Dispatch `click` on first matching element (submits enclosing `Form` for enabled `submit` buttons) |
| `input <name> <selector> "<text>"` | Set `.value` and dispatch `input` |
| `focus <name> <selector>` | Dispatch `focus` |
| `submit <name> <selector>` | Dispatch `submit` |
| `mutate <name> <mut> <json> [client_id=...] [mutation_id=...] [schema_version=...]` | Call `/_noon/mutate` directly |
| `action <name> <ActionName> [<json>]` | Call `/_noon/action` directly, updating cookies and refreshing on `session_changed` |
| `refresh <name>` | Fetch fresh route snapshot (following redirects) and apply delta diff (`bad_request` for a `400`) |
| `dom <name>` | Print canonical `SimDOM` snapshot |
| `tags <name> <ClientTag>` | Print sorted entity IDs holding `<ClientTag>` |
| `derive_stats <name> <Derive>` | Print `recomputations=<N> deltas=<M>` from last step |
| `assert ssr_parity <name>` | Verify fresh SSR HTML matches live `SimDOM` |
| `stats <name>` | Print `stats <name>: statements=<n> requests=<n> wire_up=<n> wire_down=<n> dom_ops=<n> renders=<n>` for the previous step |
| `assert <counter> <name> == <n>` / `assert <counter> <name> <= <n>` | Check a counter of the previous step; print `assert dom_ops alice == 0 -> ok`, or fail the script with `assert dom_ops alice == 0 failed: dom_ops=3` |
| `quit` | End simulation |

A line whose first non-blank character is `#` is a comment; `#` is the only
comment form. A line starting with `//` fails the script with
``line 3: `//` is not a comment: use `#` for line comments``.

Each script line is a step, and the driver counts per client and per step:

| Counter | Counts |
|---|---|
| `statements` | statements executed through `Host.sql` while serving the client's requests, including transaction control and the viewer statement |
| `requests` | HTTP requests the client sent, including followed redirects |
| `wire_up` / `wire_down` | UTF-8 bytes of request and response bodies |
| `dom_ops` | `SimDOM` mutations by the client runtime: element, text, and comment creation; insertion and moves; removal; attribute set and removal (including `className` and `disabled`); `.value` sets; text `data` sets. The `.value` that `input` sets is not counted |
| `renders` | view and component instances mounted |

`stats` and `assert` read the counters of the most recent step that was not
itself a `stats`, `assert`, `dom`, `tags`, or `derive_stats` line. The request
that `assert ssr_parity` makes counts in no step.

Supported `SimDOM` selectors: tag (`button`), attribute presence/equality
(`[disabled]`, `[aria-label="..."]`, `[href="..."]`), descendant (`aside
button`), direct child (`aside > button`), and `:nth-of-type(N)` (1-based).
