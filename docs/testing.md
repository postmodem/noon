# Testing Noon

Noon verifies the compiler and runtime through unit tests and golden program
suites run via `cargo test` and `nix flake check`.

## Suites

- **Unit tests (`src/`):** Lexer casing/newline stack, parser grammar and
  foreign-idiom hints, diagnostic rendering, SHA-256, linear-time PikeVM regex
  compilation, and full screenplay semantic checking.
- **`tests/fail/` (`NAME.12pm` + `NAME.err`):** Exact `noon check` diagnostic
  output for trust-boundary leaks, missing policies, mutation purity rules,
  derive cycles, N+1 checks, HTML5 nesting, display modes, styling errors, and
  type errors.
- **`tests/plan/` & `examples/` (`NAME.12pm` + `NAME.plan`):** Exact `noon plan`
  output and byte-for-byte determinism checks.
- **`tests/drive/` & `examples/` (`NAME.12pm` + `NAME.drive` + `NAME.out`):**
  Deterministic single-process multi-client simulations (also run by
  `checks.sim` inside the Nix build sandbox).
- **`primitive_exactness`:** Verifies 53-bit `Int` overflow/division/remainder,
  `-0.0` canonicalization, `NonFiniteFloat`, half-away-from-zero `.round`,
  Unicode scalar-value `.length`/`.slice`, `COLLATE BINARY` string comparison,
  and `OrderKey.between` invariants in Node 22+.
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
  `InvalidOffset`, canonical copy-on-write `Map<K, V>` wire round-tripping and
  `server`-column stripping, `[T].group_by` (including FK `.id`), pure stable
  `[T].sort_by`, Unicode-scalar `String` / `[T]` / `Int` / `Float` / lazy
  `Option.unwrap_or` stdlib, and linear-time PikeVM `Regex` / `RegexMatch`.

To regenerate expected golden files for review:

```sh
UPDATE_EXPECT=1 nix develop -c cargo test
```

## `noon drive` script commands

| Command | Effect |
|---|---|
| `seed <u64>` | Seed virtual PRNG |
| `clock <ms>` / `advance <ms>` | Set or advance virtual clock (epoch ms) |
| `migrate_to <version>` | Initialize DB lazily and apply migrations `0001..=<version>` |
| `migrate_up [--allow-destructive]` | Apply remaining pending migrations |
| `run_seed <SeedName> [<json>] [as <alias>]` | Run compiled seed through `Host`, optionally binding primitive `$alias.field` values (`$$` escapes literal `$`) |
| `sql <SQL>` | Execute raw SQL against the in-memory SQLite DB |
| `client <name> as <user_id \| public>` | Create a simulated browser client with per-client cookie jar and session |
| `connect <name> <path>` | Fetch SSR HTML (following `302` redirects), hydrate `SimDOM`, print chain |
| `click <name> <selector>` | Dispatch `click` on first matching element (submits enclosing `Form` for enabled `submit` buttons) |
| `input <name> <selector> "<text>"` | Set `.value` and dispatch `input` |
| `focus <name> <selector>` | Dispatch `focus` |
| `submit <name> <selector>` | Dispatch `submit` |
| `mutate <name> <mut> <json> [client_id=...] [mutation_id=...] [schema_version=...]` | Call `/_noon/mutate` directly |
| `action <name> <ActionName> [<json>]` | Call `/_noon/action` directly, updating cookies and refreshing on `session_changed` |
| `refresh <name>` | Fetch fresh route snapshot (following redirects) and apply delta diff |
| `dom <name>` | Print canonical `SimDOM` snapshot |
| `tags <name> <ClientTag>` | Print sorted entity IDs holding `<ClientTag>` |
| `derive_stats <name> <Derive>` | Print `recomputations=<N> deltas=<M>` from last step |
| `assert ssr_parity <name>` | Verify fresh SSR HTML matches live `SimDOM` |
| `quit` | End simulation |

Supported `SimDOM` selectors: tag (`button`), attribute presence/equality
(`[disabled]`, `[aria-label="..."]`, `[href="..."]`), descendant (`aside
button`), direct child (`aside > button`), and `:nth-of-type(N)` (1-based).
