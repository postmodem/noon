# Testing Noon

Noon verifies the compiler and runtime through unit tests and golden program
suites run via `cargo test` and `nix flake check`.

## Suites

- **Unit tests (`src/`):** Lexer casing/newline stack, parser grammar and
  foreign-idiom hints, diagnostic rendering, SHA-256, and full screenplay
  semantic checking.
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
  identical `schema.sql`, `app.css`, `server.mjs`, and `client.mjs`.
- **`live_http_server_smoke`:** Launches `noon run examples/screenplay.12pm
  --port 0 --db <tmp>`, seeds SQLite with an XSS payload (`</script>`), verifies
  SSR HTML escaping, JSON snapshot, CSS, CSRF `403`, authenticated mutation
  persistence, and updated SSR output.

To regenerate expected golden files for review:

```sh
UPDATE_EXPECT=1 nix develop -c cargo test
```

## `noon drive` script commands

| Command | Effect |
|---|---|
| `seed <u64>` | Seed virtual PRNG |
| `clock <ms>` / `advance <ms>` | Set or advance virtual clock (epoch ms) |
| `sql <SQL>` | Execute raw SQL against the in-memory SQLite DB |
| `client <name> as <user_id \| public>` | Create a simulated browser client and session |
| `connect <name> <path>` | Fetch SSR HTML, hydrate `SimDOM`, print status |
| `click <name> <selector>` | Dispatch `click` on first matching element |
| `input <name> <selector> "<text>"` | Set `.value` and dispatch `input` |
| `focus <name> <selector>` | Dispatch `focus` |
| `submit <name> <selector>` | Dispatch `submit` |
| `mutate <name> <mut> <json> [client_id=...] [mutation_id=...] [schema_version=...]` | Call `/_noon/mutate` directly |
| `refresh <name>` | Fetch fresh route snapshot and apply delta diff |
| `dom <name>` | Print canonical `SimDOM` snapshot |
| `tags <name> <ClientTag>` | Print sorted entity IDs holding `<ClientTag>` |
| `derive_stats <name> <Derive>` | Print `recomputations=<N> deltas=<M>` from last step |
| `assert ssr_parity <name>` | Verify fresh SSR HTML matches live `SimDOM` |
| `quit` | End simulation |

Supported `SimDOM` selectors: tag (`button`), attribute presence/equality
(`[disabled]`, `[aria-label="..."]`, `[href="..."]`), descendant (`aside
button`), direct child (`aside > button`), and `:nth-of-type(N)` (1-based).
