# Noon

**A compiled full-stack web language.**

You write scopes, entities, components, tags, authorization policies,
derivations, mutations, visual styles, routes, and reactive views in one
language. The compiler enforces the boundary between database, server, and
browser, prints every SQL slice, policy dependency, wire tuple, and atomic CSS
rule before you run, and simulates server and multiple browser clients together
deterministically.

Source files end in `.12pm`.

## The idea

Web applications usually split one domain across SQL, an ORM, a server
framework, an API schema, CSS files, a client cache, and a UI library. Noon
puts the full-stack domain into a single compiled language built in broad
daylight:

- **Explicit boundaries:** Data is explicitly `synced`, `server`, or `local`.
  Server-only tables and columns cannot cross into client views, and every
  scope and global synced entity carries a default-deny Cedar-style `policy`.
- **Compiler introspection (`noon plan`):** Inspect `schema_version`, hoisted
  route guards, read-revocation and write-policy dependencies, shredded SQL
  slices, derive DAGs, index warnings, and CSS rule budgets without running the
  app.
- **Compiler-owned styling:** Zero `.css` files and zero `class="..."` strings.
  Named `theme`, `page`, and `style` declarations compile to deduplicated
  `@layer` atomic CSS alongside compile-time HTML5 nesting and accessibility
  checks.
- **Deterministic full-stack simulation (`noon drive`):** Run in-memory SQLite,
  the compiled server, and multiple simulated clients (executing compiled client
  ESM against `SimDOM`) in one deterministic process with exact, repeatable
  output and SSR parity checks.

## Quick start

```sh
nix run . -- plan examples/screenplay.12pm
nix run . -- drive examples/screenplay.12pm examples/screenplay.drive
nix run . -- run examples/screenplay.12pm --port 3000 --db screenplay.db
```

Inside `nix develop` (or with `direnv allow`), run `cargo run -- ...` or `cargo test`.

## Documentation

- [`docs/principles.md`](docs/principles.md) — design principles
- [`docs/language.md`](docs/language.md) — language reference (`0.1`)
- [`docs/building.md`](docs/building.md) — building, Nix flake, and CLI usage
- [`docs/runtime.md`](docs/runtime.md) — Node 22+ SQLite runtime, wire protocol,
  and CSS/DOM lowering
- [`docs/testing.md`](docs/testing.md) — golden test suites and `noon drive`
- [`examples/screenplay.12pm`](examples/screenplay.12pm) — multi-pane
  collaborative screenplay workspace example

## License

MIT.
