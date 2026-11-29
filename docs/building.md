# Building & Developing Noon

Noon is a zero-crate Rust compiler targeting Node 22+ ESM and SQLite (`STRICT`,
WAL mode), packaged with a pinned Nix flake.

## Prerequisites

With Nix flakes enabled:

```sh
nix develop
```

The dev shell provides `cargo`, `rustc`, `clippy`, `rustfmt`, `rust-analyzer`,
`nodejs_22`, `sqlite`, and `nixfmt`, and sets `NOON_NODE` to the pinned Node 22
binary.

## Verification & checks

Run the complete flake check suite (package build + unit/golden tests, `clippy
-D warnings`, `rustfmt --check`, `nixfmt --check`, and sandboxed `sim`
simulations):

```sh
nix flake check -L
```

To verify dev shell isolation (every tool resolves inside `/nix/store/`):

```sh
nix develop -i -k HOME -k TERM -c bash --norc --noprofile -c 'command -v cargo rustc node sqlite3 nixfmt'
```

## Using the `noon` CLI

```sh
# Check types, policies, styles, and HTML5 nesting
noon check examples/screenplay.12pm

# Inspect schema_version, hoisted guards, SQL slices, derives, and CSS budget
noon plan examples/screenplay.12pm

# Emit SQLite DDL + route queries or atomic CSS
noon emit-sql examples/screenplay.12pm
noon emit-css examples/screenplay.12pm

# Build an ESM bundle into ./dist
noon build examples/screenplay.12pm -o dist

# Run a local HTTP server (pass --port 0 for an ephemeral port)
noon run examples/screenplay.12pm --port 3000 --db app.db

# Run deterministic multi-client simulation
noon drive examples/screenplay.12pm examples/screenplay.drive
```

`noon` resolves the Node 22+ runtime from `NOON_NODE` (defaulting to `node` on
`PATH`) and strips `LD_LIBRARY_PATH` before spawning child processes.
