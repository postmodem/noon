# Building & Developing Noon

Noon is a zero-crate Rust compiler targeting Node 22.16+ ESM and SQLite (`STRICT`,
WAL mode), packaged with a Nix flake pinned to `nixos-26.11` in `flake.lock`.

## Prerequisites

With Nix flakes enabled:

```sh
nix develop
```

The dev shell provides `cargo`, `rustc`, `clippy`, `rustfmt`, `rust-analyzer`,
`nodejs_22`, `sqlite`, and `nixfmt`, and sets `NOON_NODE` to the pinned Node 22
binary.

The `proofs` shell adds the pinned Lean 4 toolchain (`lean`, `lake`,
`leanchecker`) to the same tools and sets `NOON_LEAN` to the directory that
holds them:

```sh
nix develop .#proofs
```

The default shell does not contain Lean.

## Verification & checks

Run the complete flake check suite (package build + unit/golden tests, `clippy
-D warnings`, `rustfmt --check`, `nixfmt --check`, sandboxed `sim`
simulations, and `proofs`):

```sh
nix flake check -L
```

`checks.proofs` builds the Lean prelude in `proofs/` (`lake build --wfail`),
rejects `sorry`, `axiom`, `native_decide`, `unsafe`, `implemented_by`, and
`@[extern]`, prints the axioms of every exported theorem (only `propext`,
`Classical.choice`, and `Quot.sound` are allowed), re-checks with
`leanchecker`, rejects every mutant (the prelude and certificate mutants of
`proofs/Mutants/` and the text-level certificate mutants), runs the
`OrderKey`, SQL, JavaScript, and meaning differentials, and runs
`noon prove` on the screenplay through the prove app. It runs offline in the
sandbox, but `nix flake check` now fetches the Lean toolchain (about 0.8 GB
on `x86_64-linux`, a 3.2 GB closure); the default shell stays Lean-free.

The flake also offers:

- `packages.proofs`: the prelude built with `lake build`, with its source hash
  in `noon-prelude.sha256` (the SHA-256 of, for each embedded file in path
  order, its path, a NUL byte, its length in decimal, a NUL byte, and its
  bytes). The compiler embeds the same files (`proofs/lakefile.toml`,
  `proofs/Noon.lean`, and `proofs/Noon/`) through `build.rs`.
- `apps.prove`: `nix run .#prove -- FILE` runs `noon prove` with the pinned
  Lean (`NOON_LEAN`), the prebuilt prelude (`NOON_LEAN_PRELUDE`), and the
  pinned Node (`NOON_NODE`), on a clean machine with flakes enabled.

To verify dev shell isolation (every tool resolves inside `/nix/store/`):

```sh
nix develop -i -k HOME -k TERM -c bash --norc --noprofile -c 'command -v cargo rustc node sqlite3 nixfmt'
nix develop .#proofs -i -k HOME -k TERM -c bash --norc --noprofile -c 'command -v lean lake leanchecker'
```

## Using the `noon` CLI

Run the packaged compiler directly with `nix run . -- <args>` (or build it into
`result/bin/noon` with `nix build`), or use `cargo run -- <args>` inside `nix
develop`:

```sh
# Check types, policies, styles, and HTML5 nesting
nix run . -- check examples/screenplay.noon

# Inspect statement counts, policy SQL, slices, wire columns, and CSS budget
nix run . -- plan examples/screenplay.noon

# Emit SQLite DDL + route queries or atomic CSS
nix run . -- emit-sql examples/screenplay.noon
nix run . -- emit-css examples/screenplay.noon

# Print the Lean certificate, or check it and print the guarantees report
nix run . -- emit-lean examples/screenplay.noon
nix run .#prove -- examples/screenplay.noon

# Build an ESM bundle into ./dist
nix run . -- build examples/screenplay.noon -o dist

# Run a local HTTP server (pass --port 0 for an ephemeral port)
nix run . -- run examples/screenplay.noon --port 3000 --db app.db

# Run deterministic multi-client simulation
nix run . -- drive examples/screenplay.noon examples/screenplay.drive
```

`noon build` writes:

| File | Contents |
|---|---|
| `server.mjs` | The compiled server: statement table, routes, mutations, actions, SSR, and `assetPaths` (the hashed URLs of `client.mjs` and `app.css`) |
| `client.mjs` | One self-contained browser module with no imports: the compiled client program and only the runtime parts it reaches |
| `app.css` | The atomic stylesheet |
| `schema.sql` | The SQLite DDL |
| `manifest.json` | `noon`, `schema_version`, and `stmt_table_sha256` (see `docs/runtime.md`) |
| `core.mjs`, `server_host.mjs`, `migrator.mjs`, `driver.mjs`, `sim_dom.mjs` | The Node runtime modules |
| `run.mjs`, `drive_entry.mjs`, `seed_entry.mjs`, `migrate_entry.mjs` | Entry modules for `noon run`, `noon drive`, `noon seed`, and `noon migrate` |

The server serves `client.mjs` at `/_noon/client.<h>.mjs` and `app.css` at
`/_noon/app.<h>.css`, where `<h>` is the first 16 hex characters of the
SHA-256 of the file's bytes, with immutable caching, and compresses responses
by `Accept-Encoding` (see `docs/runtime.md`).

`noon` resolves the Node runtime from `NOON_NODE` (defaulting to `node` on
`PATH`) and strips `LD_LIBRARY_PATH` before spawning child processes. Bundles
need Node 22.16 or newer (`StatementSync.setReturnArrays`); every bundle entry
module checks the version first and refuses older ones.

## Benchmarks

```sh
nix develop -c node bench/run.mjs
```

`bench/run.mjs` uses only Node built-ins. It runs `cargo build --release` and
uses `target/release/noon` (or the binary named by `NOON_BIN`), builds
`examples/screenplay.noon` into a temporary directory, initializes a database
there through the bundle's own startup, and fills it with direct SQL from a
fixed seed: 1,000 users, 2,000 screenplays with two memberships each, 3,000
blocks in one screenplay owned by `alice@example.com`, and a session row per
client. It starts `run.mjs` on port 0 and measures, with 8 concurrent
keep-alive clients, a warm-up of 10 requests each, and the median of three
3-second rounds: `ssr_rps` and `snapshot_rps` (`GET` of the 3,000-block
`/scripts/:script` as HTML or `application/vnd.noon+json`, no
`Accept-Encoding`) and `mutation_rps` (`UpdateBlockText` keystrokes, one
block and `client_id` per client, each reply checked for the block's row).
`home_ms` is the median of 200 sequential `GET /` requests after 20 warm-up
requests. `first_load_bytes` gives the HTML, `client.mjs`, and `app.css` bytes
of `/scripts/:script` for `identity`, `gzip`, and `brotli`.
`drive_steps_per_s` runs a drive script that adds the same 3,000 blocks to the
`DemoScreenplay` seed, connects, and types 300 keystrokes into one block; it
is the keystroke count over the difference between the median full run and
the median setup-only run (three runs each). The script prints one JSON
object to stdout and its progress to stderr, stops every process it starts,
and removes its temporary directory on exit. Benchmark numbers depend on the
machine; compare runs on the same idle machine.

## Regenerating the Unicode case tables

`src/case_tables.rs` and `src/emit/case_table.js` are generated from the
Unicode 17.0 Character Database by `tools/gen_case_tables.rs`, a standalone
program with no crates that is run by hand; its output is committed. Download
`UnicodeData.txt`, `SpecialCasing.txt`, and `DerivedCoreProperties.txt` from
<https://www.unicode.org/Public/17.0.0/ucd/> into a directory outside the
repository, then from the repository root:

```sh
nix develop -c rustc --edition 2024 -O -o target/gen_case_tables tools/gen_case_tables.rs
nix develop -c target/gen_case_tables <ucd-dir>
```

Each generated file records the source URLs and the SHA-256 of each input in
its header. The `v07_case_table_matches_node_on_every_scalar` suite test and
the `case_map` unit tests check the result against Node's `toLowerCase` /
`toUpperCase` (which must report `process.versions.unicode` `17.0`) on every
Unicode scalar value.
