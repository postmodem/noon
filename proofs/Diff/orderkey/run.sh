#!/usr/bin/env bash
# The `OrderKey` differential test: the Lean model, `src/order_key.rs`, and
# `runtime/core.mjs` compute the same six results for every pair of the
# corpus, and the three outputs must be byte-identical.
#
#   run.sh LEAN_EXE RUST_EXE RUNTIME_CORE_MJS OUT_DIR
#
# LEAN_EXE is `orderkey-diff` (`lake build orderkey-diff` in `proofs/`), and
# RUST_EXE is `harness.rs` compiled with `rustc --edition 2024 -O`. Needs
# `node` on PATH. Writes the corpus and the outputs to OUT_DIR.
set -euo pipefail
if [ $# -ne 4 ]; then
  echo "usage: run.sh LEAN_EXE RUST_EXE RUNTIME_CORE_MJS OUT_DIR" >&2
  exit 2
fi
lean=$1
rust=$2
core=$3
out=$4
here=$(cd "$(dirname "$0")" && pwd)
pairs=1485300
results=$((pairs * 6))
mkdir -p "$out"

"$lean" corpus > "$out/corpus.txt"
"$rust" corpus > "$out/corpus.rust.txt"
if ! cmp "$out/corpus.txt" "$out/corpus.rust.txt"; then
  echo "orderkey: the Lean and Rust harnesses generate different corpora" >&2
  exit 1
fi
count=$(wc -l < "$out/corpus.txt")
if [ "$count" -ne "$pairs" ]; then
  echo "orderkey: corpus has $count pairs, expected $pairs" >&2
  exit 1
fi

"$lean" run "$out/corpus.txt" > "$out/lean.txt"
"$rust" run "$out/corpus.txt" > "$out/rust.txt"
node "$here/harness.mjs" "$core" "$out/corpus.txt" > "$out/js.txt"

status=0
for other in rust js; do
  if ! cmp -s "$out/lean.txt" "$out/$other.txt"; then
    status=1
    echo "orderkey: lean != $other; first differences (pair | lean | $other):" >&2
    paste -d'|' "$out/corpus.txt" "$out/lean.txt" "$out/$other.txt" \
      | awk -F'|' '$2 != $3 && shown < 5 { print; shown++ }' >&2
  fi
done
count=$(wc -l < "$out/lean.txt")
if [ "$count" -ne "$pairs" ]; then
  echo "orderkey: output has $count lines, expected $pairs" >&2
  status=1
fi
if [ "$status" -eq 0 ]; then
  echo "orderkey: lean, rust, and js agree on $pairs key pairs ($results results)"
fi
exit $status
