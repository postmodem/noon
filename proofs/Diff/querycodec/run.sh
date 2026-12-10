#!/usr/bin/env bash
# The `QueryCodec` 3-way differential test: the Lean model,
# `src/query_codec.rs`, and the codec in `runtime/core.mjs` compute the same
# results for every input of the corpus, and the three outputs must be
# byte-identical.
#
#   run.sh LEAN_EXE RUST_EXE RUNTIME_CORE_MJS OUT_DIR
#
# LEAN_EXE is `querycodec-diff` (`lake build querycodec-diff` in `proofs/`),
# and RUST_EXE is `harness.rs` compiled with `rustc --edition 2024 -O`. Needs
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
mkdir -p "$out"

"$lean" corpus > "$out/corpus.txt"
count=$(wc -l < "$out/corpus.txt")
if [ "$count" -lt 60000 ]; then
  echo "querycodec: corpus has $count inputs, expected at least 60000" >&2
  exit 1
fi

"$lean" run "$out/corpus.txt" > "$out/lean.txt"
"$rust" run "$out/corpus.txt" > "$out/rust.txt"
node "$here/harness.mjs" "$core" "$out/corpus.txt" > "$out/js.txt"

status=0
for other in rust js; do
  if ! cmp -s "$out/lean.txt" "$out/$other.txt"; then
    status=1
    echo "querycodec: lean != $other; first differences (input | lean | $other):" >&2
    paste -d'|' "$out/corpus.txt" "$out/lean.txt" "$out/$other.txt" \
      | awk -F'|' '$2 != $3 && shown < 5 { print; shown++ }' >&2
  fi
done
out_count=$(wc -l < "$out/lean.txt")
if [ "$out_count" -ne "$count" ]; then
  echo "querycodec: output has $out_count lines, expected $count" >&2
  status=1
fi
# The corpus reaches both outcomes of decoding and of every query schema.
for pattern in ' - ' ' x' 'e1,' ',i2 ' 'f?' 'f$'; do
  if ! grep -q -E -- "$pattern" "$out/lean.txt"; then
    echo "querycodec: corpus output never matches '$pattern'" >&2
    status=1
  fi
done
if [ "$status" -eq 0 ]; then
  echo "querycodec: lean, rust, and js agree on $count inputs"
fi
exit $status
