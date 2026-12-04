#!/usr/bin/env bash
# The JavaScript differential test: 100,000 generated decisions evaluated by
# the Lean model and by Node with the runtime's `idOf`.
#
#   run.sh LEAN_EXE RUNTIME_CORE_MJS OUT_DIR
#
# LEAN_EXE is `js-diff` (`lake build js-diff` in `proofs/`). Needs `node` on
# PATH. Writes the cases to OUT_DIR.
set -euo pipefail
if [ $# -ne 3 ]; then
  echo "usage: run.sh LEAN_EXE RUNTIME_CORE_MJS OUT_DIR" >&2
  exit 2
fi
lean=$1
core=$2
out=$3
here=$(cd "$(dirname "$0")" && pwd)
mkdir -p "$out"
"$lean" 100000 > "$out/cases.jsonl"
count=$(wc -l < "$out/cases.jsonl")
if [ "$count" -ne 100000 ]; then
  echo "js: $count decisions generated, expected 100000" >&2
  exit 1
fi
node "$here/check.mjs" "$core" "$out/cases.jsonl"
