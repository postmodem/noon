#!/usr/bin/env bash
# The `KeyBind` 2-way differential test: the Lean model
# (`Noon.KeyBind.dispatchKey`) and `runtime/client_view.mjs::matchKeyBind`
# agree on every generated dispatch case.
#
#   run.sh LEAN_EXE RUNTIME_CLIENT_VIEW_MJS OUT_DIR
#
# LEAN_EXE is `keybind-diff` (`lake build keybind-diff` in `proofs/`). Needs
# `node` on PATH. Writes the generated cases to OUT_DIR.
set -euo pipefail
if [ $# -ne 3 ]; then
  echo "usage: run.sh LEAN_EXE RUNTIME_CLIENT_VIEW_MJS OUT_DIR" >&2
  exit 2
fi
lean=$1
client_view=$2
out=$3
here=$(cd "$(dirname "$0")" && pwd)
mkdir -p "$out"

"$lean" > "$out/cases.jsonl"
count=$(wc -l < "$out/cases.jsonl")
if [ "$count" -lt 5000 ]; then
  echo "keybind: $count cases generated, expected at least 5000" >&2
  exit 1
fi
node "$here/harness.mjs" "$client_view" "$out/cases.jsonl"
