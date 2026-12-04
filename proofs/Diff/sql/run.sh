#!/usr/bin/env bash
# The SQL differential test: 100,000 generated statements over 4,000 generated
# databases, evaluated by the Lean model and by `node:sqlite`.
#
#   run.sh LEAN_EXE OUT_DIR
#
# LEAN_EXE is `sql-diff` (`lake build sql-diff` in `proofs/`). Needs `node`
# on PATH. Writes the cases to OUT_DIR.
set -euo pipefail
if [ $# -ne 2 ]; then
  echo "usage: run.sh LEAN_EXE OUT_DIR" >&2
  exit 2
fi
lean=$1
out=$2
here=$(cd "$(dirname "$0")" && pwd)
mkdir -p "$out"
"$lean" 4000 25 > "$out/cases.jsonl"
count=$(grep -c '^{"sql"' "$out/cases.jsonl")
if [ "$count" -ne 100000 ]; then
  echo "sql: $count statements generated, expected 100000" >&2
  exit 1
fi
node --no-warnings "$here/check.mjs" "$out/cases.jsonl"
