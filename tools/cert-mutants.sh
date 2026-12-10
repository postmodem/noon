#!/usr/bin/env bash
# Checks that every text-level certificate mutant is rejected by Lean, and by
# the `certify` item meant to reject it.
#
#   cert-mutants.sh PROOFS_DIR MUTANTS_DIR
#
# PROOFS_DIR is a built `proofs/` (`lake build Noon`); MUTANTS_DIR holds
# `NAME.lean` and `expected` (`NAME ITEM` lines), as written by the unit test
# `emit::lean::tests::v08_certificate_mutants` with `NOON_MUTANTS_DIR` set.
set -euo pipefail
if [ $# -ne 2 ]; then
  echo "usage: cert-mutants.sh PROOFS_DIR MUTANTS_DIR" >&2
  exit 2
fi
mutants=$(cd "$2" && pwd)
cd "$1"
count=0
while read -r name item; do
  if lake env lean "$mutants/$name.lean" > "$mutants/$name.log" 2>&1; then
    echo "cert-mutants: $name: accepted by Lean" >&2
    exit 1
  fi
  grep -v '^theorem ' "$mutants/$name.lean" > "$mutants/$name.explain.lean"
  echo '#eval IO.println (Noon.explainLine cert)' >> "$mutants/$name.explain.lean"
  line=$(lake env lean "$mutants/$name.explain.lean" 2>&1 | tail -n 1)
  case "$line" in
    "item $item:"*) echo "mutant $name: rejected by item $item: ${line#item $item: }" ;;
    *)
      echo "cert-mutants: $name: expected rejection by item $item, got: $line" >&2
      exit 1 ;;
  esac
  count=$((count + 1))
done < "$mutants/expected"
if [ "$count" -lt 15 ]; then
  echo "cert-mutants: only $count mutants" >&2
  exit 1
fi
