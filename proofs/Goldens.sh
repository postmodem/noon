#!/usr/bin/env bash
# Proves certificate modules: each is built, so the kernel checks its
# `certified` and `guarantees`; the axioms of its `guarantees` are audited;
# and `leanchecker` checks the module again in a separate process.
#
#   Goldens.sh WORK_DIR CERT_LEAN…
#
# Run in `proofs/` after `lake build Noon`. Needs `lake`, `lean`, and
# `leanchecker` on PATH. Copies the certificates into `Goldens/`, the
# sources of the `Goldens` library, and writes the audits under WORK_DIR.
set -euo pipefail
if [ $# -lt 2 ]; then
  echo "usage: Goldens.sh WORK_DIR CERT_LEAN…" >&2
  exit 2
fi
work=$1
shift
mkdir -p "$work" Goldens
names=()
for cert in "$@"; do
  name=$(basename "$cert" .lean)
  cp "$cert" "Goldens/$name.lean"
  names+=("$name")
done
lake build --wfail Goldens
for name in "${names[@]}"; do
  printf 'import Goldens.%s\n#print axioms guarantees\n' "$name" > "$work/$name.audit.lean"
  lake env lean "$work/$name.audit.lean" > "$work/$name.audit.txt"
  line=$(tr '\n' ' ' < "$work/$name.audit.txt" | sed 's/  */ /g; s/ $//')
  case "$line" in
    "'guarantees' does not depend on any axioms") ;;
    "'guarantees' depends on axioms: ["*"]")
      if printf '%s\n' "$line" | sed 's/^[^[]*\[//; s/\]$//' | tr ',' '\n' | sed 's/^ *//; s/ *$//' \
          | grep -q -v -x -E 'propext|Classical\.choice|Quot\.sound'; then
        echo "goldens: $name: $line" >&2
        exit 1
      fi ;;
    *)
      echo "goldens: $name: unexpected audit output: $line" >&2
      exit 1 ;;
  esac
  lake env leanchecker "Goldens.$name"
done
echo "goldens: ${#names[@]} certificates proved, audited, and re-checked"
