#!/usr/bin/env bash
# Checks that every mutant under `Mutants/` is rejected, each by the guard
# that is there to reject it.
#
#   run.sh WORK_DIR
#
# Run in `proofs/` after `lake build Noon Examples`. Needs `lake`, `lean`,
# `leanchecker`, and `patch` on PATH. Writes logs and mutated copies of the
# prelude under WORK_DIR.
#
# Certificate mutants (`Cert*.lean`) are built, audited, and re-checked:
#   CertSorry         `certified` not proved          rejected by the axiom audit
#   CertNativeDecide  `certified` by `native_decide`  rejected by the axiom audit
#   CertSkipKernel    the kernel turned off           rejected by `leanchecker`
# Prelude mutants (`*.patch`) are applied to a copy of the prelude, which
# must then fail to build:
#   meaning-ignores-forbid  `meaning` without `forbid`   the soundness proofs fail
#   guarantees-true         `Guarantees` is `True`       the guard theorem fails
set -euo pipefail
if [ $# -ne 1 ]; then
  echo "usage: run.sh WORK_DIR" >&2
  exit 2
fi
work=$1
here=$(cd "$(dirname "$0")" && pwd)
proofs=$(cd "$here/.." && pwd)
mkdir -p "$work"
cd "$proofs"

# Prints who rejects a certificate mutant: lean, audit, leanchecker, or nobody.
rejected_by() {
  local name=$1
  if ! lake build "+Mutants.$name" > "$work/$name.build.log" 2>&1; then
    echo lean
    return
  fi
  printf 'import Mutants.%s\n#print axioms Mutant.guarantees\n' "$name" > "$work/$name.audit.lean"
  if ! lake env lean "$work/$name.audit.lean" > "$work/$name.audit.txt" 2>&1; then
    echo lean
    return
  fi
  local flat
  flat=$(tr '\n' ' ' < "$work/$name.audit.txt" | sed 's/  */ /g; s/ $//')
  case "$flat" in
    "'Mutant.guarantees' does not depend on any axioms") ;;
    "'Mutant.guarantees' depends on axioms: ["*"]")
      if printf '%s\n' "$flat" | sed 's/^[^[]*\[//; s/\]$//' | tr ',' '\n' | sed 's/^ *//; s/ *$//' \
          | grep -q -v -x -E 'propext|Classical\.choice|Quot\.sound'; then
        echo audit
        return
      fi ;;
    *)
      echo audit
      return ;;
  esac
  if ! lake env leanchecker "Mutants.$name" > "$work/$name.leanchecker.log" 2>&1; then
    echo leanchecker
    return
  fi
  echo nobody
}

cert_mutant() {
  local name=$1 expect=$2 got
  got=$(rejected_by "$name")
  if [ "$got" != "$expect" ]; then
    echo "mutants: $name: expected rejection by $expect, got $got" >&2
    exit 1
  fi
  echo "mutant $name: rejected by $got"
}

# Applies a patch to a copy of the prelude and expects the build to fail in
# FILE, at or after the line of the first match of FROM when it is given.
prelude_mutant() {
  local name=$1 file=$2 from=${3:-}
  local dir="$work/$name"
  mkdir -p "$dir"
  cp -r "$proofs/." "$dir/"
  chmod -R u+w "$dir"
  (cd "$dir" && patch -s -p1 < "$here/$name.patch")
  if (cd "$dir" && lake build Noon > "$work/$name.build.log" 2>&1); then
    echo "mutants: $name: the mutated prelude builds" >&2
    exit 1
  fi
  local errors
  errors=$(grep -E '^error: [^ ]+\.lean:[0-9]+:' "$work/$name.build.log" || true)
  if [ -z "$errors" ]; then
    echo "mutants: $name: the build failed without a Lean error" >&2
    exit 1
  fi
  if printf '%s\n' "$errors" | grep -q -v "^error: $file:"; then
    echo "mutants: $name: an error outside $file" >&2
    exit 1
  fi
  if [ -n "$from" ]; then
    local start
    start=$(grep -n -m 1 -F "$from" "$dir/$file" | cut -d: -f1)
    if printf '%s\n' "$errors" | sed -E 's/^error: [^:]+:([0-9]+):.*/\1/' \
        | awk -v s="$start" '$1 < s { bad = 1 } END { exit !bad }'; then
      echo "mutants: $name: an error before \`$from\`" >&2
      exit 1
    fi
  fi
  echo "mutant $name: rejected by lean in $file"
}

cert_mutant CertSorry audit
cert_mutant CertNativeDecide audit
cert_mutant CertSkipKernel leanchecker
prelude_mutant meaning-ignores-forbid Noon/LowerSound.lean
prelude_mutant guarantees-true Noon/Cert.lean 'theorem guarantees_not_trivial'
