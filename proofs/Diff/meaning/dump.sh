#!/usr/bin/env bash
# Writes the dump of a certificate that `meaning-diff` reads: its names,
# schema, and rules.
#
#   dump.sh CERT_LEAN OUT_DUMP
#
# CERT_LEAN is a certificate module as `noon emit-lean` prints it. Run in
# `proofs/` after `lake build meaning-diff`; needs `lake` on PATH. The
# certificate's two theorems are left out, so nothing is proved here.
set -euo pipefail
if [ $# -ne 2 ]; then
  echo "usage: dump.sh CERT_LEAN OUT_DUMP" >&2
  exit 2
fi
cert=$1
out=$2
work=$(mktemp -d)
{
  echo 'import Diff.MeaningData'
  grep -v '^theorem ' "$cert"
  echo '#eval Diff.Meaning.printDump cert'
} > "$work/Dump.lean"
lake env lean "$work/Dump.lean" > "$out"
rm "$work/Dump.lean"
rmdir "$work"
if [ "$(head -n 1 "$out")" != "noon-meaning-dump 1" ]; then
  echo "meaning: $cert did not produce a dump" >&2
  exit 1
fi
