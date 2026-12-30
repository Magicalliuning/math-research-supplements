#!/usr/bin/env bash
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
cd "$here"
: "${LEAN_PATH:?Set LEAN_PATH to the Mathlib library and its compiled dependencies}"
: "${PROOF:?Set PROOF to the Proof directory of regulator-relations-lean}"
out=$(mktemp -d)
echo "Checking with Lean output in $out"
export LEAN_PATH="$out:$LEAN_PATH"
lean --version | grep -F 'version 4.34.1,'
(cd "$PROOF" && sha256sum -c "$here/dependency-sha256.txt")
for m in Regulators FixedCounts Fields; do
  lean -j1 -R "$PROOF" -o "$out/$m.olean" "$PROOF/$m.lean"
done
for m in Defs RealRows RowAudit Separation Pair CoreAudit Ratio RatioAudit; do
  lean -j1 -R src -o "$out/$m.olean" "src/$m.lean"
done
