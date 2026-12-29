#!/usr/bin/env bash
set -euo pipefail
export OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 MKL_NUM_THREADS=1 LEAN_NUM_THREADS=1
DIR="$(cd "$(dirname "$0")" && pwd)"
OUT="$DIR/out"
mkdir -p "$OUT"
export LEAN_PATH="$OUT${LEAN_PATH:+:$LEAN_PATH}"
for m in Support FourBlocks DigitType MultiBlocks TwelveCert Checks; do
  echo "=== Building $m (-DwarningAsError=true) ==="
  lean -j1 -M6144 -DwarningAsError=true -R "$DIR" -o "$OUT/$m.olean" "$DIR/$m.lean"
done
echo "=== Axiom Audit ==="
lean -j1 -M6144 -R "$DIR" "$DIR/Audit.lean"
echo "=== REPLAY_PASS:twelve-blocks ==="
