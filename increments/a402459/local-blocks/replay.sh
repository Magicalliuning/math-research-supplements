#!/usr/bin/env bash
set -euo pipefail

# Clean independent replay script for `local-blocks` (Lean 4.33.1 + Mathlib)
# Expects `lean` and `LEAN_PATH` configured (e.g., via `source ~/build/oma-math/env.sh`).

export OMP_NUM_THREADS=1
export OPENBLAS_NUM_THREADS=1
export MKL_NUM_THREADS=1
export LEAN_NUM_THREADS=1

SRC_DIR="$(cd "$(dirname "$0")" && pwd)"
OUT_DIR="${OUT_DIR:-$SRC_DIR/out}"
mkdir -p "$OUT_DIR"
export LEAN_PATH="$OUT_DIR:${LEAN_PATH:-}"

MEM_LIMIT="${MEM_LIMIT:-6144}"

echo "=== Lean version ==="
lean --version

for mod in Support FourBlocks DigitType MultiBlocks LocalBlocks Cert40 Checks; do
  echo "=== Building $mod.lean ==="
  /usr/bin/time -f "ELAPSED=%es MAXRSS=%MKB" \
    lean -j1 -M"$MEM_LIMIT" -DwarningAsError=true \
    -R "$SRC_DIR" -o "$OUT_DIR/$mod.olean" "$SRC_DIR/$mod.lean"
done

echo "=== Auditing axioms (Audit.lean) ==="
/usr/bin/time -f "ELAPSED=%es MAXRSS=%MKB" \
  lean -j1 -M"$MEM_LIMIT" -DwarningAsError=true \
  -R "$SRC_DIR" "$SRC_DIR/Audit.lean"

echo "=== REPLAY_PASS:local-blocks ==="
