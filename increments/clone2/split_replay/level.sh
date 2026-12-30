#!/usr/bin/env bash
# Run via lake env in a built Mathlib v4.33.1 workspace. Single-core clean build.
set -euo pipefail
base=$(cd "$(dirname "$0")/.." && pwd)
out=$(mktemp -d)
cd "$base"
export LEAN_NUM_THREADS=1 LEAN_PATH="$out:${LEAN_PATH:-}"
lean --version
compile() {
  local sub="$1" m
  shift
  mkdir -p "$out/$sub"
  for m in "$@"; do
    printf '%s  %s/%s\n' "$(date -u +%FT%TZ)" "$sub" "$m"
    lean -j1 -M7800 -R "$base" -o "$out/$sub/$m.olean" "$sub/$m.lean"
  done
}
compile duality Laws Cone Separate Phase
compile normal Factor Shape Contact Cycle Reduction Minimax Bridge
compile physical Game Schur ConvexFlags Unify
compile sos PauliAlgebra Symmetry CertBridge
compile sos_l2 Sparse Tags Bucket{0..15} Buckets Blk{0..4}_Rows
for f in sos_l2/Blk*_C*.lean; do
  name=${f##*/}
  compile sos_l2 "${name%.lean}"
done
compile sos_l2 Blk{0..4} Theorem Audit
echo "Clean replay complete."
