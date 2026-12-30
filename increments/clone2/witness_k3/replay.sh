#!/usr/bin/env bash
set -euo pipefail
base=$(cd "$(dirname "$0")/.." && pwd)
out=$(mktemp -d)
trap 'rm -rf "$out"' EXIT
mkdir "$out/duality" "$out/normal" "$out/physical" "$out/witness_k3"
lean --version
export LEAN_PATH="$out:${LEAN_PATH:-}"
cd "$base"
for m in Laws Cone Separate Phase; do
  lean -j1 -R "$base" -o "$out/duality/$m.olean" "duality/$m.lean"
done
for m in Factor Shape Contact Cycle Reduction Minimax Bridge; do
  lean -j1 -R "$base" -o "$out/normal/$m.olean" "normal/$m.lean"
done
for m in Game Schur ConvexFlags Unify; do
  lean -j1 -R "$base" -o "$out/physical/$m.olean" "physical/$m.lean"
done
for m in Cayley WitnessK2 WitnessK3 Audit; do
  lean -j1 -R "$base" -o "$out/witness_k3/$m.olean" "witness_k3/$m.lean"
done
