#!/usr/bin/env bash
set -euo pipefail
base=$(cd "$(dirname "$0")/.." && pwd)
out=$(mktemp -d)
cd "$base"
export LEAN_NUM_THREADS=1 LEAN_PATH="$out:${LEAN_PATH:-}"
lean --version
for f in duality/{Laws,Cone,Separate,Phase} normal/{Factor,Shape,Contact,Cycle,Reduction,Minimax,Bridge} physical/{Game,Schur,ConvexFlags,Unify} sos/{PauliAlgebra,Symmetry} word_bound/{Orbit,Symmetric,Family,Audit}; do
  mkdir -p "$out/${f%/*}"
  lean -j1 -M7800 -R "$base" -o "$out/$f.olean" "$f.lean"
done
