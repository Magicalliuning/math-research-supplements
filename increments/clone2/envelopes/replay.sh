#!/usr/bin/env bash
set -euo pipefail
base=$(cd "$(dirname "$0")/.." && pwd)
tmp=$(mktemp -d)
cd "$base"
export LEAN_NUM_THREADS=1
lean --version
export LEAN_PATH="$tmp:${LEAN_PATH:-}"
for f in duality/{Laws,Cone,Separate,Phase} normal/{Factor,Shape,Contact,Cycle,Reduction,Minimax,Bridge} physical/{Game,Schur,ConvexFlags,Unify}; do
  mkdir -p "$tmp/${f%/*}"
  lean -j1 -M7800 -R "$base" -o "$tmp/$f.olean" "$f.lean"
done
mkdir "$tmp/envelopes"
for m in Response Hierarchy Finite Rates Audit; do
  echo "envelopes/$m"
  lean -j1 -M7800 -R "$base" -o "$tmp/envelopes/$m.olean" "envelopes/$m.lean"
done
echo "Clean replay complete."
