#!/usr/bin/env bash
# Run in lake env with a built Mathlib v4.33.1.
set -euo pipefail
base=$(cd "$(dirname "$0")/.." && pwd)
tmp=$(mktemp -d)
mkdir "$tmp"/{duality,normal,physical,sos,sos_l2,out}
cd "$base"
cp duality/{Laws,Cone,Separate,Phase}.lean "$tmp/duality/"
cp normal/{Factor,Shape,Contact,Cycle,Reduction,Minimax,Bridge}.lean "$tmp/normal/"
cp physical/{Game,Schur,ConvexFlags,Unify}.lean "$tmp/physical/"
cp sos/{PauliAlgebra,Symmetry,CertBridge}.lean level2/sos/FastBridge.lean "$tmp/sos/"
cp level2/sos_l2/*.lean "$tmp/sos_l2/"
cd "$tmp"
export LEAN_NUM_THREADS=1 LEAN_PATH="$tmp/out:${LEAN_PATH:-}"
lean --version
compile() {
  local f
  for f in "$@"; do
    mkdir -p "out/${f%/*}"
    echo "$f"
    lean -j1 -R "$tmp" -o "out/$f.olean" "$f.lean"
  done
}
compile duality/{Laws,Cone,Separate,Phase}
compile normal/{Factor,Shape,Contact,Cycle,Reduction,Minimax,Bridge}
compile physical/{Game,Schur,ConvexFlags,Unify}
compile sos/{PauliAlgebra,Symmetry,CertBridge,FastBridge}
compile sos_l2/Tags sos_l2/Bucket{0..15} sos_l2/Buckets sos_l2/Blk{0..4}_Rows
for f in sos_l2/Blk*_C*.lean; do compile "${f%.lean}"; done
compile sos_l2/Blk{0..4} sos_l2/{Theorem,Audit}
