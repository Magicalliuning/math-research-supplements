#!/usr/bin/env bash
set -euo pipefail
base=$(cd "$(dirname "$0")/.." && pwd)
out=$(mktemp -d)
trap 'rm -rf "$out"' EXIT
mkdir -p "$out/duality" "$out/normal" "$out/physical" "$out/sos" "$out/sos_l1x1"
lean --version
export LEAN_NUM_THREADS=1
export LEAN_PATH="$out:${LEAN_PATH:-}"
JOBS="${JOBS:-1}"
MEM="${LEAN_MEM_MB:-8192}"
cd "$base"

run_batch() {
  local dir="$1"; shift
  if [ "$JOBS" -le 1 ]; then
    for m in "$@"; do
      lean -j1 -M"$MEM" -R "$base" -o "$out/$dir/$m.olean" "$dir/$m.lean"
    done
    return 0
  fi
  local pids=()
  local failed=0
  for m in "$@"; do
    while [ "$(jobs -rp | wc -l)" -ge "$JOBS" ]; do sleep 0.3; done
    lean -j1 -M"$MEM" -R "$base" -o "$out/$dir/$m.olean" "$dir/$m.lean" &
    pids+=($!)
  done
  for p in "${pids[@]}"; do wait "$p" || failed=1; done
  return $failed
}

for m in Laws Cone Separate Phase; do
  lean -j1 -M"$MEM" -R "$base" -o "$out/duality/$m.olean" "duality/$m.lean"
done
for m in Factor Shape Contact Cycle Reduction Minimax Bridge; do
  lean -j1 -M"$MEM" -R "$base" -o "$out/normal/$m.olean" "normal/$m.lean"
done
for m in Game Schur ConvexFlags Unify; do
  lean -j1 -M"$MEM" -R "$base" -o "$out/physical/$m.olean" "physical/$m.lean"
done
for m in PauliAlgebra Symmetry CertBridge FastBridge; do
  lean -j1 -M"$MEM" -R "$base" -o "$out/sos/$m.olean" "sos/$m.lean"
done

lean -j1 -M"$MEM" -R "$base" -o "$out/sos_l1x1/Tags.olean" "sos_l1x1/Tags.lean"
run_batch sos_l1x1 Bucket0 Bucket1 Bucket2 Bucket3 Bucket4 Bucket5 Bucket6 Bucket7 \
  Bucket8 Bucket9 Bucket10 Bucket11 Bucket12 Bucket13 Bucket14 Bucket15
lean -j1 -M"$MEM" -R "$base" -o "$out/sos_l1x1/Buckets.olean" "sos_l1x1/Buckets.lean"
run_batch sos_l1x1 Blk0_Rows Blk1_Rows Blk2_Rows Blk3_Rows Blk4_Rows Blk5_Rows

CHUNKS=()
for f in sos_l1x1/Blk*_C*.lean; do
  CHUNKS+=("$(basename "$f" .lean)")
done
run_batch sos_l1x1 "${CHUNKS[@]}"

run_batch sos_l1x1 Blk0 Blk1 Blk2 Blk3 Blk4 Blk5
lean -j1 -M"$MEM" -R "$base" -o "$out/sos_l1x1/Theorem.olean" "sos_l1x1/Theorem.lean"
lean -j1 -M"$MEM" -R "$base" -o "$out/sos_l1x1/Audit.olean" "sos_l1x1/Audit.lean"
