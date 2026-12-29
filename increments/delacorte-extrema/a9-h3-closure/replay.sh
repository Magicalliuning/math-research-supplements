#!/usr/bin/env bash
set -euo pipefail
# Replay of the 27-module side-9 H3 terminal closure (Base9 + 24 cert modules + Close_H1 + Close_H2).
# Requires Lean 4.33.1 + Mathlib + compiled OMAStatements.S_oeis_a261177.olean on LEAN_PATH.

ROOT="$(cd "$(dirname "$0")" && pwd)"
SRC="$ROOT/src"
OUT="${OUT_DIR:-$ROOT/build}"
mkdir -p "$OUT"
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-1}"
export LEAN_PATH="$OUT${LEAN_PATH:+:$LEAN_PATH}"
OPTS=(-j1 -M8192 -R "$SRC")

echo "=== Building Base9 ==="
lean "${OPTS[@]}" -o "$OUT/Base9.olean" "$SRC/Base9.lean"

for h in H1 H2; do
  for c in 0 1 2 3 4 5; do
    for s in S1 S2; do
      m="Cert_${h}_c${c}_${s}"
      echo "=== Building $m ==="
      lean "${OPTS[@]}" -o "$OUT/$m.olean" "$SRC/$m.lean"
    done
  done
  echo "=== Building Close_$h ==="
  lean "${OPTS[@]}" -o "$OUT/Close_$h.olean" "$SRC/Close_$h.lean"
done

lean -j1 -M8192 --stdin <<'EOF'
import Close_H1
import Close_H2
#print axioms OMA.R_oeis_a261177_R1_H1_R1_H4_R2_H1_R1_H3_R1_H1_R1_H1.proved
#print axioms OMA.R_oeis_a261177_R1_H1_R1_H4_R2_H1_R1_H3_R1_H2_R1_H1.proved
EOF

if command -v leanchecker >/dev/null 2>&1; then
  leanchecker -v Base9
  leanchecker -v Close_H1
  leanchecker -v Close_H2
fi
echo "REPLAY_OK"
