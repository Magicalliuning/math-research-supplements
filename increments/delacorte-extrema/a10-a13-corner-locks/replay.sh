#!/usr/bin/env bash
set -euo pipefail
# Clean end-to-end replay of DelacorteS1Any, all 16 Cert_n* pure-Init modules,
# DelacorteS1Bridge, and CornerLocks_10_13.
# Prerequisites for --bridge:
#   UNIFIED_BUILD (built DelacorteUnified.olean from ../unified-duality)
#   SYMMETRY_BUILD (built DelacorteSymmetry.olean from ../gcd-symmetry)
#   OMA_STATEMENTS_OLEAN (built OMAStatements/S_oeis_a261177.olean)
# Usage:
#   ./replay.sh               # replays all 17 pure-Init modules (zero Mathlib) + leanchecker
#   ./replay.sh --bridge      # also compiles & audits DelacorteS1Bridge and CornerLocks_10_13

ROOT="$(cd "$(dirname "$0")" && pwd)"
SRC="$ROOT/src"
OUT="${OUT_DIR:-$ROOT/build}"
mkdir -p "$OUT"
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-1}"
export LEAN_PATH="$OUT${LEAN_PATH:+:$LEAN_PATH}"
OPTS=(-j1 -DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true -R "$SRC")

echo "=== Building DelacorteS1Any (-M4096) ==="
lean -M4096 "${OPTS[@]}" -o "$OUT/DelacorteS1Any.olean" "$SRC/DelacorteS1Any.lean"

for f in "$SRC"/Cert_n*.lean; do
  m="$(basename "$f" .lean)"
  MEM=6144
  case "$m" in Cert_n13_*) MEM=8192 ;; esac
  echo "=== Building $m (-M$MEM) ==="
  lean -M"$MEM" "${OPTS[@]}" -o "$OUT/$m.olean" "$f"
done

if command -v leanchecker >/dev/null 2>&1; then
  leanchecker -v DelacorteS1Any
fi

if [ "${1:-}" = "--bridge" ]; then
  echo "=== Building DelacorteS1Bridge (-M8192) ==="
  lean -M8192 "${OPTS[@]}" -o "$OUT/DelacorteS1Bridge.olean" "$SRC/DelacorteS1Bridge.lean"
  echo "=== Building CornerLocks_10_13 (-M8192) ==="
  lean -M8192 "${OPTS[@]}" -o "$OUT/CornerLocks_10_13.olean" "$SRC/CornerLocks_10_13.lean"
  lean -M8192 -R "$SRC" --stdin <<'EOF'
import CornerLocks_10_13
#print axioms CornerLocks10_13.a10_le_of_corner_frame
#print axioms CornerLocks10_13.a11_le_of_corner_frame
#print axioms CornerLocks10_13.a12_le_of_two_corner_frame
#print axioms CornerLocks10_13.a13_le_of_corner_frame
EOF
  if command -v leanchecker >/dev/null 2>&1; then
    leanchecker -v DelacorteS1Bridge
    leanchecker -v CornerLocks_10_13
  fi
fi
echo "REPLAY_OK"
