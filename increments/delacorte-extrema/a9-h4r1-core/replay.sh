#!/usr/bin/env bash
set -euo pipefail
# Clean end-to-end replay of the pure-Init DelacorteCore + H4R1_Core + DelacorteBridge9
# (Lean 4.33.1; DelacorteBridge9 additionally imports Mathlib and OMAStatements.S_oeis_a261177).
# Usage:
#   ./replay.sh               # replays all 20 pure-Init modules (zero Mathlib) + leanchecker
#   OMA_STATEMENTS_OLEAN=... ./replay.sh --bridge  # also compiles & checks DelacorteBridge9

ROOT="$(cd "$(dirname "$0")" && pwd)"
SRC="$ROOT/src"
OUT="${OUT_DIR:-$ROOT/build}"
mkdir -p "$OUT"
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-1}"
export LEAN_PATH="$OUT${LEAN_PATH:+:$LEAN_PATH}"
OPTS=(-j1 -DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true -R "$SRC")

PURE_MODS=(
  DelacorteCore DelacorteCoreCheck
  H4R1_c36 H4R1_c30 H4R1_c40a H4R1_c40b_1 H4R1_c40b_9
  H4R1_k_1_62_63 H4R1_k_1_62_72 H4R1_k_1_62_73
  H4R1_k_1_78_63 H4R1_k_1_78_72 H4R1_k_1_78_73
  H4R1_k_9_62_63 H4R1_k_9_62_72 H4R1_k_9_62_73
  H4R1_k_9_78_63 H4R1_k_9_78_72 H4R1_k_9_78_73
  H4R1_Core
)

for m in "${PURE_MODS[@]}"; do
  MEM=6144
  [ "$m" = "H4R1_k_9_62_73" ] && MEM=8192
  echo "=== Building $m (-M$MEM) ==="
  lean -M"$MEM" "${OPTS[@]}" -o "$OUT/$m.olean" "$SRC/$m.lean"
done

lean -M4096 -R "$SRC" --stdin <<'EOF'
import H4R1_Core
#print axioms H4R1_Core.H4_to_12core
EOF

if command -v leanchecker >/dev/null 2>&1; then
  leanchecker -v DelacorteCore
  leanchecker -v DelacorteCoreCheck
  leanchecker -v H4R1_Core
fi

if [ "${1:-}" = "--bridge" ]; then
  echo "=== Building DelacorteBridge9 (-M8192) ==="
  lean -M8192 "${OPTS[@]}" -o "$OUT/DelacorteBridge9.olean" "$SRC/DelacorteBridge9.lean"
  lean -M8192 -R "$SRC" --stdin <<'EOF'
import DelacorteBridge9
#print axioms DelacorteBridge9.four_val_eq_scoreLHS
#print axioms DelacorteBridge9.H4R1_to_12core
EOF
  if command -v leanchecker >/dev/null 2>&1; then
    leanchecker -v DelacorteBridge9
  fi
fi
echo "REPLAY_OK"
