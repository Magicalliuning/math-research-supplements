#!/usr/bin/env bash
set -euo pipefail
# Clean end-to-end replay of all 63 H4R2 pure-Init cert modules + H4R2_Core + DelacorteBridge9_R2.
# Prerequisite: build ../a9-h4r1-core first (or set H4R1_BUILD to its build directory).
# Usage:
#   H4R1_BUILD=../a9-h4r1-core/build ./replay.sh
#   H4R1_BUILD=../a9-h4r1-core/build OMA_STATEMENTS_OLEAN=... ./replay.sh --bridge

ROOT="$(cd "$(dirname "$0")" && pwd)"
SRC="$ROOT/src"
OUT="${OUT_DIR:-$ROOT/build}"
H4R1_BUILD="${H4R1_BUILD:-$ROOT/../a9-h4r1-core/build}"
mkdir -p "$OUT"
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-1}"
export LEAN_PATH="$OUT:$H4R1_BUILD${LEAN_PATH:+:$LEAN_PATH}"
OPTS=(-j1 -DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true -R "$SRC")

for f in "$SRC"/H4R2_*.lean; do
  m="$(basename "$f" .lean)"
  [ "$m" = "H4R2_Core" ] && continue
  MEM=6144
  if grep -q "checkS2" "$f"; then MEM=8192; fi
  echo "=== Building $m (-M$MEM) ==="
  lean -M"$MEM" "${OPTS[@]}" -o "$OUT/$m.olean" "$f"
done

echo "=== Building H4R2_Core (-M6144) ==="
lean -M6144 "${OPTS[@]}" -o "$OUT/H4R2_Core.olean" "$SRC/H4R2_Core.lean"

lean -M4096 -R "$SRC" --stdin <<'EOF'
import H4R2_Core
#print axioms H4R2_Core.H4_to_24core
EOF

if command -v leanchecker >/dev/null 2>&1; then
  leanchecker -v H4R2_Core
fi

if [ "${1:-}" = "--bridge" ]; then
  echo "=== Building DelacorteBridge9_R2 (-M8192) ==="
  lean -M8192 "${OPTS[@]}" -o "$OUT/DelacorteBridge9_R2.olean" "$SRC/DelacorteBridge9_R2.lean"
  lean -M8192 -R "$SRC" --stdin <<'EOF'
import DelacorteBridge9_R2
#print axioms DelacorteBridge9.H4R2_to_24core
EOF
  if command -v leanchecker >/dev/null 2>&1; then
    leanchecker -v DelacorteBridge9_R2
  fi
fi
echo "REPLAY_OK"
