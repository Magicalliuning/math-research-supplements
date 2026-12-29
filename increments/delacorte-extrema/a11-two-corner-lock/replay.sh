#!/usr/bin/env bash
set -euo pipefail
# Standalone replay script for a11-two-corner-lock (Lean 4.33.1 + Mathlib + a10-a13-corner-locks)
# Requires OMA_MATH_DIR (default ~/build/oma-math), OMA_STATEMENTS_BUILD, and A10_13_BUILD.

SCRIPT_DIR="$(cd "$(dirname "$0")" && pwd)"
OMA_MATH_DIR="${OMA_MATH_DIR:-$HOME/build/oma-math}"
BUILD_DIR="${BUILD_DIR:-$SCRIPT_DIR/build}"
mkdir -p "$BUILD_DIR"

export PATH="$OMA_MATH_DIR/toolchain/bin:$PATH"
export LEAN_NUM_THREADS=1

# 1. Pure-Init build (zero Mathlib)
export LEAN_PATH="$BUILD_DIR"
for mod in DelacorteS2Core DelacorteS2Check Cert_n11_L60_corners_S2 Cert_n11_L60_adj_S1; do
  lean -j1 -M8192 -DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true \
    -o "$BUILD_DIR/${mod}.olean" "$SCRIPT_DIR/src/${mod}.lean"
done

# 2. Mathlib bridge & master theorem (needs compiled OMAStatements + a10-a13-corner-locks on LEAN_PATH)
MATHLIB_PATH="$OMA_MATH_DIR/mathlib/.lake/build/lib/lean"
for dep in "$OMA_MATH_DIR/mathlib/.lake/packages"/*; do
  [ -d "$dep/.lake/build/lib/lean" ] && MATHLIB_PATH="$MATHLIB_PATH:$dep/.lake/build/lib/lean"
done
export LEAN_PATH="$BUILD_DIR:${EXTRA_LEAN_PATH:-}:$MATHLIB_PATH"

for mod in DelacorteS2Bridge A11TwoCornerLock; do
  lean -j1 -M10240 -DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true \
    -o "$BUILD_DIR/${mod}.olean" "$SCRIPT_DIR/src/${mod}.lean"
done

cat > "$BUILD_DIR/Audit.lean" <<'EOF'
import A11TwoCornerLock
#print axioms A11TwoCornerLock.a11_kill_L60_noncorner
#print axioms A11TwoCornerLock.a11_kill_L60_adj
#print axioms A11TwoCornerLock.a11_le_of_unique_diagonal_frame
EOF
lean -j1 -M8192 "$BUILD_DIR/Audit.lean"
leanchecker -v A11TwoCornerLock
echo "REPLAY_OK"
