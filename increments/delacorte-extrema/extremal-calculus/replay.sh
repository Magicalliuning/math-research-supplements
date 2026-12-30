#!/usr/bin/env bash
set -euo pipefail
# Clean end-to-end replay of DelacorteExtremal.lean (requires DelacorteUnified.olean & OMAStatements/S_oeis_a261177.olean on LEAN_PATH).
ROOT="$(cd "$(dirname "$0")" && pwd)"
OUT="${OUT_DIR:-$ROOT/build}"
mkdir -p "$OUT"
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-1}"
export LEAN_PATH="$OUT${LEAN_PATH:+:$LEAN_PATH}"

lean -j1 -M8192 -DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true \
  -R "$ROOT" -o "$OUT/DelacorteExtremal.olean" "$ROOT/DelacorteExtremal.lean"

lean -j1 -M8192 -R "$ROOT" --stdin <<'EOF'
import DelacorteExtremal
#print axioms DelacorteExtremal.four_val_swap_sub
#print axioms DelacorteExtremal.four_val_swap_of_dvd
#print axioms DelacorteExtremal.val_swap_eq_of_same_small_divisors
#print axioms DelacorteExtremal.four_val_le_radial_sub_even_parity
#print axioms DelacorteExtremal.four_a_le_rearrangement_sub_even_parity
EOF

if command -v leanchecker >/dev/null 2>&1; then
  leanchecker -v DelacorteExtremal
fi
echo "REPLAY_OK"
