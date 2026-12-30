#!/usr/bin/env bash
# Run in the fresh directory prepared by prepare.py, with Mathlib on LEAN_PATH.
set -euo pipefail
export LEAN_PATH="$PWD${LEAN_PATH:+:$LEAN_PATH}"
lean --version
for mod in OMAStatements/S_finance_berry_two_armed_bandit \
           OMAReductions/R_finance_berry_two_armed_bandit_R3 \
           Reduction Guard Established Bridge Shift Reversal Transfer FailureTest Bound Barrier Offset Wide Witness Harmonic Seven Gain Slice Uniform Frontier External Lattice Separation Mesh Narrow Allowance AllowanceTest Runs Solo Pivot Rival RivalCount QuadraticLow Free FloorLaw LinearBarrier LinearLow ChargeDefs Recovery Returning Moments Probe Duel SinglePrior FailureTie Cell CheckCell Grid Discard Dense Arithmetic; do
  lean -j1 -R "$PWD" -o "$mod.olean" "$mod.lean"
done
