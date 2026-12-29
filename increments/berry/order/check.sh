#!/usr/bin/env bash
set -euo pipefail
test "$#" -eq 1 || { echo 'usage: bash check.sh NEW_DIRECTORY'; exit 1; }
cd "$(dirname "$0")"
python3 ../prepare.py "$1"
cp RunReduction.lean R2Guard.lean RunSpec.lean SpecGuard.lean "$1/"
cd "$1"
cp RunReduction.lean OMAReductions/R_finance_berry_two_armed_bandit_R3_H2_R2.lean
export LEAN_PATH="$PWD${LEAN_PATH:+:$LEAN_PATH}"
lean --version
for mod in OMAStatements/S_finance_berry_two_armed_bandit \
           OMAReductions/R_finance_berry_two_armed_bandit_R3 \
           RunReduction R2Guard OMAReductions/R_finance_berry_two_armed_bandit_R3_H2_R2 \
           RunSpec SpecGuard; do
  lean -j1 -R "$PWD" -o "$mod.olean" "$mod.lean"
done
