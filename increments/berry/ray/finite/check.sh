#!/usr/bin/env bash
set -euo pipefail
test "$#" -eq 1 || { echo 'usage: bash check.sh NEW_DIRECTORY'; exit 1; }
cd "$(dirname "$0")"
python3 ../prepare.py "$1"
cp Pieces.lean RayScale.lean Numerator.lean Boundary.lean RayFinite.lean "$1/"
cd "$1"
export LEAN_PATH="$PWD${LEAN_PATH:+:$LEAN_PATH}"
lean --version
for mod in OMAStatements/S_finance_berry_two_armed_bandit \
           OMAReductions/R_finance_berry_two_armed_bandit_R1 \
           OMAReductions/R_finance_berry_two_armed_bandit_R1_H1_R2 \
           RayMonotone RayProof RayGuard Pieces RayScale Numerator Boundary RayFinite; do
  lean -j1 -R "$PWD" -o "$mod.olean" "$mod.lean"
done
