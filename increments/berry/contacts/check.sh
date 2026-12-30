#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
test "$#" -eq 1
python3 prepare.py "$1"
cd "$1"
export LEAN_PATH="$PWD${LEAN_PATH:+:$LEAN_PATH}"
lean --version
name=finance_berry_two_armed_bandit
for m in OMAStatements/S_$name OMAReductions/R_${name}_R3 OMAReductions/R_${name}_R3_H2_R1 \
    OMAReductions/R_${name}_R3_H2_R1_H2_R3 Low R3Edge GateProof GateGuard; do
  lean -j1 -DwarningAsError=true -R "$PWD" -o "$m.olean" "$m.lean"
done
