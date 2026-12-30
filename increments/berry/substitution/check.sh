#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
test "$#" -eq 1
python3 ../ray/prepare.py "$1"
python3 assemble.py "$1"
cd "$1"
export LEAN_PATH="$PWD${LEAN_PATH:+:$LEAN_PATH}"
lean --version
lean -j1 -DwarningAsError=true -R "$PWD" -o Interactions.olean Interactions.lean
