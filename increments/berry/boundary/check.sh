#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
test "$#" -eq 1
python3 prepare.py "$1"
cd "$1"
export LEAN_PATH="$PWD${LEAN_PATH:+:$LEAN_PATH}"
lean --version
for m in Kernel30 AllGates FirstTools OnePath AtLast BoundaryMain RowZero; do
  lean -j1 -DwarningAsError=true -R "$PWD" -o "$m.olean" "$m.lean"
done
