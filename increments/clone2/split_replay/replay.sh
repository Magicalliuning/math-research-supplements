#!/usr/bin/env bash
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
tmp=$(mktemp -d)
python3 -B "$here/prepare.py" "$tmp/src"
cd "$tmp/src"
mkdir "$tmp/deps"
TMPDIR="$tmp/deps" bash sos_l2/replay.sh
deps=("$tmp/deps"/tmp.*/sos_l2/Theorem.olean)
test "${#deps[@]}" = 1
test -s "${deps[0]}"
export LEAN_NUM_THREADS=1
export LEAN_PATH="$tmp:${deps[0]%/sos_l2/Theorem.olean}:${LEAN_PATH:-}"
mkdir "$tmp/word_bound" "$tmp/weighted"
for m in word_bound/{Orbit,Symmetric,Family,Audit} weighted/{Price,Tree,Apply,LevelTwo,Audit}; do
  echo "$m"
  lean -j1 -M7800 -R "$PWD" -o "$tmp/$m.olean" "$m.lean"
done
