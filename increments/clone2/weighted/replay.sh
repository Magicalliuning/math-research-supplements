#!/usr/bin/env bash
set -euo pipefail
base=$(cd "$(dirname "$0")/.." && pwd)
tmp=$(mktemp -d)
cd "$base"
export LEAN_NUM_THREADS=1
lean --version
mkdir "$tmp/deps"
TMPDIR="$tmp/deps" bash level2/replay.sh
deps=("$tmp/deps"/tmp.*/out/sos_l2/Theorem.olean)
test "${#deps[@]}" = 1
test -s "${deps[0]}"
export LEAN_PATH="$tmp:${deps[0]%/sos_l2/Theorem.olean}:${LEAN_PATH:-}"
mkdir "$tmp/word_bound" "$tmp/weighted"
for m in word_bound/{Orbit,Symmetric,Family} weighted/{Price,Tree,Apply,LevelTwo,Audit}; do
  echo "$m"
  lean -j1 -R "$base" -o "$tmp/$m.olean" "$m.lean"
done
echo "Clean replay complete."
