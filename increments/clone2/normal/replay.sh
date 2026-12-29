#!/usr/bin/env bash
set -euo pipefail
base=$(cd "$(dirname "$0")/.." && pwd)
out=$(mktemp -d)
trap 'rm -rf "$out"' EXIT
mkdir "$out/normal"
lean --version
export LEAN_PATH="$out:${LEAN_PATH:-}"
cd "$base"
for m in Factor Shape Contact Cycle Reduction Minimax Audit; do
  lean -j1 -R "$base" -o "$out/normal/$m.olean" "normal/$m.lean"
done
