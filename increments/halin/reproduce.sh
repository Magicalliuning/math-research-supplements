#!/usr/bin/env bash
# Use "lake env bash /path/to/reproduce.sh" from a Mathlib workspace.
set -euo pipefail
dir=$(cd "$(dirname "$0")" && pwd)
out=$(mktemp -d)
echo "Build output $out"
lean --version
export LEAN_PATH="$out:${LEAN_PATH:-}"
cd "$dir"
for m in Seam Model Audit Certificates Upper Ends Depth Shapes Labels Obstruction Classification Semantics Criterion Larger Checks; do
  echo "Checking $m"
  lean -j1 -R "$dir" -o "$out/$m.olean" "$m.lean"
done
