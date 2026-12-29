#!/usr/bin/env bash
# Run with lake env bash /path/to/whole/reproduce.sh
set -euo pipefail
dir=$(cd "$(dirname "$0")" && pwd)
out=$(mktemp -d)
echo "Output $out"
export LEAN_PATH="$out:${LEAN_PATH:-}"
lean --version
cd "$dir/.."
for m in Seam Model; do
  lean -j1 -R "$PWD" -o "$out/$m.olean" "$m.lean"
done
cd "$dir"
for m in Triangle Plane Prism SixVertices Index Profile Fork Turn Composition Witness Forms Row{0..10} AllTrees Order ClassificationByOrder LineBlocks Contour Standard Checks; do
  echo "Checking $m"
  lean -j1 -R "$dir" -o "$out/$m.olean" "$m.lean"
done
