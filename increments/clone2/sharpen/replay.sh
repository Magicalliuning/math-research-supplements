#!/usr/bin/env bash
# Run under lake env in a Mathlib v4.33.1 workspace.
set -euo pipefail
base=$(cd "$(dirname "$0")/.." && pwd)
out=$(mktemp -d)
mkdir "$out/sharpen"
lean --version
export LEAN_PATH="$out:${LEAN_PATH:-}"
cd "$base"
for m in Words Joint Cut Comparison Audit; do
  lean -j1 -R "$base" -o "$out/sharpen/$m.olean" "sharpen/$m.lean"
done
