#!/usr/bin/env bash
# Run in a Mathlib v4.33.1 workspace under lake env.
set -euo pipefail
base=$(cd "$(dirname "$0")/.." && pwd)
out=$(mktemp -d)
mkdir "$out/gram"
lean --version
export LEAN_PATH="$out:${LEAN_PATH:-}"
cd "$base"
for m in Squares Header Bound Audit; do
  lean -j1 -R "$base" -o "$out/gram/$m.olean" "gram/$m.lean"
done
