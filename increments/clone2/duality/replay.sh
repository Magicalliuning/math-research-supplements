#!/usr/bin/env bash
set -euo pipefail
base=$(cd "$(dirname "$0")/.." && pwd)
out=$(mktemp -d)
mkdir "$out/duality"
lean --version
export LEAN_PATH="$out:${LEAN_PATH:-}"
cd "$base"
for m in Laws Cone Separate Phase Audit; do
  lean -j1 -R "$base" -o "$out/duality/$m.olean" "duality/$m.lean"
done
