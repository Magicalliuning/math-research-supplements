#!/usr/bin/env bash
# Run in a Mathlib v4.33.1 workspace with lake env.
set -euo pipefail
base=$(cd "$(dirname "$0")/.." && pwd)
out=$(mktemp -d)
mkdir "$out/sextic"
lean --version
export LEAN_PATH="$out:${LEAN_PATH:-}"
cd "$base"
for m in Quartic sextic/Optimize sextic/Spectral sextic/Discriminant sextic/Bracket sextic/Application sextic/Audit; do
  lean -j1 -R "$base" -o "$out/$m.olean" "$m.lean"
done
