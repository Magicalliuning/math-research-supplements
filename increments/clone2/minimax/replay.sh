#!/usr/bin/env bash
# Use lake env in a Mathlib v4.33.1 workspace.
set -euo pipefail
base=$(cd "$(dirname "$0")/.." && pwd)
out=$(mktemp -d)
mkdir "$out/minimax" "$out/sextic"
lean --version
export LEAN_PATH="$out:${LEAN_PATH:-}"
cd "$base"
for m in sextic/Optimize sextic/Spectral minimax/Box minimax/Universal minimax/Audit; do
  lean -j1 -R "$base" -o "$out/$m.olean" "$m.lean"
done
