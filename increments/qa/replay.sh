#!/usr/bin/env bash
# Invoke with lake env bash /path/to/replay.sh in a prepared Mathlib workspace.
set -euo pipefail
src="$(cd "$(dirname "$0")" && pwd)"
build="$(mktemp -d)"
trap 'rm -rf -- "$build"' EXIT
export LEAN_NUM_THREADS=1
lean --version
read -r -a modules < "$src/modules.txt"
export LEAN_PATH="$build:${LEAN_PATH:-}"
for name in "${modules[@]}"; do
  echo "Compiling $name"
  lean -j1 -DautoImplicit=false -DwarningAsError=true -R "$src" -o "$build/$name.olean" "$src/$name.lean"
done

if [[ "${1:-}" == --kernel ]]; then
  for name in "${modules[@]}"; do
    leanchecker --verbose "$name"
  done
fi
