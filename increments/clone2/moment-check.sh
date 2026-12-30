#!/usr/bin/env bash
# Use lake env bash /absolute/path/to/moment-check.sh in the pinned Mathlib workspace.
set -euo pipefail
dir=$(cd "$(dirname "$0")" && pwd)
out=$(mktemp -d)
lean --version
echo "Fresh object directory $out"
export LEAN_PATH="$out:${LEAN_PATH:-}"
cd "$dir"
for m in Singlet GeometricProbe MomentCollision FlagProbe SplitRoot ProbeConsequences MomentAudit; do
  lean -j1 -R "$dir" -o "$out/$m.olean" "$m.lean"
done
