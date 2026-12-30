#!/usr/bin/env bash
# Run with Lean 4.33.1 and leanchecker in PATH.
set -euo pipefail
cd "$(dirname "$0")"
sha256sum -c SHA256SUMS
sha256sum -c sources.sha256
dir="$(mktemp -d)"
trap 'rm -rf -- "$dir"' EXIT
export LEAN_NUM_THREADS=1
export LEAN_PATH="$dir${LEAN_PATH:+:$LEAN_PATH}"
lean --version
while read -r digest file; do
  name="$(basename "$file" .lean)"
  cp "$file" "$dir/$name.lean"
  (
    cd "$dir"
    echo "Building $name"
    lean -j1 -s 32768 -DautoImplicit=false -DrelaxedAutoImplicit=false -o "$name.olean" "$name.lean" </dev/null
    echo "Replaying $name"
    leanchecker --verbose "$name" </dev/null
  )
done < sources.sha256
