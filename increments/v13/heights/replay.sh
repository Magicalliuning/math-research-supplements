#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
if command -v sha256sum >/dev/null; then
  sha256sum -c sources.sha256
else
  shasum -a 256 -c sources.sha256
fi
out="$(mktemp -d)"
export LEAN_PATH="$out:${LEAN_PATH:-}" LEAN_NUM_THREADS=1
lean --version
while read -r digest file; do
  module="$(basename "$file" .lean)"
  lean -j1 -M6500 -R "$(dirname "$file")" -o "$out/$module.olean" "$file"
done < sources.sha256
