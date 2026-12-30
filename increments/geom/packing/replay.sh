#!/usr/bin/env bash
# Run with Lean 4.33.1 on PATH and the pinned compiled Mathlib on LEAN_PATH.
set -euo pipefail
cd "$(dirname "$0")"
: "${LEAN_PATH:?Set LEAN_PATH to the compiled Mathlib and its dependencies}"
lean --version | grep -F 'version 4.33.1,'
sha256sum --quiet --check SHA256SUMS
out="$(mktemp -d)"
trap 'rm -rf -- "$out"' EXIT
mkdir "$out/src" "$out/build"
export LEAN_PATH="$out/build:$LEAN_PATH"
while IFS= read -r src; do
    file="$(basename "$src")"
    echo "Checking $file"
    cp "$src" "$out/src/$file"
    (cd "$out/src" && lean -j1 -t0 -M8704 -o "$out/build/${file%.lean}.olean" "$file") | tee "$out/$file.stdout"
done < modules.txt
diff -u axioms.txt "$out/AuditPacking.lean.stdout"
echo "Clean replay and axiom audit passed."
