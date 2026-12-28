#!/usr/bin/env bash
# Supply Lean on PATH and compiled Mathlib and its dependencies on LEAN_PATH.
set -euo pipefail
cd "$(dirname "$0")"
: "${LEAN_PATH:?Set LEAN_PATH to the pinned Mathlib and dependency library directories}"
lean --version | grep -F 'version 4.33.1,'
sha256sum --check --quiet SHA256SUMS
out="$(mktemp -d)"
trap 'rm -rf -- "$out"' EXIT
export LEAN_PATH="$out:$LEAN_PATH"
while read -r mod; do
    echo "Checking $mod"
    (cd src && lean -j1 -t0 -M6144 -o "$out/$mod.olean" "$mod.lean") | tee "$out/$mod.stdout"
done < modules.txt
diff -u axioms.txt "$out/Audit.stdout"
echo "All modules and axiom checks passed."
