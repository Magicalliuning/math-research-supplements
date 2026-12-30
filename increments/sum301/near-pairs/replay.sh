#!/usr/bin/env bash
# Use lake env bash in a Lean 4.33.1 Mathlib environment.
set -euo pipefail
cd "$(dirname "$0")"
here="$PWD"
temp=$(mktemp -d)
trap 'rm -rf -- "$temp"' EXIT
mkdir -p "$temp/out" "$temp/src"
export LEAN_PATH="$temp/out:${LEAN_PATH:-}"
lean --version
while read -r f; do
  mkdir -p "$temp/src/$(dirname "$f")" "$temp/out/$(dirname "$f")"
  if test "$f" = LocalResidue; then
    sed '1s/^import OMAReductions.R_oeis_a301743_R1_H2_R1_H2_R1$/import Window/' "$here/../dec30-residue/ResidueEscape.lean" >"$temp/src/$f.lean"
  elif [[ "$f" = CesaroDensityBridge || "$f" = HarmonicLogDensity || "$f" = SigPartClosure ]]; then
    cp "$here/../../2026-12-30/a301743/$f.lean" "$temp/src/$f.lean"
  elif test -f "$here/$f.lean"; then
    cp "$here/$f.lean" "$temp/src/$f.lean"
  else
    cp "$here/../$f.lean" "$temp/src/$f.lean"
  fi
  (cd "$temp/src" && lean -j1 -DautoImplicit=false -DrelaxedAutoImplicit=false -R . -o "$temp/out/$f.olean" "$f.lean" </dev/null)
done <"$here/order.txt"
