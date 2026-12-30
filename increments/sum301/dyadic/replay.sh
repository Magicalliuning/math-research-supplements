#!/usr/bin/env bash
# From a Lean 4.33.1 Mathlib environment.
set -euo pipefail
cd "$(dirname "$0")"
here="$PWD"
out=$(mktemp -d)
trap 'rm -rf -- "$out"' EXIT
export LEAN_PATH="$out:${LEAN_PATH:-}"
mkdir -p "$out/OMAStatements" "$out/OMAReductions"
lean --version
while read -r mod; do
  case "$mod" in
    LocalResidue) sed '1s/^import OMAReductions.R_oeis_a301743_R1_H2_R1_H2_R1$/import Window/' "$here/../dec30-residue/ResidueEscape.lean" >"$out/$mod.lean"; f="" ;;
    LowerDensitySlices) f="$here/../dec30-residue/$mod.lean" ;;
    CesaroDensityBridge|HarmonicLogDensity|SigPartClosure) f="$here/../../2026-12-30/a301743/$mod.lean" ;;
    OMAStatements/*|OMAReductions/*) f="$here/../$mod.lean" ;;
    *) if test -f "$here/$mod.lean"; then f="$here/$mod.lean"; else f="$here/../$mod.lean"; fi ;;
  esac
  if [[ -n "$f" ]]; then cp "$f" "$out/$mod.lean"; fi
  (cd "$out" && lean -j1 -DautoImplicit=false -DrelaxedAutoImplicit=false -R . -o "$mod.olean" "$mod.lean" </dev/null)
done < "$here/order.txt"
