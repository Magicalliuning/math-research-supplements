#!/usr/bin/env bash
# Run within a Mathlib 4.33.1 environment. All inputs come from the same supplement checkout.
set -euo pipefail
cd "$(dirname "$0")"
here="$PWD"
build="$(mktemp -d)"
trap 'rm -rf -- "$build"' EXIT
export LEAN_PATH="$build/out:${LEAN_PATH:-}"
mkdir -p "$build/src" "$build/out"
lean --version
while read -r f; do
  mkdir -p "$build/out/$(dirname "$f")" "$build/src/$(dirname "$f")"
  case "$f" in
    LocalResidue)
      sed '1s/^import OMAReductions.R_oeis_a301743_R1_H2_R1_H2_R1$/import Window/' "$here/ResidueEscape.lean" > "$build/src/$f.lean"
      ;;
    CesaroDensityBridge|HarmonicLogDensity|SigPartClosure|AuditCesaroDensityBridge|AuditHarmonicLogDensity|AuditSigPartClosure)
      cp "$here/../../2026-12-30/a301743/$f.lean" "$build/src/$f.lean" ;;
    LowerDensitySlices|ValueSlices|AuditSlices|AuditValueSlices)
      cp "$here/$f.lean" "$build/src/$f.lean" ;;
    *) cp "$here/../$f.lean" "$build/src/$f.lean" ;;
  esac
  (cd "$build/src" && lean -j1 -DautoImplicit=false -DrelaxedAutoImplicit=false -R . -o "$build/out/$f.olean" "$f.lean" </dev/null)
done < "$here/density-order.txt"
