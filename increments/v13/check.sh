#!/usr/bin/env bash
# Invoke with lake env bash check.sh after preparing the Mathlib cache.
set -euo pipefail
cd "$(dirname "$0")"
out="$(mktemp -d)"
export LEAN_PATH="$out:${LEAN_PATH:-}"
lean --version
for m in Boundary Tiles Cover Moment Blocking Simultaneous Main Cuts Support Chain Reach Coefficients Section Short Six Reference Fan Facet FanCheck Exact Mattioni Minimum Escape Deep Fork Long Gram GramSeven Eight RelaxCore ProjectionOnly Mirrors Counter CutGeometry CutMoment Shear Second Audit Positions FinalAudit; do
  lean -j1 -M6144 -o "$out/$m.olean" "$m.lean"
done
