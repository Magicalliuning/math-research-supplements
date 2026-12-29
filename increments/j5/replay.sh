#!/usr/bin/env bash
# Requires Lean 4.33.1, leanchecker and a populated Mathlib LEAN_PATH.
set -euo pipefail
cd "$(dirname "$0")"
out="$(mktemp -d)"
trap 'rm -rf -- "$out"' EXIT
export LEAN_PATH="$out:${LEAN_PATH:?Set LEAN_PATH to Mathlib and its dependencies}"
export LEAN_NUM_THREADS=1
lean --version
modules=(Qutrit Faces Pencil Directions Rank Eight Design Singular Hull Dual Witness Spectral Slices Purity Contact Tangent Interval Normals Prefix Mesh Interpolate Grid PhasePairs Orthogonal PositiveRay Inner Gershgorin Clipped Relaxed Examples)
for name in "${modules[@]}"; do
  echo "Building $name"
  lean -j1 -DautoImplicit=false -DrelaxedAutoImplicit=false -o "$out/$name.olean" "$name.lean"
done
for name in "${modules[@]}"; do
  echo "Replaying $name"
  leanchecker --verbose "$name"
done
