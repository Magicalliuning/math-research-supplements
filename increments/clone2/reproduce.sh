#!/usr/bin/env bash
# Use lake env bash /absolute/path/to/reproduce.sh in the pinned Mathlib workspace.
set -euo pipefail
dir=$(cd "$(dirname "$0")" && pwd)
out=$(mktemp -d)
lean --version
echo "Fresh object directory $out"
export LEAN_PATH="$out:${LEAN_PATH:-}"
cd "$dir"
for m in Gram Fidelity Array Balance Support Hubs Critical Attain Algebra CellLaw Coupled Rigid Reflect Rank Bell Endpoint Polarize PhysicalRank Defect Quantitative Split Reverse EndpointBounds EndpointIteration EndpointWindow EndpointCriterion EndpointRate EndpointGame Krylov Ritz Envelope UniformFamily Quartic OneParameter QuarticReduction Contacts SwapFamily QuarticThreshold GateWitness GateThreshold Ladder Lifting Reserve Audit; do
  lean -j1 -R "$dir" -o "$out/$m.olean" "$m.lean"
done
