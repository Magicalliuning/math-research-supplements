#!/usr/bin/env bash
set -euo pipefail
src=$(cd "$(dirname "$0")" && pwd)
out=$(mktemp -d)
export LEAN_PATH="$out${LEAN_PATH:+:$LEAN_PATH}"
lean --version
for module in Core OriginalHalf Assembly Prune EdgeBundle FairStates CliqueEstimate Stable CutSum CutEnvelope FreeWires FailedCut ReserveEdges DyadicTune ReserveGap PartitionColors StarExtension ColorResidue StarWeights ColorBudget FactorCost FirstBit StarFormula StarPacking Multipartite WideResidue FanDesign FreeDigits IndependentStars StarProbability FanLoad FanCoverage NeighborhoodBag IntegerArray FanExcess ArrayTarget; do
  lean -j1 -DwarningAsError=true -R "$src" -o "$out/$module.olean" "$src/$module.lean"
done
