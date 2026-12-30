#!/usr/bin/env bash
set -euo pipefail
src=$(cd "$(dirname "$0")" && pwd)
out=$(mktemp -d)
export LEAN_PATH="$out${LEAN_PATH:+:$LEAN_PATH}"
lean --version
for module in Core OriginalHalf PowerTable PowerCertificate PowerGap PowerSize DyadicTune PowerBarrier Assembly Prune EdgeBundle PartitionColors StarExtension ColorResidue StarWeights ColorBudget FactorCost FirstBit StarFormula StarPacking Multipartite WideResidue FanDesign FreeDigits FairStates CliqueEstimate IndependentStars StarProbability JoinWindow TipCut JoinCuts FixedPower FinitePowerTest CutBands SmallJoinBands NeighborhoodBag IntegerArray DegenerateBound GeneralStructure ReliabilityMonotonicity TinyJoins JoinCases Opposite TreePair CrossingRank JoinObstruction IndependentSide SplitClique SplitMod24 AllSplit; do
  lean -j1 -DwarningAsError=true -R "$src" -o "$out/$module.olean" "$src/$module.lean"
done
