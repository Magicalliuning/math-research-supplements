#!/usr/bin/env bash
set -euo pipefail
src=$(cd "$(dirname "$0")" && pwd)
out=$(mktemp -d)
export LEAN_PATH="$out${LEAN_PATH:+:$LEAN_PATH}"
lean --version
for module in Core OriginalHalf Assembly Prune RootLabels DyadicTune FrontierProduct FrontierBound DegenerateBound DegreeEnvelope RootLift InsidePrice EdgeBundle PartitionColors StarExtension ColorResidue StarWeights ColorBudget FactorCost FirstBit StarFormula ThreePhases SpinScore AlternatingCut Spoke NoSelfNesting FairStates SingleStar PivotRecursion DoubleStar TwinMonotone PowerTable PowerCertificate PowerGap PowerSize PowerBarrier StarPacking Multipartite WideResidue FanDesign FreeDigits CliqueEstimate IndependentStars StarProbability JoinWindow PairEvents PairRows FixedPower FinitePowerTest MixedWindows OutsideCut NeighborhoodBag IntegerArray GeneralStructure ReliabilityMonotonicity TinyJoins TipCut JoinCuts CutBands MixtureRange JoinObstruction SplitClique SplitMod24 MatchingJoin MatchPresentation MixtureSize CrossThreshold JoinPrice; do
  lean -j1 -DwarningAsError=true -R "$src" -o "$out/$module.olean" "$src/$module.lean"
done
