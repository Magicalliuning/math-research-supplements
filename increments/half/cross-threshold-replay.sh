#!/usr/bin/env bash
set -euo pipefail
src=$(cd "$(dirname "$0")" && pwd)
out=$(mktemp -d)
export LEAN_PATH="$out${LEAN_PATH:+:$LEAN_PATH}"
lean --version
for module in Core OriginalHalf Assembly Prune EdgeBundle PartitionColors StarExtension ColorResidue StarWeights ColorBudget FactorCost FirstBit StarFormula ThreePhases SpinScore AlternatingCut Spoke RootLabels NoSelfNesting FairStates SingleStar PivotRecursion DoubleStar TwinMonotone PowerTable PowerCertificate PowerGap PowerSize DyadicTune PowerBarrier StarPacking Multipartite WideResidue FanDesign FreeDigits CliqueEstimate IndependentStars StarProbability JoinWindow PairEvents PairRows FixedPower FinitePowerTest MixedWindows OutsideCut NeighborhoodBag IntegerArray DegenerateBound GeneralStructure ReliabilityMonotonicity TinyJoins TipCut JoinCuts CutBands MixtureRange JoinObstruction SplitClique SplitMod24 MatchingJoin MatchPresentation MixtureSize Stable CutSum CutEnvelope FreeWires FailedCut SmallCut LowVertex IndependenceBound Reindex HighRows Retain Representatives ContactCap CellPacking SpareVertex DeletionBound BagEquivalence ConnectedCore ThinDominators ConnectDominators GroupRisk RiskSum LowProbability LocalCuts Chunks CheapDeletion Robust ProjectStates SmallOutside FrontierProduct FrontierBound DegreeEnvelope CrossThreshold; do
  lean -j1 -DwarningAsError=true -R "$src" -o "$out/$module.olean" "$src/$module.lean"
done
