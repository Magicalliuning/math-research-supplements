#!/usr/bin/env bash
set -euo pipefail
src=$(cd "$(dirname "$0")" && pwd)
out=$(mktemp -d)
export LEAN_PATH="$out${LEAN_PATH:+:$LEAN_PATH}"
lean --version
for module in Core OriginalHalf PowerTable PowerCertificate PowerGap PowerSize DyadicTune PowerBarrier LinearPrice Assembly Prune EdgeBundle PartitionColors StarExtension ColorResidue StarWeights ColorBudget FactorCost FirstBit StarFormula StarPacking Multipartite WideResidue FanDesign FreeDigits FairStates CliqueEstimate IndependentStars StarProbability JoinWindow Stable CutSum CutEnvelope FreeWires TwinBlocks TwinCost LinearGap RootLabels FrontierProduct BlockFrontier FrontierBound DegenerateBound DegreeEnvelope BlockDegree CutMass RootLoss RootFactor SquareLoss LogLoss SmallMax AllSlopes RootLift InsidePrice ThreePhases SpinScore AlternatingCut Spoke NoSelfNesting SingleStar PivotRecursion DoubleStar TwinMonotone PairEvents PairRows FixedPower FinitePowerTest MixedWindows OutsideCut NeighborhoodBag IntegerArray GeneralStructure ReliabilityMonotonicity TinyJoins TipCut JoinCuts CutBands MixtureRange JoinObstruction SplitClique SplitMod24 MatchingJoin MatchPresentation MixtureSize CrossThreshold JoinPrice FailedCut ReserveEdges SetClones HalfSides CoverBudget; do
  lean -j1 -DwarningAsError=true -R "$src" -o "$out/$module.olean" "$src/$module.lean"
done
