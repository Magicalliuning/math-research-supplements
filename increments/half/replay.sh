#!/usr/bin/env bash
set -euo pipefail
src=$(cd "$(dirname "$0")" && pwd)
out=$(mktemp -d)
echo "Build directory $out"
export LEAN_PATH="$out${LEAN_PATH:+:$LEAN_PATH}"
lean --version
for module in Core Assembly Prune Necessary EdgeBundle PartitionColors StarExtension ColorResidue ColorBudget FactorCost FirstBit StarFormula JoinObstruction ChromaticJoin DegenerateBound GeneralStructure MinDegreeBound Root Anchor Double Separation ProductGap Nested Units Approximants Realization Verify Switch Contact Assignment Xor Trim Gain VerifySwitch Directed Cancellation Parity OddExchange Boxes ConicCost Triple Contrast Transpose RootLabels Rung Rails Consecutive Backlinks UnitHistory SignSum MatchingFrame MatchCancel Alternating VerifyMatching ThreeRows RowDet RowFamily DenseRows FairStates CliqueEstimate IndependentStars RowEstimate Tunable UnitColumns DyadicTune RowPrecision RowSwitch RowBracket BitSwap TwoMetrics StarWeights StarPacking Multipartite WideResidue FanDesign FreeDigits StarProbability GridProbability LargeFans GridBounds GridChoice OddSupport CompareParts RepeatedTests ThreeWeights AllWords EvenResidues OpenProtocol MaskLaw MaskEntropy PrismCounts PrismView PrismMoments PatternFamily NeighborhoodBag BagReduction CarryTerms PanelReduction WeightBound Exceptional PartCost TwoFailures TwicePrecision ValuationGap MissingHalf Stable CutSum CutEnvelope FreeWires FailedCut SmallCut LowVertex IndependenceBound Reindex HighRows BagEquivalence IntegerArray ArrayEquivalence CommonSets ShrinkOverlap PatternSplit PatternArray TwoArrays Retain Representatives ContactCap CellPacking SpareVertex DeletionBound ConnectedCore ThinDominators ConnectDominators GroupRisk RiskSum LowProbability LocalCuts Chunks CheapDeletion Robust ProjectStates AllRestrictions StableArrays LocalRepair CutRepairCost StrongRows Faults DenseLoss RowOrder DenseNear DenseFamily DenseObstruction ExactValuation SplitClique; do
  lean -j1 -R "$src" -o "$out/$module.olean" "$src/$module.lean"
done
