#!/usr/bin/env bash
set -euo pipefail
src=$(cd "$(dirname "$0")" && pwd)
out=$(mktemp -d)
export LEAN_PATH="$out${LEAN_PATH:+:$LEAN_PATH}"
lean --version
for module in Core OriginalHalf Assembly Prune EdgeBundle PartitionColors StarExtension ColorResidue StarWeights ColorBudget FactorCost FirstBit StarFormula ThreePhases SpinScore AlternatingCut Spoke PivotRecursion PairForms LocalPhase LocalComplement PhaseCycle RootedPhases FanPhases FairStates CliqueEstimate Stable CutSum CutEnvelope FreeWires FailedCut ReserveEdges DyadicTune ReserveGap StarPacking Multipartite WideResidue FanDesign FreeDigits IndependentStars StarProbability FanLoad FanCoverage NeighborhoodBag IntegerArray FanExcess ParitySupports SevenSets LocalFields SmallCut LowVertex IndependenceBound Reindex StableLabels LocalClass LocalRules Transverse DegenerateBound GeneralStructure FlatTest TransverseDensity; do
  lean -j1 -DwarningAsError=true -R "$src" -o "$out/$module.olean" "$src/$module.lean"
done
