#!/usr/bin/env bash
set -euo pipefail
src=$(cd "$(dirname "$0")" && pwd)
out=$(mktemp -d)
export LEAN_PATH="$out${LEAN_PATH:+:$LEAN_PATH}"
lean --version
for module in Core OriginalHalf Assembly Prune EdgeBundle FairStates CliqueEstimate IndependentStars Opposite TreePair CrossingRank DegenerateBound GeneralStructure LooseCompletion RankTail CellProbability BlockDefect WeakCells PairedCells SmallBoundary; do
  lean -j1 -DwarningAsError=true -R "$src" -o "$out/$module.olean" "$src/$module.lean"
done
