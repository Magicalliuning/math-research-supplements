#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
here=$PWD
out=$(mktemp -d "${TMPDIR:-/tmp}/serre-prime.XXXXXXXX")
printf 'Writing to %s\n' "$out"
mkdir "$out/SerreUniformity"
: "${LEAN_PATH:?Use the pinned Arithmetic environment}"
export LEAN_PATH="$out:$LEAN_PATH"
export LEAN_NUM_THREADS=1
lean --version
check_serre() {
  local folder="$1" file="$2"
  printf '\nChecking %s\n' "$file"
  (cd "$folder" && lean -j1 -DautoImplicit=false -DrelaxedAutoImplicit=false \
      -o "$out/SerreUniformity/$file.olean" "SerreUniformity/$file.lean")
}
for unit in FixedPoint CMIntervals IntegralTable; do
  check_serre "$here/../serre-uniformity" "$unit"
done
for unit in Statement SmallDiscriminants CMReduction SmallNorms NormClassification \
  IntegralReduction NormDescent Avoidance PrincipalBySplit CollisionNorm SplitRoot \
  FiberSeparation FiniteClasses Orbit TwoBranches SpecializeGraphs PoleGraphs ExpansionTransfer TransferGraphs; do
  check_serre "$here" "$unit"
done
for unit in Principal ArithmeticBridge LocalBridge PrimeFibers GraphBridge AutomaticGraphs; do
  check_serre "$here/combined" "$unit"
done
