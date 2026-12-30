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
for unit in Principal ArithmeticBridge LocalBridge PrimeFibers GraphBridge AutomaticGraphs PrimeFormBound; do
  check_serre "$here/combined" "$unit"
done

: "${WANG_SUBSET:?Set WANG_SUBSET to the output of wang/prepare-numerator.py}"
for unit in DiscriminantCoefficients JInvariant/Basic ModularPolynomial/Basic QExpansion/Integral; do
  mod="BakerHeegnerStark/ModularForms/$unit"
  mkdir -p "$out/$(dirname "$mod")"
  (cd "$WANG_SUBSET" && lean -j1 -DmaxHeartbeats=320000 -DrelaxedAutoImplicit=false \
    -DmaxSynthPendingDepth=3 -o "$out/$mod.olean" "$mod.lean")
done
for unit in MonicInput NumeratorInput StandardInputs; do
  check_serre "$here/wang" "$unit"
done
