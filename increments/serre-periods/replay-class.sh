#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
here=$PWD
out=$(mktemp -d "${TMPDIR:-/tmp}/serre-monic.XXXXXXXX")
printf 'Writing to %s\n' "$out"
mkdir "$out/SerreUniformity"
: "${LEAN_PATH:?Use the pinned Arithmetic environment}"
: "${WANG_SUBSET:?Set WANG_SUBSET to the output of wang/prepare-monic.py}"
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
  IntegralReduction PrimeLeading NormDescent Avoidance PrincipalBySplit CollisionNorm SplitRoot \
  FiberSeparation FiniteClasses Orbit TwoBranches SpecializeGraphs PoleGraphs ExpansionTransfer TransferGraphs; do
  check_serre "$here" "$unit"
done
for unit in Principal ArithmeticBridge LocalBridge PrimeFibers GraphBridge AutomaticGraphs PrimeFormBound; do
  check_serre "$here/combined" "$unit"
done
while read -r digest file; do
  mkdir -p "$out/$(dirname "$file")"
  (cd "$WANG_SUBSET" && lean -j1 -DmaxHeartbeats=320000 -DrelaxedAutoImplicit=false \
    -DmaxSynthPendingDepth=3 -o "$out/${file%.lean}.olean" "$file")
done < "$here/wang/monic-files.sha256"
for unit in MonicInput NumeratorInput StandardInputs BoundedInput; do
  check_serre "$here/wang" "$unit"
done

: "${COUNT_SUBSET:?Set COUNT_SUBSET to the output of wang/prepare-count.py}"
while read -r digest file; do
  mkdir -p "$out/$(dirname "$file")"
  (cd "$COUNT_SUBSET" && lean -j1 -DmaxHeartbeats=320000 -DrelaxedAutoImplicit=false \
    -DmaxSynthPendingDepth=3 -o "$out/${file%.lean}.olean" "$file")
done < "$COUNT_SUBSET/count-files.sha256"
check_serre "$here/wang" ClassReduction

: "${CLASS_SUBSET:?Set CLASS_SUBSET to the output of wang/prepare-classification.py}"
while read -r digest file; do
  mkdir -p "$out/$(dirname "$file")"
  (cd "$CLASS_SUBSET" && lean -j1 -DmaxHeartbeats=320000 -DrelaxedAutoImplicit=false \
    -DmaxSynthPendingDepth=3 -o "$out/${file%.lean}.olean" "$file")
done < "$CLASS_SUBSET/classification-files.sha256"
check_serre "$here/wang" ClassInput
