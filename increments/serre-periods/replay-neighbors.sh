#!/usr/bin/env bash
# Run from the published periods directory with the sibling numerical
# project present. The pinned Arithmetic imports must already be available
# in LEAN_PATH, e.g. after building the three upstream modules.
set -euo pipefail
cd "$(dirname "$0")"
here=$PWD
out=$(mktemp -d "${TMPDIR:-/tmp}/serre-replay.XXXXXXXX")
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
for unit in Statement SmallDiscriminants CMReduction SmallNorms NormClassification IntegralReduction NormDescent Avoidance PrincipalBySplit CollisionNorm SplitRoot; do
  check_serre "$here" "$unit"
done
for unit in Principal ArithmeticBridge LocalBridge; do
  check_serre "$here/combined" "$unit"
done
