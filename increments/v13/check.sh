#!/usr/bin/env bash
# Invoke with lake env bash check.sh after preparing the Mathlib cache.
set -euo pipefail
cd "$(dirname "$0")"
out="$(mktemp -d)"
export LEAN_PATH="$out:${LEAN_PATH:-}"
lean --version
for m in Boundary Tiles Cover Moment Blocking Simultaneous Main Cuts Support Chain Reach Coefficients Section Short Six Reference Fan Facet FanCheck Exact Mattioni Minimum Escape Deep Fork Long Gram GramSeven Eight RelaxCore ProjectionOnly Mirrors Counter CutGeometry CutMoment Shear Second Audit Positions FinalAudit Axes OrderedPairs Rows5 Rows5L00 Rows5L01 Rows5L02 Rows5L03 Rows5L04 Rows5L05 Rows5L06 Rows5L07 Rows5L08 Rows5L09 Sum5 Rows6 Rows6L00 Rows6L01 Rows6L02 Rows6L03 Rows6L04 Rows6L05 Rows6L06 Rows6L07 Rows6L08 Rows6L09 Sum6 Rows0 Rows0L00 Rows0L01 Rows0L02 Rows0L03 Rows0L04 Rows0L05 Rows0L06 Rows0L07 Rows0L08 Rows0L09 Rows0L10 Rows0L11 Rows0L12 Rows0L13 Rows0L14 Rows0L15 Rows0L16 Rows0L17 Rows0L18 Rows0L19 Rows0L20 Rows0L21 Rows0L22 Rows0L23 Rows0L24 Rows0L25 Rows0L26 Rows0L27 Rows0L28 Rows0L29 Rows0L30 Rows0L31 Rows0L32 Rows0L33 Rows0L34 Rows0L35 Rows0L36 Rows0L37 Rows0L38 Rows0L39 Sum0 Nine NineAudit Fibre Coefficient Triple ThreeLowest TripleAudit Height HeightAudit RelaxPositions ModelLower ModelData ModelNine ModelAudit WeightedSpace Mixed MixedGap MixedAudit LexWeights LexCells Pull PullInt PullAudit SimplexWeights Moments MomentAudit Omission Compare CompareAudit RadialMean FanAdjustment FanAudit Certificate Dual SortedSets HardData Hard00 Hard01 Hard02 Hard03 Hard04 Hard05 Hard06 Hard07 Hard08 Hard09 Hard10 Hard11 Hard12 Hard13 Hard14 Hard15 Hard16 Hard17 Hard18 Hard19 Hard20 HardMain HardAudit; do
  lean -j1 -M6144 -o "$out/$m.olean" "$m.lean"
done
