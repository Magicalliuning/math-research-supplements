#!/usr/bin/env bash
# Run via lake env bash /path/to/replay.sh /path/to/open-math-agents
set -euo pipefail
src="$(cd "$(dirname "$0")" && pwd)"
root="${1:?pass a checkout of open-math-agents}"
work="$(mktemp -d)"
trap 'rm -rf -- "$work"' EXIT
export LEAN_NUM_THREADS=1 LEAN_PATH="$work:${LEAN_PATH:-}"
mkdir -p "$work/OMAStatements"
m=OMAStatements/S_oeis_a261177
cp "$root/statements/oeis-a261177.lean" "$work/$m.lean"
lean -j1 -R "$work" -o "$work/$m.olean" "$work/$m.lean"
read -r -a localmods < "$src/modules.txt"
modules=(DelacorteDivisorVariance DelacorteRadialBound DelacorteRadialGroupSize DelacorteRadialPairs Orbit Triples Ledger PerBoard Off60 Off72 Inner80 Locations Swap Split Outer Score Anchors Counting GcdCore Threshold Public Rank Grid Frame9 "${localmods[@]}")
for mod in "${modules[@]}"; do
  base="$src"
  if [[ ! -f "$base/$mod.lean" ]]; then base="$(cd "$src/../radial" && pwd)"; fi
  if [[ ! -f "$base/$mod.lean" ]]; then base="$(cd "$src/../../qa" && pwd)"; fi
  echo "Checking $mod"
  lean -j1 -DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true -R "$base" -o "$work/$mod.olean" "$base/$mod.lean"
  if [[ "${2:-}" == --kernel ]]; then leanchecker --verbose "$mod"; fi
done
