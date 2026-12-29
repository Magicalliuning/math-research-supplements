#!/usr/bin/env bash
# Invoke via lake env bash .../replay.sh in a matched Mathlib environment.
set -euo pipefail
src="$(cd "$(dirname "$0")" && pwd)"
root="${1:?pass an open-math-agents checkout with the upstream files}"
work="$(mktemp -d)"
trap 'rm -rf -- "$work"' EXIT
export LEAN_NUM_THREADS=1 LEAN_PATH="$work:${LEAN_PATH:-}"
mkdir -p "$work/OMAReductions" "$work/OMAStatements"
for name in oeis-a261177 oeis-a261177.R1 oeis-a261177.R1.H1.R1; do
 if [[ $name = oeis-a261177 ]]; then
   dir=statements
   mod=OMAStatements/S_
 else
   dir=reductions
   mod=OMAReductions/R_
 fi
 mod+=$(printf '%s' "$name"|tr '.-' '__')
 cp "$root/$dir/$name.lean" "$work/$mod.lean"
 lean -j1 -R "$work" -o "$work/$mod.olean" "$work/$mod.lean"
done
mod=OMAReductions/R_oeis_a261177_R1_H1_R1_H4_R2
cp "$src/../composite/oeis-a261177.R1.H1.R1.H4.R2.lean" "$work/$mod.lean"
lean -j1 -R "$work" -o "$work/$mod.olean" "$work/$mod.lean"
read -r -a modules < "$src/modules.txt"
for f in "${modules[@]}"; do
  lean -j1 -DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true -R "$src" -o "$work/$f.olean" "$src/$f.lean"
  leanchecker --verbose "$f"
done
