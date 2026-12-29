#!/usr/bin/env bash
# Invoke in a prepared Lean 4.33.1 / Mathlib environment.
set -euo pipefail
src="$(cd "$(dirname "$0")" && pwd)"
root="${1:?pass an open-math-agents checkout at the revision in the README}"
work="$(mktemp -d)"
trap 'rm -rf -- "$work"' EXIT
export LEAN_NUM_THREADS=1 LEAN_PATH="$work:${LEAN_PATH:-}"
mkdir -p "$work/OMAStatements" "$work/OMAReductions"
parent=oeis-a261177
for ending in "" .R1 .H1.R1 .H3.R1 .H2.R1 .H3.R1 .H1.R1 .H2.R1 .H2.R1; do
  parent="$parent$ending"
  if [[ -z $ending ]]; then
    folder=statements; mod=OMAStatements/S_
  else
    folder=reductions; mod=OMAReductions/R_
  fi
  mod+=$(printf '%s' "$parent" | tr '.-' '__')
  echo "Upstream $parent"
  cp "$root/$folder/$parent.lean" "$work/$mod.lean"
  lean -j1 -DautoImplicit=false -DrelaxedAutoImplicit=false -R "$work" -o "$work/$mod.olean" "$work/$mod.lean"
done
read -r -a mods < "$src/eight-modules.txt"
for mod in "${mods[@]}"; do
  base="$src"
  if [[ ! -f "$base/$mod.lean" ]]; then base="$(cd "$src/../radial" && pwd)"; fi
  if [[ ! -f "$base/$mod.lean" ]]; then base="$(cd "$src/../../qa" && pwd)"; fi
  echo "Checking $mod"
  lean -j1 -DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true -R "$base" -o "$work/$mod.olean" "$base/$mod.lean"
  if [[ "${2:-}" == --kernel ]]; then leanchecker --verbose "$mod"; fi
done
