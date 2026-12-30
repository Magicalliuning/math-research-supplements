#!/usr/bin/env bash
# Run from the root of a Mathlib checkout with its dependencies built.
set -euo pipefail
src=$(cd "$(dirname "$0")" && pwd)
out=$(mktemp -d)
echo "Fresh output in $out"
if [[ -n "${LEAN_PATH:-}" ]]; then
  lean=$(command -v lean)
  lp=$LEAN_PATH
else
  lean=$(lake env which lean)
  lp=$(lake env printenv LEAN_PATH)
fi
lp=$(python3 -c 'import os,sys;print(os.pathsep.join(os.path.abspath(p) for p in sys.argv[1].split(os.pathsep) if p))' "$lp")
"$lean" --version
export LEAN_PATH="$out:$lp"
export LEAN_NUM_THREADS=1
mode=${1:-all}
case "$mode" in
  even) files=(Alignment Finite Blowup Repetition Boundary Facing Forced Paired Gaps EvenUpper Even Packed ListOrder Positions GraphModel Ordinary EvenList) ;;
  all) files=(Alignment Ends Eight Conflict Period Finite Four Bridge Witness \
  Bank Templates Masks Columns Pack Tables Canon Walk Pool Split \
  Cases{0..13} Coverage Blowup Transfer Minimum Extra Packed GraphModel Main \
  Repetition Boundary Facing Forced Paired Gaps EvenUpper Even \
  ListOrder Positions Ordinary EvenList SixList) ;;
  *) echo 'expected all or even' >&2; exit 2 ;;
esac
for module in "${files[@]}"; do
  echo "$module"
  "$lean" -j1 -R "$src" -o "$out/$module.olean" "$src/$module.lean" | tee "$out/$module.log"
done
python3 - "$out" "$mode" <<'PY'
from pathlib import Path
import re,sys
seen=set()
for path in Path(sys.argv[1]).glob('*.log'):
    raw=path.read_text()
    if re.search(r'(?:warning:|error:|sorryAx)',raw):
        raise SystemExit(f'Unexpected diagnostic in {path}')
    for name,deps in re.findall(r"'Words6\.([^']+)' depends on axioms: \[([^\]]*)\]",raw):
        if not set(deps.split(', ')) <= {'propext','Classical.choice','Quot.sound'}:
            raise SystemExit((name,deps))
        seen.add(name)
required={'EvenSide.universal','EvenSide.still_sharp','EvenSide.lower','EvenSide.upper',
          'ListWord.packed_iff','EvenSide.main','EvenSide.fewer_vertices'}
if sys.argv[2] == 'all':
    required |= {'eight','table_sound','cover7','minimum','enough_seven_masks','gap_free','main','EvenSide.necessary','ListWord.six_minimum'}
if not required<=seen:
    raise SystemExit('Missing axiom output: '+str(required-seen))
print('Checked',len(seen),'axiom reports')
PY
