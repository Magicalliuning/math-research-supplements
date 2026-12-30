#!/usr/bin/env bash
set -euo pipefail
export LEAN_PATH="$(python3 -c 'import os;print(os.pathsep.join(os.path.abspath(p) for p in os.environ["LEAN_PATH"].split(os.pathsep) if p))')"
cd "$(dirname "$0")"
out=$(mktemp -d)
trap 'rm -rf "$out"' EXIT
mkdir -p "$out/OMAReductions"
python3 - "$out" <<'PY'
import os,sys
from pathlib import Path
dest=Path(sys.argv[1])/'OMAReductions'
for mod in ['R_oeis_a402459_R2','R_oeis_a402459_R2_H1_R1','R_oeis_a402459_R2_H1_R1_H2_R1']:
    src=next(Path(p)/'OMAReductions' for p in os.environ['LEAN_PATH'].split(os.pathsep) if (Path(p)/'OMAReductions'/(mod+'.olean')).exists())
    for f in src.glob(mod+'.olean*'):
        (dest/f.name).symlink_to(f)
PY
export LEAN_NUM_THREADS=1
export LEAN_PATH="$out:$LEAN_PATH"
lean --version
opts=(-j1 -DElab.async=false -DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true)
for i in 1 2; do
  base="oeis-a402459.R2.H1.R1.H2.R1.H$i.R1"
  mod="OMAReductions/R_oeis_a402459_R2_H1_R1_H2_R1_H${i}_R1"
  cp "../parity-suffixes/$base.lean" "$out/$mod.lean"
  cp "$base.H1.lean" "$out/P$i.lean"
  printf '\n#print axioms OMA.solution\n' >> "$out/P$i.lean"
  (cd "$out" && lean "${opts[@]}" -o "$mod.olean" "$mod.lean" && lean "${opts[@]}" "P$i.lean") | tee "$out/P$i.log"
  grep -F "'OMA.solution' depends on axioms: [propext, Classical.choice, Quot.sound]" "$out/P$i.log" >/dev/null
done
