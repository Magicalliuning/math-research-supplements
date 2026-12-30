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
base=Path(sys.argv[1])/'OMAReductions'
for mod in ['R_oeis_a402459_R3','R_oeis_a402459_R3_H1_R1']:
    src=next(Path(p)/'OMAReductions' for p in os.environ['LEAN_PATH'].split(os.pathsep) if (Path(p)/'OMAReductions'/(mod+'.olean')).exists())
    for f in src.glob(mod+'.olean*'):
        (base/f.name).symlink_to(f)
PY
export LEAN_PATH="$out:$LEAN_PATH"
export LEAN_NUM_THREADS=1
id=oeis-a402459.R3.H1.R1.H2.R2
module=R_oeis_a402459_R3_H1_R1_H2_R2
lean --version
cp "$id.lean" "$out/OMAReductions/$module.lean"
printf '\n#print axioms OMA.%s.main\n' "$module" >> "$out/OMAReductions/$module.lean"
for j in 1 2; do
  cp "$id.H$j.lean" "$out/Proof$j.lean"
  printf '\n#print axioms OMA.solution\n' >> "$out/Proof$j.lean"
done
cd "$out"
for f in "OMAReductions/$module" Proof1 Proof2; do
  lean -j1 -DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true -R "$PWD" -o "$f.olean" "$f.lean" | tee "$f.log"
  grep -F "depends on axioms: [propext, Classical.choice, Quot.sound]" "$f.log" >/dev/null
done
