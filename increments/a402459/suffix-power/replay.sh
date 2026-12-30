#!/usr/bin/env bash
set -euo pipefail
f="$(dirname "$0")/oeis-a402459.R2.H1.R1.H2.R2.lean"
d=$(mktemp -d)
trap 'rm -rf "$d"' EXIT
cp "$f" "$d/Submission.lean"
for name in cube inverse recover main; do
  printf '\n#print axioms OMA.R_oeis_a402459_R2_H1_R1_H2_R2.%s\n' "$name" >> "$d/Submission.lean"
done
lean --version
lean -j1 -DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true "$d/Submission.lean" | tee "$d/check.log"
python3 - "$d/check.log" <<'PY'
import re,sys
log=open(sys.argv[1]).read()
for nm in ('cube','inverse','recover','main'):
    m=re.search(r"^'OMA\.R_oeis_a402459_R2_H1_R1_H2_R2\."+nm+r"' depends on axioms: \[([^\]]*)\]$",log,re.M)
    assert m and set(m[1].split(', ')) <= {'propext','Quot.sound','Classical.choice'},nm
PY
