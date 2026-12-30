#!/usr/bin/env bash
set -euo pipefail
f="$(dirname "$0")/oeis-a402459.R2.H1.R1.H2.R2.H2.R1.lean"
d=$(mktemp -d)
trap 'rm -rf "$d"' EXIT
cp "$f" "$d/Submission.lean"
python3 - "$d/Submission.lean" <<'PY'
import sys,re,pathlib
p=pathlib.Path(sys.argv[1])
s=p.read_text()
names=re.findall(r'^(?:def|theorem|lemma) ([.a-zA-Z0-9_]+)',s,re.M)
assert len(set(names))==len(names)==22
p.write_text(s+'\n'+''.join('#print axioms OMA.R_oeis_a402459_R2_H1_R1_H2_R2_H2_R1.'+n+'\n' for n in names))
PY
lean --version
lean -j1 -DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true "$d/Submission.lean" | tee "$d/check.log"
python3 - "$d/check.log" "$d/Submission.lean" <<'PY'
import re,sys
log=open(sys.argv[1]).read()
for nm in re.findall(r'^#print axioms (\S+)',open(sys.argv[2]).read(),re.M):
    m=re.search(r"^'"+re.escape(nm)+r"' (?:does not depend on any axioms|depends on axioms: \[([^\]]*)\])$",log,re.M)
    assert m,nm
    if m[1]:assert set(map(str.strip,m[1].split(','))) <= {'propext','Quot.sound','Classical.choice'}
PY
