#!/usr/bin/env bash
# Run under lake env in the Lean 4.33.1 OMA project with the R3 and decoder parents built.
set -euo pipefail
export LEAN_PATH="$(python3 -c 'import os;print(os.pathsep.join(os.path.abspath(p) for p in os.environ["LEAN_PATH"].split(os.pathsep) if p))')"
cd "$(dirname "$0")"
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
cp ../reflected-middle/oeis-a402459.R2.H1.R1.H2.R2.H2.R1.lean "$tmp/Reflection.lean"
cp Bridge.lean "$tmp"
cd "$tmp"
export LEAN_PATH="$tmp:$LEAN_PATH"
lean --version
for f in Reflection Bridge; do
  lean -j1 -DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true -R "$tmp" -o "$tmp/$f.olean" "$f.lean" | tee "$f.log"
done
python3 - <<'PY'
import re
log=open('Bridge.log').read()
names=re.findall(r'^#print axioms (\S+)',open('Bridge.lean').read(),re.M)
assert len(set(names))==len(names)==12
for nm in names:
    m=re.search(r"^'"+re.escape(nm)+r"' (?:does not depend on any axioms|depends on axioms: \[([^\]]*)\])$",log,re.M)
    assert m,nm
    if m[1]:assert set(map(str.strip,m[1].split(','))) <= {'propext','Classical.choice','Quot.sound'}
print('Checked',len(names),'axiom reports.')
PY
