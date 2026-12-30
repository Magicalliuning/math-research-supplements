#!/usr/bin/env bash
# In a Lean 4.33.1 Mathlib project, run lake env bash /path/to/replay.sh
set -euo pipefail
export LEAN_PATH="$(python3 -c 'import os;print(os.pathsep.join(os.path.abspath(p) for p in os.environ["LEAN_PATH"].split(os.pathsep) if p))')"
cd "$(dirname "$0")"
out=$(mktemp -d)
trap 'rm -rf "$out"' EXIT
export LEAN_PATH="$out:$LEAN_PATH"
lean --version
mkdir "$out/src"
for f in TernarySum PairedSum PrefixBound EveryCarry; do cp "../cubic-prefix/$f.lean" "$out/src/"; done
for f in DyadicRun DyadicCost Scaling; do cp "../leading-zeros/$f.lean" "$out/src/"; done
for f in OddOrbit OrbitCarry OrbitWord OrbitGaps OrbitChecks OrbitAudit; do cp "$f.lean" "$out/src/"; done
cd "$out/src"
for f in TernarySum PairedSum PrefixBound EveryCarry DyadicRun DyadicCost Scaling OddOrbit OrbitCarry OrbitWord OrbitGaps OrbitChecks OrbitAudit; do
  lean -j1 -R "$PWD" -o "$out/$f.olean" "$f.lean" | tee "$out/$f.log"
done
python3 - "$out/OrbitAudit.log" <<'PY'
from pathlib import Path
import sys,re
log=Path(sys.argv[1]).read_text()
for nm in re.findall(r'^#print axioms (\S+)', Path('OrbitAudit.lean').read_text(),re.M):
    m=re.search(r"^'"+re.escape(nm)+r"' (?:does not depend on any axioms|depends on axioms: \[([^\]]*)\])$",log,re.M)
    assert m,nm
    if m[1]: assert set(m[1].split(', ')) <= {'propext','Quot.sound','Classical.choice'},nm
PY
