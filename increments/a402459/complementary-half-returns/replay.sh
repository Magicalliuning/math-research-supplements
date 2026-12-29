#!/usr/bin/env bash
set -euo pipefail
dir=$(cd "$(dirname "$0")" && pwd)
work=$(mktemp -d "${TMPDIR:-/tmp}/plusret.XXXXXX")
trap 'rm -rf "$work"' EXIT
export LEAN_PATH="$work:${LEAN_PATH:-}"
lean --version
for m in HalfBasic Cuts NoMeet Distinct Arithmetic HalfReturn Steps Straight Early Period ThreeParts Separation Unit Coincide Joint Macroscopic PlusChart PlusApps PlusChecks; do
  echo "=== Building $m.lean ==="
  lean -j1 -M10600 -o "$work/$m.olean" "$dir/$m.lean"
done
echo "=== Auditing axioms ==="
lean -j1 -M10600 "$dir/PlusAudit.lean" | tee "$work/Audit.log"
python3 - "$dir/PlusAudit.lean" "$work/Audit.log" <<'PY'
from pathlib import Path
import sys, re
audit = Path(sys.argv[1]).read_text()
log = Path(sys.argv[2]).read_text()
names = re.findall(r'^#print axioms (\S+)', audit, re.M)
assert names, 'no axioms checked'
for nm in names:
    m = re.search(r"^'" + re.escape(nm) + r"' (?:does not depend on any axioms|depends on axioms: \[([^\]]*)\])$", log, re.M)
    assert m, f'missing axiom report for {nm}'
    if m[1]:
        ax = set(m[1].split(', '))
        assert ax <= {'propext', 'Quot.sound', 'Classical.choice'}, f'bad axioms for {nm}: {ax}'
print(f'AXIOM AUDIT OK ({len(names)} declarations)')
PY
