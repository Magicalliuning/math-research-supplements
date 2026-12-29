#!/usr/bin/env bash
# In a Lean 4.35.0-rc2 ShortOrderABC project, run lake env bash /path/to/replay.sh
set -euo pipefail
export LEAN_PATH="$(python3 -c 'import os;print(os.pathsep.join(os.path.abspath(p) for p in os.environ["LEAN_PATH"].split(os.pathsep) if p))')"
cd "$(dirname "$0")"
out=$(mktemp -d)
trap 'rm -rf "$out"' EXIT
export LEAN_PATH="$out:$LEAN_PATH"
lean --version
for f in HalfBasic Cuts NoMeet Distinct Arithmetic HalfReturn Steps Straight Early Period ThreeParts Separation Unit Coincide Joint Macroscopic Applications Checks Audit; do
  src="$PWD"
  case "$f" in HalfBasic|Cuts|NoMeet|Distinct|Arithmetic|HalfReturn|Macroscopic) src="../half-return-blocks" ;;
    ThreeParts|Separation) src="../signed-root-gap" ;;
    Steps|Straight|Early|Period) src="../square-period" ;;
  esac
  (cd "$src" && lean -j1 -R "$PWD" -o "$out/$f.olean" "$f.lean") | tee "$out/$f.log"
done
python3 - "$out/Audit.log" <<'PY'
from pathlib import Path
import sys,re
log=Path(sys.argv[1]).read_text()
for nm in re.findall(r'^#print axioms (\S+)', Path('Audit.lean').read_text(),re.M):
    m=re.search(r"^'"+re.escape(nm)+r"' (?:does not depend on any axioms|depends on axioms: \[([^\]]*)\])$",log,re.M)
    assert m,nm
    if m[1]: assert set(m[1].split(', ')) <= {'propext','Quot.sound','Classical.choice'},nm
PY
