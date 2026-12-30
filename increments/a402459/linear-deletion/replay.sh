#!/usr/bin/env bash
# Run in a Lean 4.33.1 Mathlib project with lake env bash /path/to/replay.sh.
set -euo pipefail
export LEAN_PATH="$(python3 -c 'import os;print(os.pathsep.join(os.path.abspath(p) for p in os.environ["LEAN_PATH"].split(os.pathsep) if p))')"
cd "$(dirname "$0")"
out=$(mktemp -d)
trap 'rm -rf "$out"' EXIT
export LEAN_PATH="$out:$LEAN_PATH"
export LEAN_NUM_THREADS=1
lean --version
for f in ThreeParts Separation Blocks Splice; do
  case "$f" in
    ThreeParts|Separation) src="$PWD/../signed-root-gap" ;;
    Blocks) src="$PWD/../square-blocks" ;;
    Splice) src="$PWD" ;;
  esac
  echo "$f"
  (cd "$src" && lean -j1 -DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true -R "$PWD" -o "$out/$f.olean" "$f.lean") | tee "$out/$f.log"
done
python3 - "$out/Splice.log" <<'PY'
from pathlib import Path
import sys,re
log=Path(sys.argv[1]).read_text()
names=re.findall(r'^#print axioms (\S+)',Path('Splice.lean').read_text(),re.M)
for nm in names:
    m=re.search(r"^'"+re.escape(nm)+r"' (?:does not depend on any axioms|depends on axioms: \[([^\]]*)\])$",log,re.M)
    assert m,nm
    if m[1]: assert set(m[1].split(', ')) <= {'propext','Quot.sound','Classical.choice'},nm
print("Checked",len(names),"axiom reports.")
PY
