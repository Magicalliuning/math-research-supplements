#!/usr/bin/env bash
# Run from a prepared Lean 4.33.1 Mathlib environment.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
tmp=$(mktemp -d)
cd "$tmp"
echo "Replaying in $tmp"
mkdir OMAStatements
rev=0d2955d45654338d55ed818b9d2c979483f2bd89
for id in 261301 261302 261303 261304 261305 261306 261308 261309 261310 186253 186254 186255; do
  curl -fsSL --retry 2 "https://raw.githubusercontent.com/lefttosolve2/open-math-agents/$rev/statements/oeis-a$id.lean" -o "OMAStatements/S_oeis_a$id.lean"
done
sha256sum -c "$here/upstream.sha256"
export LEAN_PATH="$tmp:${LEAN_PATH:-}"
for src in OMAStatements/*.lean; do
  lean -j2 -o "${src%.lean}.olean" "$src"
done
for name in F03 Pair Reach Drift Barrier Original; do
  cp "$here/$name.lean" .
  lean -j2 -DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true -o "$name.olean" "$name.lean" | tee "$name.log"
done
python3 - <<'PY'
from pathlib import Path
import re
matches = re.findall(r"'(F03\.[^']+)' depends on axioms: \[(.*?)\]", '\n'.join(f.read_text() for f in Path('.').glob('*.log')))
assert len(matches) == 30, matches
for name, axioms in matches:
    assert set(axioms.split(', ')) <= {'propext','Classical.choice','Quot.sound'}, (name, axioms)
PY
