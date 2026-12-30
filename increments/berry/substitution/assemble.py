"""Use the exact inputs prepared by the independent ray proof."""
from pathlib import Path
import sys
from hashlib import sha256
if len(sys.argv)!=2:
    raise SystemExit('python3 assemble.py PREPARED_DIRECTORY')
d=Path(sys.argv[1])
here=Path(__file__).resolve().parent
ns='finance_berry_two_armed_bandit'
files=[d/('OMAStatements/S_'+ns+'.lean'),d/('OMAReductions/R_'+ns+'_R1.lean'),
       d/('OMAReductions/R_'+ns+'_R1_H1_R2.lean'),d/'RayProof.lean',
       here/'Substitution.lean',here/'Premium.lean']
parts=['import Mathlib']
for file in files:
    text=file.read_text()
    if any(i in text for i in ('sorry','admit','native_decide','\naxiom ')): raise ValueError(file)
    parts.append('\n'.join(l for l in text.splitlines() if not l.startswith('import ')))
t=d/'Interactions.lean'
with t.open('x') as f: f.write('\n\n'.join(parts)+'\n')
print(sha256(t.read_bytes()).hexdigest(),t.name)
