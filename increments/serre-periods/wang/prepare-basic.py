"""Prepare an isolated 4.36 port of just the monic modular-polynomial dependencies.
The original 4.35 tree and the full experimental build are left intact.
"""
from pathlib import Path
import subprocess, hashlib, sys, shutil
path = 'BakerHeegnerStark/ModularForms/ModularPolynomial/Basic.lean'
root = Path(sys.argv[1]).resolve()
compat = Path(sys.argv[2]).resolve()
source = root/path
if compat.exists(): raise SystemExit('Choose a new output directory')
assert subprocess.check_output(['git','-C',str(root),'rev-parse','HEAD']).decode().strip() == 'a5e0361558db4d74736ca5965c1d8836eb62705e'
for f in [path,'BakerHeegnerStark/ModularForms/JInvariant/Basic.lean','LICENSE']:
    assert (root/f).read_bytes() == subprocess.check_output(['git','-C',str(root),'show','HEAD:'+f])
    if f != path:
        (compat/f).parent.mkdir(parents=True,exist_ok=True)
        shutil.copyfile(root/f,compat/f)
s=source.read_text()
s=s.replace('import BakerHeegnerStark.ModularForms.ModularPolynomial.LevelTwo',
  '''-- D01 Lean 4.36 compatibility subset, modified from Frankie Wang's original.
-- Only the standalone explicit level-two example and its imports are omitted.
import BakerHeegnerStark.ModularForms.JInvariant.Basic
import Mathlib.Algebra.Polynomial.Bivariate
import Mathlib.Tactic.ComputeDegree
import Mathlib.NumberTheory.Modular
import Mathlib.RingTheory.IntegralClosure.IsIntegral.Basic''')
s=s[:s.index('/-- The level-two case')]+s[s.index('/-- Evaluating `Φ'):]
out=compat/path;out.parent.mkdir(parents=True,exist_ok=True)
if out.exists():assert out.read_text()==s
else:out.write_text(s)
print(hashlib.sha256(out.read_bytes()).hexdigest(),out)
