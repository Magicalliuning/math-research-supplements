"""Compare all 17 signatures to the archived D02 challenge, with no Lean execution."""
from pathlib import Path
import hashlib
import re
import sys

base = Path(__file__).resolve().parent
archive = Path(sys.argv[1]) if len(sys.argv) == 2 else base.parent / "repo/Challenge.lean"
src = archive.read_bytes()
digest = hashlib.sha256(src).hexdigest()
assert digest == "978223b7f7b1f896f816fcd7e7711758dbbcd70127cdf4155bb587173c82bc2f"
print("D02 challenge", digest)
raw = src.decode()
targets = re.findall(r"^theorem (\w+)([\s\S]*?) := sorry", raw, re.M)
assert len(targets) == 17
formal = (base/"PCurvatureLinearODE/ChallengeAudit.lean").read_text()
dihedral = (base/"PCurvatureLinearODE/DihedralAudit.lean").read_text()
euler = (base/"PCurvatureLinearODE/EulerAudit.lean").read_text()
first = (base/"PCurvatureLinearODE/FirstOrderAudit.lean").read_text()
family = (base/"compatibility/Family.lean").read_text().split(
    'structure AlgebraicityFamily : Prop where\n')[1].split('\ntheorem family_of_upstream')[0]
fields = re.findall(r"^  (\w+) :\n    ([\s\S]*?)(?=^  \w+ :\n|\Z)",family,re.M)
assert [n for n,_ in fields] == [n for n,_ in targets[3:]]
defs = raw.split("open Polynomial PowerSeries MvPolynomial Matrix")[1].split(
    "/-! ### Unconditional Pure")[0]
defs = defs.replace("=> derivative^[","=> Polynomial.derivative^[").replace(
    "* derivative^[","* Polynomial.derivative^[")
assert defs.strip() in formal

def norm(s):
    return ' '.join(s.split())

for i,(name,sig) in enumerate(targets,1):
    check = formal.split('theorem '+name,1)[1].split(' :=\n',1)[0]
    assert sig == check, name
    status = "no input"
    if i > 3:
        arg = "(hGK : PCurvatureTheory.Grothendieck)" if i < 10 else "(hSF : PCurvatureTheory.ScalarForm)"
        assert sig.count(arg) == 1 and sig.strip().startswith(arg)
        rest = sig.replace(arg, "").strip()
        expected = "∀ "+rest.replace(" :\n", ",\n",1) if not rest.startswith(":") else rest[1:]
        assert norm(expected) == norm(fields[i-4][1]), (name,norm(expected),norm(fields[i-4][1]))
        status = "system" if i < 10 else "scalar"
        if 6 <= i <= 9 or i in (11,14):
            independent = (dihedral if i == 14 else euler if i == 11 else first).split("theorem "+name,1)[1].split(" :=",1)[0]
            assert norm(independent) == norm(rest)
            status += " + independent"
    print(f"{i:2d} MATCH {name} ({status})")
print("17 archived signatures, 6 system and 8 scalar projections, 4 independent first-order copies and independent Euler and dihedral copies")
