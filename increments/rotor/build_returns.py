"""Extend the pinned replay of the odd-modulus test with the local return law."""
from pathlib import Path
from hashlib import sha256
root=Path(__file__).resolve().parent
s=Path("OddChecks.lean").read_text(encoding="utf-8")
if sha256(s.encode()).hexdigest()!='835d9a2d67355b02fd78f57e1d57602eb79f04e7514bb44ebd34fbdd4e5c5e3e':
    raise ValueError("Unexpected arithmetic proof source")
def part(name):
    return '\n'.join(l for l in (root/(name+'.lean')).read_text(encoding='utf-8').splitlines()
                      if not l.startswith('import ')).strip()
s='\n\n'.join([s.strip()]+[part(k) for k in ['Trace','Locality','ReturnLaw']])+'\n\n#check RotorTrace.returns\n'
p=Path('Returns.lean')
if p.exists() and p.read_bytes()!=s.encode():
    raise FileExistsError('Use an empty directory')
p.write_bytes(s.encode())
print(sha256(s.encode()).hexdigest(),p)
