"""Combine the boundary-current results with the pinned A402155 replay."""
from pathlib import Path
from hashlib import sha256
root=Path(__file__).resolve().parent
s=Path('TiltCheck.lean').read_text(encoding='utf-8')
if sha256(s.encode()).hexdigest()!='4ca873b7848e758ddf4f9f2d94e512591abe2c7bc2b03601f626eef556af84f3':
    raise ValueError('Unexpected return law source')
def part(name):
    return '\n'.join(l for l in (root/(name+'.lean.in')).read_text(encoding='utf-8').splitlines()
                      if not l.startswith('import ')).strip()
s='\n\n'.join([s.strip(),part('ColorsReduction'),part('RelativeEnd').replace('theorem OMA.solution', 'theorem RotorRelative.analytic'),part('ColorEnd')])+'\n'
p=Path('ColorCheck.lean')
if p.exists() and p.read_bytes()!=s.encode():
    raise FileExistsError('Use an empty directory')
p.write_bytes(s.encode())
print(sha256(s.encode()).hexdigest(),p)
