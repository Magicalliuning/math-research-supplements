"""Combine the boundary-current results with the pinned A402155 replay."""
from pathlib import Path
from hashlib import sha256
root=Path(__file__).resolve().parent
s=Path('MonoCheck.lean').read_text(encoding='utf-8')
if sha256(s.encode()).hexdigest()!='d8e237d28f8fe2dcca552556295b281bfe8e19d94a4377ab7ad237f0df016b80':
    raise ValueError('Unexpected return law source')
def part(name):
    return '\n'.join(l for l in (root/(name+'.lean')).read_text(encoding='utf-8').splitlines()
                      if not l.startswith('import ')).strip()
s='\n\n'.join([s.strip()]+[part(k) for k in ['Column','TiltTest']])+'\n\n#check RotorBlock.tilt\n#check RotorBlock.exact_failure\n#check RotorBlock.disjoint_test\n'
p=Path('TiltCheck.lean')
if p.exists() and p.read_bytes()!=s.encode():
    raise FileExistsError('Use an empty directory')
p.write_bytes(s.encode())
print(sha256(s.encode()).hexdigest(),p)
