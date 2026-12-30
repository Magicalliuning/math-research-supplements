"""Combine the boundary-current results with the pinned A402155 replay."""
from pathlib import Path
from hashlib import sha256
root=Path(__file__).resolve().parent
s=Path('BlocksCheck.lean').read_text(encoding='utf-8')
if sha256(s.encode()).hexdigest()!='9c6782b65f170ad488bbe64d197dc7c60106172be75722cfb41e439edc436307':
    raise ValueError('Unexpected return law source')
def part(name):
    return '\n'.join(l for l in (root/(name+'.lean')).read_text(encoding='utf-8').splitlines()
                      if not l.startswith('import ')).strip()
s='\n\n'.join([s.strip()]+[part(k) for k in ['Mono','MonoMain','MonoDrift','MonoRotor']])+'\n\n#check RotorBlock.test\n#check RotorBlock.obstruction\n'
p=Path('MonoCheck.lean')
if p.exists() and p.read_bytes()!=s.encode():
    raise FileExistsError('Use an empty directory')
p.write_bytes(s.encode())
print(sha256(s.encode()).hexdigest(),p)
