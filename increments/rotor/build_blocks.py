"""Combine the boundary-current results with the pinned A402155 replay."""
from pathlib import Path
from hashlib import sha256
root=Path(__file__).resolve().parent
s=Path('Returns.lean').read_text(encoding='utf-8')
if sha256(s.encode()).hexdigest()!='15e89033ce1c7359f996b776b9d1304b69d5e25dc1eb0c5a997ee3190f51c849':
    raise ValueError('Unexpected return law source')
def part(name):
    return '\n'.join(l for l in (root/(name+'.lean')).read_text(encoding='utf-8').splitlines()
                      if not l.startswith('import ')).strip()
s='\n\n'.join([s.strip()]+[part(k) for k in ['Block','Color']])+'\n\n#check RotorBlock.recover\n#check RotorBlock.criterion\n'
p=Path('BlocksCheck.lean')
if p.exists() and p.read_bytes()!=s.encode():
    raise FileExistsError('Use an empty directory')
p.write_bytes(s.encode())
print(sha256(s.encode()).hexdigest(),p)
