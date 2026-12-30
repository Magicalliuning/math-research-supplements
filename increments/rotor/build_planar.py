"""Run build_color.py and build_work.py first."""
from pathlib import Path
from hashlib import sha256
home=Path(__file__).resolve().parent
def drop(s):
    return '\n'.join(l.rstrip() for l in s.splitlines() if not l.startswith(('import ', '#print ', '#check '))).strip()
def read(name):
    return (home/name).read_text(encoding='utf-8')
def local(name):
    return Path(name).read_text(encoding='utf-8')
color=local('ColorCheck.lean')
work=local('WorkCheck.lean')
if sha256(work.encode()).hexdigest()!='1f96fcaa24c2c4537902e0cd4508715a2aa8a9b17fc94422318a6a08e78d44d7':
    raise ValueError('Unexpected WorkCheck.lean')
base=drop(read('Readout.lean'))
assert drop(work).count(base)==1
extension=drop(work).replace(base,'-- The Readout lemmas are included in ColorCheck.')
res='\n\n'.join(['import Mathlib',drop(color),extension,drop(read('Planar.lean.in')),read('PlanarEnd.lean.in').strip()])+'\n'
dest=Path('PlanarCheck.lean')
if dest.exists() and dest.read_text(encoding='utf-8')!=res:
    raise FileExistsError('Use a fresh working directory')
dest.write_text(res,encoding='utf-8')
print(sha256(res.encode()).hexdigest(),dest)
