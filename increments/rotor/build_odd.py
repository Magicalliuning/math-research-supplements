"""Assemble after build_reset.py. The only external inputs are the pinned upstream proofs."""
from hashlib import sha256
from pathlib import Path
root=Path(__file__).resolve().parent
source=Path("Resets.lean").read_text(encoding="utf-8")
if sha256(source.encode()).hexdigest()!='2e630964d49f415dbb0216f93bd44d74d50a0e9e232637eba9a5208086f3935a':
    raise ValueError("Unexpected reset file")
def lean(module):
    return '\n'.join(s for s in (root/(module+'.lean')).read_text(encoding="utf-8").splitlines()
                     if not s.startswith(('import ', '#print ', '#check '))).strip()
out=Path('OddChecks.lean')
combined='\n\n'.join([source.strip(),lean('Spectrum'),lean('Wave'),lean('Modulus'),
                     (root/'OddEnd.lean.in').read_text(encoding="utf-8").strip()])+'\n'
if out.exists() and out.read_bytes()!=combined.encode():
    raise FileExistsError('Use a fresh working directory')
out.write_bytes(combined.encode())
print(sha256(combined.encode()).hexdigest(),out)
