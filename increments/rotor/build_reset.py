"""Assemble after build_equivalence.py and build_digits.py. No network required here."""
from hashlib import sha256
from pathlib import Path
root = Path(__file__).resolve().parent
base = Path("DigitReplay.lean").read_text(encoding='utf-8')
if sha256(base.encode()).hexdigest()!='5c03775aabcbf0712dbb9b9fcb22b5bd9464b8a4d6de46d8d9c145b0c5cd8157':
    raise ValueError('Unexpected digit proof source')
def load(name):
    return (root/name).read_text(encoding='utf-8').strip()
def lean(name):
    return '\n'.join(l for l in load(name+'.lean').splitlines()
                     if not l.startswith(('import ','#print ','#check ')))
text='\n\n'.join([base.strip()]+[lean(s) for s in ('Carry','Additive','Local','Moment','Parity')]+[load('ResetEnd.lean.in')])+'\n'
out = Path("Resets.lean")
if out.exists() and out.read_bytes()!=text.encode():
    raise FileExistsError('Use a fresh working directory')
out.write_bytes(text.encode())
print(sha256(text.encode()).hexdigest(),out)
