"""Run build_equivalence.py first. The script assembles the direct H4 proof from Full.lean."""
from pathlib import Path
from hashlib import sha256
root=Path(__file__).resolve().parent
def load(filename):
    return (root/filename).read_text(encoding='utf-8')
def drop(s):
    return '\n'.join(line.rstrip() for line in s.splitlines() if not line.startswith(('import ', '#print ', '#check '))).strip()
full=Path('Full.lean').read_text(encoding='utf-8')
if sha256(full.encode()).hexdigest()!='6183a0edc4e34b025c7da58292625218225b3d5e7263c443dbb0b68123344cf3':
    raise ValueError('Unexpected base file')
rows=load('Readout.lean')
rows=rows[rows.rindex('noncomputable section',0,rows.index('def injection (n :')):]
body='\n\n'.join([full.rstrip(),drop(rows),drop(load('Reverse.lean')),drop(load('DigitReduction.lean.in')),
                  drop(load('DigitBridges.lean.in')),load('DigitEnd.lean.in').strip()])+'\n'
output=Path('DigitReplay.lean')
if output.exists() and output.read_bytes()!=body.encode():
    raise FileExistsError('Use a fresh working directory')
output.write_bytes(body.encode())
print(sha256(body.encode()).hexdigest(),output)
