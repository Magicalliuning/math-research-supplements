"""Assemble the finite triangle checks. Run build_work.py first."""
from pathlib import Path
from hashlib import sha256
root=Path(__file__).resolve().parent
def read(name):return (root/name).read_text(encoding='utf-8')
def clean(text):
    return '\n'.join(line.rstrip() for line in text.splitlines() if not line.startswith(('import ','#check ','#print '))).strip()
def write(name,text,expected):
    data=text.encode('utf-8')
    if sha256(data).hexdigest()!=expected: raise ValueError('unexpected assembly: '+name)
    dest=Path(name)
    if dest.exists() and dest.read_bytes()!=data: raise FileExistsError(name)
    dest.write_bytes(data)
    print(expected,dest)
env=read('Envelope.lean')
dig=read('DigitReduction.lean.in')
body=env[env.index('-- Credit: @kamn, selected H3 lemmas'):env.index('noncomputable section\nnamespace RotorEnergy')]
height='''import Mathlib
import WorkCheck

/-!
Height bound extracted from the verified envelope of Liuning Peng with
OpenAI Codex. Credits to @kamn and @joaotiagojose below. Apache-2.0.
The statement definitions are supplied by WorkCheck.
-/
'''+body.rstrip()+'\n\n#print axioms HalfPlane.growth\n'
ns='OMA.R_oeis_a402155_R1_H4_R2'
red=read('GridReduction.lean.in')
start=dig.index('namespace OMA.')
header=dig[start:dig.index('lemma combine',start)].strip()+'\n\nend '+ns+'\n'
part=red[red.index('namespace OMA.'):]
bundle=height+'\n'+header+'\n'+part+'\n#print axioms '+ns+'_H3_R1.main\n'
write('LandingGeometry.lean',bundle,'a1590e725f8c0a629975cc9ce5fab138f05fb3b99a757890209c29f7c526440f')
proof=read('FiniteGrid.lean')+'\n'+read('GridEnd.lean.in')+'\n#print axioms OMA.solution\n'
write('GridProof.lean',proof,'f1f75045acf2b38665ba7df18fdbddb16a7d6f9af0381c543d7d1aae233c41f0')
