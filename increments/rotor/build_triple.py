"""Run build_work.py first. The three independent replays share a pinned header."""
from pathlib import Path
from hashlib import sha256
home=Path(__file__).resolve().parent
def load(name):
    return (home/name).read_text(encoding="utf-8")
def drop(s):
    return '\n'.join(l.rstrip() for l in s.splitlines() if not l.startswith(('import ','#print ','#check '))).strip()
def emit(name,code,expected):
    dest=Path(name+".lean")
    raw=(code.rstrip()+'\n').encode()
    if sha256(raw).hexdigest()!=expected:
        raise ValueError("Unexpected inputs for "+name)
    if dest.exists() and dest.read_bytes()!=raw:
        raise FileExistsError("Use a fresh working directory")
    dest.write_bytes(raw)
    print(expected,dest)
work=drop(Path('WorkCheck.lean').read_text(encoding='utf-8'))
body=work[:work.index('namespace OMA.S_oeis_a402155')]+work[work.index('end OMA.S_oeis_a402155')+len('end OMA.S_oeis_a402155'):]
hdr=load('Envelope.lean').split('namespace OMA.R_oeis_a402155_R1_H4_R1')[0]
base=hdr+drop(load('Triple.lean.in'))+'\n#print axioms OMA.R_oeis_a402155_R1_H4_R3.main\n'
first=load('TripleHeader.lean.in')+'\n'+body+'\n\n'
emit('TripleSmall',base,'d81d908814d6e82470d077f1aeb4a3995999d4c9bef3bbced234e85c1a5ca927')
emit('TripleFirst',base+drop(first+'theorem OMA.solution : OMA.R_oeis_a402155_R1_H4_R3.H1 := RotorDual.all_sites')+'\n#print axioms OMA.solution','669822955615121104c977e7195775cf9de682c7324cf77619e991b79341c271')
emit('TripleSecond',base+drop(first+load('TripleTransfer.lean.in'))+'\n#print axioms OMA.solution','a05b4f963a6264d08ce09fe5298efc950c84c97ff083ea67a4fcd016d8bde992')
