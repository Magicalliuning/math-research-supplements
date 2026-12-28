"""V=13 inventory after the joint, two-cone and two-step contact bounds."""
from residue import trees,leq,code
from pathlib import Path
from collections import Counter
import sys

RULES=('1234','44','334')

def generate(rules=RULES):
    table=[(s,tuple(map(int,s))) for s in rules]
    hit=Counter()
    left=[]
    for key,h,d,k in trees():
        for name,v in table:
            if leq(k,v):
                hit[name,h,d]+=1
                break
        else:left.append(f'{key}\t{h}\t{d}\t{code(k)}\n')
    return ''.join(left).encode('ascii'),hit

def check(raw,ref):
    if raw!=ref:raise ValueError('catalog differs')

def run(op,name,rules):
    ref,hit=generate(rules)
    if op=='build':Path(name).write_bytes(ref)
    elif op!='replay':raise ValueError('build or replay')
    raw=Path(name).read_bytes()
    check(raw,ref)
    print('covered',sorted(hit.items()),'left',len(ref.splitlines()))
    print('by diameter',sorted(Counter(int(t.split()[2]) for t in raw.splitlines()).items()))
    for key,p in [('last',raw[:-1]),('extra',raw+b'\n'),('omit',raw.split(b'\n',1)[1]),('first',b'9'+raw[1:]),('duplicate',raw+raw.splitlines()[0]+b'\n')]:
        try:check(p,ref)
        except ValueError:print('REJECT',key)
        else:raise ValueError('accepted '+key)
if __name__=='__main__':run(*sys.argv[1:],RULES)
