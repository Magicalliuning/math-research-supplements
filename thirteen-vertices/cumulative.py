"""Conditional inventories for the independently specified V=13 exclusion families."""
from residue import code,leq,trees
from open09 import NEW
from collections import Counter
from pathlib import Path
import sys

ADDITIONS={'g':'2234','i':'2324','b':'54','s':'2314','a':'0324','h':'2034','t':'424','m':'12114'}
def create(tag):
    if not tag or len(set(tag))!=len(tag) or any(t not in ADDITIONS for t in tag):raise ValueError('rule set')
    patterns=[(s,tuple(map(int,s))) for s in list(NEW)+[ADDITIONS[s] for s in tag]]
    hit=Counter();remaining=Counter();output=[]
    for ident,h,d,k in trees():
        for s,x in patterns:
            if not leq(k,x):continue
            # The depth-five argument presupposes the two-arm, h=5,d=10 setting.
            if s=='54' and (h,d)!=(5,10):continue
            hit[s,h,d]+=1
            break
        else:
            output.append(f'{ident}\t{h}\t{d}\t{code(k)}\n')
            remaining[h,d]+=1
    return ''.join(output).encode('ascii'),hit,remaining

def verify(data,goal):
    if data!=goal:raise ValueError('different set')
if __name__=='__main__':
    op,tag,path=sys.argv[1:]
    ref,c,r=create(tag)
    if op=='build':Path(path).write_bytes(ref)
    elif op!='replay':raise ValueError('operation')
    raw=Path(path).read_bytes()
    verify(raw,ref)
    print('rules',tag,'covered',sorted(c.items()),'remaining',len(raw.splitlines()))
    print('height diameter',sorted(r.items()))
    print('diameter',sorted(Counter(int(t.split()[2]) for t in raw.splitlines()).items()))
    for name,u in [('first',b'1'+raw[1:]),('empty',b''),('omit',raw.split(b'\n',1)[1]),('length',raw[:-1]),('extra',raw+b'\n')]:
        if u==raw:raise ValueError('unchanged')
        try:verify(u,ref)
        except ValueError:print('REJECT',name)
        else:raise ValueError('accepted '+name)
