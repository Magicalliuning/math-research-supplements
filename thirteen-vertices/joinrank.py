"""An inventory independent of the full 2234 cover. Read ranks from rank09.tsv."""
from rank_table import parse,within
from pathlib import Path
from collections import Counter
import sys
LIM=((2,1,0),(3,2,1),(4,3,2))
def join(x,y):
    # Only the base of a group occurs at depth zero. Remove the extra padding.
    real=tuple(i for i in y if i>0)
    if len(real)<3:real=real+(0,)
    return tuple(sorted(x+tuple(i+1 for i in real),reverse=True)[:3])
def last(t):
    a,b,c,d=t
    return within((a,join(b,c),d),LIM)
def reason(t,bridge):
    if len(t)==4 and last(t):return 'last'
    if bridge and len(t)==5 and all(q[0]<=m for q,m in zip(t,(1,1,3,3,4))):
        a,b,c,d,e=t
        f=join(a,b)
        if f[0]<=1:return 'via1334'
        if last((f,c,d,e)):return 'vialast'
    return ''
def produce(base,ranks,mode):
    if mode not in ('alone','bridge'):raise ValueError('mode')
    rows=base.decode('ascii').splitlines(keepends=True)
    if len(rows)!=946 or len(set(rows))!=946:raise ValueError('base')
    tags={}
    for s in ranks.decode('ascii').splitlines():
        key,h,d,k,t,i=s.split()
        if key in tags:raise ValueError('dup')
        tags[key]=(h,d,k,parse(t))
    keep=[];cut=[];co=Counter();rem=Counter()
    for s in rows:
        key,h,d,k=s.split()
        a,b,c,t=tags[key]
        if (a,b,c)!=(h,d,k):raise ValueError('row')
        proof=reason(t,mode=='bridge')
        if proof:
            cut.append(s.rstrip('\n')+'\t'+proof+'\n')
            co[proof]+=1
        else:
            keep.append(s)
            rem[int(d),int(h)]+=1
    return ''.join(keep).encode(),''.join(cut).encode(),co,rem
def check(p,q):
    if p!=q:raise ValueError('inventory')
if __name__=='__main__':
    op,mode,name=sys.argv[1:]
    p,q,c,d=produce(Path('open946.tsv').read_bytes(),Path('rank09.tsv').read_bytes(),mode)
    print(mode,sorted(c.items()),sum(d.values()),sorted(d.items()))
    for ext,ref in [('.tsv',p),('.removed',q)]:
        path=Path(name+ext)
        if op=='build':path.write_bytes(ref)
        elif op!='replay':raise ValueError('operation')
        raw=path.read_bytes()
        check(raw,ref)
        for label,z in [('short',raw[:-1]),('dup',raw+raw),('omit',raw.split(b'\n',1)[1]),('changed',b'1'+raw[1:]),('trailing',raw+b'\n')]:
            try:check(z,ref)
            except ValueError:print('REJECT',ext,label)
            else:raise ValueError('accepted '+label)
