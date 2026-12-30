"""The three largest actual distances in each prefix group; tied depths retained."""
from residue import checked_levels,paths,lcas,profile,code
from collections import Counter
from pathlib import Path
import sys

def distances(level,L,end,m):
    groups=[[] for _ in range(m+1)]
    for i,d in enumerate(level):
        treegroup=min(m,L[end][i])
        groups[treegroup].append(d-treegroup)
    return tuple(tuple((sorted(x,reverse=True)+[0,0])[:3]) for x in groups)

def tag(rows):return '-'.join(code(x) for x in rows)
def parse(tagged):
    x=tuple(tuple(int(i,13) for i in u) for u in tagged.split('-'))
    if len(x)<2 or any(len(u)!=3 or not u[0]>=u[1]>=u[2]>=0 for u in x) or x[-1][0]!=4:
        raise ValueError('rank triple')
    return x

def within(x,y):
    return len(x)==len(y) and all(v<=w for a,b in zip(x,y) for v,w in zip(a,b))

def ranked():
    for level in checked_levels():
        h=max(level)
        if h<5:continue
        L=lcas(paths(level));m=h-4
        diameter=max(level[i]+level[j]-2*t for i,row in enumerate(L) for j,t in enumerate(row))
        def at(e):
            base=profile(level,L,e,m)
            u=distances(level,L,e,m)
            if tuple(t[0] for t in u)!=base:raise ValueError('rank mismatch')
            return base,u,e
        base,row,e=min(at(i) for i,x in enumerate(level) if x==h)
        yield code(level),h,diameter,code(base),tag(row),e

def catalog(residual):
    source=Path(residual).read_bytes().decode('ascii').splitlines()
    requested={s.split()[0]:s for s in source}
    if len(requested)!=len(source):raise ValueError('duplicate')
    seen=[];output=[];counts=Counter()
    for key,h,d,base,rows,e in ranked():
        if key not in requested:continue
        ref=f'{key}\t{h}\t{d}\t{base}'
        if requested[key]!=ref:raise ValueError('inconsistent input')
        seen.append(ref)
        a=parse(rows)
        output.append(f'{ref}\t{rows}\t{e}\n')
        counts[d,h,a[-1]]+=1
    if seen!=source:raise ValueError('unaccounted profile')
    return ''.join(output).encode('ascii'),counts
def check(raw,basis):
    if raw!=basis:raise ValueError('inconsistent ranks')
if __name__=='__main__':
    op,res,name=sys.argv[1:]
    ref,c=catalog(res)
    if op=='build':Path(name).write_bytes(ref)
    elif op!='replay':raise ValueError('operation')
    data=Path(name).read_bytes()
    check(data,ref)
    print('rows',sum(c.values()))
    for (d,h,v),n in sorted(c.items()):print('d,h',d,h,'last',code(v),n)
    for label,raw in [('short',data[:-1]),('empty',b''),('alter',b'1'+data[1:]),('omit',data.split(b'\n',1)[1]),('duplicate',data+data.splitlines()[0]+b'\n')]:
        try:check(raw,ref)
        except ValueError:print('REJECT',label)
        else:raise ValueError('accepted '+label)
