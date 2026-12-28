"""Rebuild the ordered tree, test forbidden walks directly, then audit the tables."""
from itertools import combinations
from collections import Counter
from pathlib import Path
from hashlib import sha256
import re
assert __debug__
doc = (Path(__file__).resolve().parent.parent/'02-七叶替换与无限族.md').read_bytes()
print('02 SHA256', sha256(doc).hexdigest())
rows = dict(re.findall(r'^\| (\d+) \| (.+?) \|$', doc.decode(), re.M))
def edge(u,v):
    assert u!=v
    return tuple(sorted((u,v)))
def graph(T,closed):
    E=set()
    leaves=[]
    ids=iter(range(10000))
    def visit(t):
        i=next(ids)
        if t is None: leaves.append(i)
        else:
            for s in t: E.add(edge(i,visit(s)))
        return i
    visit(T)
    E.update(zip(leaves,leaves[1:]))
    if closed: E.add(edge(leaves[0],leaves[-1]))
    else:
        for v in [0,leaves[0],leaves[-1]]: E.add(edge(v,next(ids)))
    A={i:set() for e in E for i in e}
    for u,v in E: A[u].add(v); A[v].add(u)
    return E,A,leaves
x=None
P=(((x,x),x),(x,(x,(x,x))))
E,A,L=graph(P,False)
assert L==[3,4,5,7,9,11,12] and len(E)==21
col={}
for k in range(1,6):
    for u,v in re.findall(r'(\d+)-(\d+)', rows[str(k)]):
        e=edge(int(u),int(v))
        assert e not in col
        col[e]=k
assert set(col)==E
for v in A: assert len({col[edge(v,u)] for u in A[v]})==len(A[v])
def routes(p):
    if len(p)==5:
        yield min(p,p[::-1])
        return
    for u in A[p[-1]]:
        if u not in p or (len(p)==4 and u==p[0]): yield from routes(p+(u,))
traces={p for v in A for p in routes((v,))}
def edges(p): return [edge(a,b) for a,b in zip(p,p[1:])]
hist=Counter((p[0]==p[-1],len(set(map(col.get,edges(p))))) for p in traces)
print('P5 by palette size',sorted((k,n) for (closed,k),n in hist.items() if not closed))
print('C4 by palette size, 4 starts',sorted((k,n) for (closed,k),n in hist.items() if closed))
assert all(k>=3 for closed,k in hist)
for a,b in combinations(range(1,6),2):
    paths=[list(map(int,s.split('-'))) for s in rows[str(a)+str(b)].split(', ')]
    flat=sum(paths,[])
    assert len(set(flat))==len(flat) and all(2<=len(p)<=4 for p in paths)
    assert set(sum(map(edges,paths),[]))=={e for e in E if col[e] in [a,b]}
print('All ten path rows exact')
for i,s in enumerate([13,14,15],1):
    v,=A[s]
    assert col[edge(s,v)]==i
    h={}
    for j in set(range(1,6))-{i}:
        p=[s,v]
        while True:
            nxt=[u for u in A[p[-1]]-{p[-2]} if col[edge(u,p[-1])] in (i,j)]
            if not nxt: break
            u,=nxt
            assert u not in p
            p.append(u)
        h[j]=len(p)-2
        assert h[j]==int(j<=3)
    print('port',i,h)
# Recover triangles from adjacency only, without detecting siblings.
t=x
for n in range(1,9):
    def grow(t): return P if t is None else (grow(t[0]),t[1])
    t=grow(t)
    E,A,L=graph((t,x,x),True)
    assert len(A)==4+12*n and all(len(S)==3 for S in A.values())
    tris={frozenset((u,v,w)) for u,v in E for w in A[u]&A[v]}
    assert len(tris)==n+2 and len(set.union(*map(set,tris)))==3*len(tris)
    N={s:set.union(*(A[v] for v in s))-s for s in tris}
    deg=sorted(sum(bool(N[s]&z) for z in tris) for s in tris)
    assert deg==[0]*(n-1)+[1,1,2]
    print(n,len(A),len(tris),deg)
