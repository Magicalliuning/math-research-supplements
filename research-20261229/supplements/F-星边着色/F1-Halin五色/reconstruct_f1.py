"""Construct one seven-leaf certificate using only shape, ports and local tests."""
from itertools import combinations
assert __debug__
rooted=[(0,1),(0,6),(1,2),(1,5),(2,3),(2,4),(6,7),(6,8),(8,9),(8,10),(10,11),(10,12)]
leaves=[3,4,5,7,9,11,12]
ports=[(0,13),(3,14),(12,15)]
graph=rooted+list(zip(leaves,leaves[1:]))+ports
palette=set(range(1,6))
c={e:i for i,e in enumerate(ports,1)}
D={e:palette.copy() for e in graph}
for i,(u,_) in enumerate(ports,1):
    for e in graph:
        if u in e and e not in ports:
            D[e]&={1,2,3}-{i}
            w,=set(e)-{u}
            for f in graph:
                if w in f and f!=e: D[f].discard(i)
def small(pair):
    todo={e for e in c if c[e] in pair}
    while todo:
        comp=set(todo.pop())
        while True:
            add={e for e in todo if comp.intersection(e)}
            if not add: break
            todo-=add
            for e in add: comp.update(e)
        if len(comp)>4 or sum(c[e] in pair and set(e)<=comp for e in c)>3:
            return False
    return True
def domains(e):
    return D[e]-{c[f] for f in c if set(f).intersection(e)}
def solve():
    if len(c)==len(graph): return True
    _,e=min((len(domains(e)),e) for e in graph if e not in c)
    for a in sorted(domains(e)):
        c[e]=a
        if all(small((a,b)) for b in palette-{a}) and solve(): return True
        del c[e]
    return False
assert solve()
assert all(c[e]!=c[f] or not set(e).intersection(f) for e,f in combinations(graph,2))
assert all(small(pair) for pair in combinations(palette,2))
for i,(u,_) in enumerate(ports,1):
    assert {c[e] for e in graph if u in e}=={1,2,3}
    for e in graph:
        if u in e and e not in ports:
            w,=set(e)-{u}
            assert all(c[f]!=i for f in graph if w in f)
for k in sorted(palette):
    print(k,' '.join('%d-%d'%e for e in graph if c[e]==k))
