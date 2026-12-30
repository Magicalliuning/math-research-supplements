"""Independent exact finite check of the two six-vertex inputs from Examples6.
Liuning Peng, assisted by OpenAI Codex (GPT-6). This is not a Lean proof.
"""
from collections import Counter
from itertools import combinations

BASE = [(0,2),(0,3),(0,4),(0,5),(1,2),(1,3),(1,4),(1,5),(2,4),(2,5),(3,4)]
SWAP = [(0,2),(0,3),(0,4),(0,5),(1,2),(1,3),(1,4),(1,5),(2,4),(3,4),(3,5)]


def forest(edges):
    labels = list(range(7))
    for i, j in edges:
        x, y = sorted((labels[i], labels[j]))
        if x == y:
            return None
        labels = [x if a == y else a for a in labels]
    return tuple(labels)


def four(edges):
    marks = [[], [(0,1)], [(2,3)], [(0,1),(2,3)]]
    counts = [0] * 4
    occurrence = [[0] * 4 for _ in edges]
    snapshots = [Counter() for _ in marks]
    for mask in range(1 << len(edges)):
        labels = [j for j in range(len(edges)) if mask >> j & 1]
        subset = [edges[j] for j in labels]
        for m, fixed in enumerate(marks):
            p = forest(fixed + subset)
            if p is not None:
                snapshots[m][p] += 1
                counts[m] += 1
                for j in labels:
                    occurrence[j][m] += 1
    return counts, occurrence, snapshots


def check(edges, target):
    (n,a,b,u), rows, snapshots = four(edges)
    assert (n,a,b,u) == (722,292,326,126)
    assert a*b - n*u == 4220
    d = n*(a*b//n + 1) - a*b
    for r,s,t,h in rows:
        x,y,l,m = a*r-n*s,b*r-n*t,s*u-a*h,t*u-b*h
        assert min(x,y,l,m,r,s,t) > 0 and 2*r < n and 2*s < a and 2*t < b and 2*h < u
        assert u+2*r <= n+s+t and (n-a)*(n-b) < n*((n-r-a+s)+(n-r-b+t))
        assert x*y >= d*r*(n-r) and x*l >= d*s*(a-s)
        assert y*m >= d*t*(b-t) and l*m >= d*h*(u-h)
    def kernel(snap,i,j,v,w):
        return sum(weight for p,weight in snap.items() if p[i] != p[j] and
                   p[v] == p[w] and p[v] not in (p[i],p[j]))
    for i,j,idx,count in [(0,1,2,a),(1,0,2,a),(2,3,1,b),(3,2,1,b)]:
        exits = [v+w-i for v,w in edges if i in (v,w)]
        def gain(v,w):
            return (count*kernel(snapshots[idx],i,j,v,w) -
                    u*kernel(snapshots[0],i,j,v,w))
        assert all(gain(v,v) < 0 for v in exits)
        assert sum(gain(v,v)+sum(gain(v,w) for w in exits) for v in exits) == n*u-a*b
        assert any((len(exits)-1)*gain(v,w) > -gain(v,v)-gain(w,w)
                   for v,w in combinations(exits,2))
    full = Counter()
    for part, count in snapshots[0].items():
        full[part[:4]] += count
    print('Raw masses', sorted(full.items()))
    ext,_,_ = four(edges + [(0,6),(6,2)])
    assert ext == target
    print('Extended counts', ext, 'slack',ext[1]*ext[2]-ext[0]*ext[3])
    return full


if __name__ == '__main__':
    one = check(BASE, [2410,948,1060,398])
    two = check(SWAP, [2434,958,1060,398])
    assert one != two
    print('Both pass the numeric pivot and four exit tests, both have positive slack.')
