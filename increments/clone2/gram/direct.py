"""Separate expansion of the new orbit squares.

Construct the full axis orbit of the left descriptor. In the inner product
with the right descriptor, undo that axis change on the right word.
Only word canonicalization and the signs use the upstream core.
"""
from collections import Counter
from itertools import permutations,product
from functools import lru_cache
from fractions import Fraction as Q

axes = [(0,) + p for p in permutations((1,2,3))]
pairs = list(product(axes, repeat=2))

def weights(i, p):
    if i == 0:
        return 1
    if i == 1:
        return 2 if p[1] == 1 else -1
    if i == 2:
        return [0,0,1,-1][p.index(1)]
    assert i == 3
    return 1 if p[1:] in ((1,2,3),(2,3,1),(3,1,2)) else -1

@lru_cache(None)
def move(p,q):
    return tuple(p.index(i) for i in q)

def relabel(w, p, q):
    return tuple(n-(n%16) + 4*p[n//4%4]+q[n%4] for n in w)

@lru_cache(None)
def orbit(v, f, g, h, k):
    x,a,b = v
    coeff = Counter()
    for p,q in pairs:
        left = weights(f,p)*weights(g,q)
        if not left:
            continue
        for r,s in pairs:
            right = weights(h,r)*weights(k,s)
            if not right:
                continue
            i,j = move(p,r),move(q,s)
            coeff[(x,relabel(a,i,j),relabel(b,i,j))] += left*right
    return [(t,u) for t,u in coeff.items() if u]

def collect(doc,core):
    out = Counter()
    for data, F in doc['factors']:
        desc = [(core['checked_row'](word),f,g) for word,f,g in data]
        for j,(v,h,k) in enumerate(desc):
            for i in range(j,len(desc)):
                u,f,g = desc[i]
                t = sum(a*b for a,b in zip(F[i],F[j],strict=True))
                if t == 0:
                    continue
                for word,w in orbit(v,f,g,h,k):
                    label, sign = core['entry'](u,word)
                    if sign:
                        out[label] += sign*w*t*(1 if i == j else 2)
    return {k:Q(x,10**31) for k,x in out.items() if x}
