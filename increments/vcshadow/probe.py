"""Finite comparison of two set families. No inference from approximate arithmetic."""
from itertools import combinations
from fractions import Fraction as Q
from math import comb
def model(widths):
    p=0; rows=[]
    for u in widths:
        rows.extend([frozenset(range(p,p+4)),frozenset(range(p+4-u,p+8-u))]);p+=8-u
    return rows
def subs(s,k):return {frozenset(t) for t in combinations(s,k)}
def sunflower(g):
    return len({a&b for a,b in combinations(g,2)})==1
def check(widths):
    F=model(widths); X=frozenset().union(*F)
    assert all(not a<=b for a in F for b in F if a!=b) and len(F)==len(set(F))==8
    sh=[set().union(*(subs(a,t) for a in F)) for t in range(5)]
    vc=max(t for t,H in enumerate(sh) if any(len({a&s for a in F})==2**t for s in H))
    flowers=[sum(sunflower(g) for g in combinations(F,r)) for r in range(3,9)]
    assert all(sum(s<=a for a in F)*Q(1,16)<=Q(1,2)**len(s) for H in sh for s in H)
    assert 8*Q(1,2)**4==Q(1,2)
    swaps=sum(len(a&b)==3 for a,b in combinations(F,2))
    print(widths,"support",len(X),"VC",vc,"sunflowers(3..8)",flowers,"dual cost",8*Q(1,16),"shadow3",len(sh[3]),"swaps",swaps)
    return (len(X),vc,flowers,len(sh[3]),swaps)
a=check([3,1,0,0]);b=check([2,2,0,0])
assert a[:3]==b[:3] and a[3:]!=(b[3:])
