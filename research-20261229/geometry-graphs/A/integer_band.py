"""Exact rational geometry for IntegerWitness.lean. Python 3.9+, standard library.

The CLI accepts only d>=2, n>=d+1. Failure of a submitted table to separate
does not certify complete mixability. No optimization or numerical LP is used.
"""
if not __debug__:
    raise RuntimeError("run without -O or -OO")
from itertools import combinations, product
from fractions import Fraction as Q
from math import gcd, lcm, prod, factorial
from functools import lru_cache
from pathlib import Path
import json
import sys


def need(condition,msg):
    if not condition:
        raise ValueError(msg)


def unique(items):
    out={}
    for k,v in items:
        need(k not in out,"duplicate key")
        out[k]=v
    return out


def bad_number(text):
    raise ValueError("JSON must contain integers only")


def read(path):
    return json.loads(Path(path).read_text(encoding="utf8"),object_pairs_hook=unique,
                      parse_float=bad_number,parse_constant=bad_number)


def integer(x):
    return type(x) is int


def vec(x,d):
    need(type(x) is list and len(x)==d and all(integer(t) for t in x),"integer vector")
    return tuple(x)


def parse(o,control):
    need(type(o) is dict and set(o)=={"points","den","n","k","l","cost"},"schema")
    V=o["points"]
    need(type(V) is list and V and type(V[0]) is list,"points")
    d=len(V[0])
    need(d>=2 and len(V)>d,"dimension or size")
    V=tuple(vec(v,d) for v in V)
    need(len(set(V))==len(V),"repeated point")
    a,n,k,l=(o[key] for key in ("den","n","k","l"))
    need(all(integer(t) and t>0 for t in (a,n,k,l)),"positive parameters")
    if control:
        need(n<d+1,"control must be below threshold")
    else:
        need(n>=d+1,"outside the problem")
    need(type(o["cost"]) is list,"cost list")
    C={}
    for pair in o["cost"]:
        need(type(pair) is list and len(pair)==2 and integer(pair[1]),"cost entry")
        index=vec(pair[0],d)
        need(index not in C,"duplicate cell")
        C[index]=pair[1]
    return d,V,a,n,k,l,C


def determinant(A):
    """Bareiss elimination; all input rows have integer entries."""
    n=len(A)
    if not n:
        return 1
    M=[list(row) for row in A]
    pivot,sign=1,1
    for j in range(n-1):
        i=next((i for i in range(j,n) if M[i][j]),None)
        if i is None:
            return 0
        if i!=j:
            M[j],M[i]=M[i],M[j]
            sign=-sign
        u=M[j][j]
        for i in range(j+1,n):
            for t in range(j+1,n):
                x=M[i][t]*u-M[j][t]*M[i][j]
                need(x%pivot==0,"Bareiss exact division")
                M[i][t]=x//pivot
        pivot=u
    return sign*M[-1][-1]


def rank(A):
    # Homogeneous vertex rank is affine dimension plus one.
    basis={}
    for row in A:
        v=list(row)
        for j in range(len(v)):
            if not v[j]:
                continue
            if j not in basis:
                basis[j]=v
                break
            u=basis[j]
            a,b=v[j],u[j]
            v=[b*x-a*y for x,y in zip(v,u)]
    return len(basis)


def dot(u,v):
    return sum(a*b for a,b in zip(u,v))


def nullvector(A):
    # For d integer rows of length d+1: a homogeneous normal or zero.
    v=tuple((-1)**j*determinant([u[:j]+u[j+1:] for u in A])
            for j in range(len(A)+1))
    g=gcd(*v)
    return tuple(x//g for x in v) if g else None


def faces(V,d):
    H=set()
    for T in combinations(V,d):
        v=nullvector(T)
        if v is None:
            continue
        signs=[dot(v,p) for p in V]
        if max(signs)<=0:
            H.add(v)
        elif min(signs)>=0:
            H.add(tuple(-x for x in v))
    need(len(H)>=d+1,"facet count")
    return tuple(sorted(H))


def vertices(H,d):
    W=set()
    for T in combinations(H,d):
        v=nullvector(T)
        if v is None or v[-1]==0:
            continue
        if v[-1]<0:
            v=tuple(-x for x in v)
        if all(dot(v,h)<=0 for h in H):
            W.add(v)
    return tuple(sorted(W))


def moments(V,H,d):
    """Return d! times volume and d! times first moments in scaled coordinates."""
    if len(V)<=d or rank(V)!=d+1:
        return Q(0),[Q(0)]*d
    @lru_cache(None)
    def cones(U,r):
        if r==0:
            return ((U[0],),)
        p=U[0]
        facets={tuple(v for v in U if dot(v,h)==0) for h in H if dot(p,h)<0}
        out=[]
        for F in sorted(facets):
            if len(F)>=r and rank(F)==r:
                out.extend((p,)+s for s in cones(F,r-1))
        need(out,"face recursion")
        return tuple(out)
    weight=Q(0)
    moment=[Q(0)]*d
    for T in cones(V,d):
        mass=Q(abs(determinant(T)),prod(v[-1] for v in T))
        need(mass>0,"collapsed cone")
        weight+=mass
        for j in range(d):
            moment[j]+=mass*sum(Q(v[j],v[-1]) for v in T)/(d+1)
    return weight,moment


def geometry(o,*,control=False):
    d,P,den,n,k,l,cost=parse(o,control)
    m=lcm(k,l)
    scale=lcm(m,den)
    h=scale//m
    V=tuple(sorted(tuple(x*(scale//den) for x in p)+(1,) for p in P))
    need(rank(V)==d+1,"not full dimensional")
    H=faces(V,d)
    weight,moment=moments(V,H,d)
    need(weight>0,"empty interior")
    center=[z/(scale*weight) for z in moment]
    L=set()
    total,charge=Q(0),Q(0)
    check=[Q(0)]*d
    grid=[range(min(v[j] for v in V)//h,max(v[j] for v in V)//h+1) for j in range(d)]
    for index in product(*grid):
        upper=tuple(tuple(int(i==j) for j in range(d))+(-h*(index[i]+1),)
                    for i in range(d))
        lower=tuple(tuple(-int(i==j) for j in range(d))+(h*index[i],)
                    for i in range(d))
        T=tuple(sorted(set(H+upper+lower)))
        W=vertices(T,d)
        if not W or not all(any(dot(v,u)<0 for v in W) for u in upper):
            continue
        value=cost.get(tuple(z//(m//k) for z in index),0)
        pos=tuple(z//(m//l) for z in index)
        L.add((value,pos))  # include occupied cells of zero volume
        mass,first=moments(W,T,d)
        total+=mass
        charge+=mass*value
        check=[a+b for a,b in zip(check,first)]
    need(total==weight and check==moment and L,"mass or moment mismatch")
    low=tuple(-((-l*n*c)//1)-n for c in center)
    high=tuple((l*n*c)//1 for c in center)
    budget=(n*charge/weight)//1
    return dict(n=n,d=d,L=sorted(L),lo=low,hi=high,b=budget,
                volume=weight/(factorial(d)*scale**d),centroid=center,expectation=charge/weight)


def minimum(n,L,lo,hi):
    """Min-plus convolution of the finite label set with itself n times."""
    d=len(lo)
    states={(0,)*d:0}
    lows=tuple(min(p[j] for _,p in L) for j in range(d))
    highs=tuple(max(p[j] for _,p in L) for j in range(d))
    for r in range(n-1,-1,-1):
        layer={}
        for t,c in states.items():
            for a,u in L:
                w=tuple(x+y for x,y in zip(t,u))
                if any(w[j]+r*lows[j]>hi[j] or w[j]+r*highs[j]<lo[j] for j in range(d)):
                    continue
                if w not in layer or layer[w]>a+c:
                    layer[w]=a+c
        states=layer
    return min(states.values(),default=None)


def inspect(o,*,control=False):
    data=geometry(o,control=control)
    value=minimum(data["n"],data["L"],data["lo"],data["hi"])
    data["minimum"]=value
    data["separates"]=value is None or value>data["b"]
    return data


def verify(o):
    data=inspect(o)
    need(data["separates"],"not a separating table")
    return data


if __name__=="__main__":
    if len(sys.argv)!=2:
        raise SystemExit("usage: python3 -B integer_band.py proposed_table.json")
    data=verify(read(sys.argv[1]))
    print("separating integer band",json.dumps(data,default=str,separators=(",",":")))
