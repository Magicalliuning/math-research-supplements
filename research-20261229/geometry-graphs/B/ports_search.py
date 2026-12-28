"""Small simple graphs with three labelled terminals, grouped by transfer data.
This script only produces candidates. Checks from edge lists use ports_check.py.
No labels in the earlier half-graph data are used.
"""
from collections import Counter, defaultdict
from itertools import combinations, permutations, product, groupby
from math import isqrt, gcd
from fractions import Fraction as Q
import sys


def submasks(mask):
    t=mask
    while t:
        yield t
        t=(t-1)&mask


def graphs(n):
    pairs=list(combinations(range(n),2))
    full=(1<<n)-1
    pos={(i,j):k for k,(i,j) in enumerate(pairs)}
    def code(rows,seq):
        return sum(1<<pos[i,j] for i,j in pairs if rows[seq[i]]>>seq[j]&1)
    # Degree ordering then a canonical label within each tie set.
    def inspect(rows):
        degrees=tuple(r.bit_count() for r in rows)
        if not degrees[0] or degrees!=tuple(sorted(degrees)):
            return False
        s=1
        while 1:
            new=s
            for i in range(n):
                if s>>i&1:
                    new|=rows[i]
            if new==s:
                break
            s=new
        if s!=full:
            return False
        string=code(rows,tuple(range(n)))
        classes=[list(v) for _,v in groupby(range(n),key=lambda i:degrees[i])]
        for parts in product(*(permutations(c) for c in classes)):
            if code(rows,sum(parts,()))<string:
                return False
        return True
    rows=[0]*n
    # Gray-code update changes only one edge at a time.
    for t in range(1,1<<len(pairs)):
        i,j=pairs[(t&-t).bit_length()-1]
        rows[i]^=1<<j
        rows[j]^=1<<i
        if inspect(rows):
            yield tuple(rows)


def wired(rows):
    n=len(rows)
    full=(1<<n)-1
    g=[1]*(1<<n)
    inv=[1]+[0]*full
    for s in range(1,full+1):
        bit=s&-s
        i=bit.bit_length()-1
        g[s]=g[s^bit] << (rows[i]&s).bit_count()
        inv[s]=-sum(g[t]*inv[s^t] for t in submasks(s))
    z=[inv[i]*g[full^i] for i in range(full+1)]
    for b in range(n):
        for s in range(full+1):
            if s>>b&1:
                z[s]+=z[s^(1<<b)]
    y=[z[full^i] for i in range(full+1)]
    assert y[full]==g[full] and y[0]==0 and len({y[1<<i] for i in range(n)})==1
    return y


def summaries(rows):
    n=len(rows)
    y=wired(rows)
    a=y[1]
    assert a>0
    for r in range(n):
        for u,v in combinations([j for j in range(n) if j!=r],2):
            x=y[(1<<r)|(1<<u)]
            z=y[(1<<r)|(1<<v)]
            t=y[(1<<v)|(1<<u)]
            Y=y[(1<<r)|(1<<v)|(1<<u)]
            assert (x+z-t-a)%2==0
            d=(x+z-t-a)//2
            b=z-a-d
            c=x-a-d
            e=Y-a-b-c-d
            assert min(b,c,d)>=0 and e>0
            key=(x,Y-x,a,z-a)
            yield (r,u,v),key,d
            if x!=z:
                yield (r,v,u),(z,Y-z,a,x-a),d


def edges(rows):
    return tuple((i,j) for i,j in combinations(range(len(rows)),2) if rows[i]>>j&1)


def main(limit,prune=False):
    best={}
    denom={}
    for n in range(3,limit+1):
        buckets={}
        eig={}
        dist=Counter()
        total=0
        for rows in graphs(n):
            total+=1
            ed=edges(rows)
            m=len(ed)
            for term,T,d in summaries(rows):
                r,u,v=term
                if prune and (rows[r]>>u&1 or rows[r]>>v&1 or rows[u]>>v&1):
                    continue
                key=(m,T)
                info=(d,term,ed)
                if key in buckets and buckets[key][0]!=d:
                    shift=abs(buckets[key][0]-d)
                    dist["d"]+=1
                    if ("d",n) not in best or best["d",n][0]>shift:
                        best["d",n]=(shift,key,buckets[key],info)
                else:
                    buckets[key]=info
                A,B,C,D=T
                tr=A+D
                disc=(A-D)**2+4*B*C
                k=isqrt(disc)
                if k*k!=disc or d==0 or tr<=k:
                    continue
                assert (tr-k)%2==0 and B>0
                dist["split"]+=1
                l0=(tr+k)//2
                l1=(tr-k)//2
                slope=Q(l0-A,B)
                factor=Q(l0,l1)
                rec=(factor,key,info,slope,l0,l1)
                if n not in denom or denom[n][0]<factor:
                    denom[n]=rec
                for side,proj in [("right",slope),("left",Q(l0-A,C))]:
                    vkey=(m,side,proj,l0,l1,d)
                    if vkey in eig and eig[vkey][0]!=T:
                        dist[side]+=1
                        if (side,n) not in best or best[side,n][0]<factor:
                            best[side,n]=(factor,vkey,eig[vkey],(T,info))
                    else:
                        eig[vkey]=(T,info)
        print(n,"connected classes",total,"transfer keys",len(buckets),"stats",dict(dist),flush=True)
        if n in denom:
            print("largest spectral ratio",denom[n])
        for k in ("d","right","left"):
            if (k,n) in best:
                print("witness",k,n,best[k,n],flush=True)
    print("PASS finite candidates, terminal independence filter",prune)


if __name__=='__main__':
    main(int(sys.argv[1]),"--free" in sys.argv)

