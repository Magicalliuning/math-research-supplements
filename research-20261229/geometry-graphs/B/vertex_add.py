"""All new vertices on each audited graph. Exact signed subset convolution and a
two-vertex separator speedup. Run in the new root with python3 -B.
No division by a numerical approximation is used."""
from structure import require,graph,count,separators
from vertex_moves import graphs
from itertools import combinations
from fractions import Fraction as F
from time import monotonic_ns
from pathlib import Path
from functools import lru_cache
import sys,json
def submasks(u):
    while True:
        yield u
        if not u: break
        u=(u-1)&u
def inv(g):
    require(g[0]==1)
    b=[1]+[0]*(len(g)-1)
    for mask in range(1,len(g)):
        t=(mask-1)&mask
        a=g[mask]
        while t:
            a+=g[mask^t]*b[t]
            t=(t-1)&mask
        b[mask]=-a
    return b
def z2(q):
    """q[A] := sum_T (2^|A & T|) q_old[T]"""
    k=1
    while k<len(q):
        for lo in range(0,len(q),2*k):
            for i in range(lo,lo+k):
                x=q[i]+q[i+k]
                q[i]=x
                q[i+k]+=x
        k*=2
    return q
def weights(n,es):
    adj=[0]*n
    for a,b in es:
        adj[a]|=1<<b
        adj[b]|=1<<a
    g=[1]
    for i in range(n):
        for j in range(1<<i): g.append(g[j]<<((adj[i]&j).bit_count()))
    require(g[-1]==1<<len(es))
    return g
def star(g,joined=False):
    b=inv(g)
    v=[x*y for x,y in zip(g,reversed(b))]
    if not joined: return z2(v)
    # s,t are last two bits. Contracting a pair requires a separate inverse
    # on the quotient. Its last bit represents the pair.
    n=len(g)//4
    quotient=g[:n]+g[3*n:]
    b2=inv(quotient)
    z=[x*y for x,y in zip(quotient,reversed(b2))]
    return [z2(q) for q in (v,
        [u if i&n else 0 for i,u in enumerate(v)],
        [u if i&(2*n) else 0 for i,u in enumerate(v)],
        [u if i>=3*n else 0 for i,u in enumerate(v)],
        z[:n]+[0]*(2*n)+z[n:])]
def signature(v):
    c,su,tu,total,st=v
    su-=c
    tu-=c
    st-=c
    b,r=divmod(su+tu-st,2)
    left=tu-b
    right=su-b
    three=total-c-b-left-right
    require(r==0 and min(c,b,left,right,three)>=0)
    # dot product with the complementary row of other side
    return c,b,left,right,three
def complement(sig):
    c,b,l,r,t=sig
    return c+b+l+r+t,c+l+r,c+b+r,c+b+l,c
@lru_cache(maxsize=30)
def signatures(n,es):
    g=weights(n,es)
    v=star(g,True)
    out=list(map(signature,zip(*v)))
    require(all(sum(s)<=1<<(len(es)+i.bit_count()) for i,s in enumerate(out)))
    return out
def expand(mask,V):
    return [v for i,v in enumerate(V) if mask&(1<<i)]
def edge_map(V,es,remove):
    i={x:j for j,x in enumerate(V)}
    return tuple(sorted(tuple(sorted((i[a],i[b]))) for a,b in es if a in i and b in i and
        (not remove or min(i[a],i[b])<len(V)-2)))
def test_factor(n,es,V,W):
    left,right=edge_map(V,es,False),edge_map(W,es,True)
    require(len(left)+len(right)==len(es))
    X=signatures(len(V),left)
    Y=signatures(len(W),right)[:1<<(len(W)-2)]
    return X,Y
def run(z):
    n,m,es=z['n'],z['m'],z['edges']
    g=graph(n,es)
    k,cuts=separators(g)
    require(k>=2 and len(es)==m and n<=28 and z['connected']==1<<(m-1))
    best=[None,None]
    hist=[0,0,0]
    def record(positive,delta,deg,neighbors):
        f=F(abs(delta),1<<(m+deg))
        if best[positive] is None or f<best[positive][0]:
            best[positive]=(f,sorted(neighbors))
    if k>2:
        require(n<=17)
        split=[]
        for i,c in enumerate(star(weights(n,es))):
            d=i.bit_count()
            delta=c-(1<<(m+d-1))
            hist[(delta>0)-(delta<0)+1]+=1
            if not delta: print('HIT',n,expand(i,range(n)),flush=True)
            record(delta>=0,delta,d,expand(i,range(n)))
    else:
        s,parts=cuts[0]
        V,W=parts[0]+s,sum(parts[1:],())+s
        require(max(len(V),len(W))<=16)
        split=[list(V),list(W)]
        X,Y=test_factor(n,es,V,W)
        y=[(j.bit_count(),complement(t)) for j,t in enumerate(Y)]
        # Compare signed gaps scaled to denominator 2^(m+n), uniformly over degrees.
        neg=pos=1<<(m+n)
        ni=pi=None
        for i,(a,b,c,d,e) in enumerate(X):
            h=i.bit_count()
            z0=1<<(m+h-1)
            for j,(u,(A,B,C,D,E)) in enumerate(y):
                v=a*A+b*B+c*C+d*D+e*E-(z0<<u)
                if v<0:
                    hist[0]+=1
                    v=(-v)<<(n-h-u)
                    if v<neg: neg,ni=v,(i,j)
                elif v>0:
                    hist[2]+=1
                    v=v<<(n-h-u)
                    if v<pos: pos,pi=v,(i,j)
                else:
                    hist[1]+=1
                    print('HIT',n,sorted(expand(i,V)+expand(j,W)),flush=True)
        for t,(v,ij) in enumerate(((neg,ni),(pos,pi))):
            if ij is not None:
                i,j=ij
                record(t,v,n,expand(i,V)+expand(j,W))
    require(sum(hist)==1<<n)
    for sign,a in enumerate(best):
        if a is None: continue
        gap,neighbors=a
        C=count(range(n+1),es+[[w,n] for w in neighbors])
        require(F(C,1<<(m+len(neighbors)))-F(1,2)==(2*sign-1)*gap,'nearest mismatch')
        best[sign]=[str(gap),neighbors]
    return dict(n=n,m=m,split=split,hist=hist,nearest=best)
def small():
    cases=patterns=0
    for n in range(2,5):
        pairs=[list(p) for p in combinations(range(n),2)]
        for mask in range(1<<len(pairs)):
            es=expand(mask,pairs)
            direct=star(weights(n,es))
            V=tuple(range(n))
            sig=signatures(n,edge_map(V,es,False))
            for a in range(1<<n):
                edges=es+[[w,n] for w in expand(a,V)]
                count0=count(range(n+1),edges)
                c,b,l,r,t=sig[a]
                require(count0==direct[a]==c)
                require(count(range(n+1),edges,wire=(n-2,n-1))==c+l+r)
                require(count(range(n+1),edges,wire=(n-2,n))==c+b+r)
                require(count(range(n+1),edges,wire=(n-1,n))==c+b+l)
                # Enumerate every edge state on small graphs, tracking all five types.
                hist=[0]*5
                for mask2 in range(1<<len(edges)):
                    label=list(range(n+1))
                    for x,y in expand(mask2,edges):
                        i,j=label[x],label[y]
                        label=[j if q==i else q for q in label]
                    S,T,U=label[-3:]
                    if set(label)!={S,T,U}: continue
                    hist[0 if S==T==U else 1 if S==T else 2 if S==U else 3 if T==U else 4]+=1
                require(tuple(hist)==sig[a])
                patterns+=1
            cases+=1
    print('small_exact',cases,'graphs',patterns,'star_patterns',flush=True)
if __name__=='__main__':
    small()
    if '--small' in sys.argv: sys.exit()
    total=hits=0
    then=monotonic_ns()
    for p,j,z in graphs():
        r=run(z)
        total+=sum(r['hist'])
        hits+=r['hist'][1]
        print(p,j,json.dumps(r,separators=(',',':')),'elapsed_ms',(monotonic_ns()-then)//1000000,flush=True)
    print('ALL',total,'hits',hits,flush=True)
