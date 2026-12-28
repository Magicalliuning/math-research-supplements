"""Independent audit of all single-vertex additions.
Frontier DP carries ALL allowed star masks as coefficients of a packed
polynomial. The final comparison processes an entire row in parallel.
No subset convolution and no floating point.
"""
from pathlib import Path
from fractions import Fraction as Q
from functools import lru_cache
from vertex_moves import graphs
import json,sys
here=Path(__file__).resolve().parent
def check(ok,why='verification failed'):
    if not ok: raise ValueError(why)
def fuse(state,i,j):
    a=next(a for a in state if a&i)
    if a&j: return state
    b=next(a for a in state if a&j)
    return tuple(sorted([x for x in state if x!=a and x!=b]+[a|b]))
def send(d,key,p):
    d[key]=d.get(key,0)+p
def edge(d,i,j):
    a,b=1<<i,1<<j
    out=dict(d)
    for key,p in d.items(): send(out,fuse(key,a,b),p)
    return out
def finish(d,i,z,join):
    x=1<<i
    out={}
    for key,p in d.items():
        if x not in key:
            send(out,tuple(sorted(a&~x for a in key)),p if not join else p+(p<<join))
        if join:
            send(out,tuple(sorted(a&~x for a in fuse(key,x,z))),p<<join)
    return out
def expand_word(d,i,z,join):
    x=1<<i
    out={}
    for key,p in d.items():
        send(out,key,p+(p<<join))
        send(out,fuse(key,x,z),p<<join)
    return out
def unit_bytes(k): return (k+8)//8
def unpack(p,n,k):
    s=unit_bytes(k)
    t=p.to_bytes(s*(1<<n),'little')
    return [int.from_bytes(t[i:i+s],'little') for i in range(0,len(t),s)]
def table(V,es,sep,star):
    # Entry for every *allowed* subset in chosen elimination order.
    Z=1<<(max(V)+1)
    d={tuple(sorted([1<<i for i in V]+[Z])):1}
    alive=set(V)-set(sep)
    adj={v:set() for v in V}
    for a,b in es:
        adj[a].add(b)
        adj[b].add(a)
    ids=[]
    stride=8*unit_bytes(len(es)+len(star))
    while alive:
        x=min(alive,key=lambda v:(len(adj[v]),-len(adj[v]&set(sep)),v))
        for y in sorted(adj[x]):
            d=edge(d,x,y)
            adj[y].remove(x)
        alive.remove(x)
        check(x in star)
        d=finish(d,x,Z,stride<<len(ids))
        ids.append(x)
    if sep:
        s,t=sep
        if s in adj[t]: d=edge(d,s,t)
        for x in sep:
            if x in star:
                d=expand_word(d,x,Z,stride<<len(ids))
                ids.append(x)
    check(set(ids)==star)
    N=len(ids)
    M=len(es)+N
    if not sep:
        check(set(d)=={(Z,)})
        return ids,unpack(d[Z,],N,M)
    s,t=1<<s,1<<t
    h=[(s|t|Z,), (s|t,Z), (t|Z,s), (s|Z,t), (s,t,Z)]
    check(all(k in {tuple(sorted(e)) for e in h} for k in d))
    return ids,[unpack(d.get(tuple(sorted(e)),0),N,M) for e in h]
def pack(v,b):
    return int.from_bytes(b''.join(x.to_bytes(b,'little') for x in v),'little')
def eval_graph(z,r):
    n,m=z['n'],z['m']
    check((r['n'],r['m'])==(n,m))
    V=set(range(n))
    E=list(map(tuple,z['edges']))
    split=r['split']
    if not split:
        left,t=table(V,E,(),V)
        check(n<=17)
        right=[]
        rows=[(i,p) for i,p in enumerate(t)]
    else:
        L,R=map(set,split)
        s=tuple(sorted(L&R))
        check(len(s)==2 and L|R==V and L-R and R-L)
        a=[e for e in E if set(e)<=R]
        b=[e for e in E if set(e)<=L and set(e)!=set(s)]
        check(len(a)+len(b)==m)
        # Reverse the sides used by the original computation. Give all
        # shared edges and the two terminal star choices to the original right.
        left,y=table(L,b,s,L-R)
        right,x=table(R,a,s,R)
    l,rn=len(left),len(right)
    check(l+rn==n)
    # All outcomes are scaled to denominator 2^(m+n), with a high bit
    # per lane greater than every possible count or target.
    size=unit_bytes(m+n+1)
    w=size*8
    mask=(1<<w)-1
    ones=((1<<(w*(1<<rn)))-1)//mask
    high=ones<<(w-1)
    half=ones<<(m+n-1)
    hist=[0,0,0]
    if split:
        def prepare():
            C,A,B,D,T=[pack([a<<(rn-j.bit_count()) for j,a in enumerate(v)],size) for v in x]
            W=C+A+B+D+T
            for i,(c,a,b,d,t) in enumerate(zip(*y)):
                z=c*W+(a+b+d+t)*C+a*(B+D)+b*(A+D)+d*(A+B)
                yield i,z
        rows=prepare()
    def index(nb,ids):
        return sum(1<<i for i,v in enumerate(ids) if v in nb)
    seen=[False,False]
    close=[]
    for k,(delta,nb) in enumerate(r['nearest']):
        check(len(nb)==len(set(nb)) and set(nb)<=V)
        diff=Q(delta)*(1<<(m+n))
        check(diff.denominator==1 and 0<diff<1<<(m+n-1))
        close.append((index(nb,left),index(nb,right),int(diff)))
    low=half-ones*close[0][2]
    up=half+ones*close[1][2]
    for i,p in rows:
        full=p<<(l-i.bit_count())
        check(not full&high)
        ge=(((full|high)-half)&high).bit_count()
        neq=((((full^half)|high)-ones)&high).bit_count()
        hist[0]+=(1<<rn)-ge
        hist[1]+=(1<<rn)-neq
        hist[2]+=ge+neq-(1<<rn)
        # Verify that no coefficient is strictly between the two claimed nearest values.
        within=((full|high)-(low+ones))&high
        check(not within&~(((full|high)-up)&high),'closer witness or hit')
        for k,(a,b,delta) in enumerate(close):
            if i==a:
                seen[k]=True
                check(((full>>(w*b))&mask)==(1<<(m+n-1))+(2*k-1)*delta,'bad witness')
    check(all(seen) and hist==r['hist'] and sum(hist)==1<<n)
    return hist
def main():
    name=sys.argv[1] if len(sys.argv)>1 else 'vertex_add'
    log=(here.parent/'logs'/(name+'.log')).read_text().splitlines()
    check(log[0]=='small_exact 74 graphs 1096 star_patterns')
    rows=list(graphs())
    check(len(rows)+2==len(log))
    got=[0,0,0]
    for (p,j,z),line in zip(rows,log[1:-1]):
        a,b,c,d,_=line.split()
        check(a==p and int(b)==j and d=='elapsed_ms')
        h=eval_graph(z,json.loads(c))
        got=[x+y for x,y in zip(got,h)]
        print('PASS',p,j,*h,flush=True)
    check(got[1]==0 and log[-1]==f'ALL {sum(got)} hits 0')
    print('VERIFIED',len(rows),sum(got),'below, equal, above',*got,flush=True)
if __name__=='__main__': main()
