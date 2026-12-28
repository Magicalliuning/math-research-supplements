"""Exact, independent checks of the ring response and the switch estimates.
All probabilities are compared by integer cross-products. Python standard library.
Run as python3 -B B/twist_check.py. Vertex 0 is a distinguished root.
"""
from itertools import product, combinations
from collections import defaultdict, Counter
from fractions import Fraction

def require(ok):
    if not ok:
        raise AssertionError("exact check failed")

def connected(n, ed):
    """Track the partition induced by each edge subset. At last use of a
    nonroot vertex reject components about to disappear. Keep 0 to the end.
    Each (u,v,r) stands for r independent edges, allowing u=v (unused bits).
    """
    es=sorted((max(x,y),min(x,y),r) for x,y,r in ed if r)
    end={v:j for j,(x,y,_) in enumerate(es) for v in (x,y)}
    if len(end)<n:
        return int(n==1 and not es)
    rows={(0,):1}
    front=[0]
    for j,(x,y,r) in enumerate(es):
        require(0<=y<=x<n and r>0)
        extra=sorted(set([x,y])-set(front))
        front.extend(extra)
        i1,i2=front.index(x),front.index(y)
        keep=[i for i,t in enumerate(front) if not t or end[t]>j]
        out=defaultdict(int)
        for state,c in rows.items():
            state=state+tuple(extra)
            a,b=state[i1],state[i2]
            fused=tuple(b if z==a else z for z in state)
            for sp,mul in ((state,1),(fused,(1<<r)-1)):
                selected=tuple(sp[i] for i in keep)
                if len(set(selected))==len(set(sp)):
                    d={}
                    key=tuple(d.setdefault(z,front[i]) for z,i in zip(selected,keep))
                    out[key]+=mul*c
        front=[front[i] for i in keep]
        rows=out
    require(front==[0])
    return rows.get((0,),0)

def mm(A,B):
    a,b,c,d=A
    x,y,z,t=B
    return (a*x+b*z,a*y+b*t,c*x+d*z,c*y+d*t)

def trace(mats):
    M=(1,0,0,1)
    for x in mats:
        M=mm(M,x)
    return M[0]+M[3]

def word(w):
    e=[]
    h=len(w)
    for i,b in enumerate(w):
        x,y=i+1,(i+1)%h+1
        e.extend(((x,0,1),(0,y,1)) if b else ((x,y,1),(0,0,1)))
    return connected(h+1,e)

def gaps(w):
    if not sum(w):
        return 0
    j=w.index(1)
    q=1
    k=0
    for b in w[j+1:]+w[:j+1]:
        if b:
            q*=(k+3)<<k
            k=0
        else:
            k+=1
    return q

def words():
    num=0
    for h in range(3,11):
        labels=list(product(range(2),repeat=h))
        sums=[0,0]
        for edge in (0,1):
            freq=Counter(tuple(l[i]^l[(i+1)%h]^(edge if i+1==h else 0) for i in range(h))
                         for l in labels)
            for w in labels:
                require(freq[w]==(2 if sum(w)%2==edge else 0))
                if not freq[w]:
                    continue
                c=word(w)
                t=trace((3,0,1,0) if b else (2,2,0,2) for b in w)
                require(c==gaps(w)==t-((1<<(h+1)) if not sum(w) else 0))
                sums[edge]+=freq[w]*c
                num+=1
        require(sums[1]-sums[0]==2*((1<<(h+1))-1))
        print('words',h,2**h,'straight/crossed',*sums,'gain',sums[1]-sums[0])
    return num

def single(r):
    h=len(r)
    e=[(i+1,0,a) for i,a in enumerate(r)]
    e.extend((i+1,1+(i+1)%h,1) for i in range(h))
    return connected(1+h,e)

def lift(r,edges,sw,core=1):
    """Anchor each member of a pair in r[v] places. core=1 contracts
    the core to a root. Otherwise the result is a simple graph."""
    if core>1:
        require(max(r)<=core)
    e=[(a,b,1) for a,b in combinations(range(core),2)]
    for v,t in enumerate(r):
        for l in range(2):
            u=core+2*v+l
            if core==1:
                e.append((0,u,t))
            else:
                e.extend((j,u,1) for j in range(t))
    for j,(x,y) in enumerate(edges):
        for l in range(2):
            e.append((core+2*x+l,core+2*y+(l^(j in sw)),1))
    return connected(core+len(r)*2,e)

def isolated_rings():
    num=0
    for h in range(3,10):
        edges=[(j,(j+1)%h) for j in range(h)]
        cases=set(product(range(3),repeat=h)) if h<=5 else set()
        cases.update(tuple((i*i+3*i+seed)%(1+seed) for i in range(h)) for seed in range(12))
        cases.update((d,)*h for d in (0,1,2,3,9,22,75))
        for r in sorted(cases):
            u=[1<<i for i in r]
            U=1<<sum(r)
            c=single(r)
            t=trace((2*i-1,i-1,1,1) for i in u)
            require(c==t-2)
            a=lift(r,edges,set())
            b=lift(r,edges,{h-1})
            require(a==c*c and b-a==4*c+2-2*U)
            require((b>a)==(U>1))
            require(c>=(h+1)*(U-1))
            if min(r)>0:
                require(c%4==2 and a%8==4 and b%4==2)
            if h==3 or r==(2,)*h:
                for j in range(h):
                    require(lift(r,edges,{j})==b)
                    require(lift(r,edges,{j,(j+1)%h})==a)
            num+=1
        print('exact rings',h,'profiles',len(cases))
    return num

def multicycle():
    """Two triangles sharing a tree edge, and the longer cycle through
    both switches. Test the estimate for every setting of the other switch.
    Also test the gauge action on the whole graph without contracting a core.
    """
    e=[(0,1),(0,2),(0,3),(1,2),(1,3)]
    gauges=diffs=0
    for core,r in ((2,[1,2,1,2]),(3,[2,1,3,2]),(4,[2,3,4,1])):
        values={}
        for mask in range(1<<len(e)):
            s={i for i in range(len(e)) if (mask>>i)&1}
            values[mask]=lift(r,e,s,core)
            for l in range(4):
                q=mask^sum(1<<j for j,z in enumerate(e) if l in z)
                if q<mask:
                    require(values[q]==values[mask])
                    gauges+=1
    for a in (6,12,24,48,96):
        r=[a,a+2,a+1,a+3]
        values={s:lift(r,e,{j+3 for j in range(2) if (s>>j)&1}) for s in range(4)}
        den=1<<(2*sum(r)+2*len(e))
        worst=Fraction(0)
        for j in range(2):
            D=sum(r[t]+sum(t in p for p in e) for t in (0,1,j+2))
            for s in range(4):
                if (s>>j)&1:
                    gain=values[s]-values[s^(1<<j)]
                    err=abs(Fraction(gain*(1<<D),30*den)-1)
                    worst=max(worst,err)
                    require(gain>0 and err < Fraction(16,1<<a))
                    diffs+=1
        print('overlap triangles base',a,'relative error <',f'2^-{a-4}')
    print('simple graphs gauge checks',gauges,'multiple-cycle switches',diffs)
    return gauges,diffs

def main():
    a=words()
    b=isolated_rings()
    c,d=multicycle()
    print('PASS',a,'words',b,'integer double lift checks',c,'gauge',d,'switch comparisons')
if __name__=='__main__':
    main()
