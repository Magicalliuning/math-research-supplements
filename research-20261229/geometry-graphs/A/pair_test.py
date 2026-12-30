"""Relaxed polygonal coarea with independent nonnegative boundary-pair weights."""
from fractions import Fraction as Q
from math import lcm,gcd
from exact_grids import poly, bodies, hull, cross, sides,require
from exact_phase1 import solve,check
import sys,random
def sub(a,b):return (a[0]-b[0],a[1]-b[1])
def mul(c,a):return (c*a[0], c*a[1])
def add(a,b):return (a[0]+b[0],a[1]+b[1])
def lin(a,b,t):return add(a,mul(t,sub(b,a)))
def sgn(x):return (x>0)-(x<0)
def angular(P,detail=False):
    E=list(sides(P))
    D=[sub(b,a) for a,b in E]
    n=len(P)
    idx={}
    for i in range(n):
        for j in range(i+1,n):
            if cross(D[i],D[j]):
                idx[i,j]=idx[j,i]=n+len(idx)//2
    m=n+len(idx)//2
    L=[];eq=[];init=[0]*m;knots=[]
    for i,v in enumerate(P):
        for j,(c,d) in enumerate(E):
            l,r=Q(0),Q(1)
            for k,(h,u) in enumerate(E):
                g=cross(D[k],add(add(v,c),h))
                f=cross(D[k],D[j])
                if f>0:r=min(r,-g/f)
                elif f<0:l=max(l,-g/f)
                elif g>=0:r=-1
            if r<=l: continue
            V=[0]*m;V[i]=1
            for b,z in [(i,1),((i+n-1)%n,-1)]:
                if (b,j) in idx:
                    V[idx[b,j]]+=z*sgn(cross(D[j],D[b]))
            eq.append(V)
            init[i]=1
    for i,(a,b) in enumerate(E):
        M={Q(0),Q(1)}
        # intervals of admissible pairs, in two segment parameters
        wr=[]
        for j,(c,d) in enumerate(E):
            J=abs(cross(D[i],D[j]))
            if J==0:continue
            # r+t*h+u*k >= 0
            lo=[(Q(0),Q(0))];hi=[(Q(1),Q(0))]
            t0,t1=Q(0),Q(1)
            for k,(v,w) in enumerate(E):
                r=-cross(D[k],add(v,add(a,c)))
                g=-cross(D[k],D[i])
                h=-cross(D[k],D[j])
                if h==0:
                    if not g:
                        if r<0:t1=-1
                    elif g>0:t0=max(t0,-r/g)
                    else:t1=min(t1,-r/g)
                else: (lo if h>0 else hi).append((-r/h,-g/h))
            if t0>=t1:continue
            part=lo+hi
            for h,G in enumerate(part):
                for H in part[h+1:]:
                    if H[1]!=G[1]:
                        t=(H[0]-G[0])/(G[1]-H[1])
                        if t0<t<t1 and max(p+q*t for p,q in lo)<=min(p+q*t for p,q in hi):
                            M.add(t)
            M.add(t0);M.add(t1)
            wr.append((j,J,t0,t1,lo,hi))
        def weight(t,middle):
            w=[Q(0)]*n
            for j,J,t0,t1,lo,hi in wr:
                if t0<middle<t1:
                    w[j]=J*max(Q(0),min(p+q*t for p,q in hi)-max(p+q*t for p,q in lo))
            out=[0]*m
            for j,x in enumerate(w):
                if x:
                    out[idx[i,j]]=x
                    init[idx[i,j]]=1
            return out
        old=der=None
        count=0
        for l,r in zip(sorted(M),sorted(M)[1:]):
            v=weight(l,(l+r)/2)
            w=weight(r,(l+r)/2)
            slope=[(y-x)/(r-l) for x,y in zip(v,w)]
            if old is not None:
                h=[x-y for x,y in zip(v,old)]
                if any(h): L.extend([h,[-x for x in h]])
                h=[x-y for x,y in zip(slope,der)]
                if any(h):
                    count+=1
                    L.append(h)
                    if detail: print(i,str(l),''.join('+' if x>0 else '-' if x<0 else '.' for x in h))
            old=w;der=slope
        knots.append(count)
    return init,eq,L,knots

def test(P,detail=False):
    init,eq,L,knots=angular(P,detail)
    m=len(init)
    C=[[(0,a)] if a else [] for a in init]
    for t,row in enumerate(eq+L):
        d=lcm(*(Q(x).denominator for x in row))
        g=gcd(*(int(d*x) for x in row))
        for j,x in enumerate(row):
            if x:C[j].append((1+t,int(x*d)//g))
        if t>=len(eq):C.append([(1+t,-1)])
    b=[1]+[0]*(len(eq)+len(L))
    R=solve(C,b)
    check(C,b,R)
    if detail:print(R,flush=True)
    return R['feasible'],sum(init),len(eq),len(L),knots,R['steps']


if __name__=='__main__':
    t=int(sys.argv[1]) if len(sys.argv)>1 else 0
    a=0
    for i,(name,V,d) in enumerate(bodies):
        if t<0 and -t-1!=i:continue
        print(name,len(hull(V)),test(poly(V,d,1),t<0),flush=True)
    rng=random.Random(19260526)
    for i in range(t):
        V=hull([(rng.randrange(-200,201),rng.randrange(-200,201)) for _ in range(4+i%33)])
        if len(V)<=3:continue
        h=test(poly(V,1,1))
        if not h[0]:
            if a<10:print('infeasible',V,h)
            a+=1
    print('total failures on random set',a,t)

