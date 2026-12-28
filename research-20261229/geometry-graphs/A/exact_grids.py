"""Rational stress tests for exact zero-sum grid rounding. Standard library only."""
from collections import Counter, defaultdict
from fractions import Fraction as Q
from math import gcd,lcm
from pathlib import Path
from exact_phase1 import solve, check
import sys,json

def require(b,msg='invariant'):
    if not b: raise ValueError(msg)

def cross(a,b,c=(0,0)):
    return (a[0]-c[0])*(b[1]-c[1])-(a[1]-c[1])*(b[0]-c[0])

def sides(p):
    return zip(p,p[1:]+p[:1])

def hull(v):
    s=sorted(set(map(tuple,v)))
    def half(seq):
        t=[]
        for x in seq:
            while len(t)>1 and cross(t[-1],x,t[-2])<=0: t.pop()
            t.append(x)
        return t[:-1]
    return half(s)+half(reversed(s))

def poly(v,den,k):
    p=hull(v)
    require(len(p)>=3 and den>0 and k>0)
    a=sum(cross(x,y) for x,y in sides(p))
    require(a>0)
    c=[Q(sum(cross(x,y)*(x[j]+y[j]) for x,y in sides(p)),3*a) for j in range(2)]
    return [tuple((x[j]-c[j])*Q(k,den) for j in range(2)) for x in p]

def clip(p,a,b,h):
    out=[]
    for x,y in sides(p):
        u,v=(a*z[0]+b*z[1]-h for z in (x,y))
        if u<=0: out.append(x)
        if u*v<0:
            t=Q(u,u-v)
            out.append(tuple(w+(z-w)*t for w,z in zip(x,y)))
    return out

def grid(p,rule):
    """Twice integrals. On each local cell the polynomial degree is at most two."""
    require(rule in ('tensor','alcove'))
    d=defaultdict(Q)
    for i in range(min(x for x,y in p)//1,max(x for x,y in p)//1+1):
        strip=clip(clip(p,-1,0,-i),1,0,i+1)
        if len(strip)<3: continue
        for j in range(min(y for x,y in strip)//1,max(y for x,y in strip)//1+1):
            cell=clip(clip(strip,0,-1,-j),0,1,j+1)
            cell=[(x-i,y-j) for x,y in cell]
            targets=[cell] if rule=='tensor' else [clip(cell,1,1,1),clip(cell,-1,-1,-1)]
            for upper,P in enumerate(targets):
                for a in range(1,len(P)-1):
                    T=[P[0],P[a],P[a+1]]
                    w=cross(*T)
                    require(w>=0,'orientation')
                    if not w: continue
                    sx=sum(x for x,y in T)
                    sy=sum(y for x,y in T)
                    sxy=sum(x*y for x,y in T)
                    u=sx/3
                    v=sy/3
                    uv=(sx*sy+sxy)/12 if rule=='tensor' else u+v-1 if upper else Q(0)
                    weights=(1-u-v+uv,u-uv,v-uv,uv)
                    for z,t in zip(((i,j),(i+1,j),(i,j+1),(i+1,j+1)),weights):
                        require(t>=0)
                        if t: d[z]+=w*t
    require(sum(d.values())==sum(cross(x,y) for x,y in sides(p)),'area')
    require(all(sum(z[j]*t for z,t in d.items())==0 for j in range(2)),'mean')
    z=sorted(d)
    D=lcm(*(v.denominator for v in d.values()))
    b=[int(D*d[t]) for t in z]
    g=gcd(*b)
    return z,[w//g for w in b]

def words(z,n):
    at={p:j for j,p in enumerate(z)}
    out=[]
    def step(start,x,y,t):
        if len(t)==n-1:
            k=at.get((-x,-y),-1)
            if k>=start: out.append(t+(k,))
            return
        for j in range(start,len(z)):
            a,b=z[j]
            if x+(n-len(t))*a>0: break
            step(j,x+a,y+b,t+(j,))
    step(0,0,0,())
    return out

def one(name,v,den,n,k,rule):
    P=poly(v,den,k)
    z,b=grid(P,rule)
    W=words(z,n)
    cols=[list(Counter(w).items()) for w in W]
    R=solve(cols,b,limit=12000)
    check(cols,b,R)
    data=dict(name=name,points=hull(v),den=den,n=n,k=k,rule=rule,nodes=z,mass=b)
    if R['feasible']:
        data.update(scale=R['den'],coupling=[[list(W[i]),u] for i,u in sorted(R['sol'].items())])
    else:
        data.update(cost=[-u for u in R['dual']])
    print(name,rule,n,k,'nodes',len(b),'words',len(W),'steps',R['steps'],
          'solution' if R['feasible'] else 'SEPARATED',flush=True)
    if n>=3 and not R['feasible']:
        print('POTENTIAL COUNTEREXAMPLE, RECHECK BEFORE INTERPRETING',flush=True)
    return data

bodies=[
 ('one_flat',[(0,0),(99,0),(100,1),(65,37),(2,100),(0,99)],100),
 ('two_flat',[(0,0),(83,0),(100,16),(45,68),(7,100),(0,99)],100),
 ('skew',[(0,4),(1,1),(5,0),(12,1),(15,4),(14,12),(4,8)],15),
 ('three_cuts',[(0,9),(9,0),(71,0),(71,29),(42,58),(0,58)],100),
 ('beak',[(0,0),(11,1),(16,2),(55,21),(14,32),(5,36),(2,35)],50),
 ('reflected_kink',[(0,5),(6,0),(9,0),(16,5),(9,10),(6,10)],16),
 ('shoulder',[(0,0),(84,0),(95,9),(99,22),(100,42),(0,100)],100),
 ('lens',[(i,2*i*i) for i in range(-4,5)]+[(3,35),(-2,38)],20),
 ('oblique',[(0,0),(1,-1),(8,2),(11,4),(12,7),(6,6),(1,2)],12),
 ('wide',[(0,0),(17,0),(25,7),(29,11),(1,9),(0,8)],24),
 ('zigzag',[(0,6),(1,2),(3,1),(9,0),(14,1),(16,4),(16,7),(15,10),(13,13),(11,14),(4,11)],16),
 ('nearly_cone',[(0,0),(1000,0),(995,6),(9,999),(0,1000)],1000)
]

def tests(mode):
    if mode=='std':
        for rule in ('tensor','alcove'):
            yield one('control_simplex',[(0,0),(1,0),(0,1)],1,2,3,rule)
            yield one('control_square',[(0,0),(1,0),(1,1),(0,1)],1,2,4,rule)
    for name,v,d in bodies:
        for k in ([4,7] if mode=='std' else [10]):
            for rule in ('tensor','alcove'):
                yield one(name,v,d,3,k,rule)
    if mode=='std':
        for name,v,d in bodies[:4]:
            yield one(name,v,d,4,4,'tensor')

if __name__=='__main__':
    mode=sys.argv[1]
    require(mode in ('std','deep'))
    with open(Path(__file__).with_name(mode+'.jsonl'),'x') as out:
        for r in tests(mode):
            out.write(json.dumps(r,separators=(',',':'))+'\n')
            out.flush()
    print('FINISHED',mode)
