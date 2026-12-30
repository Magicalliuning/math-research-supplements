"""One cost mesh, every position mesh of the older integer band.
Eliminate any cost on a fixed mesh by listing a fractional matching of
words with honest points in the open cells. Strict rational witnesses.
Only standard-library integers and fractions are used."""
from collections import Counter
from fractions import Fraction as F
from functools import reduce
from itertools import product
from math import gcd,lcm
from pathlib import Path
from exact_grids import bodies, sides, clip, hull, cross, require
from exact_phase1 import solve,check
from integer_band import inspect
import json,sys

def pt(p):
    d=lcm(*(x.denominator for x in p))
    return [int(x*d) for x in p]+[d]
def scale(x,a):
    return tuple(v*a for v in x)
def sub(x,y):
    return tuple(u-v for u,v in zip(x,y))
def add(x,y):
    return tuple(u+v for u,v in zip(x,y))
def dot(x,y):
    return sum(u*v for u,v in zip(x,y))
def avg(P):
    return scale(reduce(add,P),F(1,len(P)))

def area(P):
    return sum(cross(a,b) for a,b in sides(P))
def centroid(P):
    return tuple(sum((a[i]+b[i])*cross(a,b) for a,b in sides(P))/(3*area(P)) for i in [0,1])
def cell(P,i,j):
    for u,v,c in ((1,0,i+1),(-1,0,-i),(0,1,j+1),(0,-1,-j)):
        P=clip(P,u,v,c)
    return hull(P) if area(P)>0 else []

def build(P):
    dirs=[(1,0),(-1,0),(0,1),(0,-1)]
    for a,b in sides(P):
        x,y,d=pt(sub(b,a))
        dirs.append((y,-x))
    dirs=list(dict.fromkeys(dirs))
    cells={}
    for i,j in product(*(range(min(x)//1,max(x)//1+1) for x in zip(*P))):
        Q=cell(P,i,j)
        if Q: cells[i,j]=Q
    Z=sorted(cells)
    C=[cells[z] for z in Z]
    A=list(map(area,C))
    require(sum(A)==area(P))
    den=lcm(*(a.denominator for a in A))
    m=[int(x*den) for x in A]
    g=gcd(*m)
    m=[x//g for x in m]
    return Z,C,m,dirs

def make_words(z,C,dirs,S,n):
    """Open cell sums are open polygons. All their normals are from dirs."""
    H=[[max(dot(u,x) for x in P) for u in dirs] for P in C]
    t=[dot(u,S) for u in dirs]
    D=lcm(*(x.denominator for row in H+[t] for x in row))
    H=[[int(x*D) for x in row] for row in H]
    t=[int(x*D) for x in t]
    at={p:j for j,p in enumerate(z)}
    W=[]
    def step(start,a,b,I):
        if len(I)+1==n:
            for i in range(S[0]//1-n+1-a,S[0]//1+1-a):
                for j in range(S[1]//1-n+1-b,S[1]//1+1-b):
                    q=at.get((i,j),-1)
                    if q<start: continue
                    J=I+(q,)
                    if all(sum(H[o][l] for o in J)>w for l,w in enumerate(t)): W.append(J)
            return
        for q in range(start,len(z)):
            x,y=z[q]
            if (n-len(I))*x+a>=S[0]: break
            step(q,a+x,b+y,I+(q,))
    step(0,0,0,())
    return W

def witness(Ps,dirs,S):
    """Write S as a positive fraction of the sum of interior points and
    a convex combination of (at most two) sums of vertices on a supporting line."""
    Q=[avg(P) for P in Ps]
    T=reduce(add,Q)
    if T==S: return Q
    v=sub(S,T)
    r,u=min(((sum(max(dot(d,x) for x in P) for P in Ps)-dot(d,T))/dot(d,v),d)
            for d in dirs if dot(d,v)>0)
    require(r>1)
    Z=add(T,scale(v,r))
    w=(-u[1],u[0])
    def pick(P,sign):
        return max(P,key=lambda x:(dot(x,u),sign*dot(x,w)))
    A=[pick(P,-1) for P in Ps]
    B=[pick(P,1) for P in Ps]
    lo,hi=dot(reduce(add,A),w),dot(reduce(add,B),w)
    require(lo<=dot(Z,w)<=hi)
    h=(dot(Z,w)-lo)/(hi-lo) if hi!=lo else 0
    X=[add(scale(q,1-1/r),scale(add(scale(a,1-h),scale(b,h)),1/r)) for q,a,b in zip(Q,A,B)]
    require(reduce(add,X)==S)
    return X

def make(name,V,den,n,k):
    P=[tuple(F(x*k,den) for x in a) for a in hull(V)]
    S=scale(centroid(P),n)
    z,C,b,dirs=build(P)
    W=make_words(z,C,dirs,S,n)
    cols=[list(Counter(I).items()) for I in W]
    sol=solve(cols,b,limit=20000)
    check(cols,b,sol)
    print(name,n,k,'cells',len(z),'strict words',len(W),'steps',sol['steps'],flush=True)
    data=dict(name=name,n=n,k=k,den=den,points=hull(V),nodes=z,mass=b)
    if not sol['feasible']:
        cost=[[x,-t] for x,t in zip(z,sol['dual']) if t]
        data['cost']=cost
        for l in [k,k*2,k*5,k*12]:
            o=dict(n=n,k=k,den=den,points=list(map(list,hull(V))),l=l,cost=[[list(x),a] for x,a in cost])
            q=inspect(o,control=n<3)
            print('strict obstruction: band',l,'budget',q['b'],'minimum',q['minimum'],'separates',q['separates'],flush=True)
            if q['separates']:
                data['band']=l
                break
        return data
    out=[]
    for i,m in sorted(sol['sol'].items()):
        I=W[i]
        X=witness([C[j] for j in I],dirs,S)
        out.append([m,I,[pt(scale(x,F(1,k))) for x in X]])
    data.update(factor=sol['den'],terms=out)
    print('open witness',len(out),'for all position resolutions',flush=True)
    return data

def cases():
    yield 'triangle_control',[(0,0),(1,0),(0,1)],1,2,6
    yield 'triangle_main',[(0,0),(1,0),(0,1)],1,3,8
    for name,v,d in bodies:
        for k in [5,8]: yield name,v,d,3,k
    for name,v,d in bodies[:4]:
        yield name,v,d,4,4

if __name__=='__main__':
    with open(sys.argv[1],'x') as out:
        for args in cases():
            print(json.dumps(make(*args),separators=(',',':')),file=out,flush=True)
    print('COMPLETED')
