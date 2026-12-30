"""Scalar couplings of two Beta(2,1) radii and a smaller scaled copy.
Columns are affine images of a uniform reference triangle; no floating point."""
from fractions import Fraction as F
from itertools import combinations_with_replacement
from math import gcd,lcm
from functools import lru_cache
from exact_phase1 import solve,check
import json,sys

@lru_cache(None)
def tent(xs):
    a,b,c=xs
    if a==c: return None
    out={}
    for i in range(a,c):
        for j in (i,i+1):
            p=F(2*(j-a),(b-a)*(c-a)) if i<b else F(2*(c-j),(c-b)*(c-a))
            if p:
                out[2*i+(j-i)]=p
    return out

def scaled(row):
    d=lcm(*(t.denominator for t in row.values()))
    return d,[(i,int(q*d)) for i,q in sorted(row.items())]

def columns(N,m):
    for kind in range(2):
        V=[(x,y,y-x if kind==0 else x+y) for x in range(N+1) for y in range(N+1)
            if (0<=y-x<=m if kind==0 else x+y<=m)]
        for tri in combinations_with_replacement(V,3):
            X,Y,Z=[tent(tuple(sorted(col))) for col in zip(*tri)]
            if not (X and Y and Z): continue
            if 0 in X or 0 in Y or 0 in Z: continue
            row={i:X.get(i,0)+Y.get(i,0) for i in X.keys()|Y.keys()}
            row.update({2*N+i:2*v for i,v in Z.items()})
            d,h=scaled(row)
            yield h,(kind,tri,d)

def trial(N,m):
    cols,info=zip(*columns(N,m))
    den=lcm(N*N,m*m)
    rhs=[4*j*den//(n*n) for n in (N,m) for i in range(n) for j in (i,i+1)]
    R=solve(cols,rhs,limit=3000)
    check(cols,rhs,R)
    print(N,m,len(cols),R['steps'],R['feasible'],flush=True)
    if not R['feasible']: return None
    out=[]
    for t,a in sorted(R['sol'].items()):
        kind,tri,d=info[t]
        w=F(a*d,den*R['den'])
        out.append([kind,tri,w.numerator,w.denominator])
    return dict(N=N,m=m,atoms=out)

def main():
    for label in sys.argv[1:]:
        N,m=map(int,label.split(','))
        z=trial(N,m)
        if z is not None:
            print('atoms',len(z['atoms']),flush=True)
            with open(f'A/radii{N}_{m}.json','x') as f:
                json.dump(z,f,separators=(',',':'))
                f.write('\n')
if __name__=='__main__': main()
