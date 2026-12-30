"""Check affine triangle couplings from knots via truncated quadratic CDFs."""
from fractions import Fraction as F
from pathlib import Path
from verify_grids import read,need,nat,integer,deepcopy
from collections import Counter
import sys

def cdf(knots,t):
    a,b,c=sorted(knots)
    need(a<c,'no point mass')
    if t<=a: return F(0)
    if t>=c: return F(1)
    if t<=b: return F((t-a)**2,(b-a)*(c-a))
    return 1-F((c-t)**2,(c-a)*(c-b))

def verify(data):
    need(set(data)=={'N','m','atoms'},'schema')
    n,m,A=data['N'],data['m'],data['atoms']
    need(nat(n) and n>0 and nat(m) and m>0 and type(A)==list,'parameters')
    P=[Counter(),Counter()]
    total=0
    for row in A:
        need(type(row)==list and len(row)==4,'row')
        kind,tri,a,b=row
        need(nat(a) and a>0 and nat(b) and b>0 and nat(kind) and kind<=1,'weight')
        need(len(tri)==3 and all(len(p)==3 and all(map(nat,p)) for p in tri),'triangle')
        need(all((x+z==y if kind==0 else x+y==z) and max(x,y)<=n and z<=m for x,y,z in tri),'sum')
        w=F(a,b)
        for j,K in enumerate(zip(*tri)):
            P[int(j==2)][tuple(sorted(K))]+=w if j==2 else w/2
        total+=w
    need(total==1,'sum of weights')
    for M,H in zip((n,m),P):
        for j in range(2*M+1):
            t=F(j,2)
            need(sum(cdf(p,t)*w for p,w in H.items())==(t/M)**2,'marginal CDF')
    return n,m,len(A)

def main():
    first=None
    for file in sys.argv[1:]:
        r=read(Path(file).read_text())
        print('PASS',*verify(r),file)
        if first is None: first=r
    for path in (('N',),('m',),('atoms',0,0),('atoms',0,1,0,0),('atoms',0,2),('atoms',0,3)):
        q=deepcopy(first)
        t=q
        for a in path[:-1]: t=t[a]
        if path==('atoms',0,0): t[path[-1]]=2
        else: t[path[-1]]+=1
        try: verify(q)
        except ValueError: continue
        raise RuntimeError('negative test accepted')
    print('negative tests rejected 6')
if __name__=='__main__': main()
