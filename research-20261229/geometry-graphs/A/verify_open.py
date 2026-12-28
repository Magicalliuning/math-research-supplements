"""Independent verification and directed use of the original integer band oracle.
No clipping, search code or LP solver is imported. Convex halfspaces and
volumes come from the original integer_band.py. Every point of every word
is checked explicitly in an OPEN cell, with exact target sum."""
from copy import deepcopy
from fractions import Fraction as F
from itertools import product
from pathlib import Path
import sys,json
from integer_band import (need,integer,unique,bad_number,faces,vertices,moments,dot,inspect)

def read(s):
    return json.loads(s,object_pairs_hook=unique,parse_float=bad_number,parse_constant=bad_number)
def point(x):
    return type(x)is list and len(x)==2 and all(map(integer,x))
def positive(x):
    return integer(x) and x>0

def geometry(r):
    V,k,d,m,z=(r[k] for k in ('points','k','den','mass','nodes'))
    need(positive(k) and positive(d) and positive(r['n']),'parameters')
    need(type(V)is list and len(V)>=3 and all(map(point,V)),'hull')
    need(len(V)==len(set(map(tuple,V))),'repeated point')
    need(type(z)is list and len(z)>0 and all(map(point,z)),'cell labels')
    need(type(m)is list and len(m)==len(z) and all(map(positive,m)),'cell masses')
    need(sorted(set(map(tuple,z)))==list(map(tuple,z)),'labels')
    # Work with true rational coordinates. Halfspaces have integer coefficients.
    U=tuple((*p,d) for p in V)
    H=faces(U,2)
    D,M=moments(vertices(H,2),H,2)
    need(D>0,'degenerate')
    T=sum(m)
    for (a,b),w in zip(z,m):
        J=H+((k,0,-a-1),(-k,0,a),(0,k,-b-1),(0,-k,b))
        area,_=moments(vertices(J,2),J,2)
        need(area*T==w*D,'wrong area')
    # Since all cells are disjoint up to null sets, the sum certifies completeness.
    return H,[r['n']*x/D for x in M]

def check(r):
    need(type(r)is dict and set(r)=={'n','k','points','name','den','mass','nodes','factor','terms'},'schema')
    z,k,n=r['nodes'],r['k'],r['n']
    H,S=geometry(r)
    need(positive(r['factor']),'factor')
    target=[x*r['factor'] for x in r['mass']]
    need(type(r['terms'])is list,'terms')
    for term in r['terms']:
        need(type(term)is list and len(term)==3,'term')
        m,W,X=term
        need(positive(m) and type(W)is type(X)is list and len(W)==len(X)==n,'weight/arity')
        A=[0,0]
        for j,x in zip(W,X):
            need(integer(j) and 0<=j<len(z),'index')
            need(type(x)is list and len(x)==3 and all(map(integer,x)) and x[-1]>0,'point')
            need(all(dot(x,f)<0 for f in H),'point outside open hull')
            for l in [0,1]:
                y=F(x[l],x[-1])
                need(z[j][l]<k*y<z[j][l]+1,'outside open cell')
                A[l]+=y
            target[j]-=m
        need(A==S,'unbalanced word')
    need(not any(target),'box frequency mismatch')

def control(r):
    # The control is aligned with the grid. Test the strict obstruction by
    # exhaustive interval arithmetic for every possible partner in the triangle.
    need((r['n'],r['k'],r['den'],r['points'])==(2,6,1,[[0,0],[1,0],[0,1]]),'control input')
    H,S=geometry(r)
    cost={tuple(p):c for p,c in r['cost']}
    Z=list(map(tuple,r['nodes']))
    need(sum(w*cost.get(p,0) for w,p in zip(r['mass'],Z))<0,'control gap')
    # Test all pairs by intersecting both cells, the triangle and its reflection.
    valid=0
    for a,b in product(Z,repeat=2):
        J=list(H)
        J+= [(-3*u,-3*v,2*(u+v)+3*c) for u,v,c in H]
        for i in range(2):
            lo=max(a[i],3-b[i])
            hi=min(a[i]+1,4-b[i])
            J+=[(-6*(i==0),-6*(i==1),lo),(6*(i==0),6*(i==1),-hi)]
        if moments(vertices(J,2),J,2)[0]>0:
            valid+=1
            need(cost.get(a,0)+cost.get(b,0)>=0,'control pair')
    need(valid>0,'control vacuous')
    print('n=2 strict obstruction validated;',valid,'ordered realizable pairs')
    # Deliberately test boundary issues. An open-cell obstruction need
    # not itself separate in the old inclusive position band.
    raw={t:r[t] for t in ('points','den','n','k','cost')}
    q=inspect(dict(raw,l=6),control=True)
    need(not q['separates'],'control band expected a boundary word')
    print('same n=2 cost table at l=6: budget,minimum',q['b'],q['minimum'])
    # A second cost isolates a cap unattainable even in the inclusive band.
    raw.update(cost=[[[5,0],-1]],l=6)
    v=inspect(raw,control=True)
    need(v['separates'] and v['b']==-1 and v['minimum']==0,'control nonseparation')
    print('n=2 cap: original band separated; budget,minimum',v['b'],v['minimum'])
    v=inspect(dict(raw,n=3))
    need(not v['separates'] and v['minimum']==-1,'in-scope separation')
    print('n=3 cap: original band NOT separated; budget,minimum',v['b'],v['minimum'])

def stress(r):
    # Charge all cells in a thin tilted cap, then add a sparse correction
    # of either sign. Do not remove zero-volume labels from the band search.
    z=r['nodes']
    s=max(2*a-3*b for a,b in z)
    table=[[p,-7 if 2*p[0]-3*p[1]>=s-2 else ((p[0]+4*p[1])%5)-2] for p in z]
    data={t:r[t] for t in ('points','den','n','k')}
    q=inspect(dict(data,cost=table,l=r['k']))
    b=sum(c*w for (_,c),w in zip(table,r['mass']))
    need(q['expectation']==F(b,sum(r['mass'])) and not q['separates'],'old band discrepancy')
    print('direct',r['name'],r['n'],r['k'],'labels',len(q['L']),'minimum',q['minimum'],'budget',q['b'])

def regress(r):
    for i in range(8):
        w=deepcopy(r)
        if i==0: w['terms'][0][0]=-1
        if i==1: w['terms'][0][2][0][2]=0
        if i==2: w['terms'][0][2][0][0]+=1
        if i==3: w['mass'][0]+=1
        if i==4: w['nodes'][0][0]+=10
        if i==5: w['terms'][0][1][0]=True
        if i==6: w['terms'].pop()
        if i==7: w['den']=2*w['den']
        try: check(w)
        except ValueError: continue
        raise AssertionError('accepted tamper '+str(i))
    print('8 alterations rejected')

def main():
    control0,*rows=[read(t) for t in Path(sys.argv[1]).read_text().splitlines()]
    control(control0)
    for r in rows:
        check(r)
        if r['k']<=5: stress(r)
    print('PASS open words',len(rows),'distinct cases',len({(r['name'],r['n'],r['k']) for r in rows}),
          'words',sum(len(r['terms']) for r in rows),'cells',sum(len(r['nodes']) for r in rows))
    regress(rows[1])
    print('COMPLETED')
if __name__=='__main__': main()
