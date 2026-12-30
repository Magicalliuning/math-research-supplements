"""Independent proof checker. Integrates nodal functions by boundary flux.
No polygon clipping, LP, triangulation, or code from the generator is used."""
from fractions import Fraction as F
from math import ceil, floor, gcd
from itertools import combinations_with_replacement
from copy import deepcopy
from pathlib import Path
import sys, json

def need(b,why):
    if not b: raise ValueError(why)

def nat(x): return type(x)==int and x>=0
def integer(x): return type(x)==int

def unique(pairs):
    d={}
    for k,v in pairs:
        need(k not in d,'duplicate key')
        d[k]=v
    return d

def bad(*unused):
    raise ValueError('float')

def read(s):
    return json.loads(s,object_pairs_hook=unique,parse_float=bad,parse_constant=bad)

def oriented(p,q,r=(0,0)):
    return (p[0]-r[0])*(q[1]-r[1])-(q[0]-r[0])*(p[1]-r[1])

def around(P):
    return zip(P[-1:]+P[:-1],P)

def shifted(V,k,den):
    need(type(V)==list and len(V)>=3 and
         all(type(x)==list and len(x)==2 and all(map(integer,x)) for x in V),'points')
    need(len(set(map(tuple,V)))==len(V),'distinct')
    for p,q in around(V):
        need(all(oriented(p,q,r)>0 for r in V if r!=p and r!=q),'convex clockwise test')
    # centroid from origin fans, in input units
    area=sum(oriented(p,q) for p,q in around(V))
    need(area>0,'area')
    c=[sum(F((p[j]+q[j])*oriented(p,q),3*area) for p,q in around(V)) for j in range(2)]
    return [tuple(F(k,den)*(p[j]-c[j]) for j in range(2)) for p in V]

def ramp2(z):
    return max(0,z)**2

def prim(x,y,tri):
    # Twice the x-antiderivative from -infinity of the nodal basis.
    if abs(y)>=1: return 0
    if not tri: return (1-abs(y))*(ramp2(x+1)-2*ramp2(x)+ramp2(x-1))
    return ramp2(x+1+min(y,0))-ramp2(x)-ramp2(x+y)+ramp2(x-1+max(y,0))

def flux(P,tri):
    pieces=[]
    for a,b in around(P):
        if a[1]==b[1]: continue
        cuts={F(0),F(1)}
        for x,y in zip(a+(sum(a),),b+(sum(b),)):
            if x==y: continue
            for m in range(floor(min(x,y))+1,ceil(max(x,y))):
                cuts.add((m-x)/(y-x))
        q=sorted(cuts)
        for l,r in zip(q,q[1:]):
            def pos(t):
                return tuple(x+(y-x)*t for x,y in zip(a,b))
            for t,w in [(l,1),((l+r)/2,4),(r,1)]:
                x,y=pos(t)
                pieces.append((x,y,(b[1]-a[1])*(r-l)*w/6))
    out={}
    for j in range(floor(min(p[1] for p in P)),ceil(max(p[1] for p in P))+1):
        row=[(x,y-j,w) for x,y,w in pieces if abs(y-j)<1]
        for i in range(floor(min(p[0] for p in P)),ceil(max(p[0] for p in P))+1):
            v=sum(w*prim(x-i,y,tri) for x,y,w in row if x>i-1)
            need(v>=0,'negative integral')
            if v: out[i,j]=v
    need(sum(out.values())==sum(oriented(p,q) for p,q in around(P)),'partition')
    return out

def verify(r):
    fields={'name','points','den','n','k','rule','nodes','mass'}
    positive='coupling' in r
    need(set(r)==fields|({'scale','coupling'} if positive else {'cost'}),'schema')
    need(type(r['name'])==str and r['rule'] in ('tensor','alcove'),'names')
    n,k,d=r['n'],r['k'],r['den']
    need(all(nat(x) and x>0 for x in (n,k,d)) and 2<=n<=4,'params')
    P=shifted(r['points'],k,d)
    w=flux(P,r['rule']=='alcove')
    need(all(type(p)==list and len(p)==2 and all(map(integer,p)) for p in r['nodes']),'label')
    z=list(map(tuple,r['nodes']))
    b=r['mass']
    need(z==sorted(w) and len(z)==len(b),'active nodes')
    need(all(nat(a) and a>0 for a in b) and gcd(*b)==1,'mass')
    need(all(b[i]*w[z[0]]==b[0]*w[zi] for i,zi in enumerate(z)),'area per site')
    if positive:
        D=r['scale']
        need(nat(D) and D>0,'scale')
        rhs=[a*D for a in b]
        for triple,a in r['coupling']:
            need(nat(a) and a>0 and len(triple)==n,'coefficient')
            need(all(nat(t) and t<len(z) for t in triple),'site')
            need(all(sum(z[t][j] for t in triple)==0 for j in range(2)),'balance')
            for t in triple: rhs[t]-=a
        need(not any(rhs),'marginal')
    else:
        a=r['cost']
        need(len(a)==len(b) and all(map(integer,a)),'integer cost')
        rhs=n*sum(x*y for x,y in zip(a,b))
        total=sum(b)
        loc={p:i for i,p in enumerate(z)}
        for part in combinations_with_replacement(range(len(z)),n-1):
            p=tuple(-sum(z[t][j] for t in part) for j in range(2))
            if p in loc:
                need(total*(sum(a[t] for t in part)+a[loc[p]])>rhs,'strict dual')
    if n<3:
        need(r['name'] in ('control_square','control_simplex') and
            positive==(r['name']=='control_square'),'control')
    return positive

def regress(first):
    tried=0
    for edit in (lambda d:d['coupling'][0].__setitem__(1,True),
                 lambda d:d['coupling'][0].__setitem__(1,d['coupling'][0][1]+1),
                 lambda d:d['nodes'][0].__setitem__(0,100),
                 lambda d:d['mass'].__setitem__(1,d['mass'][1]+1),
                 lambda d:d.__setitem__('scale',-1),
                 lambda d:d['points'].reverse(),
                 lambda d:d['coupling'][0][0].__setitem__(0,-1)):
        obj=deepcopy(first)
        edit(obj)
        try: verify(obj)
        except ValueError: tried+=1
        else: raise RuntimeError('mutation accepted')
    for t in ['{"a":0,"a":1}','[1.0]','NaN']:
        try: read(t)
        except ValueError: tried+=1
        else: raise RuntimeError('bad JSON')
    print('negative tests rejected',tried)

def main():
    summary={}
    tested=set()
    first=None
    for file in sys.argv[1:]:
        count=0
        for line in Path(file).read_text().splitlines():
            r=read(line)
            ans=verify(r)
            label=tuple(r[x] for x in ('name','rule','n','k'))
            need(label not in tested,'repeat')
            tested.add(label)
            s=r['rule'],r['n'],'feasible' if ans else 'excluded'
            if r['n']>=3 and ans and first is None: first=r
            summary[s]=summary.get(s,0)+1
            count+=1
        print(file,count,'verified by boundary integration')
    need(first is not None,'no feasible cases')
    print(sorted(summary.items()))
    regress(first)
    print('VERIFIED',len(tested))
if __name__=='__main__': main()
