"""Short exact product decompositions on the worst local-unitary orbits.

Coefficients live in Q[r] modulo the defining polynomial. Each edge may
also use a positive square root q and the same cubic phase w. The verifier
expands all entries from the listed local factors. It does not evaluate
roots numerically or use a semidefinite solver, Gram data, or Lean.
"""
from fractions import Fraction as Fr
from pathlib import Path
from copy import deepcopy
from itertools import product
import json,sys
from tangent import (entries,projections,clean,plus,scale,mul,divmod_poly,
                     interval,require,identity)
ROOT=Path(__file__).resolve().parents[1]

class Field:
    """Reduced polynomials. Each operation has a rational coefficient result."""
    def __init__(self,p):
        self.g,l,h,self.probe=entries(p)
        self.L,self.H=Fr(l,10**20),Fr(h,10**20)
    def red(self,x):
        return divmod_poly(clean(x),self.g)[1]
    def prod(self,*xs):
        a=(1,)
        for x in xs:a=self.red(mul(a,x))
        return a
    def inverse(self,x):
        a,b=self.g,self.red(x)
        s,t=(),(1,)
        while b:
            q,m=divmod_poly(a,b)
            a,b,s,t=b,m,t,plus(s,scale(-1,mul(q,t)))
        require(len(a)==1,'nonunit')
        z=self.red(scale(Fr(1,a[0]),s))
        require(self.prod(z,x)==(1,),'division failed')
        return z
    def positive(self,x):
        return interval(self.red(x),self.L,self.H)[0]>0
    def write(self,x):
        return [str(q) for q in self.red(x)]
    def read(self,a):
        require(type(a)==list and all(type(v)==str for v in a),'polynomial syntax')
        x=tuple(map(Fr,a))
        require(a==self.write(x),'canonical polynomial')
        return x

def construct(p):
    K=Field(p)
    one=(1,); r=K.red((0,1)); c=scale(Fr(1,2),r)
    D=plus(one,c)
    d=K.prod(plus(one,r),K.inverse(D))
    ratio=K.prod(scale(-1,c),K.inverse(D))
    c2=K.prod(c,c)
    A=[]
    if p==4:
        A=[(0,1,c),(0,2,plus(one,scale(-1,c))),(1,2,plus(one,scale(-1,c)))]
    elif p==5:
        A=[(0,1,c2),(0,2,plus(one,scale(-1,c2)))]
    elif p==6:
        A=[(0,1,one)]
    else:raise ValueError('rank')
    terms=[]; roots=[]
    def mono(i,c=one,b=0,k=0):
        return [i,K.write(c),b,k]
    def basis(i,j,w):
        terms.append(dict(w=K.write(w),q=None,x=[mono(i)],y=[mono(j)]))
    for m,(i,j,a) in enumerate(A):
        roots.append(K.write(K.prod(D,K.inverse(a))))
        for k in range(3):
            terms.append(dict(w=K.write(scale(Fr(1,3),a)),q=m,
                               x=[mono(i),mono(j,ratio,1,k)],y=[mono(i),mono(j,one,1,k)]))
        basis(j,i,d)
    if p==5:
        for i,j in [(1,2),(2,1)]:basis(i,j,plus(one,r))
    if p==6:
        for i,j in [(0,2),(2,0),(1,2),(2,1),(2,2)]:basis(i,j,plus(one,r))
    return dict(p=p,length=len(terms),root_polynomial=list(K.g),interval=[str(K.L),str(K.H)],
                q_squared=roots,terms=terms)

def verify(item,verbose=False):
    p=item['p']
    require(type(p)==int and p in (4,5,6),'rank')
    K=Field(p)
    require(list(K.g)==item['root_polynomial'] and item['interval']==[str(K.L),str(K.H)],'root spec')
    require(interval(K.g,K.L,K.L)[1]<=0<=interval(K.g,K.H,K.H)[0] and
            interval(tuple(i*K.g[i] for i in range(1,len(K.g))),K.L,K.H)[0]>0,'root not isolated')
    roots=list(map(K.read,item['q_squared']))
    require(len(roots)==7-p and all(K.positive(x) for x in roots),'square root')
    terms=item['terms']
    require(type(item['length'])==int and len(terms)==item['length']=={4:12,5:10,6:9}[p],'length')
    cells={}
    def collect(dest,slot,q,u,b,k):
        # q^2 is positive in the real embedding. Distinct radicals remain
        # separate. Products never mix two edges. w^2 = -1-w, w^3 = 1.
        if b:
            require(q is not None,'radical missing')
            for _ in range(b//2):u=K.prod(u,roots[q])
        radical=q if b%2 else None
        for e in ([0,1] if k%3==2 else [k%3]):
            key=(slot,radical,e)
            value=plus(dest.get(key,()),scale(-1 if k%3==2 else 1,u))
            if value:dest[key]=value
            else:dest.pop(key,None)
    def read_col(raw):
        out={}
        for i,x,b,k in raw:
            require(type(i)==type(b)==type(k)==int and 0<=i<3 and i not in out and
                    b in (0,1) and 0<=k<=2,'monomial syntax')
            u=K.read(x)
            require(K.positive(u) or K.positive(scale(-1,u)),'zero local component')
            out[i]=(u,b,k)
        require(out,'empty factor')
        return out
    for T in terms:
        w=K.read(T['w'])
        require(K.positive(w),'weight')
        q=T['q']
        require(q is None or type(q)==int and 0<=q<len(roots),'root index')
        x=read_col(T['x']); y=read_col(T['y'])
        vector={}; test={}
        for i,j in product(x,y):
            u,b,k=x[i]; v,d,h=y[j]
            vector[3*i+j]=(K.prod(u,v),b+d,k+h)
            if i==j:collect(test,0,q,K.prod(K.probe[i],u,v),b+d,h-k)
        require(not test,'nonzero pairing with the PT kernel')
        for i,j in product(vector,repeat=2):
            a,b,k=vector[i]; c,d,h=vector[j]
            collect(cells,(i,j),q,K.prod(w,a,c),b+d,k-h)
    P=projections(p)
    for i,j in product(range(9),repeat=2):
        expected=K.red((identity(i,j),Fr(P[i][j],2)))
        require(cells.pop(((i,j),None,0),())==expected,('wrong matrix entry',i,j))
    require(not cells,'uncancelled phase or radical')
    if verbose:
        print('PASS p',p,'terms',len(terms),'positive weights and nonzero factors,',
              '81 exact entries, all product vectors orthogonal after partial conjugation')
    return len(terms)

def run():
    rays=[construct(p) for p in (4,5,6)]
    data={'operator':'I+rP, P=twice_P/2 from tangent.json. Divide all weights by 9+p*r for trace one.',
          'w':'positive weight polynomial, ascending coefficients given as reduced fraction strings',
          'z':'one fixed primitive cubic root of unity, z^2+z+1=0',
          'q':'q is null for basis terms or the zero-based index of a positive square root in q_squared',
          'x_y':'[i,poly,b,k] is a nonzero local coordinate poly(r)*q^b*z^k, omitted coordinates are zero',
          'term':'w*(x tensor y)*(x tensor y)^*','rays':rays}
    out=(json.dumps(data,indent=2,ensure_ascii=True)+'\n').encode()
    path=ROOT/'certificates'/'products.json'
    if '--write' in sys.argv and not path.exists():
        path.parent.mkdir(exist_ok=True)
        with path.open('xb') as f:f.write(out)
    raw=path.read_bytes()
    require(raw==out,'different product file')
    got=json.loads(raw)
    require(sum(verify(x,True) for x in got['rays'])==31,'total length')
    for x in got['rays']:
        for kind in ['weight','phase','normalization','root','omission']:
            c=deepcopy(x)
            if kind=='weight':c['terms'][0]['w']=['-1']
            elif kind=='phase':
                for v in ('x','y'):c['terms'][1][v][1][3]=0
            elif kind=='normalization':c['terms'][3]['w']=['1']
            elif kind=='root':c['q_squared'][0]=['1']
            else:c['terms'].pop()
            try:verify(c)
            except ValueError as e:print('PASS rejected p',x['p'],kind,str(e))
            else:raise AssertionError(('unchecked',kind,x['p']))
    print('PASS 31 algebraic products, 243 exact matrix entries, 15 negative controls')
if __name__=='__main__':run()
