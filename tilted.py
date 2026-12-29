"""Polynomial verification of the full family of jointly attainable cutoffs.
Use X=T+2 (strictly positive). Coefficients are Laurent polynomials in X.
No approximate eigenvalues, trigonometric evaluation, or CAS is needed.

A term (n,i,j):c represents c X^n z^i d^j. The scaled projection B=T*P
has a two-by-two block [[d,-z],[-z,T-d]] on each active pair.
"""
from fractions import Fraction as F
from functools import lru_cache
from itertools import product
from pathlib import Path
import json,sys,ast
ROOT=Path(__file__).resolve().parents[1]
OUT=ROOT.joinpath('certificates','tilted.json')
def check(c,m):
    if not c:raise ValueError(m)
def safety():
    for x in ast.walk(ast.parse(Path(__file__).read_text())):
        if isinstance(x,ast.Constant):
            check(type(x.value) not in (float,complex),'unsupported literal')
        if isinstance(x,ast.BinOp):
            check(not isinstance(x.op,ast.Div),'untyped division')
def gather(entries):
    d={}
    for m,c in entries:
        check(type(c) in (F,int) and all(type(e) is int for e in m),'term type')
        d[m]=d.get(m,0)+c
    return tuple(sorted((m,F(a)) for m,a in d.items() if a))
def combine(*terms):
    return gather((m,c*w) for w,a in terms for m,c in a)
@lru_cache(None)
def reduce(p,n,i,j):
    # First reduce d^2=(X-2)d-z^2, then z^2 or z. Thus the order
    # (j,i), lexicographic, strictly decreases, also for negative n.
    r=lambda e,a,b:reduce(p,e,a,b)
    if j>=2:
        return combine((1,r(n+1,i,j-1)),(-2,r(n,i,j-1)),(-1,r(n,i+2,j-2)))
    if p==6 and i:return r(n,0,j)
    if i>=2:
        if p==5:return combine((1,r(n,i-2,j)),(-1,r(n-1,i-2,j)))
        h=F(1,2)
        return combine((h,r(n+1,i-2,j)),(-h,r(n,i-2,j)),(-h,r(n+1,i-1,j)),(h,r(n,i-1,j)))
    return (((n,i,j),F(1)),)
class Poly:
    def __init__(self,p,d):
        self.p=p
        self.d=d
    def coerce(self,b):
        if type(b) is Poly:
            check(b.p==self.p,'ring mismatch')
            return b
        check(type(b) in (F,int),'bad coefficient')
        return Poly(self.p,gather([((0,0,0),b)]))
    def __neg__(self):return Poly(self.p,combine((-1,self.d)))
    def __add__(self,b):return Poly(self.p,combine((1,self.d),(1,self.coerce(b).d)))
    __radd__=__add__
    def __sub__(self,b):return self+(-self.coerce(b))
    def __rsub__(self,b):return self.coerce(b)+(-self)
    def __mul__(self,b):
        v=self.coerce(b)
        return Poly(self.p,combine(*((a*c,reduce(self.p,n+m,i+k,j+l))
            for (n,i,j),a in self.d for (m,k,l),c in v.d)))
    __rmul__=__mul__
    def __pow__(self,e):
        check(type(e) is int and e>=0,'invalid power')
        y=self.coerce(1)
        for _ in range(e):y=y*self
        return y
    def __eq__(self,b):return self.d==self.coerce(b).d
    def out(self):return [[*m,str(a)] for m,a in self.d]
def mul(items):
    x=1
    for y in items:x=x*y
    return x

IX=range(9)
def idx(i,j):return 3*i+j
def zeros(o):return [[o for _ in IX] for _ in IX]
def entry(i,j):return int(i==j)
def compute(p,fault=''):
    X=Poly(p,reduce(p,1,0,0))
    T=X-2
    z=Poly(p,reduce(p,0,1,0))
    d=Poly(p,reduce(p,0,0,1))
    o=0*X
    D=1+d
    E=1+T-d
    check(d*(T-d)==z**2 and D*E-z**2==1+T,'two-by-two block')
    if p==4:
        edges=[(0,1,z,z),(0,2,1-z,F(1,2)*(1+T)),(1,2,1-z,F(1,2)*(1+T))]
        x=[1+T,1+T,2*z]
    elif p==5:
        edges=[(0,1,z*z,1+o),(0,2,1-z*z,1+T)]
        x=[1+T,z*(1+T),z]
    else:
        edges=[(0,1,1+o,1+o)]
        x=[1+o,1+o,o]
    active=[(i,j) for i,j,_,_ in edges]
    # B=T*P. Complement annihilates the 22 diagonal and all unused pairs.
    B=zeros(o)
    B[8][8]=T
    for i,j in ((0,1),(0,2),(1,2)):
        l,r=idx(i,j),idx(j,i)
        if (i,j) in active:
            B[l][l]=d
            B[r][r]=T-d
            B[l][r]=B[r][l]=-z
        else:B[l][l]=B[r][r]=T
    if fault=='diagonal':B[8][8]+=1
    if fault=='sign':B[1][3]=z
    if fault=='kernel':x[0]+=1
    if fault=='exchange':B[1][3]=B[3][1]=z
    check(sum(B[i][i] for i in IX)==p*T,'trace')
    for i,j in product(IX,repeat=2):
        check(B[i][j]==B[j][i],('Hermitian',i,j))
        check(sum(B[i][k]*B[k][j] for k in IX)==T*B[i][j],('B^2=T B',i,j))
    # Kernel of the partial transpose on the first factor.
    for i,a in product(range(3),repeat=2):
        res=sum(B[idx(j,a)][idx(i,j)]*x[j] for j in range(3))
        check(res+entry(i,a)*x[i]==0,('kernel',i,a))
    check(sum(x[i]*B[idx(j,i)][idx(i,j)]*x[j] for i,j in product(range(3),repeat=2))
          ==-sum(q*q for q in x),'fixed detector response')
    # Compare a sum of weighted pure products to (I+B). No z, D or a
    # division is performed: a common nonzero factor is cleared first.
    A=zeros(o)
    common=D*mul(t[2] for t in edges)
    check(common!=0,'common denominator')
    desc=[]
    for j0,(i,j,a,b) in enumerate(edges):
        check(a*b==z*z,('tile diagonal',i,j))
        check(x[i]*a==z*x[j],('orthogonality',i,j))
        others=mul(e[2] for k,e in enumerate(edges) if j0!=k)
        # The four tensor entries have amplitudes q^m(-z/D)^h times
        # omega^m. The scalar weight is a, averaged over omega^3=1,
        # and q^2=D/a. At equal phase frequency m, multiplying by aD
        # gives a^(2-m) D^(1+m-h-h') (-z)^(h+h').
        cols=[(idx(i,i),0,0),(idx(i,j),1,0),(idx(j,i),1,1),(idx(j,j),2,1)]
        for (r,m,h),(s,k,g) in product(cols,repeat=2):
            if (m-k)%3:continue
            f=a**(2-m)*D**(1+m-h-g)*(-z)**(h+g)
            A[r][s]+=others*f
        if fault!='basis':
            A[idx(j,i)][idx(j,i)]+=others*a*(1+T)
        desc.append(dict(pair=[i,j],a=a.out(),b=b.out()))
    extra=[idx(i,j) for i,j in product(range(3),repeat=2) if
           (i!=j and tuple(sorted((i,j))) not in active) or (i==j==2 and p==6)]
    for i in extra:A[i][i]+=common*(1+T)
    if fault=='weight':A[0][0]+=common
    for i,j in product(IX,repeat=2):
        check(A[i][j]==common*(B[i][j]+entry(i,j)),('product entry',i,j))
    count=4*len(edges)+len(extra)
    check(count=={4:12,5:10,6:9}[p],'number of products')
    return dict(rank=p,terms=count,kernel=[s.out() for s in x],
          blocks=desc,extras=extra,scaled_diagonal=[B[i][i].out() for i in IX],
          slope=z.out(),d=d.out())
def run():
    safety()
    rays=[]
    n=0
    for p in (4,5,6):
        info=compute(p)
        rays.append(info)
        print('PASS rank',p,'trace p*T, Hermitian and 81 idempotence entries, 9 kernel equations,',
              'fixed detector,',info['terms'],'products and 81 reconstructed entries')
        for fault in ('diagonal','sign','kernel','exchange','basis','weight'):
            try:compute(p,fault)
            except ValueError as e:
                print('PASS rejected rank',p,fault,str(e))
                n+=1
            else:raise AssertionError(('fault passed',p,fault))
    check(n==18,'negative controls')
    content=dict(
       variables='T is desired finite cutoff. Entries [n,i,j,c] represent c*(T+2)^n*z^i*d^j.',
       positive='T >= r_p, z in (0,T/2] positive, d in [0,T/2] with d*(T-d)=z^2.',
       rules={'4':'2 z^2=(1-z)(1+T)','5':'(2+T) z^2=1+T','6':'z=1'},
       matrix='B=T*P. Diagonal as listed. Off diagonal is -z between ij and ji for active pairs.',
       products='For each block use weights a/3 over the 3 cube roots and (1+T)/(1+d) at ji. Extra basis weights 1+T. See TILTED.md.',
       rays=rays)
    b=(json.dumps(content,indent=2)+'\n').encode()
    if '--write' in sys.argv and not OUT.exists():
        with OUT.open('xb') as f:f.write(b)
    check(b==OUT.read_bytes(),'certificate changed')
    print('PASS symbolic family identities, 243 projection entries, 243 product entries, 18 negative controls')
if __name__=='__main__':run()
