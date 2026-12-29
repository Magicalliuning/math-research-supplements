"""Algebraic check for the sharp tangent radii. No SDP or archived multipliers.
At each r, check the Sep residual by an LDL decomposition over Q[r] and a
seven-phase product twirl. Sharpness uses a pure positive test on that ball.
"""
from copy import deepcopy
from itertools import product
from fractions import Fraction as F
from pathlib import Path
import json,sys
from products import Field
from tangent import plus,scale,total,interval,require,projections,identity,partial

ROOT=Path(__file__).resolve().parents[1]
O=(1,)
I=range(3)
J=range(9)
def sub(a,b):return plus(a,scale(-1,b))
def mag(K,u):
    if not u:return ()
    if K.positive(u):return u
    require(K.positive(scale(-1,u)),'unresolved sign')
    return scale(-1,u)
def bounds(K,u):
    lo,hi=interval(u,K.L,K.H)
    D=10**16
    return [lo*D//1,-((-hi)*D//1),D]
def sqrt_bounds(K,u):
    from math import isqrt
    lo,hi=interval(u,K.L,K.H)
    require(0<lo<=hi,'squared radius')
    D=10**16
    i=isqrt(lo*D*D//1)
    j=isqrt(hi*D*D//1)+1
    require(i*i<=lo*D*D<=hi*D*D<j*j,'square bracket')
    return [i,j,D]

def matrices(p):
    K=Field(p)
    v=[K.red(x) for x in K.probe]
    n=total(K.prod(x,x) for x in v)
    w=[v[i//3] if i%4==0 else () for i in J]
    P=projections(p)
    A=[[K.red((identity(i,j),F(P[i][j],2))) for j in J] for i in J]
    W=partial([[K.prod(w[i],w[j],K.inverse(n)) for j in J] for i in J])
    return K,n,A,W

def build(p):
    K,n,A,W=matrices(p)
    other=1 if p==6 else 2
    d=K.prod(K.probe[0],K.probe[other])
    R=K.prod(n,K.inverse(sub(n,d)))
    s=K.prod(R,K.inverse((9,p)))
    B=[[sub(A[i][j],K.prod(R,sub((1,) if i==j else (),W[i][j]))) for j in J] for i in J]
    C=[[B[3*i+j][3*j+i] for j in I] for i in I]
    cols=[]
    for k in (2,1):
        u=C[k][k]
        if u:
            vec=[K.prod(C[i][k],K.inverse(u)) for i in I]
            C=[[sub(C[i][j],K.prod(u,vec[i],vec[j])) for j in I] for i in I]
            cols.append((u,vec))
    require(all(not x for row in C for x in row),'LDL remainder')
    fill=[]
    for i,j in product(I,repeat=2):
        if i==j:continue
        q=sub(B[3*i+j][3*i+j],total(K.prod(u,mag(K,K.prod(v[i],v[j]))) for u,v in cols))
        if q:fill.append([i,j,K.write(q)])
    return dict(p=p,root=list(K.g),isolation=[str(K.L),str(K.H)],pair=[0,other],normal=K.write(n),
      cone=K.write(R),cone_bounds=bounds(K,R),state_step=K.write(s),
      state_radius_squared=K.write(K.prod((F(8,9),),s,s)),
      state_radius_bounds=sqrt_bounds(K,K.prod((F(8,9),),s,s)),
      phases=[0,1,3],columns=[[K.write(q),[K.write(z) for z in v]] for q,v in cols],fill=fill)

def test(item,verbose=False):
    p=item['p']
    require(type(p)==int and p in (4,5,6),'rank')
    K,n,A,W=matrices(p)
    require(item['root']==list(K.g) and item['isolation']==[str(K.L),str(K.H)] and
        interval(K.g,K.L,K.L)[1]<=0<=interval(K.g,K.H,K.H)[0] and
        interval(tuple(i*K.g[i] for i in range(1,len(K.g))),K.L,K.H)[0]>0,'simple root')
    require(K.read(item['normal'])==n and K.positive(n),'mass')
    R=K.read(item['cone'])
    s=K.read(item['state_step'])
    sq=K.read(item['state_radius_squared'])
    require(K.positive(R) and K.positive(s) and K.prod(s,(9,p))==R,'scale')
    require(sq==K.prod((F(8,9),),s,s),'squared slice radius')
    require(item['cone_bounds']==bounds(K,R) and item['state_radius_bounds']==sqrt_bounds(K,sq),'radius bounds')
    require(total(W[i][i] for i in J)==O and
            total(K.prod(W[i][j],W[j][i]) for i,j in product(J,repeat=2))==O,'unit normal')
    require(not total(K.prod(W[i][j],A[j][i]) for i,j in product(J,repeat=2)),'support')
    a,b=item['pair']
    require(type(a)==type(b)==int and a in I and b in I and a<b,'edge pair')
    edge=(3*a+b,3*b+a)
    def val(H):return scale(F(1,2),total(H[i][j] for i,j in product(edge,repeat=2)))
    slope=sub(O,val(W))
    require(val(A)==O and K.positive(slope) and K.prod(R,slope)==O,'upper obstruction')
    ph=item['phases']
    require(len(ph)==3 and all(type(t)==int and 0<=t<7 for t in ph),'frequencies')
    require(len({(ph[i]+ph[j])%7 for i in I for j in I if i<=j})==6,'phase collision')
    M=[[() for j in J] for i in J]
    for w,raw in item['columns']:
        u=K.read(w)
        v=[K.read(x) for x in raw]
        require(len(v)==3 and any(v) and K.positive(u),'column')
        # Averaged products of the local factors sqrt(abs(v_i)) and
        # sign(v_i)*sqrt(abs(v_i)), with phase z^ph_i on both sides.
        for i,j,k,l in product(I,repeat=4):
            if (ph[i]+ph[j]-ph[k]-ph[l])%7:continue
            require((k,l) in [(i,j),(j,i)],'phase collision')
            t=K.prod(v[i],v[j])
            if (i,j)==(k,l):t=mag(K,t)
            m,h=3*i+j,3*k+l
            M[m][h]=plus(M[m][h],K.prod(u,t))
    for i,j,raw in item['fill']:
        u=K.read(raw)
        require(type(i)==type(j)==int and i in I and j in I and i!=j and K.positive(u),'basis weight')
        m=3*i+j
        M[m][m]=plus(M[m][m],u)
    for i,j in product(J,repeat=2):
        target=sub(A[i][j],K.prod(R,sub(O if i==j else (),W[i][j])))
        require(M[i][j]==target,('residual entry',i,j))
    require(not val(M),'edge equality')
    if verbose:
        print('PASS p',p,'cone radius',K.write(R),'bracket',item['cone_bounds'],
            'slice radius bracket',item['state_radius_bounds'],'columns',len(item['columns']),
            'extra basis terms',len(item['fill']),'upper pair',edge,'81 residual entries')
def run():
    rays=[build(p) for p in (4,5,6)]
    data=dict(description='Maximum inner tangent balls at A=I+rP and rho=A/(9+pr), on the singular orbit.',
       format='Ascending rational coefficients in Q[r] mod root. Brackets are [lo,hi,denominator].',
       identity='Columns and fill sum to A-cone*(I-W). W is the trace-one partially transposed kernel projector.',
       column='[weight,v]. For seven roots z, x_i=sqrt(abs(v_i))*z^phases_i, y_i=sign(v_i)*x_i, mean of product kets.',
       fill='[i,j,weight] for the computational basis projector ij.',
       pair='Sharpness test is the projector on the normalized symmetric superposition of this pair and its swap.',
       rays=rays)
    out=(json.dumps(data,ensure_ascii=True,indent=2)+'\n').encode()
    path=ROOT/'certificates'/'contact.json'
    if '--write' in sys.argv and not path.exists():
        path.parent.mkdir(exist_ok=True)
        with path.open('xb') as f:f.write(out)
    raw=path.read_bytes()
    require(out==raw,'different certificate')
    got=json.loads(raw)
    for x in got['rays']:
        test(x,True)
        for key in ['edge','radius','mean','weight','term','slice','bracket']:
            c=deepcopy(x)
            if key=='edge':c['pair']=[1,2] if x['p']==6 else [0,1]
            elif key=='radius':c['cone']=['1']
            elif key=='mean':c['phases']=[0,1,2]
            elif key=='weight':c['columns'][0][0]=['-1']
            elif key=='term':c['fill'].pop()
            elif key=='slice':c['state_radius_squared']=['1']
            else:c['state_radius_bounds'][0]+=1
            try:test(c)
            except ValueError as e:print('PASS rejected p',c['p'],key,str(e))
            else:raise AssertionError(('accepted fault',c['p'],key))
    print('PASS 3 sharp radii, 243 residual entries, 21 negative controls')
if __name__=='__main__':run()
