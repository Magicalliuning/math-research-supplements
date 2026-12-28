"""Independent algebraic check of the explicit supporting matrices for the three rays.
Integer coefficient vectors are low order first. The only field divisions in the code
are Fraction or exact integer divisions. This uses no source or data from Zenodo.
"""
from fractions import Fraction as F
from functools import lru_cache
from collections import Counter
from pathlib import Path
import itertools,sys,json
ROOT=Path(__file__).resolve().parents[1]
I=range(9)
def require(v,msg):
    if not v:raise ValueError(msg)
def clean(a):
    a=list(a)
    while a and a[-1]==0:a.pop()
    return tuple(a)
def plus(a,b):
    return clean(x+y for x,y in itertools.zip_longest(a,b,fillvalue=0))
def scale(c,a):
    return clean(c*x for x in a)
def mul(a,b):
    v=[0]*(len(a)+len(b))
    for i,x in enumerate(a):
        for j,y in enumerate(b):
            v[i+j]+=x*y
    return clean(v)
def total(v):
    a=()
    for b in v:a=plus(a,b)
    return a
def divmod_poly(a,g):
    q=[0]*max(0,len(a)+1-len(g))
    while len(a)>=len(g):
        k=len(a)-len(g)
        q[k]=F(a[-1],g[-1])
        a=plus(a,scale(-q[k],(0,)*k+g))
    return clean(q),a
def interval(a,L,H):
    low=high=F(0)
    for v in reversed(a):
        products=[l*h for l in (L,H) for h in (low,high)]
        low,high=min(products)+v,max(products)+v
    return low,high
def identity(i,j):
    return int(i==j)
def projections(p):
    # span of symmetric ij, with the extra diagonal convention ii = |ii>
    pairs=[(0,0),(1,1),(0,1),(0,2),(1,2)][:9-p]
    twiceQ=[[0]*9 for _ in I]
    for i,j in pairs:
        if i==j:twiceQ[3*i+i][3*i+i]+=2
        else:
            for a,b in itertools.product((3*i+j,3*j+i),repeat=2):twiceQ[a][b]+=1
    return [[2*identity(i,j)-twiceQ[i][j] for j in I] for i in I]
def partial(A):
    return [[A[3*(j//3)+i%3][3*(i//3)+j%3] for j in I] for i in I]
def entries(p):
    if p==4:
        return (-2,-1,2),128077640640441513745,128077640640441513746,[(1,1),(1,1),(0,1)]
    if p==5:
        return (-4,-4,2,1),170927535943692283922,170927535943692283923,[(2,2),(0,1,1),(0,1)]
    if p==6:
        return (-2,1),2*10**20,2*10**20,[(1,),(1,),()]
    raise ValueError('rank')
def verify(p,P,s,show=True):
    g,l,h,coords=entries(p)
    L,H=F(l,10**20),F(h,10**20)
    require(1<L<=H<=2 and interval(g,L,L)[1]<=0<=interval(g,H,H)[0],'isolating interval')
    require(interval(tuple(i*g[i] for i in range(1,len(g))),L,H)[0]>0,'simple root')
    require(len(P)==len(P[0])==9 and all(len(row)==9 and all(type(x)==int for x in row) for row in P),'integer matrix')
    require(all(P[i][j]==P[j][i] and sum(P[i][k]*P[k][j] for k in I)==2*P[i][j] for i in I for j in I),'orthogonal projector')
    require(sum(P[i][i] for i in I)==2*p,'rank')
    T=partial(P)
    require(partial(T)==P,'PT involutive')
    B=[[clean((2*identity(i,j),T[i][j])) for j in I] for i in I]
    def rem(a):return divmod_poly(a,g)[1]
    v=[s[i//3] if i%4==0 else () for i in I]
    norm=total(mul(x,x) for x in v)
    require(interval(norm,L,H)[0]>0,'nonzero')
    quot=[]
    for i in I:
        value=total(mul(B[i][j],v[j]) for j in I)
        q,r=divmod_poly(value,g)
        require(not r,'not a kernel vector')
        quot.append(list(map(str,q)))
    # This unnormalised coefficient is twice <d|P^Gamma|d>.
    slope=total(scale(T[i][j],mul(v[i],v[j])) for i in I for j in I)
    require(not rem(plus(mul((0,1),slope),scale(2,norm))),'crossing slope')
    require(interval(slope,L,H)[1]<0,'strict crossing')
    @lru_cache(None)
    def det(rows,cols):
        if not rows:return (1,)
        return rem(total(scale((-1)**i,mul(B[rows[0]][j],det(rows[1:],cols[:i]+cols[i+1:])))
                         for i,j in enumerate(cols) if B[rows[0]][j]))
    counts=[]
    for n in range(1,10):
        count=Counter()
        for indices in itertools.combinations(I,n):
            a=det(indices,indices)
            if not a:count['zero']+=1
            else:
                require(interval(a,L,H)[0]>0,('principal minor',indices,a))
                count['positive']+=1
        counts.append([count['positive'],count['zero']])
    require(counts[-1]==[0,1] and counts[-2][0]>0,'rank at endpoint')
    if show:print('PASS p',p,'rank(P)',p,'rank((I+rP)^Gamma) 8; 511 exact principal minors [+ ,0]',
                   counts,'; witness value (1-t/r)/(9+p*t)')
    return dict(p=p,twice_P=P,root_polynomial=list(g),interval=[str(L),str(H)],
                diagonal_coordinates=list(map(list,s)),norm_squared=list(norm),twice_unnormalized_slope=list(slope),
                kernel_quotients=quot,principal_minors_positive_zero=counts)
def main():
    data=[]
    for p in (4,5,6):
        P=projections(p)
        s=entries(p)[3]
        data.append(verify(p,P,s))
        wrong=[r.copy() for r in P]
        wrong[0][0]+=1
        for label,A,x in [('altered P',wrong,s),('altered probe',P,[plus(s[0],(1,)),*s[1:]])]:
            try:verify(p,A,x,False)
            except ValueError as e:print('PASS rejected',p,label,str(e))
            else:raise ValueError('accepted '+label)
    out=(json.dumps({'order':'ij = 3*i+j; polynomial coefficients in ascending powers of r',
             'witness':'W=partial_transpose(|d><d|)/<d|d>, d=sum_i s_i(r)|ii>',
             'formula':'tr(W*(I+t*P)/(9+p*t))=(1-t/r)/(9+p*t)','rays':data},
             indent=2,ensure_ascii=True)+'\n').encode()
    q=ROOT/'certificates'/'tangent.json'
    if '--write' in sys.argv and not q.exists():
        q.parent.mkdir(exist_ok=True)
        with q.open('xb') as f:f.write(out)
    require(q.read_bytes()==out,'different tangent data')
    print('PASS all three exact tangencies and six negative controls, 1533 principal minors')
if __name__=='__main__':main()
