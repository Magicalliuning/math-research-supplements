"""Construct integer lower envelopes for the planar three-copy quadratic lens.
All numerical work uses integers. The independent replay is lens_verify.py.
"""
import sys, json, math
from collections import Counter
from fractions import Fraction as F
from pathlib import Path
S=10**8
R4=S*2//5
D=S//5

def ceil(x,y):
    return -((-x)//y)
def up(x):
    return math.isqrt(x-1)+1 if x else 0

def qok(a,w,l,h):
    # [2(.1-.7a)+(4a-2w)s+(1-3a)s²] >= 0
    L=math.isqrt(l*S)
    H=up(h*S)
    A=S-3*a; B=2*a-w; C=(S-7*a)//5
    if A>0 and L*A<=-B*S<=H*A:
        return A*C>=B*B
    return min(A*t*t+2*B*t*S+C*S*S for t in (L,H))>=0

def rule(al,ah,du):
    arcs=[]
    for l in range(0,S*26//100,du):
        h=min(l+du,S*26//100)
        for v in reversed(range(1,36)):
            w=v*S//100
            if (20*w*w*S<=al*((2*S+6*al)*S+5*(2*S-3*al)*l)
                    or qok(ah,w,l,h)): break
        else: return None
        if arcs and arcs[-1][2]==w: arcs[-1][1]=h
        else: arcs.append([l,h,w])
    return arcs

def env(bl,bh,r,arcs):
    umax=D+ceil((R4-r)*S,bl) if bl else D
    assert umax<=26*S//100
    tr=[]
    for u,v,w in arcs:
        if u>=umax: break
        tr.append((u,min(v,umax),w))
    def cap(l,h):
        if h<0: return 0
        el=R4+bl//5-2*h
        eh=R4+ceil(bh,5)-2*l
        z=0
        for u,v,w in tr:
            # bh s²+2w s≥ el, bl s²−2w s ≤eh
            dl=w*w+bh*el
            dh=w*w+bl*eh
            if dh<0:continue
            left=(max(0,math.isqrt(max(0,dl))-w)*S//bh if bh else 0)
            if bl:
                q=up(dh)
                left=max(left,(w-q)*S//bl)
                right=ceil((w+q)*S,bl)
            else:
                left=max(left,(-eh*S)//(2*w))
                right=S
            d=max(0,min(v,ceil(right*right,S))-max(u,left*left//S))
            z+=ceil(bh*d,w)
        return z
    return cap

def caps(al,ah,r,m,n,arcs):
    hp=env(S-ah,S-al,r,arcs)
    hm=env(al,ah,r,[(0,26*S//100,35*S//100)])
    L=[(j*r)//(m*n) for j in range(-m*n,m*n+1)]
    H=[ceil(j*r,m*n) for j in range(-m*n,m*n+1)]
    g=[math.isqrt(D*S+min((R4+l)*S*S//ah,(R4-h)*S*S//(S-al))) for l,h in zip(L,H)]
    h=[hp(-H[j+1],-L[j])+hm(L[j],H[j+1]) for j in range(2*m*n)]
    b=[g[j]-max(h[max(0,j-1):j+1]) for j in range(0,2*m*n+1,n)]
    # Lower chord across every microcell.
    over=[0]*(2*m+1)
    for i in range(2*m):
        e=0
        for k in range(n+1):
            j=i*n+k
            e=max(e,ceil((n-k)*b[i]+k*b[i+1],n)-g[j]+max(h[max(0,j-1):j+1]))
        over[i]=max(e,over[i]); over[i+1]=max(e,over[i+1])
    return [v-t for v,t in zip(b,over)]

def mass(al,ah,r):
    w=F(2,3)
    for bl,bh in ((al,ah),(S-ah,S-al)):
        # subtract the guaranteed minimum consumed by each tail
        u=D+(R4-r)*S//bh
        w-=F(2*bl*u*math.isqrt(u*S),S**3)
    return ceil(w.numerator*S,w.denominator)

def solve(b,need,limit=5000):
    """Integer tableau B^{-1} times a positive common denominator."""
    N=len(b)
    M=N//2
    # Column weights in 1/S. Objective scaled by four grid units.
    letters=[(i,j,3*M-i-j) for i in range(1,M+1)
             for j in range(i,2*M) if j<=3*M-i-j<2*M]
    cols=[list(Counter(xs).items()) for xs in letters]+[[(i,1) for i in range(N)]]
    costs=[12]*len(letters)+[9*M]
    m=len(cols)
    U=[[int(i==j) for i in range(N)] for j in range(N)]
    basis=list(range(m,m+N))
    y=[0]*N
    d=1
    z=0
    seen=set()
    bland=False
    for step in range(limit):
        if z>=d*need:
            sol={j:b[i]//d for i,j in enumerate(basis) if j<m and b[i]//d}
            value=sum(costs[j]*w for j,w in sol.items())
            if value>=need:break
        key=tuple(sorted(basis))
        if key in seen:bland=True
        else:seen.add(key)
        record=0
        J=None
        for j,(i,k,l) in enumerate(letters):
            v=12*d-y[i]-y[k]-y[l]
            if v>record:
                record,J=v,j
                if bland:break
        if not (bland and J is not None):
            v=9*M*d-sum(y)
            if v>record:record,J=v,m-1
        if not (bland and J is not None):
            for i,w in enumerate(y):
                if -w>record:
                    record,J=-w,m+i
                    if bland:break
        if J is None:
            sol={j:b[i]//d for i,j in enumerate(basis) if j<m and b[i]//d}
            value=sum(costs[j]*w for j,w in sol.items())
            break
        col=cols[J] if J<m else [(J-m,1)]
        v=[sum(a*row[i] for i,a in col) for row in U]
        p=None
        for i,w in enumerate(v):
            if w>0 and (p is None or b[i]*v[p]<b[p]*w or
                (b[i]*v[p]==b[p]*w and basis[i]<basis[p])):p=i
        if p is None:raise ValueError('unbounded')
        old=U[p]
        r=v[p]
        z=(r*z+record*b[p])//d
        y=[(r*x+record*t)//d for x,t in zip(y,old)]
        for i,w in enumerate(v):
            if i==p or (not w and r==d):continue
            U[i]=[(r*x-w*t)//d for x,t in zip(U[i],old)]
            b[i]=(r*b[i]-w*b[p])//d
        basis[p]=J
        d=r
    else:raise ValueError('limit')
    c=sol.pop(m-1,0)
    return value,c,[[i-M,j-M,k-M,w] for key,w in sorted(sol.items())
                      for i,j,k in [letters[key]]],step

def plan(al,ah,r,m=24,n=16,du=S//100,debug=False):
    arcs=rule(al,ah,du)
    if arcs is None: return None
    b=caps(al,ah,r,m,n,arcs)
    if min(b)<=0:return None
    need=ceil(m*4*mass(al,ah,r)*S,r)
    value,c,tri,steps=solve(b.copy(),need+4*m*20000)
    if debug:
        print(al,ah,'R',r,'M',m,'arcs',len(arcs),'minimum',min(b),'c',c,'steps',steps,'margin',(value-need)//(4*m),'tri',len(tri))
    if c>2000 and value>=need+9*m*2000:
        return dict(al=al,ah=ah,r=r,M=m,N=n,width=arcs,base=c-2000,tri=tri)

if __name__=='__main__':
    rows=[]
    for j in range(50):
        a=j*S//100
        r=40000000 if j<33 else 39000000 if j<40 else 38000000 if j<46 else 37500000
        row=plan(a,a+S//100,r,24,16,debug=True)
        if not row: raise ValueError(('no plan',j))
        rows.append(row)
    with Path(sys.argv[1]).open('x') as out:
        for row in rows: print(json.dumps(row,separators=(',',':')),file=out)
    print('DONE',len(rows),'total triples',sum(len(row['tri']) for row in rows))
