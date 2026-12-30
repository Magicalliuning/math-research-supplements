"""Exact local 2x3 certificate for zeta_6.
Averaging directions are used to *generate* integer tables. Correctness
needs just positivity of each local term and the final finite identity.
"""
from itertools import product,combinations_with_replacement,permutations
from fractions import Fraction as F
from math import lcm
from form import req,cross,dot
I=range(3)
K=range(2)
G=list(combinations_with_replacement(I,3))
X=list(product(I,repeat=2))[:-1]
pts=[(0,0,1,1),(0,3,4,5),(2,3,6,7),(4,4,7,9)]
def moments(s):
    a,b,c,d=s
    v=[F(x*x,d*d) for x in s[:3]]
    return [F(1),sum(i**2 for i in v),sum(i**3 for i in v),sum(i**4 for i in v),sum(i**2 for i in v)**2]
def solve():
    t=[1,F(1,2),F(3,10),F(1,5),F(4,15)]
    m=[list(row)+[q] for row,q in zip(zip(*map(moments,pts)),t)]
    for i in range(4):
        m[i]=[x/m[i][i] for x in m[i]]
        for j in range(5):
            if i!=j:m[j]=[v-u*m[j][i] for u,v in zip(m[i],m[j])]
    req(not any(m[4]),'design dependency')
    return [row[-1] for row in m[:4]]
def ortho(n,d):
    for v in product(range(-d,d+1),repeat=3):
        if dot(v,n) or dot(v,v)!=d*d:continue
        w=cross(n,v)
        if any(x%d for x in w):continue
        return v,tuple(x//d for x in w)
    raise ValueError(n)
def e(a,b,c):
    return (b-a)*(c-a)*(c-b)//2
def Xc(x,r,s):
    return int(X[x]==(r,s))-int(r==s==2 and X[x][0]==X[x][1])
def design():
    L=[]
    for (*n,d),w in zip(pts,solve(),strict=True):
        V=sorted(set(permutations(n)))
        for p in V:
            U=ortho(p,d)
            req(cross(*U)==tuple(d*x for x in p),'orientation')
            H=[[sum(U[i][a]*U[j][b]*U[k][c] for a,b,c in set(permutations(g))) for g in G]
                  for i,j,k in combinations_with_replacement(K,3)]
            Z=[[d*sum(Xc(x,a,b)*U[i][a]*p[b] for a,b in product(I,repeat=2))
                  for x in range(8)] for i in K]
            Y=[[d*sum(Xc(x,a,b)*U[i][b]*p[a] for a,b in product(I,repeat=2))
                  for x in range(8)] for i in K]
            L.append((w/(len(V)*d**8),U,H,Z,Y))
    den=lcm(*(a[0].denominator for a in L))
    return den,[(int(w*den),*a) for w,*a in L]
if __name__=='__main__':
    print(solve(),design()[0],[p[0] for p in design()[1]])

def charge(p):
    if p<10:return tuple(G[p].count(a) for a in I)
    r,s=X[p-10];return tuple(1+int(a==r)-int(a==s) for a in I)
def active(i,j,p,q):
    return all(x+int(a==j)==y+int(a==i) for a,x,y in zip(I,charge(p),charge(q)))
def local(H,Z,Y,i,j,p,q):
    if p<10 and q<10:
        def f(i,j):return sum(H[i+k+l][p]*H[j+k+l][q] for k,l in product(K,repeat=2))
        return (-46*f(i,j)+58*(i==j)*(f(0,0)+f(1,1)),0,0)
    if p>=10 and q<10:return local(H,Z,Y,j,i,q,p)
    if p<10:
        return (-40*(1-2*j)*sum(H[i+k+1-j][p]*Z[k][q-10] for k in K),0,0)
    a=p-10;b=q-10
    zz=Z[i][a]*Z[j][b];zs=(i==j)*sum(Z[k][a]*Z[k][b] for k in K)
    yy=(i==j)*sum(Y[k][a]*Y[k][b] for k in K)
    return (23*zz-13*zs,37*zz+10*zs+3*yy,36*(zs-zz))
def D2(i,j,k,p):
    if p<10:return 2*int(G[p]==tuple(sorted((i,j,k))))
    return sum(e(t,i,j)*Xc(p-10,k,t)+e(t,i,k)*Xc(p-10,j,t) for t in I)
def target(i,j,p,q):
    h=sum(D2(i,a,b,p)*D2(j,a,b,q) for a,b in product(I,repeat=2))
    ht=(i==j)*sum(D2(t,a,b,p)*D2(t,a,b,q) for t,a,b in product(I,repeat=3))
    if p<10 or q<10:
        return (-8*h+12*ht*(p<10 and q<10),0,0)
    p-=10;q-=10
    d=(i==j)*sum(Xc(p,a,b)*Xc(q,a,b) for a,b in product(I,repeat=2))
    s=sum(Xc(p,i,a)*Xc(q,j,a) for a in I)
    c=sum(Xc(p,a,j)*Xc(q,a,i) for a in I)
    return (-8*h+24*d-27*c,12*d+27*s,4*ht-24*s-12*c)
def check():
    d,L=design()
    count=0
    sums=[0,0,0]
    req(all(w>0 for w,*_ in L),'weights')
    for i,j,p,q in product(I,I,range(18),range(18)):
        y=[0,0,0]
        if active(i,j,p,q):
            count+=1
            for w,U,H,Z,Y in L:
                for a,b in product(K,repeat=2):
                    u=4*w*U[a][i]*U[b][j]
                    for m,v in enumerate(local(H,Z,Y,a,b,p,q)):y[m]+=u*v
        t=target(i,j,p,q)
        req(y==[d*v for v in t],('identity',i,j,p,q,y,t))
        for m,v in enumerate(t):sums[m]+=int(v!=0)
    print('PASS discrete three-plane identity: denominator',d,'directions',len(L),
        'terms',18*18*9,'phase survivors',count,'nonzero L,R,N',sums)
if __name__=='__main__':check()

