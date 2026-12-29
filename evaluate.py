"""Independent exact evaluations of the real-coordinate synthesis.

No use of the assembler's bilinear, projection, determinant, character or
coefficient routines for the reference values. The products are evaluated
as 1D Laurent polynomials, the bordered determinants in Z[i,sqrt(2)].
This is a deterministic regression check and is not used to accept PSD.
"""
from itertools import permutations,combinations,product
from form import req,Form
Z=(0,0);O=(1,0)
def ga(x,y):return x[0]+y[0],x[1]+y[1]
def gm(x,y):return x[0]*y[0]-x[1]*y[1],x[0]*y[1]+x[1]*y[0]
def gc(x):return x[0],-x[1]
def gs(m,x):return m*x[0],m*x[1]
def gt(x):return sum(a*a for a in x)
def gsum(l):
    a=b=0
    for u,v in l:a+=u;b+=v
    return a,b
def rm(x,y):
    return ga(gm(x[0],y[0]),gs(2,gm(x[1],y[1]))),ga(gm(x[0],y[1]),gm(x[1],y[0]))
def rsum(xs):
    l=list(xs)
    return gsum(u for u,v in l),gsum(v for u,v in l)
def rc(x):return gc(x[0]),gc(x[1])
def idx(i,j):return 3*i+j
I=range(3);J=range(9)
def rev(i):return idx(i%3,i//3)
def turn(X):return [[X[rev(i)][rev(j)] for j in J] for i in J]
def trans(X):return [[X[3*(i//3)+j%3][3*(j//3)+i%3] for j in J] for i in J]
def mul(A,B):return [[gsum(gm(A[i][j],B[j][k]) for j in J) for k in J] for i in J]
T=13
def mat(seed,tr):
    def entry(i,j):
        u,v=sorted((i,j))
        a=(seed*(u+7)*(v+41)+7*u+v**2)%29-14
        b=(u**2*3+v**3+seed*u*v+seed+57)%43-21
        return a,b*((i<j)-(i>j))
    x=[[entry(i,j) for j in J] for i in J]
    x[8][8]=(tr-sum(x[i][i][0] for i in range(8)),0)
    return x
def charge(i):return (0,1,9)[i//3]+(0,1,9)[i%3]
def laurent(X,x,y,h=(0,0,0)):
    r={}
    z=[gs(x[i//3]*y[i%3],(O,(0,1),(-1,0),(0,-1))[(h[i//3]+h[i%3])%4]) for i in J]
    for i,j in product(J,repeat=2):
        d=charge(i)-charge(j)
        v=gm(gm(gc(z[i]),X[i][j]),z[j])
        r[d]=ga(r.get(d,Z),v)
    return r
def paired(X,x,y,u,v,h=(0,0,0)):
    vals=[]
    for A in [X,[[gc(a) for a in row] for row in X]]:
        p,q=laurent(A,x,y),laurent(A,u,v,h)
        g=gsum(gm(p[i],q[-i]) for i in p)
        req(g[1]==0,'non-real product')
        vals.append(g[0])
    return sum(vals)
def permpairs():
    for p in permutations(range(4)):
        if p[3]==3:continue
        yield p,(-1)**sum(x>y for x,y in combinations(p,2))
ps=list(permpairs())
def minor(A,D,b):
    total=[]
    for u,v in product([O,(0,1),(-1,0),(0,-1)],repeat=2):
        x=[(Z,g) if t==2 else (gs(2 if t==4 else t,g),Z)
           for g,t in zip((O,u,v),D)]
        C=[[rsum(rm(rm(rc(x[a]),x[e]),(A[idx(a,i)][idx(e,j)],Z))
             for a,e in product(I,repeat=2)) for j in I] for i in I]
        z=[(gs(c,r),gs(c,s)) for c,(r,s) in zip(b,x)]
        arr=[row+[a] for row,a in zip(C,z)]+[list(map(rc,z))+[(Z,Z)]]
        for p,sg in ps:
            a=((-sg,0),Z)
            for i,j in enumerate(p):a=rm(a,arr[i][j])
            total.append(a)
    (a,i),w=rsum(total)
    req(w==Z and i==0 and a%4==0,'phase integral')
    return a//4 # average * 2 in the test * 2 in Gram storage
def ref_mins(X,b,special):
    for d in product((0,1,2,4),repeat=3):
        if 4 not in d:continue
        if d==(0,0,4) and special:
            yield sum(c*c for c in b)*sum(minor(a,d,(0,0,1)) for a in [X,turn(X)])
        else:yield sum(minor(a,d,b) for a in [X,turn(X)])
def tests(X,b,fb,k):
    yield from ref_mins(X,b,fb and k in (3,4))
    e=[(1,0,0),(0,1,0),(0,0,1)]
    def simple(choices):
        for i,j in combinations(I,2):
            for p,c in choices:
                x=[0]*3;y=[0]*3
                x[i]=c;x[j]=p;y[i]=p*b[j];y[j]=-c*b[i]
                if fb or any(y):yield x,y,j
    def dots(x,v):
        a,d,g=[u*w for u,w in zip(b,x)]
        l,m,n=v
        return d*n-g*m,g*l-a*n,a*m-d*l
    first=list(permutations(e,2))
    a=first+[(x,y) for x,y,_ in simple([(1,1),(2,1),(1,2)] if fb else [(1,2),(1,1),(2,1)])]
    if fb:
        for x,y in first:
            for j,(u,v) in enumerate(a):
                yield paired(X,x,y,u,v)*(sum(t*t for t in b) if j<6 else 1)
    else:
        for (x,y),(u,v) in combinations(a,2):yield paired(X,x,y,u,v)
        for u,v,w in product((1,2,4),(1,2,4),(-1,0,1)):
            x=(2,u,v);y=dots(x,(w,1,-1))
            if any(y):a.append((x,y))
        for x,y in a:yield paired(X,x,y,y,x)
    if k==5:return
    for x,y,j in simple([(1,1),(1,2),(2,1),(1,4),(4,1)]):
        for h in (1,2):
            z=[0]*3;z[j]=h
            yield paired(X,x,y,x,y,z)
    for u,c in product(e[:2]+[(1,1,0)],(1,2)):
        x=u[:2]+(c,)
        for v in e+[(1,0,1),(1,0,-1),(0,1,1),(0,1,-1)]:
            if fb and u==v:y=(-c*b[0]*u[1],c*b[0]*u[0],0)
            else:y=dots(x,v)
            if not fb and not any(y):continue
            for h in [(0,0,2),(0,2,0),(0,2,2),(0,0,1)]:yield paired(X,x,y,x,y,h)
def ref(X,Q,b,f):
    def at(key,sec):
        if key[0]=='tau':return T,0
        label,i,j=key
        x=(X if label=='X' else Q)[i][j]
        if charge(i)==charge(j):
            return x if sec==(0,0,0) else (x[1],0)
        return x if charge(i)>charge(j) else gc(x)
    def value(term):
        s,a,b=term
        u,v=at(a,s),at(b,s)
        return (1 if a==b else 2)*(u[0]*v[0]+(0 if s in [(0,0,0),(9,9,9)] else u[1]*v[1]))
    vals=list(map(value,f.r))
    def ev(m):return sum(vals[j]*x for j,x in m.items())
    XQ=mul(X,Q)
    req(ev(f.objective)==2*(T*T*f.ell-10**24*sum(XQ[i][i][0] for i in J)),'objective')
    req(ev(f.purity)==-2*sum(gt(x) for l in X for x in l),'purity')
    req(ev(f.z2)==2*T*T,'tau')
    Q2=mul(Q,Q);QX=mul(Q,X)
    ps=[(i,j) for i,j in product(J,repeat=2) if charge(i)==charge(j)]
    ids=[2*(Q2[i][j][0]-T*Q[i][j][0]) for i,j in ps]
    ids+=[2*(XQ[i][j][0]-QX[i][j][0]) for i,j in ps if i!=j]
    req(ids==list(map(ev,f.ident)),'identities')
    def defect(A,i,j):
        t=lambda i:sum(A[3*i+j][3*i+j][0] for j in I)
        return t(i)*t(j)-sum(gt(A[3*i+r][3*j+s]) for r,s in product(I,repeat=2))
    req([2*(defect(X,i,j)+defect(turn(X),i,j)) for i,j in product(I,repeat=2)]
        ==list(map(ev,f.defects)),'defects')
    a=f.d;Y=trans(X)
    y=[gsum(gs(b[i],row[4*i]) for i in I) for row in Y]
    for lo,hi in [(76,99),(f.fiber,f.fiber)]:
        w=gsum(gs(b[i],y[4*i]) for i in I)
        q=-a*a*sum(map(gt,y))+(lo+hi)*a*T*w[0]-lo*hi*T*T*sum(t*t for t in b)
        req(w[1]==0 and ev(f.spectral(b,lo,hi))==2*q,'spectral')
    count=0
    for fb in [False,True]:
        for i,(want,get) in enumerate(zip(tests(X,b,fb,f.k),map(ev,f.tests(b,fb)),strict=True)):
            req(want==get,(b,fb,'test',i,want,get))
            count+=1
    print('PASS exact direct evaluation k',f.k,'b',b,'objective identities purity spectral defects and',count,'tests',flush=True)
if __name__=='__main__':
    for k in (3,4,5):
        f=Form(k)
        for seed,b in enumerate(((9,5,2),(1,0,0),(4,4,0)),1):
            ref(mat(seed,T),mat(seed+12,k*T),b,f)
