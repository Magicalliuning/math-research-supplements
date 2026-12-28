"""Wave 2: independent real-coordinate synthesis from specified inequalities.
The only input from the external certificate is the integer multipliers.
All forms store twice the usual symmetric Gram matrix (upper triangle).
"""
from collections import defaultdict
from itertools import product, combinations, permutations
from functools import lru_cache
I=range(3)
J=range(9)
basis=[(1,0,0),(0,1,0),(0,0,1)]
def req(b,msg):
    if not b: raise ValueError(msg)
def dot(u,v):
    return sum(a*b for a,b in zip(u,v,strict=True))
def add(a,b):
    return tuple(x+y for x,y in zip(a,b,strict=True))
def mul(a,c):
    return tuple(x*c for x in a)
def vec(i,j,ci,cj):
    return add(mul(basis[i],ci),mul(basis[j],cj))
def cross(x,y):
    return tuple(x[(a+1)%3]*y[(a+2)%3]-x[(a+2)%3]*y[(a+1)%3] for a in I)
def outer(x,y):
    return tuple(a*b for a in x for b in y)
def chi(r,s):
    return tuple(int(r//3==i)+int(r%3==i)-int(s//3==i)-int(s%3==i) for i in I)
def charge(c):
    return max(c,mul(c,-1))
O=(0,0,0)
IM=(9,9,9)
same=[(i,j) for i in J for j in J if chi(i,j)==O]
dirs=[(i,j) for i,j in same if i!=j]
all_diff=sorted({charge(chi(i,j)) for i,j in combinations(J,2)}-{O})
sectors=[O,IM]+all_diff
pairs=list(product(J,repeat=2))
triples=[d for d in product((0,1,2,4),repeat=3) if max(d)==4]
perm=list(permutations(I))
def parity(t):return 1 if (t[1]-t[0])%3==1 else -1

class Form:
    def __init__(self,k):
        self.k=k
        self.d=100 if k==5 else 1000
        self.ell={5:178077,4:158500,3:150000}[k]*10**19
        self.fiber={5:94,4:920,3:900}[k]
        coord={s:[] for s in sectors}
        coord[O].append(('tau',0,0))
        # Use the trace to eliminate two different diagonal entries.
        last={'X':0,'Q':4}
        for name in ('X','Q'):
            for i in J:
                if i!=last[name]:coord[O].append((name,i,i))
            for i,j in combinations(J,2):
                c=charge(chi(i,j))
                coord[c].append((name,i,j))
                if c==O:coord[IM].append((name,i,j))
        self.dim=[len(coord[s]) for s in sectors]
        req(self.dim[:2]==[23,6] and sum(self.dim[2:])*2==132,'basis')
        self.blocks=[];ix={};self.r=[];self.h=[]
        for sec in sectors:
            lo=len(self.h)
            for a in coord[sec]:
                for b in coord[sec]:
                    i,j=coord[sec].index(a),coord[sec].index(b)
                    if i<=j:
                        ix[sec,a,b]=ix[sec,b,a]=len(self.h)
                        self.h.append(2 if i==j else 1)
                        self.r.append((sec,a,b))
            self.blocks.append((lo,len(self.h),len(coord[sec])))
        req(len(self.h)==744,'Gram dimension')
        # A real linear form is represented by a list of (index, coefficient) pairs.
        # A complex entry has separate real and imaginary parts.
        self.tau=[(('tau',0,0),1)]
        self.x={};self.q={}
        for name,A in [('X',self.x),('Q',self.q)]:
            for i,j in pairs:
                u=(name,min(i,j),max(i,j))
                if i==j:
                    if i==last[name]:
                        re=[(self.tau[0][0],1 if name=='X' else k)]+[
                             ((name,a,a),-1) for a in J if a!=i]
                    else:re=[(u,1)]
                    A[i,j]=(O,re,[])
                else:A[i,j]=(chi(i,j),[(u,1)],[(u,1 if i<j else -1)])
        self.z=(O,self.tau,[])
        self.pt={(i,j):self.x[i-i%3+j%3,j-j%3+i%3] for i,j in pairs}
        self.ix=ix
        self.z2={}
        self.times(self.z2,self.z,self.z,1)
        self.ident=[]
        for i,j in same:
            e={}
            for m in J:self.times(e,self.q[i,m],self.q[m,j],1)
            self.times(e,self.q[i,j],self.z,-1)
            self.ident.append(e)
        for i,j in dirs:
            e={}
            for m in J:
                self.times(e,self.x[i,m],self.q[m,j],1)
                self.times(e,self.q[i,m],self.x[m,j],-1)
            self.ident.append(e)
        self.objective={}
        self.times(self.objective,self.z,self.z,self.ell)
        self.purity={}
        for i,j in pairs:
            self.times(self.objective,self.x[i,j],self.q[j,i],-10**24)
            self.times(self.purity,self.x[i,j],self.x[j,i],-1)
        self.defects=[]
        for i,j in product(I,repeat=2):
            e={}
            for d in (1,3):
                f=lambda i,a: d*i+(4-d)*a
                for a,b in product(I,repeat=2):
                    self.times(e,self.x[f(i,a),f(i,a)],self.x[f(j,b),f(j,b)],1)
                    self.times(e,self.x[f(i,a),f(j,b)],self.x[f(j,b),f(i,a)],-1)
            self.defects.append(e)
        self.minor=self.minors()
    def realprod(self,out,s,A,B,c):
        for a,x in A:
            for b,y in B:
                p=self.ix[s,a,b]
                out[p]=out.get(p,0)+c*x*y*self.h[p]
    def times(self,out,A,B,c):
        # Re(A B), restricted after the torus and conjugation average.
        a,x,y=A;b,z,w=B
        if not c or a!=mul(b,-1):return
        s=charge(a)
        self.realprod(out,s,x,z,c)
        if s==O:self.realprod(out,IM,y,w,-c)
        # For opposite nonzero characters Re(uv) has the same real block
        # and oriented imaginary block. The real block alone is stored.
    def minors(self):
        # Differentiate det(C+t zz*) at 0 with two alternating symbols.
        # Contributions are homogeneous in b of degree 2.
        core=defaultdict(dict)
        for a,b,c in perm:
            for u,v,w in perm:
                sign=parity((a,b,c))*parity((u,v,w))
                for i,j in product(I,repeat=2):
                    # phase multiset (a,i,j) on the unbarred side
                    p=sorted([a,i,j])
                    if u not in p:continue
                    q=p.copy();q.remove(u)
                    entry=core[tuple(p),min(a,u),max(a,u)]
                    for g,h in set(permutations(q)):
                        for d in (1,3):
                            f=lambda i,a: d*i+(4-d)*a
                            self.times(entry,self.x[f(g,b),f(i,v)],self.x[f(h,c),f(j,w)],sign)
        result=[]
        for D in triples:
            e=defaultdict(dict)
            for ((a,i,j),r,s),F in core.items():
                scatter(e[r,s],F,D[a]*D[i]*D[j])
            result.append(dict(e))
        return result
    def minor_forms(self,b,fiber):
        for D,e in zip(triples,self.minor,strict=True):
            out={}
            for (i,j),v in e.items():
                coeff=b[i]*b[j]
                if fiber and D==(0,0,4) and self.k!=5:
                    coeff=dot(b,b) if i==j==2 else 0
                scatter(out,v,coeff)
            yield out
    def spectral(self,b,lo,hi):
        e={}
        self.times(e,self.z,self.z,-lo*hi*dot(b,b))
        for i,j in product(I,repeat=2):
            coef=b[i]*b[j]
            self.times(e,self.pt[4*i,4*j],self.z,coef*self.d*(lo+hi))
            for a in J:
                self.times(e,self.pt[4*i,a],self.pt[a,4*j],-coef*self.d**2)
        return e
    @lru_cache(maxsize=160)
    def expectation(self,v,phase):
        # Decompose <v,Xv> by charges. Imaginary coefficients in the
        # second factor drop after simultaneous entrywise conjugation.
        e=defaultdict(list)
        for i,j in pairs:
            if not (v[i] and v[j]):continue
            c,x,y=self.x[i,j]
            if c!=charge(c):continue
            sign=(1,0,-1,0)[(phase[j//3]+phase[j%3]-phase[i//3]-phase[i%3])%4]
            if sign:
                for a,z in x:e[c].append((a,z*sign*v[i]*v[j]))
        return dict(e)
    def pprod(self,v,w,phase=O,factor=1):
        e={}
        a=self.expectation(v,O)
        for s,r in self.expectation(w,phase).items():
            if s in a:self.realprod(e,s,a[s],r,factor*(1 if s==O else 2))
        return e
    def tests(self,b,fiber):
        # Construct a common list of nonnegative tests in data order.
        yield from self.minor_forms(b,fiber)
        def two(pcs):
            for i,j in combinations(I,2):
                for p,c in pcs:
                    if fiber or b[i] or b[j]:yield vec(i,j,c,p),vec(i,j,p*b[j],-c*b[i]),j
        first=[(basis[i],basis[j]) for i,j in permutations(I,2)]
        A=first+[(x,y) for x,y,_ in two(((1,1),(2,1),(1,2)) if fiber else ((1,2),(1,1),(2,1)))]
        def mix(x,v):
            return cross(tuple(t*w for t,w in zip(b,x,strict=True)),v)
        if fiber:
            for x,y in first:
                for j,(u,v) in enumerate(A):
                    yield self.pprod(outer(x,y),outer(u,v),factor=dot(b,b) if j<6 else 1)
        else:
            for a,d in combinations(A,2):
                yield self.pprod(outer(*a),outer(*d))
            for s,t,r in product((1,2,4),(1,2,4),(-1,0,1)):
                x=(2,s,t)
                y=mix(x,(r,1,-1))
                if any(y):A.append((x,y))
            for x,y in A:yield self.pprod(outer(x,y),outer(y,x))
        if self.k==5:return
        for x,y,j in two([(1,1),(1,2),(2,1),(1,4),(4,1)]):
            for a in [1,2]:
                yield self.pprod(outer(x,y),outer(x,y),mul(basis[j],a))
        for u in [basis[0],basis[1],(1,1,0)]:
            for c in [1,2]:
                x=(*u[:2],c)
                for v in basis+[(1,0,1),(1,0,-1),(0,1,1),(0,1,-1)]:
                    y=cross((0,0,c*b[0]),v) if fiber and u==v else mix(x,v)
                    if not fiber and not any(y):continue
                    for phase in [(0,0,2),(0,2,0),(0,2,2),(0,0,1)]:
                        yield self.pprod(outer(x,y),outer(x,y),phase)

def scatter(out,e,a):
    if a:
        for i,v in e.items():
            if v:out[i]=out.get(i,0)+a*v
def linear(pairs):
    q={}
    for c,e in pairs:scatter(q,e,c)
    return {i:v for i,v in q.items() if v}

