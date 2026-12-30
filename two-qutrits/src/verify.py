"""Exact verification of the finite part of the three witness inequalities.
Usage: python -B src/verify.py --zeta 4 [--method det|round] [--mode both|cap|fiber]
"""
from pathlib import Path
from form import Form,req,linear,scatter,dot,add,mul,I
from itertools import product,combinations,combinations_with_replacement,permutations
from functools import lru_cache
from math import factorial,gcd
import gzip,json,hashlib,argparse
ROOT=Path(__file__).resolve().parents[1]
RADIUS=10**12
# Index by the multiplicity of the HIGH eigenvalue of I+tP, i.e. rank P.
SCHEDULE={
    4:([72,82,94,100],[1,1,1]),
    5:([750,780,795,801,805,808,811,813,920,1000],[755,788,806,821,835,847,854,1000,1000]),
    6:([750,800,820,826,900,1000],[865,902,920,1000,1000])
}
def integers(e):
    if type(e) is list:
        for x in e:integers(x)
    else:req(type(e) is int,'noninteger data')
def read(z,name):
    path=ROOT/'data'/('zeta'+str(z))/(name+'.json.gz')
    raw=path.read_bytes()
    obj=json.loads(gzip.decompress(raw),parse_float=lambda x:req(False,'decimal'))
    integers(obj)
    return obj
def positive(A,i0,i1,n,method):
    """Eliminate in reverse order. In round mode replace a true Schur
    complement by an integer Loewner minorant. det mode uses exact minors."""
    B=[];i=i0
    for j in range(n):
        B.append(A[i:i+n-j])
        i+=n-j
    req(i==i1,'bad block size')
    prev=1
    for t in reversed(range(n)):
        p=B[t][0]
        req(p>0,('nonpositive pivot',i0,t,p))
        if method=='det':
            for j in range(t):
                row=B[j]
                a=row[t-j]
                for k in range(j,t):
                    q,r=divmod(row[k-j]*p-a*B[k][t-k],prev)
                    req(r==0,'inexact minor')
                    row[k-j]=q
            prev=p
        else:
            for j in range(t):
                row=B[j]
                a=row[t-j]
                if a:
                    for k in range(j,t):
                        row[k-j]+=(-a*B[k][t-k])//p
                row[0]-=t-1
    return True

class Verifier:
    def __init__(self,z,method):
        self.z=z;self.f=Form(9-z);self.method=method
        self.checked=0;self.digest=hashlib.sha256()
    def accept(self,m,tag):
        if isinstance(m,dict):m=[m.get(i,0) for i in range(len(self.f.h))]
        req(len(m)==744,'omitted coordinate')
        try:
            for l,h,n in self.f.blocks:
                positive(m,l,h,n,self.method)
        except ValueError as error:
            raise ValueError((tag,error.args)) from error
        self.digest.update((','.join(map(str,m))+'\n').encode())
        self.checked+=1
    def cap(self,index,row):
        f=self.f;z=self.z
        grid,pur=SCHEDULE[z]
        lo,hi=grid[index:index+2];P=pur[index]
        b,r,u,y=row;b=tuple(b)
        req(0<r<RADIUS and len(b)==3 and b[0]>0 and min(b)>=0 and len(u)==21 and min(y)>=0,'cap data')
        m={};scatter(m,f.objective,RADIUS)
        for c,e in zip(u,f.ident,strict=True):scatter(m,e,c*RADIUS)
        scatter(m,f.purity,-y[0]*RADIUS*(1 if z==4 else 1000))
        scatter(m,f.z2,-y[0]*RADIUS*P-y[1]*dot(b,b)*r*(lo+f.d//2)*(hi+f.d//2))
        scatter(m,f.spectral(b,lo,hi),-y[1]*RADIUS)
        for c,e in zip(y[2:11],f.defects,strict=True):scatter(m,e,-RADIUS*c)
        for c,e in zip(y[11:],self.ang_forms(b),strict=True):scatter(m,e,-RADIUS*c)
        return m
    @lru_cache(maxsize=16)
    def ang_forms(self,b):
        return tuple(self.f.tests(b,False))
    def node_forms(self,b):
        f=self.f
        n=dot(b,b)
        e=[f.spectral(b,f.fiber,f.fiber)]+list(f.tests(b,True))
        req(len(e)==(128 if self.z==4 else 326),'fiber tests')
        n0=n if self.z==4 else n*n
        a=[linear([(n0,q)]) for q in [f.objective]+f.ident[:15]]
        return a+[linear([(-n if i<128 and self.z!=4 else -1,q)]) for i,q in enumerate(e)]
    def node(self,p,u,y):
        req(p[0]==1024 and 0<=p[2]<=p[1]<=1024 and len(u)==15 and min(y)>=0,'node data')
        return linear(zip([1]+u+y,self.node_forms(p),strict=True))
    def sample(self):
        g,pur=SCHEDULE[self.z]
        for i in range(len(pur)):
            rows=read(self.z,'caps'+str(i))
            for j in [0,len(rows)//2,len(rows)-1]:
                self.accept(self.cap(i,rows[j]),('cap',i,j))
        vt,ts=read(self.z,'fiber')
        for j in [0,len(vt)//2,len(vt)-1]:
            self.accept(self.node(*vt[j]),('node',j))
        print('PASS zeta',self.z,'sample families',self.checked,flush=True)

    def full_fiber(self):
        from fiber import full
        full(self,read)
    def full_caps(self):
        z=self.z;grid,pur=SCHEDULE[z]
        req(len(grid)==len(pur)+1 and grid[-1]==self.f.d and grid[-2]==self.f.fiber,'span endpoints')
        for i in range(len(pur)):
            start=self.checked
            rows=read(z,'caps'+str(i))
            # Group identical centers for speed, but check every entry.
            order=sorted(range(len(rows)),key=lambda j:rows[j][0])
            for j in order:
                self.accept(self.cap(i,rows[j]),('cap',i,j))
            n,a,d=cover(z,rows,i+1==len(pur))
            print('PASS zeta',z,'lambda',grid[i],grid[i+1],'/',self.f.d,'caps',self.checked-start,
                  'initial triangles',n,'cover leaves',a,'depth',d,flush=True)
        req(self.checked=={4:454,5:1000,6:337}[z],'family count')

def inside(z,s,r,n):
    # strictly interior centroid. n scales the unit triangle to integer coordinates
    if z==4:return 8*r>=3*n
    if z==5:return 8*s>=5*n and n<=8*r<=4*n
    if z==6:return 8*s>=6*n and 8*r<=n
    raise ValueError(z)

def cells(z,last):
    for s in range(8):
        for r in range(s+1):
            a=(8,s,r);b=(8,s+1,r);c=(8,s+1,r+1);d=(8,s,r+1)
            tris=[(a,b,c)]+([(a,c,d)] if r<s else [])
            for tri in tris:
                p=add(tri[0],add(tri[1],tri[2]))
                if not last or not inside(z,p[1],p[2],p[0]):yield tri

def cover(z,rows,last):
    # Exact rational barycentric midpoint refinement. A vertex belongs
    # iff its bit is set for the cap. Full-triangle inclusion by convexity.
    entries=[(*b,(RADIUS-r)*dot(b,b)) for b,r,_,_ in rows]
    @lru_cache(maxsize=100000)
    def which(a):
        m,s,r=a;norm=m*m+s*s+r*r
        mask=0
        for i,(x,y,h,b) in enumerate(entries):
            if RADIUS*(x*m+y*s+h*r)**2>=b*norm:mask|=1<<i
        req(mask!=0,('uncovered vertex',a))
        return mask
    def mid(a,b):
        p=tuple(a[i]*b[0]+b[i]*a[0] for i in I)
        g=gcd(*p)
        return tuple(x//g for x in p)
    stack=[(a,b,c,0) for a,b,c in cells(z,last)]
    n=len(stack);count=depth=0
    while stack:
        a,b,c,d=stack.pop()
        if which(a)&which(b)&which(c):
            depth=max(depth,d);count+=1;continue
        req(d<25,'cap refinement')
        l,r,t=mid(a,b),mid(b,c),mid(c,a)
        stack.extend([(a,l,t,d+1),(l,b,r,d+1),(t,r,c,d+1),(l,r,t,d+1)])
    return n,count,depth

def main():
    p=argparse.ArgumentParser()
    p.add_argument('--zeta',type=int,nargs='+',default=[6,5,4])
    p.add_argument('--method',choices=['det','round'],default='round')
    p.add_argument('--mode',choices=['cap','fiber','both','sample'],default='both')
    args=p.parse_args()
    for z in args.zeta:
        v=Verifier(z,args.method)
        if args.mode=='sample':v.sample()
        if args.mode in ('both','cap'):v.full_caps()
        if args.mode in ('both','fiber'):v.full_fiber()
        print('DONE zeta',z,args.mode,args.method,'families',v.checked,'matrices',11*v.checked,
              'GramSHA256',v.digest.hexdigest(),flush=True)
if __name__=='__main__':main()
