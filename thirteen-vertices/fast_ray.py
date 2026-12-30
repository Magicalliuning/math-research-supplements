"""Conditional cuts with simultaneous four-layer constraints and angular budgets."""
from raycut import *
from functools import lru_cache
from math import prod
from chain_proof import main

COREMODES=('end','half','back','two')
BENDS=(8,15,24,35,48,64,78)

@cache
def exterior(k,t):
    v=C(k,t)
    return min(4*v,max(3*v,ceildiv(68*C(k,t+5*D),25)))

@lru_cache(maxsize=80000)
def water(k,t,block):
    """Upper bound prod cos(alpha) C_k(t+sum(alpha)), each alpha boxed."""
    if not block:return C(k,t)
    need=FULL-t
    low=sum(l for l,u in block)
    if need<=low:
        return ceildiv(prod(hi(l) for l,u in block),V**(len(block)-1))
    # Water-filling. For the common angle q move to the highest integer
    # grid point below the optimum, preserving an upper product bound.
    x=0;y=RIGHT
    if (k+1)*y+sum(u for l,u in block)<=need:return 0
    while x+1<y:
        z=(x+y)//2
        f=(k+1)*z
        for l,u in block:f+=l if z<l else u if z>u else z
        if f<=need:x=z
        else:y=z
    return ceildiv(hi(x)**(k+1)*prod(hi(l if x<l else u if x>u else x) for l,u in block),V**(k+len(block)))

@lru_cache(maxsize=50000)
def suffix(k,t,box):
    return max(water(z,t,box[:j]) for j,z in enumerate(k))

def direct(n,c):
    s=0
    for x,y in zip(n,c):
        v=x*y
        if v>s:s=v
    return (s+V-1)//V

def prefix(n,c,i):
    x=n[0]*c[0]
    for j in range(1,i):
        y=n[j]*c[j]
        if y>x:x=y
    return (x+V-1)//V

def budget(n,c,i,g):
    x=n[i]*c[i]
    for j in range(i+1,len(c)):
        y=n[j]*c[j]
        if y>x:x=y
    x=min(x,n[i]*g)
    for j in range(i):
        y=n[j]*c[j]
        if y>x:x=y
    return (x+V-1)//V

class FastRay(RayModel):
    def __init__(self,box,K,modes=COREMODES,parts=1):
        super().__init__(box,K,modes,parts)
        self.ex=[]
        for i in range(self.m+1):
            z=[exterior(k,sum(self.widths[min(i,j):max(i,j)])) if j<i or k+j-i>4 else 0 for j,k in enumerate(K)]
            if z[i]==0:self.ex.append((i,z))
        self.future=[suffix(K[i:],p[3],box[i:]) for i,p,_,_,_ in self.axes]
        self.nodes=[(i,c,h,g,[(j,x) for j,x in enumerate(h) if 3*c[j]<x]) for (i,p,c,h,t),g in zip(self.axes,self.future)]
        self.specs={}
        self.corespecs={}
        self.PHIS=BENDS
        self.initsteps=2

    def cap(self,a,b):
        for rnd in range(self.initsteps):
            last=a+b
            for j in range(self.m-1,-1,-1):
                a[j]=max(a[j],a[j+1]*V//self.cs[j])
            for j in range(self.m):
                b[j+1]=min(b[j+1],up(b[j],self.cs[j]))
            for i,z in self.ex:
                q=[b[j]*y for j,y in enumerate(z)]
                d=max(q)
                if d<a[i]*V:return False
                if d<b[i]*V:b[i]=ceildiv(d,V)
                if a[i]:
                    j=q.index(d)
                    if max(q[:j]+q[j+1:])<a[i]*V:
                        a[j]=max(a[j],a[i]*V//z[j])
            for i,c,h,g,pairs in self.nodes:
                n=[x*y for x,y in zip(b,c)]
                d=max(n)
                pos=0
                for r,y in zip(a,h):
                    if r*y>pos:pos=r*y
                if 3*d<pos:return False
                if 3*b[i]*g<pos or a[i]*3*g<pos:
                    if 3*max(n[:i])<pos:
                        if not g or 3*b[i]*g<pos:return False
                        a[i]=max(a[i],pos//(3*g))
                j=n.index(d)
                second=max(n[:j]+n[j+1:])
                if self.K[j]==0 and d+2*second<pos:return False
                if 3*second<pos:
                    a[j]=max(a[j],pos//(3*c[j]))
                for x,hx in pairs:
                    val=3*(second if x==j else d)
                    if val<b[x]*hx:b[x]=ceildiv(val,hx)
            if any(x>y or y<=0 for x,y in zip(a,b)):return False
            if last==a+b:break
        return True

    def data(self,idx,core):
        key=(idx,core)
        if key in self.specs:return self.specs[key]
        i,p,c,h,mode=self.axes[idx]
        l,u=p[:2]
        pos=[];neg=[]
        for q in self.PHIS:
            phi=q*D
            sn=lo(RIGHT-phi)
            sd=hi(RIGHT-phi)
            for sgn,group in ((-1,pos),(1,neg)):
                shift=sgn*phi
                ang=max(abs(l+shift),abs(u+shift)) if core else phi
                if ang>RIGHT:continue
                z,_=group_row(self.K,self.widths,i,p,shift)
                t=max(abs(p[2]-shift),abs(p[3]-shift))
                g=suffix(self.K[i:],t,self.box[i:])
                u0=hi(l) if core else V
                slope=(lo(u) if core else V)*lo(ang)//sd
                group.append((tuple(ceildiv(x*u0,sn) for x in z),ceildiv(g*u0,sn),slope))
        self.specs[key]=(pos,neg)
        return pos,neg

    def core(self,idx,n,a,b):
        i,p,c,h,mode=self.axes[idx]
        l,u=self.box[i-1]
        if not l or p[1]>=RIGHT or (isinstance(mode,int) and mode*D>l):return False
        H=h[i-1];g=self.future[idx]
        if not H:return False
        A=budget(n,c,i,g)
        if 3*A<H:return True
        if 2*A>H:return False
        ratio=a[i]*V//b[i-1]
        if 3*prefix(n,c,i)<H:
            if not g:return True
            ratio=max(ratio,H*V//(3*g))
        B=min(V-1,ratio*h[i]//hi(p[0]))
        if B<V//3:return False
        w=B*lo(p[1])*lo(RIGHT-l)//(V*hi(p[2]))
        if w<=0:return False
        L1,L2=self.data(idx,True)
        plus=[(budget(n,v,i,k),slope) for v,k,slope in L1]+[(n[0],0)]
        minus=[(budget(n,v,i,k),slope) for v,k,slope in L2]+[(n[0],0)]
        return raycut(ceildiv(A*V,H),B,w,plus,minus,self.parts)

    def width(self,n,idx,a,b):
        i,p,c,h,mode=self.axes[idx]
        H=h[i]
        w=tan(p[0])+tan(p[2])
        if not H or not w:return False
        A=budget(n,c,i,self.future[idx])
        if 3*A<=H:return True
        if 5*A>3*H:return False
        top=H
        prod1=V
        for j in range(i-1,-1,-1):
            prod1=up(prod1,self.cs[j])
            top=max(top,h[j]*V//prod1)
        if b[i]:top=max(top,max(r*t//b[i] for r,t in zip(a,h)))
        B=min(V,ceildiv(H*V,top))
        L1,L2=self.data(idx,False)
        pos=[(budget(n,v,i,k),slope) for v,k,slope in L1]
        neg=[(budget(n,v,i,k),slope) for v,k,slope in L2]
        return wline_test(A,H,w,B,pos,neg)

    def pickedge(self,i,a,b,indices):
        if a[i-1]:
            n=normalize(self.box,a,b,i-1)
            for idx in indices:
                if self.core(idx,n,a,b):return idx,'core'
        if a[i]:
            n=normalize(self.box,a,b,i)
            for idx in indices:
                if isinstance(self.axes[idx][-1],int):continue
                if self.width(n,idx,a,b):return idx,'tail'
        return None

    def solve(self,depth=4):
        m=self.m
        a=[V]+[0]*m;b=[V]*(m+1)
        acts=[]
        if not self.cap(a,b):return acts
        size=max(y-x for x,y in self.box)
        order=sorted(range(1,m+1),key=lambda i:self.box[i-1][0],reverse=True)
        edges={i:[idx for idx in self.byedge[i] if self.axes[idx][-1]!='start'] for i in order}
        for rnd in range(depth+1):
            for i in order:
                if not self.box[i-1][0]:continue
                ans=self.pickedge(i,a,b,edges[i])
                if ans:return acts+[(i,0,*ans)]
            if rnd==depth:break
            dirty=False
            for i in order:
                l=a[i];h=b[i]
                if h-l<100 or not self.box[i-1][0]:continue
                for j in ((4,12) if size>12 else (3,8,20,48)):
                    z=h-(h-l)//j
                    aa=a.copy();aa[i]=z
                    for v in range(i-1,0,-1):aa[v]=max(aa[v],aa[v+1]*V//self.cs[v])
                    ans=self.pickedge(i,aa,b,edges[i])
                    if not ans:continue
                    acts.append((i,z,*ans));b[i]=z;dirty=True
                    if not self.cap(a,b):return acts
                    break
            if not dirty:break
        return None

if __name__=='__main__':main(FastRay)
