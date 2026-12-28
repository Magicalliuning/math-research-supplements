"""Radius cuts for a chain with upper bounds on off-branch depths."""
from tailmix import *
from itertools import product

ANGLES=('end','half','back','two',12,16,18,20,24,27,30,32)
PHI=(15,25,35,45,55,65,75)


class Model:
    def __init__(self,box,K,modes=ANGLES):
        self.box=box; self.K=K; self.m=len(box)
        self.modes=modes
        self.cs=[hi(l) for l,u in box]
        self.widths=tuple(u for l,u in box)
        self.axes=group_rows(K,box,modes)
        self.byedge=[[] for _ in K]
        for j,(i,p,c,h,tag) in enumerate(self.axes):
            self.byedge[i].append(j)
        self.out=[outside(K[j],sum(self.widths[j:])) for j in range(self.m)]
        self.cache={}

    def cap(self,a,b):
        if any(x>y or y<=0 for x,y in zip(a,b)):return False
        # Transfer elementary comparisons.  All "a"s lower, "b"s upper.
        for _ in range(4):
            old=a+b
            for j in range(self.m-1,-1,-1):
                a[j]=max(a[j],a[j+1]*V//self.cs[j])
            for j in range(self.m):
                b[j+1]=min(b[j+1],up(b[j],self.cs[j]))
            if self.K[-1]<=4:b[-1]=min(b[-1],reach(b,self.out))
            for i,p,c,h,tag in self.axes:
                n=[up(v,z) for v,z in zip(b,c)]
                d=max(n)
                pos=max(dn(v,z) for v,z in zip(a,h))
                if 3*d<pos:return False
                j=n.index(d)
                second=max(n[:j]+n[j+1:])
                if self.K[j]==0 and d+2*second<pos:return False
                if 3*second<pos:
                    a[j]=max(a[j],pos*V//(3*c[j]))
                for x,hx in enumerate(h):
                    if hx and 3*c[x]<hx:
                        q=3*(second if x==j else d)
                        if q*V<b[x]*hx:b[x]=ceildiv(q*V,hx)
            if any(x>y or y<=0 for x,y in zip(a,b)):return False
            if old==a+b:break
        return True

    def test(self,idx,a,b,how,parts=1,steps=12):
        i,p,c,h,mode=self.axes[idx]
        l,u=self.box[i-1]
        if how=='tail':
            if isinstance(mode,int) or not a[i]:return False
            n=normalize(self.box,a,b,i)
            A=reach(n,c);H=h[i]
            if not H or 2*A>H:return False
            w=tan(p[0])+tan(p[2])
            if not w:return False
            pos,neg=lines(self.K,self.widths,n,i,p,H,[v*D for v in PHI])
            return integral_width(A,H,w,pos,neg,parts)
        if not a[i-1] or not p[0] or p[1]>=RIGHT or isinstance(mode,int) and mode*D>l:return False
        n=normalize(self.box,a,b,i-1)
        H=h[i-1]
        d=[up(v,z) for v,z in zip(n,c)]
        A=max(d)
        if not H or 2*A>H:return False
        ratio=a[i]*V//b[i-1]
        if max(d[:i])*3<H:
            prod=V
            maxcost=c[i]
            for j in range(i+1,len(c)):
                prod=up(prod,self.cs[j-1])
                maxcost=max(maxcost,up(prod,c[j]))
            if not maxcost:return True
            ratio=max(ratio,H*V//(3*maxcost))
        B=min(V-1,dn(ratio,h[i])*V//hi(p[0]))
        if B<=V//2:return False
        w=dn(dn(B,lo(p[1])),lo(RIGHT-l))*V//hi(p[2])
        if w<=0:return False
        plus,minus=projection_envelope(self.K,self.widths,n,i,p)
        return tailmix(ceildiv(A*V,H),B,w,plus,minus,steps)

    def edge(self,i,a,b):
        for idx in self.byedge[i]:
            if self.test(idx,a,b,'tail'):return idx,'tail'
        for idx in self.byedge[i]:
            if self.test(idx,a,b,'core'):return idx,'core'
        return None

    def solve(self,depth=3):
        m=self.m
        a=[V]+[0]*m;b=[V]*(m+1)
        actions=[]
        if not self.cap(a,b):return actions
        for i in range(m,0,-1):
            ans=self.edge(i,a,b)
            if ans:return [(i,0,*ans)]
        for rnd in range(depth):
            dirty=False
            for i in range(m,0,-1):
                l=a[i]
                h=b[i]
                if h-l<100:continue
                for j in (2,4,8,16):
                    z=h-(h-l)//j
                    aa=a.copy();aa[i]=z
                    for v in range(i-1,0,-1):aa[v]=max(aa[v],aa[v+1]*V//self.cs[v])
                    ans=self.edge(i,aa,b)
                    if not ans:continue
                    actions.append((i,z,*ans))
                    b[i]=z
                    dirty=True
                    if not self.cap(a,b):return actions
                    break
            if not dirty:break
            for i in range(m,0,-1):
                ans=self.edge(i,a,b)
                if ans:return actions+[(i,0,*ans)]
        return None


if __name__=='__main__':
    for K,aa in [((2,3,4),[(20,25),(20,30),(20,35),(35,25),(35,30),(35,35)]),((1,2,3,4),[(24,36,24),(36,24,24),(36,36,36)]),((0,1,2,3,4),[(36,18,18,36),(18,18,18,18),(30,30,30,30)])]:
        for angles in aa:
            box=tuple((v*D,v*D) for v in angles)
            m=Model(box,K)
            print(angles,m.solve(8),flush=True)
