"""Keep the sign / interval of the common spherical turning coefficient."""
from fast_ray import *
from math import isqrt
from itertools import product

TURNUNIT=4
def ceiling_sqrt(q):
    return isqrt(q-1)+1 if q else 0

@lru_cache(maxsize=100000)
def diag(lo1,hi1,lo2,hi2,sig):
    # Distance on the unit sphere does not exceed the corresponding
    # distance in the common tangent plane (polar length comparison).
    # first directed along tangent, second forward, cos in [sig[0],sig[1]]/4
    if sig==(-4,4):return max(abs(lo1),abs(hi1))+hi2
    a,b=sig
    best=0
    for x in (lo1,hi1):
        for y in (lo2,hi2):
            h=4*(x*x+y*y)-2*x*y*(a if x>=0 else b)
            if h>best:best=h
    return ceiling_sqrt((best+3)//4)

@lru_cache(maxsize=20000)
def graph(box,sigs):
    m=len(box)
    W=[[0]*(m+1) for _ in range(m+1)]
    for i in range(m+1):
        for j in range(i+1,m+1):
            w=W[i][j-1]+box[j-1][1]
            if j-2>=i:
                l,u=box[j-2]
                w=min(w,W[i][j-2]+diag(-u,-l,*box[j-1],sigs[j-2]))
            W[i][j]=W[j][i]=w
    return W

@lru_cache(maxsize=80000)
def turn_row(K,box,sigs,i,p,shift=0):
    m=len(box)
    W=graph(box,sigs)
    x,y,v,w=p
    L=x+shift;U=y+shift
    P=shift-w;Q=shift-v
    d=[0]*(m+1)
    d[i-1]=max(abs(L),abs(U))
    d[i]=max(abs(P),abs(Q))
    if i>=2:
        z=diag(-U,-L,*box[i-2],sigs[i-2])
        for j in range(i-1):
            d[j]=min(d[i-1]+W[i-1][j],z+W[i-2][j])
    if i<m:
        z=diag(P,Q,*box[i],sigs[i-1])
        for j in range(i+1,m+1):
            d[j]=min(d[i]+W[i][j],z+W[i+1][j])
    return tuple(C(k,t) for k,t in zip(K,d)),tuple(max(0,lo(t)) for t in d)

class Bend(FastRay):
    def __init__(self,box,K,sigs,modes=COREMODES,parts=1):
        if len(sigs)!=len(box)-1 or any(not -4<=l<=u<=4 for l,u in sigs):raise ValueError('turn domain')
        self.box=box;self.K=K;self.m=len(box)
        self.sigs=sigs;self.parts=parts
        self.cs=[hi(l) for l,u in box]
        self.widths=tuple(u for l,u in box)
        self.axes=[];self.byedge=[[] for _ in K]
        for i in range(1,len(K)):
            for mode in (('start',)+modes if i==1 else modes):
                p=normal(box,i,mode)
                c,h=turn_row(K,box,sigs,i,p)
                self.byedge[i].append(len(self.axes))
                self.axes.append((i,p,c,h,mode))
        self.ex=[]
        W=graph(box,sigs)
        for i in range(self.m+1):
            z=[exterior(k,W[i][j]) if j<i or k+j-i>4 else 0 for j,k in enumerate(K)]
            if z[i]==0:self.ex.append((i,z))
        self.future=[suffix(K[i:],p[3],box[i:]) for i,p,_,_,_ in self.axes]
        self.nodes=[(i,c,h,g,[(j,x) for j,x in enumerate(h) if 3*c[j]<x]) for (i,p,c,h,t),g in zip(self.axes,self.future)]
        self.specs={}
        self.PHIS=BENDS
        self.initsteps=2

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
                z,_=turn_row(self.K,self.box,self.sigs,i,p,shift)
                t=max(abs(p[2]-shift),abs(p[3]-shift))
                g=suffix(self.K[i:],t,self.box[i:])
                u0=hi(l) if core else V
                slope=(lo(u) if core else V)*lo(ang)//sd
                group.append((tuple(ceildiv(x*u0,sn) for x in z),ceildiv(g*u0,sn),slope))
        self.specs[key]=(pos,neg)
        return pos,neg

def regimes(m,cut=0):
    return tuple(product(((-4,cut),(cut,4)),repeat=m-1))

if __name__=='__main__':
    ss=tuple((0,4) if x=='p' else (-4,0) if x=='n' else (-4,4) for x in sys.argv.pop(1))
    main(lambda box,k:Bend(box,k,ss))
