"""Test a two-edge chord with the true endpoint angle interval."""
from bend5 import *
from bisect import bisect_left
from pair44 import ray as many_ray

@cache
def ctable():
    return tuple(-hi(j) for j in range(FULL+1)),tuple(-lo(j) for j in range(FULL+1))
@lru_cache(maxsize=30000)
def span_angle(x,y,sig):
    l,u=x;v,w=y
    z,h=sig
    co_lo=lo(u)*lo(w)
    co_hi=hi(l)*hi(v)
    s_lo=lo(RIGHT-l)*lo(RIGHT-v)
    s_hi=hi(RIGHT-u)*hi(RIGHT-w)
    low=(4*co_lo-h*(s_hi if h>=0 else s_lo))//(4*V)
    high=ceildiv(4*co_hi-z*(s_lo if z>=0 else s_hi),4*V)
    c,d=ctable()
    mn=max(l-w,v-u,0,bisect_left(d,-high)-1)
    mx=min(FULL,diag(-u,-l,v,w,sig),bisect_left(c,-low))
    if mn>mx:raise ValueError('bad chord interval')
    return mn,mx

@lru_cache(maxsize=60000)
def chordrow(K,box,sigs,j,t):
    W=graph(box,sigs)
    i=j-2
    x=box[i];y=box[i+1]
    sig=sigs[i]
    l,u=span_angle(x,y,sig)
    z0=abs(t)
    z2=max(abs(l-t),abs(u-t))
    d=[min(z0+W[i][k],z2+W[j][k]) for k in range(len(K))]
    if sig[0]>=0 and x[1]+y[1]<=RIGHT:
        d[i+1]=min(d[i+1],diag(t,t,*x,(sig[0],4)))
    return tuple(C(k,q) for k,q in zip(K,d)),tuple(max(0,lo(q)) for q in d)

SPHIS=(5,10,15,20,25,32,40,50,60,72,80)
class Span(Five):
    def __init__(self,box,k,sigs):
        super().__init__(box,k,sigs)
        self.start=len(self.axes)
        for j in range(2,self.m+1):
            self.axes.append((j,None,None,None,'span'))
        self.span_cache={}
    def chord(self,i,t,n,a,b,l,u):
        if not 0<=t<=l or t>=RIGHT or u-t>=RIGHT:return False
        c,h=chordrow(self.K,self.box,self.sigs,i,t)
        A=direct(n,c)
        H=lo(t)
        if 3*A<H:return True
        if 2*A>H:return False
        ratio=a[i]*V//b[i-2]
        if 3*prefix(n,c,i)<H:
            g=c[i]
            for j in range(i+1,len(c)):
                g=max(g,water(self.K[j],max(abs(l-t),abs(u-t)),self.box[i:j]))
            if not g:return True
            ratio=max(ratio,H*V//(3*g))
        B=min(V-1,ratio*lo(u-t)//hi(t))
        if B<=V//4:return False
        w=B*H*min(lo(RIGHT-l),lo(RIGHT-u))//(V*hi(l-t))
        if w<=0:return False
        key=(i,t)
        if key not in self.span_cache:
            pos=[];neg=[]
            for v in SPHIS:
                phi=v*D
                for side,bucket in ((1,neg),(-1,pos)):
                    ang=t+side*phi
                    if abs(ang)>RIGHT:continue
                    q,_=chordrow(self.K,self.box,self.sigs,i,ang)
                    bucket.append((tuple(ceildiv(x*hi(t),lo(RIGHT-phi)) for x in q),H*lo(ang)//hi(RIGHT-phi)))
            self.span_cache[key]=pos,neg
        pos,neg=self.span_cache[key]
        p=[(direct(n,q),d) for q,d in pos]+[(n[0],0)]
        m=[(direct(n,q),d) for q,d in neg]+[(n[0],0)]
        return many_ray(ceildiv(A*V,H),B,w,p,m,n=2)
    def span(self,i,a,b):
        if not a[i-2]:return False
        l,u=span_angle(self.box[i-2],self.box[i-1],self.sigs[i-2])
        if not l or u>=FULL:return False
        n=normalize(self.box,a,b,i-2)
        for t in (l//2,l//3,16*D,12*D,20*D,24*D,9*D,28*D,32*D,l*2//3,l):
            if self.chord(i,t,n,a,b,l,u):return True
        return False
    def test(self,j,a,b,how,parts=1,steps=12):
        if j>=self.start:
            return how=='core' and self.span(self.axes[j][0],a,b)
        return super().test(j,a,b,how)
    def pickedge(self,i,a,b,indices):
        u=super().pickedge(i,a,b,indices)
        if u:return u
        if i>=2 and self.span(i,a,b):return self.start+i-2,'core'
        return None

if __name__=='__main__':invoke(Span)
