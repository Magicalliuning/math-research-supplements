"""One reversed edge, followed by an ordinary forward two-step chord."""
from replay_fan import *
class Vcheck(FanCheck):
    def begin(self,box,steps,skip):
        # The markers are L,R,D. The two ratios in the subdivision are L/R and D/R.
        L=self.shape.L;U=self.shape.U
        if U[1]<L[1]:raise Contradiction
        need(steps==(1,2) and skip==10,'fork model')
        self.tighten(1,0,hi(L[0]))
        self.tighten(1,2,up(Q+hi(L[2]),2))
        self.tighten(2,1,reciprocal(lo(U[2])))
        for k,(a,b) in zip((0,2),box[3:]):
            self.tighten(1,k,b)
            if a:self.tighten(k,1,reciprocal(a))
        self.shape.prepare(box,self.B,self.wings)
    def sweep(self):
        # CORD44 axis comparison. The bound applies only on the root axis.
        self.tighten(2,1,3*cap(4,self.shape.U[2]))
        super().sweep()
    def contact_left(self,t):
        d=self.shape;a,b=d.L[0],d.U[0]
        m,h=d.dot(t,t,a,b)
        if m<=0 or d.bend[0]<=0 or self.B[0][1]>=INF:return (0,0)
        sin=sn(a,b)[0]*d.bend[0]//Q
        x=min(Q-1,(Q**2//self.B[0][1])*m//hi(t))
        return x,(x*lo(t)//Q)*sin//h
    def use(self,idx,t,n,tag,v):
        if idx not in (23,45):return super().use(idx,t,n,tag,v)
        need(abs(t)<R and max(self.B[1])<INF and self.B[2][1]<INF,'valid split basis')
        d=self.shape
        def S(z):
            return up(max(x*y for x,y in zip(self.B[1],d.col(1,2,z)[0])),Q)
        q=Q**2//self.B[2][1];l,u=d.L[2],d.U[2]
        if idx==23:
            need(n in (2,4) and tag in (0,1) and -2*Q<=v<=2*Q,'tip syntax')
            stop,p,m=fanlines(S,t,4 if tag else 2)
            for _ in range(3):
                a,b=min(p,key=lambda e:e[0]*M-e[1]*stop)
                x,y=min(m,key=lambda e:e[0]*M-e[1]*stop)
                if b+y:stop=min(stop,up((a+x)*M,b+y))
            if stop<Q:raise Contradiction
            tau=required(l,u,q)
            s,h=sn(l-t,u-t);a,b=cs(l-t,u-t)
            y=sn(l,u)[0]-up(tau*hi(l),Q)
            left=a+tau*s//Q;right=b+up(tau*h,Q)
            need(min(left,right,y)>0,'positive projected tip')
            x=min(Q-1,q*left//hi(t))
            w=(x*lo(t)//Q)*y//right
            separation(stop,x,w,p,n,v)
            separation(stop,*self.contact_left(t),m,n,-v)
        else:
            need(n in (2,4,6,12) and -2*Q<=tag<=2*Q and -Q<=v<=2*Q,'triple cut')
            b,w,c,y=contacts(l,u,q,t)
            need((Q-b)*tag+Q*w>=0 and (Q-c)*tag+Q*y>=0,'inner contacts retained')
            end,p,m=fanlines(S,t,n)
            if end<Q:raise Contradiction
            separation(end,*self.contact_left(t),m,n,tag)
            def lower(x):return -up(tag*(M+x),M)
            multichord(b,w,c,y,v,end,p,m,n,lower)
        raise Contradiction
def checkvee(name):
    if name=='coop424':
        plan=((bare(3),bare(2),bare(4)),(1,2),10,(-1,2),True)
    else:raise ValueError(name)
    with open('proof/'+name+'.cert','rb') as f:replay(name,f,(plan,None,None),Vcheck)
if __name__=='__main__':
    for name in sys.argv[1:]:checkvee(name)
