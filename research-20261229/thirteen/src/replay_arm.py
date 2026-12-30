"""Two-coordinate description of a side branch off the root (continuous cover)."""
from replay_fan import *
class Subtrunk(Limited):
    def branch(self,box):
        (a,b),(v,w)=box[5:]
        mid=max(a,min(Q//2,b))
        rad=mid*(Q-mid);t=max(v,-w,0)
        if rad<t*t:raise Contradiction
        p=ru(rad)
        z=ru(Q*Q//4-t*t)
        self.X=max(a,Q//2-z),min(b,Q//2+z)
        self.V=max(v,-p),min(w,p)
        self.rho=ru(Q*self.X[1])
    def col(self,i,j,z):
        key=(i,j,z)
        if key in self.fast:return self.fast[key]
        C,P=super().col(i,j,z)
        if i+j!=1:return C,P
        t=self.distances[key][0]
        l,h=(z,z) if not i else (self.L[0]-z,self.U[0]-z)
        m=mul(sn(l,h),self.V)[1];c=cs(l,h)
        d=mul(c,self.X)[0]-m
        r=self.rho
        top=up(r*cap(2,inv(d*Q//r,True)),Q) if r else 0
        if c[0]>Q//4:
            for p in getattr(self,'coeffs',(17,19,20,23)):
                # 4h+d <= p h/10 + c x + 10/(cp)
                top=min(top,up(10*(m+up(10*Q*Q,p*c[0])),40-p))
        out=min(cap(3,t),max(top,cap(2,t)))
        self.fast[key]=((out,C[1],C[2]),P)
        return self.fast[key]
class TrunkCheck(FanCheck):
    def __init__(self,box,plan):
        H,self.steps,self.skip,self.wings,quarter=plan
        Check.__init__(self,Subtrunk(box[:3],H),quarter)
    def begin(self,box,steps,skip):
        self.shape.branch(box)
        super().begin(box,steps,skip)
    def use(self,idx,t,n,tag,v):
        if idx!=41:return super().use(idx,t,n,tag,v)
        need(n in (2,4,6,12) and -2*Q<=tag<=2*Q and -Q<=v<=2*Q,'branch contact syntax')
        d=self.shape
        need(d.V[0]>0 and self.B[1][0]<INF and max(self.B[0])<INF,'branch signs')
        b,w,c,y=contacts(d.L[0],d.U[0],Q**2//self.B[1][0],t)
        need((Q-b)*tag+Q*w>=0 and (Q-c)*tag+Q*y>=0,'both contacts on retained side')
        def S(z):
            return up(max(x*r for x,r in zip(self.B[0],d.col(0,1,z)[0])),Q)
        end,p,m=fanlines(S,t,n)
        if end<Q:raise Contradiction
        z0=lo(t)*d.X[0]-hi(R-t)*d.V[1];z1=hi(t)*d.X[1]-lo(R-t)*d.V[0]
        x=h=0
        if z0>0:
            x=min(Q-1,z0//hi(t))
            h=(x*lo(t)//Q)*d.V[0]//up(z1,Q)
        separation(end,x,h,m,n,tag)
        multichord(b,w,c,y,v,end,p,m,n,lambda k:-up((M+k)*tag,M))
        raise Contradiction
def verify3(name):
    if name!='arm3':raise ValueError(name)
    plan=((bare(3),bare(2),bare(4)),(2,1),5,(-1,-1),True)
    with open('proof/'+name+'.cert','rb') as f:
        replay(name,f,(plan,None,None),TrunkCheck,((0,Q),(-Q//2,Q//2)))
if __name__=='__main__':
    for name in sys.argv[1:]:verify3(name)
