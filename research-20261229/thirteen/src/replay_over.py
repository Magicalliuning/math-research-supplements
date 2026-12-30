"""One projected predecessor transported across the height-nine division."""
from replay_arm import *
class Prior(Limited):
    def branch(self,box):
        self.X,self.V=box[5:]
    def col(self,i,j,z):
        key=(i,j,z)
        if key in self.fast:return self.fast[key]
        C,P=super().col(i,j,z)
        if i+j!=1:return C,P
        a=self.distances[key][0]
        l,r=(self.L[0]-z,self.U[0]-z) if i else (z,z)
        # x T - v e projected along a unit test normal.
        d=mul(cs(l,r),self.X)[0]-mul(sn(l,r),self.V)[1]
        v=min(C[0],max(cap(2,a),-d))
        self.fast[key]=((v,C[1],C[2]),(max(d,P[0]),P[1],P[2]))
        return self.fast[key]
class Over(TrunkCheck):
    def __init__(self,box,plan):
        H,self.steps,self.skip,self.wings,quarter=plan
        Check.__init__(self,Prior(box[:3],H),quarter)
    def use(self,idx,t,n,tag,v):
        if idx!=41:return FanCheck.use(self,idx,t,n,tag,v)
        d=self.shape
        need(n in (2,4,6,12) and -2*Q<=tag<=2*Q and -Q<=v<=2*Q,'prior contact syntax')
        need(d.V[0]>0 and self.B[1][0]<INF and max(self.B[0])<INF,'prior side')
        b,w,c,y=contacts(d.L[0],d.U[0],Q**2//self.B[1][0],t)
        need((Q-b)*tag+Q*w>=0 and (Q-c)*tag+Q*y>=0,'later contacts retained')
        def S(z):
            return up(max(x*r for x,r in zip(self.B[0],d.col(0,1,z)[0])),Q)
        end,p,m=fanlines(S,t,n)
        if end<Q:raise Contradiction
        # Interpolate T,R down to V[0]. Its axial coefficient is still between X[0] and X[1]
        # only if X[0]=1. If X[0]>1 use the actual ray from R instead, or replace lower by 1.
        z0=lo(t)*Q-hi(R-t)*d.V[0]
        z1=hi(t)*d.X[1]-lo(R-t)*d.V[0]
        x=h=0
        if z0>0:
            x=min(Q-1,z0//hi(t))
            h=min(d.V[0],(x*lo(t)//Q)*d.V[0]//up(z1,Q))
        separation(end,x,h,m,n,tag)
        multichord(b,w,c,y,v,end,p,m,n,lambda k:-up((M+k)*tag,M))
        raise Contradiction
def verify_over(j):
    a,b,v=BANDS[j]
    plan=((band_profile(2,v),bare(2),bare(4)),(2,2),7,(-1,-1),True)
    name='over'+str(j)
    with open('proof/'+name+'.cert','rb') as f:
        replay(name,f,(plan,(0,a,b),None),Over,((Q,185*Q//100),(-v*Q//100,v*Q//100)))
if __name__=='__main__':
    for j in map(int,sys.argv[1]):verify_over(j)
