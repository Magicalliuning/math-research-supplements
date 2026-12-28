"""Rational verification of two adjacent contact chords within a common projection."""
from replay_mixed import *

def required(l,u,q):
    # The endpoint of the *initial* interval of positivity is a safe transverse ratio.
    need(0<l<=u<N and hi(l)<q<=Q,'bridge angle or norm')
    snmax=sn(l,u)[1]
    a,b=0,min(2*Q,(snmax*Q)//(2*q))
    def g(m):return q*(Q*Q+m*m)-hi(l)*Q*Q-snmax*Q*m
    for _ in range(18):
        m=(a+b+1)//2
        if g(m)<0:b=m-1
        else:a=m
    need(a>0 and 2*q*a<=snmax*Q and g(a)>=0,'not before first root')
    return a
def contacts(l,u,q,t):
    need(0<=t<l and u-t<R and t<R,'bridge tilt')
    a=required(l,u,q)
    m,z=cs(l-t,u-t);p,r=sn(l-t,u-t)
    f=sn(l,u)[0]
    sv=f-up(a*hi(l),Q)
    h=m+(a*p)//Q;k=z+up(a*r,Q)
    need(min(sv,m,h,k,f)>0,'projection sign')
    b=min(Q-1,q*h//hi(t))
    c=min(b-Q//400,q*m//hi(t))
    y=(c*lo(t)//Q)*f//z
    w=min(y,(b*lo(t)//Q)*sv//k)
    need(0<c<b<Q and 0<w<=y<=2*Q,'projected chain')
    return b,w,c,y

def fanlines(S,t,n):
    def side(sign):
        for f in (range(2,90,2) if n==12 else angles[:7 if n==2 else 15]):
            z=t+sign*f*D
            if abs(z)>R:continue
            a=up(hi(t)*S(z),lo(R-f*D))
            d=lo(t)*lo(z)//hi(R-f*D)
            if max(a,d)<=1000*Q:
                need(min(a,d)>=0,'nonnegative line parameters')
                yield a,d
    p,m=list(side(-1)),list(side(1))
    need(p and m,'no support')
    return 3*up(S(t)*Q,lo(t)),p,m

def multichord(b,w,c,y,eta,end,p,m,n,lower=None):
    # x=3 Q u throughout. The two closest chords meet at (b,w).
    need(eta*(Q-b)<w*Q and eta*(b-c)<b*y-c*w,'partition at middle')
    def cut(x,upward):
        num=(eta-w)*x;den=3*b
        return eta+(up(num,den) if upward else num//den)
    def best(lines,t):
        return min(lines,key=lambda v:v[0]*M-v[1]*t)
    def side(first):
        h,a,f,g=(Q,b,0,w) if first else (b,c,w,y)
        if end<h:return
        def Y(e,t):return up(e[0]*M-e[1]*t,M)
        def val(t,z,top):
            v=3*(h*g-a*f-(h-a)*z)+t*(g-f)
            return up(v,M) if top else v//M
        if not first:need(val(h,Y(best(p,h),h),False)>0,'separation at distal threshold')
        def near_pair(s,l,r):
            e=best(p,s)
            take=first and M*cut(s,True)<e[0]*M-e[1]*s
            return [val(x,cut(x,True) if take else Y(e,x),False) for x in (l,r)]
        def far_pair(s,l,r):
            e=best(m,s)
            take=not first and M*cut(s,False)>e[1]*s-e[0]*M
            middle=first and lower is not None and M*lower(s)>e[1]*s-e[0]*M
            return [val(x,cut(x,False) if take else lower(x) if middle else -Y(e,x),True) for x in (l,r)]
        def steps(start,stop):
            for i in range(n):
                l=start+(stop-start)*i//n;r=start+(stop-start)*(i+1)//n
                if l<r:yield l,r,(l+r)//2
        score=0
        for l,r,s in steps(a,h):
            v,z=near_pair(s,l,r)
            if z<=0:continue
            if v<0:l+=up(-v*(r-l),z-v);v=0
            score+=integral(l,r,v,z)
        for l,r,s in steps(h,end):
            v,z=near_pair(s,l,r)
            if min(v,z)<0:v,z=near_pair(l,l,r)
            if min(v,z)<0:v=z=0
            f0,f1=far_pair(s,l,r)
            score-=integral(l,r,max(v,f0),max(z,f1))-integral(l,r,v,z)
        need(score>0,'partitioned moment')
    side(True);side(False)
class FanCheck(SplitCheck):
    def use(self,idx,t,n,tag,v):
        if idx<30:return super().use(idx,t,n,tag,v)
        i,j=divmod(idx-30,3)
        need(0<=i<2 and j==i+1 and self.steps[i]==2,'two-edge fan')
        need(tag==4 and n in (2,4,6,12) and -Q<=v<=2*Q,'fan syntax')
        B=self.B
        need(B[j][i]<INF and max(B[i])<INF,'finite radii')
        q=Q**2//B[j][i]
        b,w,c,y=contacts(self.shape.L[i*2],self.shape.U[i*2],q,t)
        def S(z):
            a=self.shape.col(i,j,z)[0]
            return up(max(x*y for x,y in zip(B[i],a)),Q)
        end,p,m=fanlines(S,t,n)
        multichord(b,w,c,y,v,end,p,m,n)
        raise Contradiction
def verify(name):
    if name=='full222':
        plan=((bare(2),bare(2),bare(4)),(2,2),7,(-1,-1),True)
    else:raise ValueError(name)
    with open('proof/'+name+'.cert','rb') as f:replay(name,f,(plan,None,None),FanCheck)
if __name__=='__main__':
    for name in sys.argv[1:]:verify(name)
