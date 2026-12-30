"""Centered fork: root in the middle of the three-marker order, arbitrary tangent."""
from replay_sext import *

def yaw(a,b,bend):
    need(0<=a<=3 and 0<=b<=3 and a+b>0,'tangent weights')
    if not b:return Q,Q
    if not a:return bend
    l,r=bend
    low=(a*a+b*b)*Q+2*a*b*l
    high=(a*a+b*b)*Q+2*a*b*r
    if low<=0:return -Q,Q
    q=ceilroot(Q*high)
    p=ceilroot(Q*low)-1
    need(0<p<q,'direction denominator')
    x=a*Q+b*l;y=a*Q+b*r
    return max(-Q,x*Q//(p if x<0 else q)),min(Q,up(y*Q,p if y>0 else q))

def wing_point(x,y,t):
    a,b=x;c,d=y
    need(c>0 and c<=d and a<=b and abs(t)<78*D,'transverse coordinate')
    l=(a-Q)*Q//(c if a<Q else d)
    r=up(b*Q,c if b>=0 else d)
    if t>=0:
        l+=lo(R-t)*Q//hi(t)
        r+=up(hi(R-t)*Q,lo(t))
    else:
        l-=up(hi(R+t)*Q,lo(t))
        r-=lo(R+t)*Q//hi(t)
    need(r>l,'point width')
    w=min(c,Q**2//(r-l))-4
    x=Q+l*w//Q
    need(0<w<=c and x>0 and x*Q>=r*w,'common point in triangle')
    return x,w

def wing_lines(S,t,n):
    need(abs(t)<78*D and n in (2,4,12),'sweep specification')
    p=[];m=[]
    for phi in (range(2,90,2) if n==12 else angles[:7 if n==2 else 15]):
        d=D*phi
        for z,bank in [(t-d,p),(t+d,m)]:
            need(abs(z)<=N,'support angle')
            a=up(hi(t)*S(z),lo(R-d))
            b=lo(t)*lo(z)//hi(R-d) if lo(z)>=0 else hi(t)*lo(z)//lo(R-d)
            if max(a,abs(b))<=1000*Q:bank.append((a,b))
    need(p and m,'lines on both sides')
    return short_tail(3*up(S(t)*Q,lo(t)),p,m),p,m

class Rotor(BranchCheck):
    def begin(self,box,steps,skip):
        a=self.shape
        if a.L[1]>a.U[1]:raise Contradiction
        need(skip in (0,1,2,3) and all(d in (1,2,3) for d in steps),'fork model')
        for k,d in enumerate(steps):
            j=2*k
            u=hi(a.L[j]) if d==1 else up(Q+hi(a.L[j]),2) if d==2 else cap(2,N-a.L[j])
            self.tighten(1,j,u)
            if skip>>k&1:self.tighten(j,1,reciprocal(lo(a.U[j])))
        for k,(l,h) in enumerate(box[3:5]):
            self.tighten(1,2*k,h)
            if l:self.tighten(2*k,1,reciprocal(l))
        a.prepare(box,self.B,self.wings)
    def leaf(self,box,steps,skip,w):
        self.strips=None
        if len(w)>=12 and len(w)%6==0 and w[-5]==99:
            need(540<w[-11]<572 and w[-6]==w[-12],'tangent record')
            self.strips=w[-4:];w=w[:-6]
        super().leaf(box,steps,skip,w)
    def use(self,idx,t,n,tag,v):
        if idx<9:return super().use(idx,t,n,tag,v)
        need(self.strips is not None and 540<idx<572,'arm code')
        mask=idx-540;d=self.shape;B=self.B
        a,b=divmod(v,10)
        ell,rr=yaw(b,a,d.bend),yaw(a,b,d.bend)
        need(max(B[1])<INF,'finite root ratios')
        def S(z):
            top=d.H[1](abs(z))
            for i,w,g,aligned in [(2,z,rr,b==0),(0,-z,ell,a==0)]:
                l,h=d.L[i],d.U[i]
                c=mul(cs(w,w),cs(l,h))[0]+mul(sn(w,w),mul(g,sn(l,h)))[0]
                v=inv(c,True)
                if aligned:v=min(v,max(abs(l-w),abs(h-w)))
                top=max(top,up(B[1][i]*d.H[i](v),Q))
            return top
        end,p,m=wing_lines(S,t,n)
        pts=[]
        for ix in range(5):
            if not mask>>ix&1:continue
            if ix==2:
                pts.append((Q,0))
                continue
            sign=1 if ix>2 else -1
            i=2 if sign==1 else 0
            g=rr if i else ell
            l,h=d.L[i],d.U[i]
            need(0<l<=h<N and B[i][1]<INF and g[0]>0,'endpoint data')
            q=Q**2//B[i][1]
            need(0<q<=Q,'endpoint ratio')
            x=cs(l,h);y=sn(l,h)
            if ix in (0,4):X,Y=x,mul(g,y)
            else:
                need(self.steps[i//2]==2,'two-step forced contact')
                tau=required(l,h,q)
                X=x[0]+tau*y[0]//Q,x[1]+up(tau*y[1],Q)
                e,f=mul(g,(y[0]-up(tau*x[1],Q),y[1]-tau*x[0]//Q))
                den=4*q*(q-x[1])
                rad=max(0,y[1]**2-den)
                slope=ceilroot(up(rad*Q**2,den))
                err=up(up(tau*slope,Q)*ceilroot(Q*Q-g[0]**2),Q)
                Y=e-err,f+err
            u,v=wing_point(mul((q,q),X),mul((q,q),Y),sign*t)
            pts.append((u,sign*v))
        both_sides(pts,end,p,m,n,tag,self.strips)
        raise Contradiction
