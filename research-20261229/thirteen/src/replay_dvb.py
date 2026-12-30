"""Independent integer reader for one direct side and a three-edge main arm.

A ball for the actual intermediate vertex and a second projected point
obtained by interpolation are never identified.  Each must supply a complete
pair of slopes before the reader can use its triangle.
"""
from replay_rank import addrange,root_range
from replay_rotor import *

@lru_cache(65536)
def last_wing(q,l,t,v):
    (rp,p),ell=balls(l,q)
    base=cap(2,t)
    if not p:return base
    u,c,d=hi(l),lo(t),lo(v)
    z=center_min(c,d,ell,1)
    bound=min(cap(4,t),up(p*cap(2,inv(z*Q//p,True)),Q))
    if bound<=base or v>=N or q<=0 or Q*Q-u*u<=Q*500:return max(base,bound)
    def clip(z):return max(0,min(3*Q,z))
    X=clip((c*Q-d*u)*Q//(Q*Q-u*u))
    Y=clip((d*Q-c*u)*Q//(Q*Q-u*u))
    def estimate(x,y,b):
        need(x>=0 and y>=0 and b>0,'dual weights')
        R2=Q**2+x*x+y*y+2*up(x*y*u,Q)-2*x*c-2*y*d
        r=x+ceilroot(max(0,R2))
        j=2*x-b
        # Supremum of r z - j z^2 over 0 <= z <= p/Q in real units.
        if 2*j*p<=r*Q:k=up((r*Q-j*p)*p,Q*Q)
        else:k=up(r*r,4*j)
        k-=y*q//Q
        # 4 H - 2 sqrt(H/b) <= k, by the three-factor arithmetic-geometric mean.
        return up((Q+ceilroot(max(0,Q**2+4*b*k)))**2,16*b)
    if 2*X>Q//2:
        for h in (max(Q//4,min(22*Q//10,2*X-Q*X//(2*p))),Q,13*Q//10):
            bound=min(bound,estimate(X,Y,h))
    if Y>=Q//2:bound=min(bound,estimate(Q//2,Y,Q))
    if Y>=Q//3:bound=min(bound,estimate(X,Q,13*Q//10))
    return max(base,bound)

class VSide(Limited):
    def prepare(self,box,B,wings):
        self.d_floor=max(box[4][0],0 if B[2][1]==INF else Q**2//B[2][1])
        self.disks=balls(self.L[2],self.d_floor)[1]
    def bounded(self,i,t,v):
        if i==1:return last_wing(self.d_floor,self.L[2],t,v)
        return self.H[i](t)

VOID=99*Q
def disk_slope(a,b,r):
    if b<=r or b>9*Q or abs(a)>9*Q:return VOID
    den=b*b-r*r
    u=up(Q*(a*b+r*ceilroot(a*a+den)),den)
    if abs(u)>=80*Q:return VOID
    if u*b<a*Q+r*ceilroot(Q**2+u*u):u+=3
    u=max(u,0)
    if u*b<a*Q+r*ceilroot(Q**2+u*u):return VOID
    return u

class Wedge:
    def __init__(self):
        self.L=self.R=self.S=VOID
    def rectangle(self,x,y):
        a,b=x;c,d=y
        if a>b or c<=0 or c>d:return
        need(self.L==self.R==self.S==VOID,'distinct contact rectangles')
        self.L=up(Q*b,c if b>=0 else d)
        self.R=up(Q*(Q-a),c if Q>=a else d)
    def ball(self,X,Y,r,tip):
        need(r>=0,'ball radius')
        a,b=X
        if r>=4*Q or max(abs(a),abs(b),abs(Y))>6*Q:return
        self.L=min(self.L,disk_slope(b,Y,r))
        self.R=min(self.R,disk_slope(Q-a,Y,r))
        x,y=tip
        if y>0:self.S=min(self.S,disk_slope(y-Y,a-x,r))
    def extend(self,tip):
        x,y=tip;r,s=self.R,self.S
        if y<=0 or x>=Q or max(abs(r),abs(s))>80*Q:return
        a,b=y*Q-s*(Q-x),Q*Q-r*s
        if a<=0 or b<=0 or r*y>=(Q-x)*Q:return
        v=a*Q//b
        if 0<v<=2*Q:
            # Intersection of X+rY=1 and sX+Y=s x+y. We may slide it towards (1,0).
            self.L=min(self.L,up(Q*Q,v)-r)
    def point(self,t,horizon=False):
        if max(self.L,self.R)>=90*Q or self.L+self.R<=0:
            if horizon:return 0,0
            raise ValueError('no triangle')
        y=min(19*Q//10,Q**2//(self.L+self.R))-4
        a,b=-self.R,self.L
        if t>=0:
            a+=lo(R-t)*Q//hi(t);b+=up(hi(R-t)*Q,lo(t))
        else:
            a-=up(hi(R+t)*Q,lo(t));b-=lo(R+t)*Q//hi(t)
        x=Q+y*a//Q
        if y<=0 or x*Q<b*y or (x<=0 and not horizon):
            if horizon:return 0,0
            raise ValueError('triangle contains no lattice representative')
        return x,y

def bridge_balls(d,start,end,side,gain,cos0,q,tip,order):
    result=Wedge()
    def offer(x,y,r):
        tx=mul(gain,x);ty=mul(gain,y)
        result.ball(tx,ty[0],up(r*Q,cos0[0]),tip)
    for den,a,b,first,last in d.disks:
        def centre(x,y):
            if order==0:
                return (2*Q*x[0]+b*y[0])//den,up(2*Q*x[1]+b*y[1],den)
            return ((a*x[0]+2*b*y[0])*Q//(a*den),
                    up((a*x[1]+2*b*y[1])*Q,a*den))
        offer(centre(start,end),centre((0,0),side),first if order==0 else last)
    for mu in (450,800,1500,2800,4800):
        b=mu*(Q//2000)
        for z in (500,600,700,775,840,900,950,1000):
            lam=z*(Q//1000)
            need(lam>0 and b>=0,'support multipliers')
            if order==0:
                a=Q//2+up(b*Q,2*lam)
                offset=b*(lam-4*q)
            else:
                k=2*Q-up(Q*Q,2*lam)
                a=Q*Q//(2*k)
                rho=Q*Q-2*k*a
                slack=20*Q+up(2*rho,Q)*Q
                need(k>0 and 0<=rho<=slack,'radius slack')
                offset=a*lam-2*b*q+slack
            radius=ceilroot(max(0,a*a+b*b+2*up(a*b*hi(d.L[2]),Q)+offset))
            center=addrange(mul((a,a),start),mul((b,b),end))
            offer(center,mul((b,b),side),radius)
    result.extend(tip)
    return result

class DirectThree(Rotor):
    def __init__(self,box,plan):
        H,self.steps,self.skip,self.wings,quarter=plan
        Check.__init__(self,VSide(box[:3],H),quarter)
    def begin(self,box,steps,skip):
        need(steps==(1,3) and skip==10,'direct three-edge rule')
        Rotor.begin(self,box,steps,2)
    def sweep(self):
        self.tighten(2,1,3*cap(4,self.shape.U[2]))
        super().sweep()
    def leaf(self,box,steps,skip,w):
        self.strips=None
        if len(w)>=12 and len(w)%6==0 and w[-5]==99:
            need(700<w[-11]<828 and w[-6]==w[-12],'long-arm pair')
            self.strips=w[-4:];w=w[:-6]
        BranchCheck.leaf(self,box,steps,skip,w)
    def use(self,idx,t,n,cut,code):
        if idx<9:return Check.use(self,idx,t,n,cut,code)
        need(self.strips is not None and 700<idx<828 and abs(t)<78*D,'arc support record')
        mask=idx-700;d=self.shape;B=self.B
        need((mask&6)==0 and max(B[1])<INF,'one edge on first arm')
        inward,coeff=divmod(code,100)
        if inward:
            need(coeff==0 and 0<inward<60*D,'oblique angle')
            l,r=d.bend
            ca=cs(inward,inward);sa=sn(inward,inward)
            m=root_range(Q+l,Q+r);w=root_range(Q-r,Q-l)
            g={0:m,2:m}
        else:
            a,b=divmod(coeff,10)
            g={0:yaw(b,a,d.bend),2:yaw(a,b,d.bend)}
            ca=(Q,Q);sa=w=(0,0)
        gain=(Q*Q//ca[1],up(Q*Q,ca[0]))
        def project(i,x,y):
            return addrange(mul(x,ca),mul(mul(y,w),sa)),mul(y,g[i])
        axes={i:project(i,cs(d.L[i],d.U[i]),sn(d.L[i],d.U[i])) for i in (0,2)}
        def S(z):
            c,h=cs(z,z),sn(z,z)
            u=inv(mul(c,ca)[0],True) if inward else abs(z)
            dist={}
            for i in (0,2):
                h0=sn(-z,-z) if i==0 else h
                x,y=axes[i]
                r=inv(mul(c,x)[0]+mul(h0,y)[0],True)
                if code==(10 if i else 1):
                    zz=z if i else -z
                    r=min(r,max(abs(d.L[i]-zz),abs(d.U[i]-zz)))
                dist[i]=r
            return max(up(B[1][0]*d.H[0](dist[0]),ca[0]),
                       up(B[1][2]*d.H[2](dist[2]),ca[0]),
                       up(d.bounded(1,u,dist[2])*Q,ca[0]))
        stop,p,minus=wing_lines(S,t,n)
        seq=[]
        for i,sign in ((0,-1),(2,1)):
            if not mask&(1 if i==0 else 112):continue
            l,h=d.L[i],d.U[i]
            need(B[i][1]<INF and 0<l<=h<N and g[i][0]>0,'marked direction')
            q=Q**2//B[i][1]
            need(0<q<=Q,'endpoint ratio')
            x,y=axes[i]
            K=mul(gain,(q,q));end=Wedge()
            end.rectangle(mul(K,x),mul(K,y))
            if i==0:
                a0,b0=end.point(-t);seq.append((a0,-b0));continue
            if mask&8:seq.append((Q,0))
            for j in range(2):
                if not mask>>(j+4)&1:continue
                wedge=bridge_balls(d,ca,x,y,gain,ca,q,end.point(0,True),j)
                if j==1 and 2*q>Q+hi(l):
                    side=sn(l,h);c=cs(l,h)
                    A=2*q-Q//2;C=2*q-Q-c[1]
                    tau=limit_tau(l,h,q,3)
                    den=4*A*C
                    ratio=max(0,side[1]**2-den)
                    if ratio<=20000*den:
                        amp=up(tau*ceilroot(up(ratio*Q**2,den)),Q)
                        a=(c[0]+tau*side[0]//Q,c[1]+up(tau*side[1],Q))
                        b=(side[0]-up(tau*c[1],Q),side[1]-tau*c[0]//Q)
                        p0,p1=project(i,a,b)
                        er=up(up(amp*m[1],Q)*sa[1],Q) if inward else 0
                        ew=up(amp*(w[1] if inward else ceilroot(Q**2-g[i][0]**2)),Q)
                        aux=Wedge()
                        aux.rectangle(mul(K,(p0[0]-er,p0[1]+er)),mul(K,(p1[0]-ew,p1[1]+ew)))
                        if aux.L+aux.R<wedge.L+wedge.R:wedge=aux
                seq.append(wedge.point(t))
            if mask&64:seq.append(end.point(t))
        if not mask&112 and mask&8:seq.append((Q,0))
        both_sides(seq,stop,p,minus,n,cut,self.strips)
        raise Contradiction

def dvb_rule(name):
    need(name=='dvb','fixed direction model')
    plan=((bare(2),bare(2),bare(4)),(1,3),10,(-1,-1),True)
    return (plan,None,None),DirectThree,()
if __name__=='__main__':
    for name in sys.argv[1:]:
        with open('proof/'+name+'.cert','rb') as rows:replay(name,rows,*dvb_rule(name))
