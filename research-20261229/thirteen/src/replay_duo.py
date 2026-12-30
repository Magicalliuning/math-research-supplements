"""One reversed step, two forward steps. Covers one optional ancestor."""
from replay_dvb import *
from replay_minimal import read

@lru_cache(65536)
def two_wings(q,l,t,v):
    # R -- P -- D, normalized by |R|. The angle to P is constrained by
    # |2P-R|<=1 and (2P-R).d >= 2q-R.d.
    c,d,u=lo(t),lo(v),hi(l)
    theta=inv(2*q-u,True)
    p=hi(max(0,l-theta)//2)
    phi=inv(q*Q//p if p else Q,True)
    s=(c+lo(min(N,v+theta)))//2
    h=min(cap(3,t),up(p*cap(2,min(N,v+phi)),Q))
    if p:h=min(h,up(p*cap(2,inv(s*Q//p,True)),Q))
    e=Q**2-u*u
    if h<=cap(2,t) or not q or not p or v>=N or e<500*Q:return h
    x=max(0,min(4*Q,(c*Q-d*u)*Q//e))
    y=max(0,min(4*Q,(d*Q-c*u)*Q//e))
    def dual(a,b,w):
        need(a>=0 and b>=0 and w>0,'two-step multipliers')
        z=ceilroot(max(0,Q*Q+a*a+b*b+2*up(a*b*u,Q)-2*(a*c+b*d)))
        r=a-w
        k=up((z*Q-r*p)*p,Q*Q) if 2*r*p<=z*Q else up(z*z,4*r)
        k-=b*q//Q
        return up((Q+ceilroot(max(0,Q*Q+4*w*k)))**2,16*w)
    if x+y:
        for w in (Q,12*Q//10,16*Q//10,max(Q//2,x)):h=min(h,dual(x,y,w))
    return min(h,dual(Q,Q,12*Q//10))

class DuoShape(Limited):
    def prepare(self,box,B,wings):
        self.floor=max(box[4][0],0 if B[2][1]==INF else Q*Q//B[2][1])
    def bounded(self,i,t,v):
        if i!=1:return self.H[i](t)
        return max(self.H[1](t),two_wings(self.floor,self.L[2],t,v))

def cap_wedge(d,X,Y,gain,cos0,q,tip):
    w=Wedge()
    for j in (2,4,7,10,15,24,32,60):
        b=j*(Q//20)
        a=addrange(mul(cos0,(Q//2,)*2),mul(X,(b,b)))
        y=mul(Y,(b,b))
        radius=ceilroot(max(0,Q**2//4+b*b+b*hi(d.L[2])-2*b*q))
        w.ball(mul(gain,a),mul(gain,y)[0],up(radius*Q,cos0[0]),tip)
    w.extend(tip)
    return w

class Duo(DirectThree):
    def __init__(self,box,plan):
        H,self.steps,self.skip,self.wings,quarter=plan
        Check.__init__(self,DuoShape(box[:3],H),quarter)
    def begin(self,box,steps,skip):
        need(steps==(1,2) and skip==2,'one plus two')
        Rotor.begin(self,box,steps,skip)
    def sweep(self):
        Check.sweep(self)
    def use(self,idx,t,n,cut,code):
        if idx<9:return Check.use(self,idx,t,n,cut,code)
        need(self.strips is not None and 700<idx<828 and abs(t)<78*D,'arc support record')
        mask=idx-700;d=self.shape;B=self.B
        need((mask&22)==0 and max(B[1])<INF,'one edge on first arm')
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
                       up(B[1][2]*cap(4,dist[2]),ca[0]),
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
            for j in (1,):
                if not mask>>(j+4)&1:continue
                wedge=cap_wedge(d,x,y,gain,ca,q,end.point(0,True))
                if q>hi(l):
                    side=sn(l,h);c=cs(l,h)
                    A=q;C=q-c[1]
                    tau=limit_tau(l,h,q,2)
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


def duo_rule(name):
    need(name=='duo82','specific halo')
    plan=((bare(3),band_profile(2,82),bare(4)),(1,2),2,(-1,-1),True)
    return (plan,None,None),Duo,()

def halo():
    from replay_154 import predecessor
    v=predecessor(Path('proof/outer0054.cert').read_bytes(),bare(0),bare(6))
    need(all(100*hi(R-h)<=82*r and 100*Q<=185*r and h<R for h,r in v),'long arm halo')
    print('PASS predecessor for fork, transverse <= 82/100',len(v),flush=True)
if __name__=='__main__':
    halo()
    read('duo82',*duo_rule('duo82'))
