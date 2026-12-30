"""True 4+6 arms with exactly one terminal at each end, and one of two external branches."""
from replay_duo import *
from replay_rank import surcharge
from replay_outer6 import domains
class Crossing(DirectThree):
    def __init__(self,box,plan):
        H,self.steps,self.skip,self.wings,quarter=plan
        Check.__init__(self,Limited(box[:3],H),quarter)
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
        mode,code=divmod(code,100000)
        need(mode in (0,1,2),'tail choice')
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
        depths=[]
        def S(z,count=False):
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
            if count:
                # The first central group has no more than three relevant
                # entries. The two outer groups have unique terminals.
                depths.extend([up(up(d.H[1](u)*Q,ca[0])*Q,lo(t))]*3)
                for i,j in ((0,3),(2,4)):
                    def upper(k):
                        return up(up(B[1][i]*cap(k,dist[i]),ca[0])*Q,lo(t))
                    depths.extend([upper(j)]+[upper(j-1)]*3)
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
        if mode:S(t,True)
        cost=surcharge(Q,seq,depths,mode)
        both_sides(seq,stop,p,minus,n,cut,self.strips,cost)
        raise Contradiction



def cross_rule():
    H=domains()
    plan=((bare(3),H.__getitem__,bare(4)),(1,2),2,(-1,-1),True)
    return (plan,None,None),Crossing,()
if __name__=='__main__':read('cross6',*cross_rule())