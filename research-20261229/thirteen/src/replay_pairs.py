"""Two exact two-step bridges. Every auxiliary bit names an actual
contact on the first link, on the second link or on the common baseline."""
from replay_duo import two_wings
from replay_sext import *
from replay_minimal import read

class TwinSide(Limited):
    def prepare(self,box,B,wings):
        self.depth=wings
        self.floor=[]
        for i in range(2):
            r=B[i+1][i]
            self.floor.append(max(box[3+i][0],0 if r==INF else Q*Q//r))
    def bounded(self,i,t,v):
        f=self.H[i](t)
        if i<2 and self.depth[i]==2:
            f=max(f,two_wings(self.floor[i],self.L[2*i],t,v))
        return f

class TwoTwo(Sext):
    shape_kind=TwinSide
    def pivot(self,mask,t,n,cut,aux):
        need(self.steps==(2,2) and 0<mask<128 and (mask&~77)==0,'only R,T,P,D')
        super().pivot(mask,t,n,cut,aux)
    def along_second(self,mask,t,n,cut,aux):
        # There are just two additional contacts in the last plane.
        need(mask==12 and len(aux)==5 and not any(aux[1:]),'two terminal chords')
        d=self.shape;B=self.B;l,u=d.L[2],d.U[2]
        need(0<=t<min(l,R) and u-t<R and n in (2,4,12),'second axis')
        need(max(B[1])<INF and B[2][1]<INF,'finite ratios')
        q=Q**2//B[2][1]
        def S(z):
            return up(max(a*b for a,b in zip(B[1],d.col(1,2,z)[0])),Q)
        end,p,m=fanlines(S,t,n)
        end=short_tail(end,p,m)
        if end<Q:raise Contradiction
        if cut==-3*Q:cut=None
        else:
            need(abs(cut)<=2*Q,'opposite chord')
            def left():
                yield 0,0
                sa=d.bend[0];a,b=d.L[0],d.U[0]
                if sa<=0:return
                h,g=d.dot(t,t,a,b)
                if h>0 and B[0][1]<INF:
                    py=sn(a,b)[0]*sa//Q
                    x=min(Q-1,(Q**2//B[0][1])*h//hi(t))
                    if x>0:yield x,(x*lo(t)//Q)*py//g
                # An actual two-step link also satisfies the three-step
                # inequalities with its first vertex repeated.
                r=Q**2//B[1][0];sm=sn(a,b)[1]
                tau=0
                for f in (10,11,13,15):
                    A=2*r-up(5*Q,f);C=A-hi(a)-f*Q//20
                    if C<=0 or A<=0:continue
                    sq=sm*sm-4*A*C
                    if sq<0:raise Contradiction
                    tau=max(tau,(sm*sa-Q*ceilroot(sq))//(2*A))
                if tau>0:
                    x=min(Q-1,Q-up(tau*hi(R-t),lo(t)))
                    if x>0:yield x,x*tau//(Q-tau*lo(R-t)//hi(t))
            for x,w in left():
                try:separation(end,x,w,m,n,cut)
                except ValueError:continue
                break
            else:raise ValueError('no opposite witness')
        def pt(a,b,yy):
            need(0<a<=b and yy>0,'second projection')
            x=min(Q-1,q*a//hi(t))
            return x,(x*lo(t)//Q)*yy//b
        a,b=cs(l-t,u-t);y=sn(l,u)[0]
        tau=limit_tau(l,u,q,2);h,g=sn(l-t,u-t)
        seq=[(Q,0)]
        for x,w in (pt(a+tau*h//Q,b+up(tau*g,Q),y-up(tau*hi(l),Q)),pt(a,b,y)):
            z=min(x,seq[-1][0]-Q//400)
            need(z>0,'contact order')
            seq.append((z,z*w//x))
        partition(seq,end,p,m,n,aux[:1],cut)
def paired(name):
    k={'pair22':'22224','pairT':'22004','pairA':'20024'}[name]
    h,w,s,z,_=map(int,k)
    plan=((bare(max(2,h)),bare(max(2,s)),bare(4)),(2,2),7,(w,z),True)
    return (plan,None,None),TwoTwo,()
if __name__=='__main__':
    for v in sys.argv[1:]:read(v,*paired(v))
