"""Check simultaneous contacts via tilt, projection and a common cutting line."""
from replay_wide import *
from replay_parent import angles,M,integral
from math import isqrt
def separation(end,b,w,side,parts,eta):
    # t units 1/M, y units 1/Q. Split at y=eta*(1-X) with eta in units 1/Q.
    def line(u):return min(side,key=lambda a:a[0]*M-a[1]*u)
    def low(l,u):
        a,d=l
        return (w*(M+u)-3*(Q-b)*up(a*M-d*u,M))//M
    p,r=line(Q)
    if p*M-r*Q<(M+Q)*eta:return
    need(0<b<Q and 0<w<8*Q and low((p,r),Q)>0,'missing contact')
    C=up(w*Q-eta*(Q-b),Q)
    need(C>0,'contact on wrong side')
    def high(x):return up(C*(M+x),M)
    credit=0
    for i in range(parts):
        a=b+(Q-b)*i//parts;c=b+(Q-b)*(i+1)//parts
        e=line((a+c)//2);l=low(e,a);r=low(e,c)
        if r<=0:continue
        if l<0:a+=up(-l*(c-a),r-l);l=0
        credit+=integral(a,c,l,r)
    for i in range(parts):
        a=Q+(end-Q)*i//parts;c=Q+(end-Q)*(i+1)//parts
        e=line((a+c)//2)
        if low(e,a)<0:e=line(a)
        l=low(e,a);r=low(e,c)
        need(min(l,r)>=0,'distal chord')
        credit+=integral(a,c,l,r)-integral(a,c,max(l,high(a)),max(r,high(c)))
    need(credit>0,'two-sided moment')
class SplitCheck(BranchCheck):
    def use(self,idx,t,n,tag,v):
        if idx<9:return super().use(idx,t,n,tag,v)
        self.split(idx-9,t,n,tag,v)
        raise Contradiction
    def split(self,j,t,n,tag,v):
        need(j in (0,2) and abs(t)<R and n in (2,3,4,5,6,12) and tag in (0,1) and -2*Q<=v<=2*Q,'split syntax')
        b=self.B;d=self.shape
        need(max(b[1])<INF,'norm')
        def S(q):
            f=d.col(1,j,q)[0]
            return up(max(h*y for h,y in zip(b[1],f)),Q)
        a=up(S(t)*Q,lo(t))
        if a*3<Q:return
        need(a<2*Q,'depth')
        def edges(sign):
            for f in angles[:7+tag*8]:
                v=t+sign*f*D
                if abs(v)>R:continue
                m=up(hi(t)*S(v),lo(R-f*D));h=lo(t)*lo(v)//hi(R-f*D)
                if max(m,h)<=1000*Q:yield m,h
        plus,minus=[list(edges(z)) for z in (-1,1)]
        need(plus and minus,'lines')
        # Any upper and lower line crossing before the end shortens the full negative side.
        stop=3*a
        for _ in range(3):
            x,y=min(plus,key=lambda e:e[0]*M-e[1]*stop)
            i,k=min(minus,key=lambda e:e[0]*M-e[1]*stop)
            if y+k:stop=min(stop,up(M*(x+i),y+k))
        if stop<Q:return
        for i,sg,ee in ((j,1,plus),(2-j,-1,minus)):
            L,U=d.L[i],d.U[i]
            py=min(lo(R-L),lo(R-U))
            if sg<0:
                py=py*max(0,d.bend[0])//Q
                l,u=d.dot(t,t,L,U)
            else:l,u=cs(L-t,U-t)
            rho=Q*Q//b[i][1] if b[i][1]<INF else 0
            x=min(Q-1,rho*max(l,0)//hi(t))
            w=(x*lo(t)//Q)*py//u if u>0 else 0
            separation(stop,x,w,ee,n,v*sg)
# Cells in (angle cap, final chord floor, turn cap, first radius floor).
ZONES=((15,0,1024,77),(18,0,1024,85),(22,0,960,83),(28,0,696,81),(34,78,576,82))
def inzone(box,op,v):
    (a,b),(p,d),(s,t),(l,h),y=box
    r=min([g for k,q,j,g in ZONES if b<=k*D and p>=q*D and t<=j]+[101])
    if op=='K':
        need(not v and 100*l>=r*Q,'connector range')
        return
    h=min(h,up(r*Q,100))
    need(l<=h,'connector outside')
    return box[:3]+((l,h),y)
def run(tok):
    if tok=='rpd3':
        conf=(((bare(1),bare(2),bare(4)),(1,3),6,(-1,-1),True),None,inzone)
        with open('proof/rpd3.cert','rb') as f:replay(tok,f,conf,SplitCheck)
    else:raise ValueError(tok)
if __name__=='__main__':
    for tok in sys.argv[1:]:run(tok)
