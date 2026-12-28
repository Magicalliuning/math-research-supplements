"""Angle-transfer checker for consecutive triples R,P,D and P,A,D."""
from replay_joint import *
def ru(x):
    need(x>=0,'square')
    v=isqrt(x)
    return v+(v*v!=x)
Z15=((15,0,1024,77),(18,0,1024,80),(21,0,850,83),(25,76,660,84),(28,79,567,84),(32,80,500,83))
Z16=((22,0,1024,77),(28,0,696,81),(34,78,576,82))
def holding(Z):
    def retain(box,op,v):
        (a,b),(c,d),(s,t),(l,h),y=box
        rel=min([g for z,w,r,g in Z if b<=z*D and w*D<=c and max(abs(s),abs(t))<=r]+[101])
        if op=='K':
            need(not v and 100*l>=rel*Q,'unproved retention')
            return
        u=min(h,up(rel*Q,100))
        need(l<=u,'inconsistent range')
        return box[:3]+((l,u),y)
    return retain
class Oblique(Limited):
    def project(self,t,e):
        best=cap(2,t)
        p=hi(R-t) if t<=R else Q
        for a,b,h,g in self.zones:
            if self.U[1]<b*D:continue
            d=a*D
            simple=up(cap(1,min(N,t+d))*100,g)
            if simple<=best:continue
            s=up(h*Q,W)
            sc=ru(Q*Q-s*s)
            if e*Q<p*(sc-1):
                # Tilt out of the P-D plane is at most e; normalized transverse bound p.
                y=up(ru(p*p-e*e)*s+e*sc,Q)
                dot=((lo(d) if t<=R else Q)*lo(t)-hi(R-d)*y)//Q
                simple=min(simple,up(50*(Q-dot),g))
            best=max(best,simple)
        return best
    def col(self,i,j,z):
        if (i,j,z) in self.fast:return self.fast[i,j,z]
        c,p=super().col(i,j,z)
        L=self.L;U=self.U
        pair=i+j-1
        if pair==1:e=0
        else:
            si=min(lo(R-L[1]),lo(R-U[1]))
            top=sn(L[2-pair],U[2-pair])[1]
            s,t=self.bend
            gap=max(0,s,-t)
            off=ru(Q*Q-gap*gap)
            if i==pair:tmp=hi(R-abs(z))
            else:tmp=max(map(abs,sn(L[pair]-z,U[pair]-z)))
            e=min(Q,up(top*up(off*tmp,Q),si)) if si>0 else Q
        d=self.distances[i,j,z][0]
        out=(self.project(d,e),c[1],c[2])
        self.fast[i,j,z]=out,p
        return out,p
    def outside(self):
        r=super().outside()
        a=self.project(self.U[1],Q);b=self.project(min(N,self.U[1]+5*D),Q)
        r[0]=min(4*a,max(3*a,up(68*b,25)))
        return r
def mixed(Z):
    class MixedCheck(SplitCheck):
        def __init__(self,box,plan):
            H,self.steps,self.skip,self.wings,quarter=plan
            shape=Oblique(box[:3],H)
            shape.zones=Z
            Check.__init__(self,shape,quarter)
    return MixedCheck
def test(tok):
    name=tok.lstrip('rpdmix')
    Z={'15':Z15,'16':Z16}[name]
    if tok=='rpd'+name:
        conf=(((bare(1),bare(2),bare(4)),(1,3),6,(-1,-1),True),None,holding(Z))
        checker=SplitCheck
    elif tok=='mix'+name:
        conf=(((bare(2),bare(1),bare(4)),(1,2),6,(-1,1),True),None,None)
        checker=mixed(Z)
    else:raise ValueError(tok)
    with open('proof/'+tok+'.cert','rb') as f:replay(tok,f,conf,checker)
if __name__=='__main__':
    for tok in sys.argv[1:]:test(tok)
