"""Sharper weighted-width caps for the central path. All lengths fixed point."""
from tighten import *
from chain_proof import verify_actions,enc

SHORT=('end','half','back','two',16,22,30)
TURN=(15,25,35,45,55,65,75)


def wline_test(A,H,w,b,pos,neg):
    if w<=0 or H<=0 or b<=0:return False
    if 3*A<=H:return True
    # 12 int t(1+b t) vs t^2(1+b t), common denominator 324 H^3 V
    p=A*A
    r=H*H*H
    X=162*p*H*V+108*p*A*b-(18*V+4*b)*r
    Y=108*p*A*H*V+81*p*p*b-(4*V+b)*r*H
    # For the 2nd integral the denominator is 324 H^4 V; transverse
    # line evaluated at H*t contributes another H.
    ca,sa=min(pos,key=lambda z:V*X*z[0]-Y*z[1])
    cb,sb=min(neg,key=lambda z:V*X*z[0]-Y*z[1])
    slope=sa+sb
    const=max(V*(ca+cb),slope*A)
    # 12/324=1/27. Equation 54 b^2 int(t+b t^2) W < (3+b)^3/12 * H*w
    return 2*b*b*(X*const-Y*slope)<(3*V+b)**3*r*H*w


class WidthModel(Model):
    def __init__(self,box,K,modes=SHORT):
        super().__init__(box,K,modes)

    def precalc(self,j):
        if j in self.cache:return self.cache[j]
        i,p,c,h,mode=self.axes[j]
        pos=[];neg=[]
        for q in TURN:
            phi=q*D
            co=lo(phi);si=lo(RIGHT-phi)
            for sign,group in ((-1,pos),(1,neg)):
                v,_=group_row(self.K,self.widths,i,p,sign*phi)
                group.append((tuple(ceildiv(x*V,si) for x in v),co*V//hi(RIGHT-phi)))
        self.cache[j]=(pos,neg)
        return pos,neg

    def test(self,idx,a,b,how,parts=1,steps=12):
        if how=='core':return super().test(idx,a,b,how)
        i,p,c,h,mode=self.axes[idx]
        if not a[i] or isinstance(mode,int):return False
        n=normalize(self.box,a,b,i)
        return self.width(n,idx,a,b)

    def width(self,n,idx,a,b):
        i,p,c,h,mode=self.axes[idx]
        H=h[i]
        w=tan(p[0])+tan(p[2])
        if not H or not w:return False
        A=reach(n,c)
        if 3*A<=H:return True
        if 5*A>3*H:return False
        # Lower bound any positive reference projection relative to the child.
        top=H
        prod=V
        for j in range(i-1,-1,-1):
            prod=up(prod,self.cs[j])
            top=max(top,h[j]*V//prod)
        if b[i]:
            top=max(top,max(r*t//b[i] for r,t in zip(a,h)))
        B=min(V,ceildiv(H*V,top))
        L1,L2=self.precalc(idx)
        pos=[(reach(n,v),slope) for v,slope in L1]
        neg=[(reach(n,v),slope) for v,slope in L2]
        return wline_test(A,H,w,B,pos,neg)

    def edge(self,i,a,b):
        if a[i]:
            n=normalize(self.box,a,b,i)
            for idx in self.byedge[i]:
                if isinstance(self.axes[idx][-1],int):continue
                if self.width(n,idx,a,b):return idx,'tail'
        for idx in self.byedge[i]:
            if self.test(idx,a,b,'core'):return idx,'core'
        return None


if __name__=='__main__':
    for K,aa in [((2,3,4),[(20,25),(20,30),(20,35),(35,25),(35,30),(35,35)]),((1,2,3,4),[(0,21,22),(24,36,24),(36,24,24),(36,36,36)]),((0,1,2,3,4),[(36,18,18,36),(18,18,18,18),(30,30,30,30)])]:
        for angles in aa:
            box=tuple((v*D,v*D) for v in angles)
            m=WidthModel(box,K)
            sol=m.solve(8)
            print(angles,None if sol is None else len(sol),flush=True)
            if sol is not None:verify_actions(m,enc(sol))
