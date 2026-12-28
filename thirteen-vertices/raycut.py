"""One-point ray moment inequality (R), 100% integer arithmetic."""
from width_chain import *
M=3*V

def sqint(l,h,a,b):
    # M^4 * int_{l/M}^{h/M} 12 t(a+b t)^2 dt
    q=h*h; r=l*l
    return 6*a*a*M*M*(q-r)+8*a*b*M*(q*h-r*l)+3*b*b*(q*q-r*r)

def pick(L,t):
    return min(L,key=lambda x:x[0]*M-x[1]*t)

def raycut(a,b,w,plus,minus,parts=1):
    if not 0<b<V or w<=0:return False
    if 3*a<V:return True
    # Here the ordinate and intercept of a line are V-scaled.
    tmax=3*a
    B=V-b
    P=w*V
    u,s=pick(plus,(b+V)//2)
    C=P-B*u; D0=P+B*s
    x=max(b,ceildiv(-M*C,D0))
    if x>=V:return False
    left=sqint(x,V,C,D0)
    for _ in range(2):
        c,d=pick(plus,tmax)
        e,f=pick(minus,tmax)
        if M*(c+e)>=(d+f)*tmax:break
        tmax=ceildiv(M*(c+e),d+f)
    if tmax<=V:return True
    right=0
    x=V
    for i in range(1,parts+1):
        y=V+i*(tmax-V)//parts
        mid=(x+y)//2
        c,d=pick(plus,mid)
        e,f=pick(minus,mid)
        if M*(P-B*c)+(P+B*d)*x<=0:c,d=u,s
        # Raise the minus intercept to make the sum of lines nonnegative.
        e=max(e,ceildiv((d+f)*y,M)-c)
        right+=sqint(x,y,P+B*e,P-B*f)-sqint(x,y,P-B*c,P+B*d)
        if right>=left:return False
        x=y
    return right<left


def quickreach(n,c):
    return (max(x*y for x,y in zip(n,c))+V-1)//V

R_MODES=('end','half','back','two',15,22,30)
R_PHIS=(8,15,24,34,44,55,67,79)

class RayModel(WidthModel):
    def __init__(self,box,K,modes=R_MODES,parts=1):
        super().__init__(box,K,modes)
        self.corecache={}
        self.parts=parts

    def clines(self,idx):
        if idx in self.corecache:return self.corecache[idx]
        i,p,c,h,mode=self.axes[idx]
        l,u=p[:2]
        pos=[];neg=[]
        for q in R_PHIS:
            v=q*D
            for sign,group in ((-1,pos),(1,neg)):
                ang=max(abs(l+sign*v),abs(u+sign*v))
                if ang>RIGHT:continue
                z,_=group_row(self.K,self.widths,i,p,sign*v)
                group.append((tuple(ceildiv(x*hi(l),lo(RIGHT-v)) for x in z),lo(u)*lo(ang)//hi(RIGHT-v)))
        self.corecache[idx]=(pos,neg)
        return pos,neg

    def core(self,idx,n,a,b):
        i,p,c,h,mode=self.axes[idx]
        l,u=self.box[i-1]
        if not l or p[1]>=RIGHT or (isinstance(mode,int) and mode*D>l):return False
        H=h[i-1]
        if not H:return False
        left=quickreach(n[:i],c[:i])
        A=max(left,quickreach(n[i:],c[i:]))
        if 3*A<H:return True
        if 2*A>H:return False
        ratio=a[i]*V//b[i-1]
        if 3*left<H:
            prod=V
            maxcost=c[i]
            for j in range(i+1,len(c)):
                prod=up(prod,self.cs[j-1])
                maxcost=max(maxcost,up(prod,c[j]))
            if not maxcost:return True
            ratio=max(ratio,H*V//(3*maxcost))
        B=min(V-1,ratio*h[i]//hi(p[0]))
        if B<V//3:return False
        w=B*lo(p[1])*lo(RIGHT-l)//(V*hi(p[2]))
        if w<=0:return False
        L1,L2=self.clines(idx)
        plus=[(quickreach(n,v),slope) for v,slope in L1]+[(n[0],0)]
        minus=[(quickreach(n,v),slope) for v,slope in L2]+[(n[0],0)]
        return raycut(ceildiv(A*V,H),B,w,plus,minus,self.parts)

    def test(self,idx,a,b,how,parts=1,steps=12):
        if how=='tail':return super().test(idx,a,b,how)
        i=self.axes[idx][0]
        if not a[i-1]:return False
        n=normalize(self.box,a,b,i-1)
        return self.core(idx,n,a,b)

    def edge(self,i,a,b):
        if a[i-1]:
            n=normalize(self.box,a,b,i-1)
            for idx in self.byedge[i]:
                if self.core(idx,n,a,b):return idx,'core'
        if a[i]:
            n=normalize(self.box,a,b,i)
            for idx in self.byedge[i]:
                if isinstance(self.axes[idx][-1],int):continue
                if self.width(n,idx,a,b):return idx,'tail'
        return None

if __name__=='__main__':
    from chain_proof import main
    main(RayModel)
