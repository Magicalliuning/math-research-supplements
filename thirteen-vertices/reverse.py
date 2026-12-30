"""Ray moment measured with the later endpoint as apex and the earlier as contact."""
from lens import *
import arc7ratio
ZETAS=(0,8,14,20,-6,-12,-18,26)
class Reversed:
    def __init__(self,box,k,turn):
        super().__init__(box,k,turn)
        self.revstart=len(self.axes)
        if self.revstart!=6*self.m:raise ValueError('axis count')
        self.axes.extend((i,None,None,None,'reverse') for i in range(1,self.m+1) for v in ZETAS)
    def test(self,j,a,b,how,parts=1,steps=12):
        if j<self.revstart:return super().test(j,a,b,how)
        if how!='core':return False
        i=self.axes[j][0]
        return self.backward(i,ZETAS[(j-self.revstart)%len(ZETAS)]*D,a,b)
    def backward(self,i,z,a,b):
        l,u=self.box[i-1]
        if not l or not a[i] or max(abs(l-z),abs(u-z))>=RIGHT:return False
        norm=ratios if isinstance(self,Bridge) else arc7ratio.normalize
        n=norm(self.box,a,b,i)
        p=(l,u,0,0)
        def support(t):
            c,_=bd.turn_row(self.K,self.box,self.sigs,i,p,-t)
            return direct(n,c)
        H=lo(z);h=hi(z)
        d=ceildiv(support(z)*V,H)
        if 3*d<V:return True
        if 2*d>V:return False
        r=max(V*V//self.cs[i-1],a[i-1]*V//b[i])
        q=min(V-1,r*lo(max(abs(l-z),abs(u-z)))//h)
        m=hi(max(0,l-z,z-u))
        w=q*H*lo(RIGHT-l)//(V*m)
        if not w:return False
        lines=([],[])
        for side,sgn in enumerate((-1,1)):
            for step in BENDS:
                phi=step*D
                t=z+sgn*phi
                if abs(t)>RIGHT:continue
                lines[side].append((ceildiv(support(t)*h,lo(RIGHT-phi)),H*lo(t)//hi(RIGHT-phi)))
        return many_ray(d,q,w,*lines,n=2)
class ReturnArc(Reversed,Bridge):pass
def read_return(f):
    install_lens()
    run(BR,f,False,ReturnArc,start=start_bridge(BR))
if __name__=='__main__':
    op,path=sys.argv[1:]
    if op!='replay':raise ValueError('operation')
    with open(path,encoding='ascii',newline='') as f:read_return(f)
