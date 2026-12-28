"""Additional fixed small tilt tests on the current arc."""
from fine import *
PIN=(4,2,6,8,0,10,13,16)

class Pins(Fine):
    def __init__(self,box,k,turn):
        super().__init__(box,k,turn)
        self.first=len(self.axes)
        for i in range(1,self.m+1):
            self.axes.append((i,None,None,None,'pin'))
        self.fixed={}
    def pin(self,i,t,n,a,b):
        l,u=self.box[i-1]
        if not l or t>l or u-t>=RIGHT:return False
        p=(t,t,l-t,u-t)
        c,h=turn_row(self.K,self.box,self.sigs,i,p)
        H=h[i-1]
        g=suffix(self.K[i:],u-t,self.box[i:])
        A=budget(n,c,i,g)
        if 3*A<H:return True
        if 2*A>H:return False
        r=a[i]*V//b[i-1]
        if 3*prefix(n,c,i)<H:
            if not g:return True
            r=max(r,H*V//(3*g))
        B=min(V-1,r*h[i]//hi(t))
        if B<V//3:return False
        w=B*H*lo(RIGHT-l)//(V*hi(l-t))
        if w<=0:return False
        spec=self.fixed.get((i,t))
        if spec is None:
            self.axes.append((i,p,c,h,'fixed'))
            index=len(self.axes)-1
            self.specs.pop((index,True),None)
            spec=self.data(index,True)
            self.axes.pop()
            self.fixed[i,t]=spec
        plus,minus=([(budget(n,x,i,k),s) for x,k,s in side]+[(n[0],0)] for side in spec)
        return many_ray(ceildiv(A*V,H),B,w,plus,minus,n=2)
    def test(self,j,a,b,how,parts=1,steps=12):
        if j<self.first:return super().test(j,a,b,how)
        i=self.axes[j][0]
        if not a[i-1] or how!='core':return False
        n=normalize(self.box,a,b,i-1)
        return any(self.pin(i,x*D,n,a,b) for x in PIN)

def read(k,f):
    install()
    m=len(k)-1
    run(k,f,False,Pins,start=(((0,RIGHT),)*m,((-UNIT,UNIT),)*(m-1)))
if __name__=='__main__':
    op,token,name=sys.argv[1:]
    if op!='replay':raise ValueError('operation')
    with open(name,'r',encoding='ascii',newline='') as f:read(tuple(map(int,token)),f)
