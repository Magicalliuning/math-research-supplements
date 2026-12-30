"""Sharp transfer coefficients for earlier groups, including depths zero and one."""
from span import *
import extend44 as ext
from fractions import Fraction as Fr

@cache
def coefficient(k,q,x):
    if not 0<=k<=4 or not 18<=q<=80 or not 0<=x<=FULL:raise ValueError('parameters')
    u=ext.D*q
    d=x*(ext.D//D)
    def maxratio(ell,l,r):
        if k>=ell:t=l
        else:
            v=ext.FULL-Fr((ell+1)*d,ell-k)
            t=max(l,min(r,v))
        return ceildiv(ext.cap(k,d+t)*V,ext.lower_cap(ell,t))
    g1=maxratio(4,0,u)
    g2=ceildiv(maxratio(2,u,ext.RIGHT)*ext.cap(2,u),ext.lower_cap(4,u))
    g3=ceildiv(3*ext.cap(k,d+ext.MID)*V,ext.L(ext.MID))
    return max(g1,g2,g3)

def initial(box,k,sigs,q):
    i=len(k)-2
    if not 1<=i or max(k)>4 or k[-1]!=4:raise ValueError('profile')
    w=graph(box,sigs)
    z=0;r=V
    for j in range(i):
        f=coefficient(k[j],q,min(FULL,w[i][j]))
        z=max(z,ceildiv(r*f,V))
        r=up(r,hi(box[j][0]))
    return min(V,z)

class Cut(Span):
    def __init__(self,box,k,sigs,q):
        super().__init__(box,k,sigs)
        self.bound=initial(box,k,sigs,q)
    def cap(self,a,b):
        i=self.m-1
        b[i]=min(b[i],self.bound)
        return super().cap(a,b)

def factory(q):
    return lambda box,k,turn:Cut(box,k,turn,q)

if __name__=='__main__':
    op,token,q,name=sys.argv[1:]
    if op!='replay':raise ValueError('operation')
    with open(name,'r',encoding='ascii',newline='') as f:
        run(tuple(map(int,token)),f,False,factory(int(q)))
