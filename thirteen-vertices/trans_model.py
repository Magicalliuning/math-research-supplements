"""Apply a certified two-cone envelope to a chain of ancestors."""
from span import *
import extend44 as ext

@lru_cache(maxsize=10000)
def limit_ratio(q,x):
    p=q*ext.D
    z=x*(ext.D//D)
    if not 18<=q<=80 or 5*z>2*(ext.FULL-p):return None
    a=ext.boundary(2,p,z)
    c=ceildiv(3*ext.cap(2,z+ext.MID)*V,ext.L(ext.MID))
    return max(a,c)

def critical(box,k,sigs,q,b):
    i=len(k)-2
    if i<1 or k[-2:]!=(4,4) or max(k[:i])>2:raise ValueError('profile')
    w=graph(box,sigs)
    bound=0
    for j in range(i):
        v=limit_ratio(q,w[i][j])
        if v is None:return V
        bound=max(bound,ceildiv(v*b[j],V))
    return min(V,bound)

class Transfer(Span):
    def __init__(self,box,k,sigs,q):
        super().__init__(box,k,sigs)
        self.q=q
    def cap(self,a,b):
        i=self.m-1
        b[i]=min(b[i],critical(self.box,self.K,self.sigs,self.q,b))
        return super().cap(a,b)

def factory(q):
    return lambda box,k,turn:Transfer(box,k,turn,q)

if __name__=='__main__':
    op,token,q,name=sys.argv[1:]
    if op!='replay':raise ValueError('operation')
    with open(name,'r',encoding='ascii',newline='') as f:
        run(tuple(map(int,token)),f,False,factory(int(q)))
