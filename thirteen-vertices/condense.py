"""Discard two unknown terminal angles but retain their two-step transfer obstruction."""
from backprop import *

def shorter(k):
    if len(k)<4 or len(k)>7 or max(k)>4 or max(k[-3:-1])>3 or k[-1]!=4:
        raise ValueError('profile')
    return k[:-3]+(6,)

def essential(k):
    m=len(k)-3
    return tuple((i,j) for i,j in required(k) if j<=m)

def compressed(k):
    m=len(k)-3
    b,s=initial(k)
    return b[:m],s[:m-1]

class EndSix(Fine):
    def __init__(self,box,k,s):
        short=shorter(k)
        super().__init__(box,short,s)
        self.links=[]
        W=graph(box,self.sigs)
        for i,j in essential(k):
            x=W[i][j]
            if j==i+2:x=min(x,span_angle(box[i],box[i+1],self.sigs[i])[1])
            d=lo(x)
            if d>0:self.links.append((i,j,d))
        self.coeff=tuple(lifted_ratio(k[i],min(FULL,W[i][self.m])) for i in range(self.m))
    def propagate(self,a,b):
        return Jump.propagate(self,a,b) and transfer(self.m,self.coeff,a,b)
    def cap(self,a,b):
        return self.propagate(a,b) and super().cap(a,b) and self.propagate(a,b)

def read(k,f):
    install_globe()
    short=shorter(k)
    run(short,f,False,lambda box,sm,s:EndSix(box,k,s),start=compressed(k))
if __name__=='__main__':
    op,tok,name=sys.argv[1:]
    if op!='replay':raise ValueError('operation')
    with open(name,encoding='ascii',newline='') as f:read(tuple(map(int,tok)),f)
