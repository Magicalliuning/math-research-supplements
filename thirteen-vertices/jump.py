"""Exclude every two-step bypass that would generate a previously forbidden profile."""
from globe import *
from residue import leq

BASES=((4,4),(3,3,4),(2,4,4),(1,2,3,4),(1,1,4,4))

def reduce(k,i,h):
    return k[:i]+(max(k[t]+t-i for t in range(i,h)),)+k[h:]
def forbidden(k,i,h):
    return any(leq(reduce(k,i,h),row) for row in BASES)

def required(k):
    return tuple((i,h) for i in range(len(k)-2) for h in range(i+2,len(k)) if forbidden(k,i,h))
def initial(k):
    m=len(k)-1
    sig=tuple((0,UNIT) if forbidden(k,j,j+2) else (-UNIT,UNIT) for j in range(m-1))
    return ((0,RIGHT),)*m,sig

class Jump(Fine):
    def __init__(self,box,k,sigs):
        super().__init__(box,k,sigs)
        W=graph(box,self.sigs)
        self.links=[]
        for i,j in required(k):
            x=W[i][j]
            if j==i+2:
                x=min(x,span_angle(box[i],box[i+1],self.sigs[i])[1])
            d=lo(x)
            if d>0:self.links.append((i,j,d))
    def propagate(self,a,b):
        for i,j,d in self.links:
            a[j]=max(a[j],a[i]*d//V)
            b[i]=min(b[i],ceildiv(b[j]*V,d))
            if a[j]>b[j] or a[i]>b[i]:return False
        return True
    def cap(self,a,b):
        return self.propagate(a,b) and super().cap(a,b) and self.propagate(a,b)
def reader(k,stream):
    if len(k)<3 or max(k)>4 or k[-1]!=4:raise ValueError('group shape')
    install_globe()
    run(k,stream,False,Jump,start=initial(k))
if __name__=='__main__':
    op,tag,path=sys.argv[1:]
    if op!='replay':raise ValueError('operation')
    with open(path,encoding='ascii',newline='') as f:reader(tuple(map(int,tag)),f)
