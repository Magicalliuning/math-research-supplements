"""A two-step chord as the first link, followed by two genuine blocking edges."""
from backprop import *
import span as sp
import raycut as rc
import width_chain as wc
import fast_ray as fr

BR=(2,3,3,4)

def start_bridge(k):
    if k!=BR or required(k)!=((1,3),):raise ValueError('bridge profile')
    return (((37*D,58*D),(0,RIGHT),(0,RIGHT)),((-UNIT,UNIT),(0,UNIT)))

def steps(box):
    return [(V+hi(box[0][0])+1)//2]+[hi(l) for l,u in box[1:]]

def ratios(box,low,high,i):
    if not low[i]:return None
    bound=[ceildiv(r*V,low[i]) for r in high]
    bound[i]=V
    cs=steps(box)
    for j in range(i+1,len(bound)):
        bound[j]=min(bound[j],up(bound[j-1],cs[j-1]))
    return bound

class Bridge(Back):
    def __init__(self,box,k,turn):
        super().__init__(box,k,turn)
        self.cs=steps(box)
        self.ex=[z for z in self.ex if z[0]!=0]
    def cap(self,a,b):
        a[1]=max(a[1],78000000,lo(self.box[0][1]))
        return super().cap(a,b)
    def width(self,n,idx,a,b):
        i,p,c,h,mode=self.axes[idx]
        if i==1 and mode not in ('start','one','half'):return False
        return super().width(n,idx,a,b)

def install_bridge():
    install_globe()
    sp.normalize=rc.normalize=wc.normalize=fr.normalize=ratios

def read_bridge(f):
    install_bridge()
    run(BR,f,False,Bridge,start=start_bridge(BR))

if __name__=='__main__':
    op,path=sys.argv[1:]
    if op!='replay':raise ValueError('operation')
    with open(path,encoding='ascii',newline='') as f:read_bridge(f)
