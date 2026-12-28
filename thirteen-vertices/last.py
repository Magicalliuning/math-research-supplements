"""V13 2304: the last two edges form a chord. Keep their true radial cost."""
from reverse import *
from rank13 import rows,dual_step

LAST=(2,3,4)
TRIPLES=((2,1,0),(3,2,1),(4,3,2))
LSTART=(((0,RIGHT),(0,RIGHT)),((-UNIT,UNIT),))

def coefficients(box):
    x,y=box
    return [hi(x[0]),(V+hi(y[0])+1)//2]
def norm2(box,a,b,i):
    if not a[i]:return None
    n=[ceildiv(v*V,a[i]) for v in b]
    n[i]=V
    q=coefficients(box)
    for j in range(i+1,len(b)):
        n[j]=min(n[j],up(n[j-1],q[j-1]))
    return n

def six_suffix(k,t,box):
    if k==(3,4):return C(6,t)
    if k==(4,):return C(4,t)
    raise ValueError('suffix')

def use_last():
    install_globe()
    bd.suffix=six_suffix
    fr.normalize=sp.normalize=wc.normalize=rc.normalize=arc7ratio.normalize=norm2

def limits(t):
    x,y,l,u=map(int,t.split(','))
    if not 0<=x<y<=90 or not 0<=l<u<=90:raise ValueError('bounds')
    return (x*D,y*D,l*D,u*D)

def complement(bounds):
    left,right,low,high=bounds
    class Cost(Jump):
        def __init__(self,box,k,s):
            if k!=LAST or required(k)!=((0,2),):raise ValueError('shape')
            super().__init__(box,k,s)
            self.cs=coefficients(box)
            self.pairs=[(c,h,suffix_row(c,self.cs)) for i,c,h,g,pairs in self.nodes]
            d=lo(box[1][1])
            if d>0:self.links.insert(0,(1,2,d))
            self.duals=rows(self,TRIPLES)
        def cap(self,a,b):
            (x,y),(l,u)=self.box
            if x>=left and y<=right and l>=low and u<=high:return False
            b[1]=min(b[1],lifted_ratio(2,y))
            if not super().cap(a,b):return False
            return all(dual_step(c,h,z,a,b) for c,h,z in self.duals)
        def width(self,n,idx,a,b):
            i,p,c,h,mode=self.axes[idx]
            if i==2 and mode not in ('one','half'):return False
            return super().width(n,idx,a,b)
    class Chord(Reversed,Cost):pass
    return Chord

def read_last(token,f):
    use_last()
    run(LAST,f,False,complement(limits(token)),start=LSTART)

if __name__=='__main__':
    op,tag,path=sys.argv[1:]
    if op!='replay':raise ValueError('operation')
    with open(path,encoding='ascii',newline='') as f:read_last(tag,f)
