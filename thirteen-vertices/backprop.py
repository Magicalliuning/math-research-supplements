"""Apply verified LIFT, CUT and LINEAR bounds dynamically to two distinct radii."""
from jump import *
from cut44 import coefficient
from linecut import broad
from fractions import Fraction
from tree13 import cos_box,Z

RATE2=13500

@cache
def denominators():
    values=[]
    for i in range(FULL):
        c=cos_box(Fraction(FULL-i,4*FULL))[0]
        values.append(max(c**4*V//Z**4,RATE2*i*V//(D*1000000)))
    if min(values)<=0:raise ValueError('denominator')
    return tuple(values)

@cache
def numerators(k):
    return tuple(C(k,j)*V for j in range(2*FULL+1))

@cache
def lifted_ratio(k,z):
    d=denominators()
    n=numerators(k)
    return 1+max((v-1)//w for v,w in zip(n[z+1:z+1+FULL],d))

@cache
def factor(t,k,z):
    if not 0<=z<=FULL:raise ValueError('distance')
    if t==0:return lifted_ratio(k,z)
    if t==1:return coefficient(k,30,z)
    if t==2:return broad(k,z)
    raise ValueError('rule')

def eligible(t,k,box):
    if t==0:return len(k)>=4 and max(k[-3:-1])<=3
    if t==1:return len(k)>=3
    if t==2:return k[-2]<=3 and box[-1][0]>=6*D
    raise ValueError('rule')

def transfer(j,c,a,b):
    vals=[b[i]*z for i,z in enumerate(c)]
    best=max(vals)
    if best<a[j]*V:return False
    b[j]=min(b[j],ceildiv(best,V))
    i=vals.index(best)
    if a[j]>0 and max(vals[:i]+vals[i+1:],default=0)<a[j]*V:
        a[i]=max(a[i],a[j]*V//c[i])
    return b[j]>0 and a[i]<=b[i]

class Back(Jump):
    def __init__(self,box,k,s):
        super().__init__(box,k,s)
        W=graph(box,self.sigs)
        self.trans=[]
        for t in range(3):
            if not eligible(t,k,box):continue
            i=self.m-(2 if t==0 else 1)
            c=tuple(factor(t,k[j],min(FULL,W[i][j])) for j in range(i))
            self.trans.append((i,c))
    def propagate(self,a,b):
        if not super().propagate(a,b):return False
        return all(transfer(i,c,a,b) for i,c in self.trans)

def play(k,f):
    if len(k)<4 or len(k)>6 or max(k)>4 or k[-1]!=4:raise ValueError('shape')
    install_globe()
    run(k,f,False,Back,start=initial(k))

if __name__=='__main__':
    op,tok,path=sys.argv[1:]
    if op!='replay':raise ValueError('operation')
    with open(path,encoding='ascii',newline='') as f:play(tuple(map(int,tok)),f)
