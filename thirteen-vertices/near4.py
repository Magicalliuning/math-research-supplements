"""Two near-axis first children. Switch from the root to the longer child as apex."""
from pair44 import *
import pair44 as lib

A0=4*D
MIDF=18*D
HI=31*D

def first():
    a=cap(4,A0)
    if 3*cap(2,HI)>=L(HI):raise ValueError('shallow group')
    b=L(A0)*V//(3*a)
    w=b*L(RIGHT-MIDF)//H(MIDF)
    pos=[];neg=[]
    for phi in PHIS:
        c=max(cap(4,A0+phi),ceildiv(cap(2,HI+phi)*V,L(HI)))
        s=ceildiv(c*V,L(RIGHT-phi))
        f=V*L(phi)//H(RIGHT-phi)
        pos.append((s,f+V*L(RIGHT-MIDF)//H(MIDF)))
        g=f-ceildiv(V*H(RIGHT-HI),L(HI))
        if g>=0:neg.append((s,g))
    if not ray(a,b,w,pos,neg,8):raise ValueError(('large inclination',a,b,w))
    return a,b,w

@cache
def constants():
    x=L(A0);y=H(RIGHT-A0)
    r=L(MIDF)*V//(3*cap(4,A0))
    if 3*cap(2,MIDF)*V>=x*r:raise ValueError('main projection')
    if cap(2,MIDF)*V>cap(4,A0)*r:raise ValueError('overall cap')
    lines=[]
    for phi in PHIS:
        c=max(cap(4,A0+phi),ceildiv(cap(2,MIDF+phi)*V,r))
        d=x*L(phi)//H(RIGHT-phi)-y
        if d>=0:lines.append((ceildiv(V*c,L(RIGHT-phi)),d))
    return x,y,lines,ceildiv(cap(4,A0)*V,x)

def trial(box,code=None):
    (l,u),(a,h)=box
    x,y,lines,maxa=constants()
    c=cap(3,u)
    r=max(0,H(max(0,l-A0)))
    if r*c<a*x:return 'angle'
    if u>=RIGHT or l<=A0:return None
    b=min(V-1,a*L(u)//c)
    w=b*(x*L(RIGHT-l)//H(l)-y)//V
    if ray(h,b,w,lines,lines,n=8):return 'ray'
    return None

def run(op,name):
    if op not in ('build','replay'):raise ValueError('operation')
    print('first',*first())
    lib.small_constants=constants
    lib.small=trial
    with open(name,'w' if op=='build' else 'r',encoding='ascii',newline='') as f:
        lib.check('small',f,op=='build')
if __name__=='__main__':run(*sys.argv[1:])
