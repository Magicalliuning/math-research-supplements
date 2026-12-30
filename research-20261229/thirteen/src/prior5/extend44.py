"""A transferable two-cone test, allowing extra points in a larger envelope."""
from pair44 import *
from tree13 import cos_box as raw_cos

# The denominator of C_2(q) must be rounded down.
@cache
def lower_cap(k,t):
    x=raw_cos(F(FULL-t,(k+1)*FULL))[0]
    return max(0,x)**(k+1)*V//Z**(k+1)
@cache
def boundary(k,q,x):
    # Extra points at offset x and group depth k <= 2.
    if not 0<=x<=FULL or k!=2:raise ValueError('early group')
    if (4-k)*(FULL-q)<5*x:return V*100
    top=cap(k,q+x)
    if not top:return 0
    return ceildiv(top*V,lower_cap(4,q))

@cache
def envelope(q,t):
    t=abs(t)
    return cap(4,t) if t<=q else max(cap(4,t),ceildiv(cap(4,q)*cap(2,t),lower_cap(2,q)))
@cache
def short(q):
    x=L(MID);y=H(RIGHT-MID)
    rows=[]
    for t in PHIS:
        sn=L(RIGHT-t)
        c=ceildiv(envelope(q,MID+t)*V,sn)
        d=x*L(t)//H(RIGHT-t)-y
        if d>=0:rows.append((c,d))
    return x,y,rows,ceildiv(cap(4,MID)*V,x)
@lru_cache(maxsize=75000)
def wide(q,l,u,t,sgn):
    v=[]
    for phi in PHIS:
        alpha=t+sgn*phi
        if abs(alpha)>RIGHT:continue
        c=envelope(q,alpha)
        g=cap(4,max(abs(l-alpha),abs(u-alpha)))
        x=H(t)
        si=L(RIGHT-phi)
        d=L(t)*L(alpha)//H(RIGHT-phi)
        v.append((c,g,x,si,d))
    return v

def install(q):
    import pair44
    if not 18*D<=q<=80*D:raise ValueError('corner')
    pair44.small_constants=lambda:short(q)
    pair44.line_values=lambda l,u,t,sgn:wide(q,l,u,t,sgn)
    def test(l,u,r,R,t,parts=4):
        return 0<=t<=q and large_angle(l,u,r,R,t,parts)
    pair44.large_angle=test

def run(op,mode,phi,name):
    if op not in ('build','replay'):raise ValueError('operation')
    install(int(phi)*D)
    with open(name,'w' if op=='build' else 'r',encoding='ascii',newline='') as f:check(mode,f,op=='build')
if __name__=='__main__':run(*sys.argv[1:])
