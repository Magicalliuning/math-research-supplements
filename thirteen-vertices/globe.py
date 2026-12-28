"""Corner evaluation of true spherical distances on the front hemisphere."""
from fine import *
from bisect import bisect_left

def numerator(x,y,r):
    # (cos x cos y + r/64 sin x sin y) * 64 V^2, rounded down
    a,b=abs(x),y
    q=r if x>=0 else -r
    f=lo if q>=0 else hi
    return UNIT*lo(a)*lo(b)+q*f(RIGHT-a)*f(RIGHT-b)

@lru_cache(maxsize=180000)
def distance(l,u,v,w,sig):
    old=exact_diag(l,u,v,w,sig)
    if l < -RIGHT or u>RIGHT or v<0 or w>RIGHT:return old
    if not l<=u or not v<=w:raise ValueError('angle order')
    s,h=[int(x*FACTOR) for x in sig]
    if s==-UNIT and h==UNIT:return old
    q=min(numerator(x,y,s if x>=0 else h) for x in (l,u) for y in (v,w))
    bound=q//(UNIT*V)
    return min(old,FULL,bisect_left(ctable()[0],-bound))
def install_globe():
    bend_module.diag=span_module.diag=distance
    for f in (graph,turn_row,span_angle,chordrow):f.cache_clear()
def globe_replay(k,f):
    install_globe()
    m=len(k)-1
    run(k,f,False,Fine,start=(((0,RIGHT),)*m,((-UNIT,UNIT),)*(m-1)))
if __name__=='__main__':
    op,token,name=sys.argv[1:]
    if op!='replay':raise ValueError('operation')
    with open(name,encoding='ascii',newline='') as f:globe_replay(tuple(map(int,token)),f)
