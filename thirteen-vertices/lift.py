"""Two terminal edges with a prescribed angular envelope for all earlier points."""
from globe import *
import fast_ray as fr
import span as sp
import bends as bd
import raycut as rc
import pair44 as two

def indices(mid):
    if mid not in (1,2,3):raise ValueError('middle depth')
    return (2 if mid==3 else 3,mid,4)

def params(a,b,mid):
    k=indices(mid)
    if a<0 or b<0 or a>315000 or a+5*b>366000 or a+180*b>3000000:
        raise ValueError('out of range')
    return k

def upper(a,b,t):
    if t<0:raise ValueError('negative angle')
    p=min(t,FULL)
    return max(C(3,p),ceildiv((a*D+b*p)*V,1000000*D))

def relax(edges):
    if not edges or edges[-1][1]!=0 or edges[-1][0]<=0:raise ValueError('missing norm')
    return edges[:-1]+[(3*edges[-1][0],0)]

def core(a,b,w,pos,neg,parts=1):
    return rc.raycut(a,b,w,relax(pos),relax(neg),parts)
def chord(a,b,w,pos,neg,n=4):
    return two.ray(a,b,w,relax(pos),relax(neg),n=n)

def install_lift(a,b,mid):
    k=params(a,b,mid)
    def lifted(j,t):
        if j==k[0]:return upper(a,b,t)
        if j not in k[1:]:raise ValueError('code')
        return C(j,t)
    fr.C=sp.C=bd.C=lifted
    fr.raycut=core
    sp.many_ray=chord
    fr.exterior.cache_clear()
    fr.water.cache_clear()
    fr.suffix.cache_clear()
    install_globe()
    return k

def replay_lift(a,b,mid,stream):
    k=install_lift(a,b,mid)
    run(k,stream,False,Fine,start=(((0,RIGHT),)*2,((-UNIT,UNIT),)))

if __name__=='__main__':
    op,x,y,g,name=sys.argv[1:]
    if op!='replay':raise ValueError('operation')
    with open(name,encoding='ascii',newline='') as f:replay_lift(int(x),int(y),int(g),f)
