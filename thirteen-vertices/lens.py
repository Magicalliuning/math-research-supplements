"""The two bounds for the missing interior vertex of a two-edge chord."""
from bridge import *
import bends as bd
from bisect import bisect_left

@cache
def intervals():
    h=ctable()[0][:RIGHT+1]
    z=(780,820,860,900,940,970,1000)
    return tuple((bisect_left(h,-(a*V//1000)),bisect_left(h,-(780*V//b)),b) for a,b in zip(z,z[1:]))

@lru_cache(maxsize=125000)
def lens(x,y):
    p=C(1,x)
    for t,u,b in intervals():
        p=max(p,ceildiv(b*C(1,min(x+t,y+u)),1000))
    return min(p,C(2,x))

@lru_cache(maxsize=80000)
def lensrow(k,box,sigs,i,p,shift=0):
    if k!=BR:raise ValueError('profile')
    c,h=turn_row(k,box,sigs,i,p,shift)
    x,y,v,w=p
    l=x+shift;u=y+shift
    a=max(abs(l),abs(u))
    b=max(abs(shift-w),abs(shift-v))
    if i==1:d,e=a,b
    elif i==2:d,e=min(a+box[0][1],distance(-u,-l,*box[0],sigs[0])),a
    elif i==3:
        g=graph(box,sigs)
        t=distance(-u,-l,*box[1],sigs[1])
        d,e=(min(a+g[2][j],t+g[1][j]) for j in (0,1))
    else:raise ValueError('size')
    return (lens(d,e),)+c[1:],h

def install_lens():
    install_bridge()
    bd.turn_row=lensrow

def read_lens(f):
    install_lens()
    run(BR,f,False,Bridge,start=start_bridge(BR))

if __name__=='__main__':
    op,path=sys.argv[1:]
    if op!='replay':raise ValueError('operation')
    with open(path,encoding='ascii',newline='') as f:read_lens(f)
