"""A higher-resolution common-turn certificate. The half-open syntax is not used."""
from pressure import *
from fractions import Fraction as Q
import bends as bend_module
import span as span_module

FACTOR=16
UNIT=4*FACTOR

@lru_cache(maxsize=100000)
def exact_diag(lo1,hi1,lo2,hi2,sig):
    a,b=sig
    s=a*FACTOR;h=b*FACTOR
    if s!=int(s) or h!=int(h):raise ValueError('turn grid')
    s=int(s);h=int(h)
    if not -UNIT<=s<=h<=UNIT:raise ValueError('turn bounds')
    z=max(UNIT*(x*x+y*y)-2*x*y*(s if x>=0 else h) for x in (lo1,hi1) for y in (lo2,hi2))
    return ceiling_sqrt(ceildiv(z,UNIT))

def install():
    bend_module.diag=span_module.diag=exact_diag
    for f in (graph,turn_row,span_angle,chordrow):f.cache_clear()

def scaled(x):
    return x//FACTOR if x%FACTOR==0 else Q(x,FACTOR)

def turns(t):
    return tuple((scaled(a),scaled(b)) for a,b in t)

class Fine(Pressure):
    def __init__(self,box,k,sigs):
        super().__init__(box,k,turns(sigs))

def replay(k,f):
    install()
    m=len(k)-1
    run(k,f,False,Fine,start=(((0,RIGHT),)*m,((-UNIT,UNIT),)*(m-1)))

if __name__=='__main__':
    op,token,name=sys.argv[1:]
    if op!='replay':raise ValueError('operation')
    with open(name,'r',encoding='ascii',newline='') as f:replay(tuple(map(int,token)),f)
