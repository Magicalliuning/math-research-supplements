"""Permit the center of the four-degree cap to move in the A,B plane."""
from near4 import *
import near4 as base

SHIFT=8*D
BIG=32*D
SMALL=20*D

def initial():
    if L(HI)*L(SHIFT)<V*H(BIG) or L(MIDF)*L(SHIFT)<V*H(SMALL):
        raise ValueError('shifted axis inclination')
    v=cap(4,A0)
    a=ceildiv(v*V,L(SHIFT))
    if 3*cap(2,BIG)>=L(BIG):raise ValueError('shallow')
    b=L(A0)*V//(3*v)
    w=b*L(RIGHT-MIDF)//H(MIDF)
    upper=ceildiv(V*V*H(RIGHT-HI),L(HI)*L(SHIFT))
    pos=[];neg=[]
    for phi in PHIS:
        c=max(ceildiv(cap(4,A0+phi)*V,L(SHIFT)),ceildiv(cap(2,BIG+phi)*V,L(BIG)))
        s=ceildiv(c*V,L(RIGHT-phi))
        f=V*L(phi)//H(RIGHT-phi)
        pos.append((s,f+V*L(RIGHT-MIDF)//H(MIDF)))
        if f>=upper:neg.append((s,f-upper))
    if not ray(a,b,w,pos,neg,8):raise ValueError(('normal orientation',a,b,w))
    return a,b,w

def run(op,name):
    base.first=initial
    base.MIDF=SMALL
    base.constants.cache_clear()
    base.run(op,name)
if __name__=='__main__':run(*sys.argv[1:])
