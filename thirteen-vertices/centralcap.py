"""The one-third section obstruction for a blocked chain."""
from arc7plus import *


def tail(D0,h,w,T,co,si):
    # All values scaled by V. D0/h is largest negative support ratio.
    if 3*D0<=h:return True
    if h<=0 or w<=0:return False
    T=max(T,ceildiv(2*co*D0,V))
    x=162*D0**2*h+108*D0**3-22*h**3
    y=108*D0**3*h+81*D0**4-5*h**4
    return V*T*x-2*co*y<32*dn(w,si)*h**4


def cap_planes(n,a,H,w,cs):
    for p,q,co,si in cs:
        T=max(up(v,z) for v,z in zip(n,p))+max(up(v,z) for v,z in zip(n,q))
        if tail(a,H,w,T,co,si):return True
    return False
