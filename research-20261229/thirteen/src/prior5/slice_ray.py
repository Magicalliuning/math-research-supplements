"""Exact upper integration on a half-domain cut at signed shadow coordinate y/V."""
from pair44 import V,M,ceildiv,integral,line

def F4(x):
    return 6*x*x*M*M+8*x**3*M+3*x**4

def cut_cost(a,b,w,lines,y,n=4):
    if not (0<b<V and 3*a>=V and w>0 and n>=1):
        raise ValueError('height or support')
    if not lines or any(c<0 or s<0 for c,s in lines):
        raise ValueError('invalid support line')
    B=V-b
    P=w*V
    Z=P-B*y
    if Z<=0:raise ValueError('outside half')
    c0,s0=line(lines,V)
    if M*(P-B*c0)+V*(P+B*s0)<=0:return 0,0
    left=0
    lo=b
    for j in range(1,n+1):
        hi=b+(V-b)*j//n
        c,s=line(lines,(lo+hi)//2)
        d=P-B*c;r=P+B*s
        start=max(lo,ceildiv(-M*d,r))
        if start<hi:left+=integral(start,hi,d,r)
        lo=hi
    right=0
    lo=V
    for j in range(1,n+1):
        hi=V+(3*a-V)*j//n
        c,s=line(lines,(lo+hi)//2)
        if M*(P-B*c)+lo*(P+B*s)<=0:c,s=c0,s0
        d=P-B*c;r=P+B*s
        if M*d+lo*r<=0:raise ValueError('positive base')
        # g is increasing. Up to k the difference is nonnegative,
        # beyond k+1 its positive part vanishes. Bound the last
        # partial grid interval by the constant term.
        k=hi if s+y<=0 else min(hi,M*(c-y)//(s+y))
        if lo<k:
            right+=Z*Z*(F4(k)-F4(lo))-integral(lo,k,d,r)
        if lo<=k<hi:
            right+=Z*Z*(F4(k+1)-F4(k))
        lo=hi
    if right<0:raise ValueError('upper integral')
    return left,right

def fails(a,b,w,lines,y,n=4):
    if not 0<b<V or w<=0 or w*V<=(V-b)*y:return False
    if 3*a<V:return True
    left,right=cut_cost(a,b,w,lines,y,n)
    return left>right
