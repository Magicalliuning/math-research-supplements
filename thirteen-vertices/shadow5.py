"""Exact half-shadow criterion at blocking height <=5. No quadrature."""
from fractions import Fraction as F
from pathlib import Path
import sys


def check(test,why):
    if not test:raise ValueError(why)


def support_lines():
    # g(Y) >= u+v*Y.  The constant is 1/(1+cos(pi/6)^6).
    yield F(64,91), F(0)
    for k in range(27,58):
        q=F(k,100)
        x,y=F(1),F(0)
        for _ in range(6):
            x,y=x-q*y,q*x+y
        check(x<0<y and 0<q<1,'ray quadrant')
        yield -x/(1-x),y/(1-x)


def upper_hull(lines):
    pieces=[]
    for u,v in sorted(lines,key=lambda p:(p[1],p[0])):
        while pieces:
            a,c,d=pieces[-1]
            if d==v:
                pieces.pop()
                continue
            start=(c-u)/(v-d)
            if start>a:break
            pieces.pop()
        if not pieces:start=F(0)
        pieces.append((start,u,v))
    return pieces


def W(t):return (3-4*t)/t**4
def U(t):return (2*t-1)/t**3
def V(t):return (8*t-3)/(2*t**2)


def integrate(a,b,u,v):
    if v==0:
        return (b-a)*W(u),(b*b-a*a)*W(u)/2
    left,right=u+v*a,u+v*b
    t=U(right)-U(left)
    return t/v, (V(right)-V(left)-u*t)/v**2


def cut_moments(pieces,b):
    g=3/(3+b)
    J=(1-b)*(3+b)**3/27
    check(W(g)==-J,'cut identity')
    s=t=F(0)
    for j,(a,u,v) in enumerate(pieces):
        if v and (j+1==len(pieces) or u+v*pieces[j+1][0]>=g):
            end=(g-u)/v
            check(end>=a,'cut orientation')
            x,y=integrate(a,end,u,v)
            return end,s+x,t+y,J
        x,y=integrate(a,pieces[j+1][0],u,v)
        s+=x;t+=y
    raise ValueError('insufficient lines')


def margin(params,b,w):
    a,s,t,J=params
    p=w/(1-b)
    return p-a,J*(p-a)-s,J*(p-a)**2/2-p*s+t


def lower(v):
    return v.numerator*10**9//v.denominator


def rows():
    pieces=upper_hull(support_lines())
    yield 'b\tw_min\tfloor_1e9_p_minus_cut\tfloor_1e9_slope\tfloor_1e9_margin\n'
    for k in range(1,100):
        b=F(k,100)
        params=cut_moments(pieces,b)
        lo,hi=0,2000
        while hi-lo>1:
            m=(lo+hi)//2
            if min(margin(params,b,F(m,1000)))>F(1,10**9):
                hi=m
            else:lo=m
        w=F(hi,1000)
        r=tuple(lower(v) for v in margin(params,b,w))
        check(min(r)>0,'margin')
        yield '\t'.join(map(str,(b,w,*r)))+'\n'


def replay(raw):
    expected=''.join(rows()).encode('ascii')
    check(expected==raw,'table mismatch')
    return 'height five, 99 conditional contacts'


if __name__=='__main__':
    if len(sys.argv)!=3 or sys.argv[1] not in ('build','replay'):
        raise SystemExit('shadow5.py build|replay shadow5.tsv')
    p=Path(sys.argv[2])
    if sys.argv[1]=='build':
        p.write_bytes(''.join(rows()).encode('ascii'))
    print(replay(p.read_bytes()))
