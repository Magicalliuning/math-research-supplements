"""Short all-integer/rational proof for a homogeneous solid of blocking height <=4."""
from fractions import Fraction as F
from pathlib import Path
import sys

A = F(1733,5000)
W = F(3,5)
P = F(9,10)
CELLS = 32


def check(ok, msg):
    if not ok:
        raise ArithmeticError(msg)


def at_first_vertex():
    # s = sin(alpha/2), 3(1+s)^2(1-2s^2)>=4
    for s in (F(1,5),F(41,100)):
        check(3*(1+s)**2*(1-2*s*s)<4, 'root isolation')
    # derivative has sign 1-2s-4s^2, strictly decreasing
    check(1-2*F(1,5)-4*F(1,5)**2>0, 'left slope')
    check(1-2*F(41,100)-4*F(41,100)**2<0, 'right slope')
    for k in range(200,410):
        a,b = F(k,1000), F(k+1,1000)
        r = 4/(3*(1+b)**2)
        x = r*(1-2*b*b)
        z2 = 4*r*r*a*a*(1-b*b)
        check(0<x<1 and z2*(1+x)**2>=W*W, 'transverse mass')
        check(z2>=P*P*(1-x)**2, 'shadow amplitude')


def direction(q):
    # (1+iq)^5 = -c + i d.  q<1, so argument is in (0,5pi/4).
    c = 10*q*q-5*q**4-1
    d = 5*q-10*q**3+q**5
    check(0<q<1 and c>0 and d>0, 'ray quadrant')
    return c,d


def primitive(t):
    return 6*t**2+8*t**3+3*t**4


def rows():
    # (1+sqrt(5))/4 is cos(pi/5).
    s = F(223607,100000)
    check(s*s>5 and ((1+s)/4)**5 < A, 'depth envelope')
    at_first_vertex()
    rays = [(k,*direction(F(k,100))) for k in range(33,73)]
    total = 0
    for j in range(CELLS):
        t,u = A*j/CELLS, A*(j+1)/CELLS
        h,k = min(((1-c*t)/((1+t)*d),k) for k,c,d in rays)
        check(0<h<P, 'shadow bound')
        gain = W*(1-h/P)**2/(4*h)
        term = (primitive(u)-primitive(t))/(1+gain)
        upper = -((-term.numerator*10**8)//term.denominator)
        total += upper
        yield f'{j}\t{k}\t{h}\t{upper}\n'
    check(total<10**8, 'centroid contradiction not obtained')
    yield f'sum_le\t{total}/100000000\n'


def replay(raw):
    expected = ''.join(rows()).encode('ascii')
    if raw != expected:
        raise ValueError('certificate mismatch')
    return expected.decode('ascii').splitlines()[-1]


if __name__ == '__main__':
    if len(sys.argv)!=3 or sys.argv[1] not in ('build','replay'):
        raise SystemExit('height4.py build|replay height4.tsv')
    target = Path(sys.argv[2])
    if sys.argv[1]=='build':
        target.write_bytes(''.join(rows()).encode('ascii'))
    print(replay(target.read_bytes()))
