"""Exact rational quarter-projection obstruction at any node, V=13 application."""
from height4 import F, A, check, at_first_vertex, direction, primitive
from math import isqrt
from pathlib import Path
import sys

C,D=direction(F(701,1000))
T=F(1,3)
Q=F(1,4)
S=10**9

def floorval(x):return (x.numerator*S)//x.denominator

def R(a):
    # divided by the 12 p from RAY.md
    def g(t):return 4*(t*t/2+(1-C)*t**3/3-C*t**4/4)
    return g(a)-g(T)

def L(p,l):
    # Integral of t(p(1+t)-(1-Ct))_+^2, divided by p
    check(p>0,'p')
    start=max(l,(1-p)/(p+C))
    if start>=T:return F(0)
    def g(t):return ((p-1)**2*t*t/2+2*(p-1)*(p+C)*t**3/3+(p+C)**2*t**4/4)/p
    return g(T)-g(start)

def bound(l,u,a,h):
    if 4*a>(1-2*l*l)*(1+u)**2:return None
    r=4*a/((1+u)**2)
    b=r*(1-2*u*u)
    z=1-u*u
    sinlo=2*l*F(isqrt((S*S*z.numerator)//z.denominator),S)
    check(sinlo**2<=4*l*l*(1-u*u) and 0<b<1,'first')
    p=D*r*sinlo/(1-b)
    return L(p,b/3)-R(h)

def rows():
    e=F(223607,100000)
    check(e*e>5 and ((1+e)/4)**5<A and C*A<1 and C>1,'depth')
    at_first_vertex()
    check(C**2+D**2<F(68,25)**2,'tilt auxiliary')
    # tan(5 deg)>5*pi/180>314/3600, direct comparison
    check(D*3600<C*314,'tilt')
    pn=(1-C*Q)/(1+Q)
    g1=L(pn,Q)-R(A)
    g2=(1+C)/324-R(A)
    check(g1>0 and g2>0,'exterior')
    yield f'C\t{C}\tD\t{D}\n'
    yield f'negative\t{floorval(g1)}\tpositive\t{floorval(g2)}\n'
    todo=[(F(1,5),F(41,100),T,A,'')]
    leaves=0
    minimum=S
    while todo:
        l,u,a,h,path=todo.pop()
        gap=bound(l,u,a,h)
        if gap is None:
            yield f'{path}\tempty\n'
        elif floorval(gap)>0:
            q=floorval(gap)
            minimum=min(q,minimum)
            yield f'{path}\t{q}\n'
        else:
            check(len(path)<30,'cover')
            if (u-l)*2>25*(h-a):
                m=(l+u)/2
                todo.extend([(m,u,a,h,path+'1'),(l,m,a,h,path+'0')])
            else:
                m=(a+h)/2
                todo.extend([(l,u,m,h,path+'1'),(l,u,a,m,path+'0')])
            continue
        leaves+=1
    yield f'leaves\t{leaves}\tgap_ge\t{minimum}/{S}\n'

def replay(data):
    expected=''.join(rows()).encode('ascii')
    if data!=expected:raise ValueError('quarter certificate differs')
    print(*expected.decode().splitlines()[:2],expected.decode().splitlines()[-1],sep='\n')

if __name__=='__main__':
    op,name=sys.argv[1:]
    if op=='build':Path(name).write_bytes(''.join(rows()).encode('ascii'))
    elif op!='replay':raise ValueError('build or replay')
    replay(Path(name).read_bytes())
