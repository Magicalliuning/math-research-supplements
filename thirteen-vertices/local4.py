"""Extension to an arbitrary pivot with outsiders.  All arithmetic rational."""
from fractions import Fraction as F
from height4 import A, check, at_first_vertex, direction, primitive
from pathlib import Path
import sys
D = F(1,6)
N = 96


def upper(z):
    return -((-z.numerator * 10**9)//z.denominator)


def excess(r):
    return max(0,1-r)**2/(4*r)


def witness_boxes():
    # (p*,w(1+b),b) lower endpoints, discard dominated boxes.
    boxes=[]
    for k in range(200,410):
        l,u=F(k,1000), F(k+1,1000)
        if 3*(1+u)**2*(1-2*l*l)<4:
            continue
        r=4/(3*(1+u)**2)
        b=r*(1-2*u*u)
        # sqrt(1-u^2) from below by integer square root.
        from math import isqrt
        w=2*r*l*F(isqrt(10**12-((k+1)*1000)**2),10**6)
        check(0<b<1 and 0<w and w*w<=4*r*r*l*l*(1-u*u),'box')
        box=(w/(1-b),w*(1+b),b)
        boxes.append(box)
    return [v for v in boxes if not any(all(x<=y for x,y in zip(p,v)) and p!=v for p in boxes)]


def gain(t,H,box):
    p,w1,b=box
    mult=1+t*(b/(b+t))**2*(2*b/(1+b)+t)
    return w1*max(0,1-H/p)**2*mult/(4*H)


def rows():
    s=F(223607,100000)
    check(s*s>5 and ((1+s)/4)**5<A,'depth')
    at_first_vertex()
    c,d=direction(F(13,20))
    check(c>1 and c*A<1 and A>D,'normalization')
    boxes=witness_boxes()
    check(bool(boxes),'boxes')
    yield f'ray\t{c}\t{d}\tboxes\t{len(boxes)}\n'
    S=[0]*len(boxes)
    ext=0
    for i in range(N):
        t,u=A*i/N,A*(i+1)/N
        value=primitive(u)-primitive(t)
        H=(1-c*t)/(d*(1+t))
        R=(1-c*t)*(1+D)/((1+t)*(1-c*D))
        X=upper(value/(1+excess(R)))
        ext+=X
        for j,box in enumerate(boxes):
            S[j]+=upper(value/(1+gain(t,H,box)))
        yield f'{i}\t{X}\t{max(S)}\n'
    check(ext<10**9 and max(S)<10**9, 'local mixed area')
    yield f'outside_le\t{ext}/1000000000\n'
    yield f'inside_le\t{max(S)}/1000000000\n'


def replay(raw):
    expected=''.join(rows()).encode('ascii')
    if expected!=raw:
        raise ValueError('local certificate mismatch')
    print(*expected.decode().splitlines()[-2:],sep='\n')


if __name__=='__main__':
    if len(sys.argv)!=3 or sys.argv[1] not in ('build','replay'):
        raise SystemExit('local4.py build|replay local4.tsv')
    out=Path(sys.argv[2])
    if sys.argv[1]=='build':
        out.write_bytes(''.join(rows()).encode('ascii'))
    replay(out.read_bytes())
