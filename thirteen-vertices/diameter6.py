"""Integer/rational certificate for the diameter-six obstruction.  Python stdlib."""
from fractions import Fraction as F
from pathlib import Path
import sys
from tree13 import Z,cos_box,cost


def check(test,why):
    if not test:raise ArithmeticError(why)


def lo(deg):
    return F(cos_box(F(deg,180))[0],Z)


def hi(deg):
    return F(cos_box(F(deg,180))[1],Z)


def C(k,deg):
    return F(cost(k,F(deg,180)),Z)


def primitive(t):
    return 6*t**2+8*t**3+3*t**4


def inequalities():
    c=F(74639,32000)
    d=F(1983293,3200000)
    yield 'support length', c*c+d*d, F(121,50)**2
    yield 'support tilt', F(3), (2-d/c)**2
    check(2-d/c>0,'tilt sign')
    T=F(483,10)
    K=F(27,40)
    def E(a):
        return max(3*C(1,a),F(121,50)*C(1,a+15))
    yield 'small turn', 3*E(33)*C(4,33), lo(33)
    yield 'middle turn',3*E(T)*C(4,T-33),lo(33)
    yield 'large turn',3*hi(T)*C(4,T-33),lo(33)
    yield 'sibling turn',3*C(1,33),lo(33)
    yield 'radius cap',max(E(T),hi(T)),K
    yield 'shallow root',3*C(2,0),F(1)
    yield 'beta small',hi(61),1/(3*K)
    yield 'root at 33',-3*lo(94),lo(33)/(3*K)
    yield 'S lower',-6*lo(93),F(1,3)
    yield 'alpha upper',hi(71),F(1,3)
    yield 'shallow tilted',3*C(2,20),lo(20)
    yield 'S upper',3*hi(49)**2*C(4,78),lo(20)
    yield 'leaf radius',3*F(43,100)*C(4,78),lo(20)
    yield 'S improved',-6*lo(94),F(43,100)
    yield 'angle window',hi(35)*hi(59),F(43,100)
    yield 'arctan lower',3*hi(72),lo(18)
    yield 'arctan upper',hi(19),3*lo(71)
    L=F(211,200)
    A=F(71,200)
    yield 'normal length',F(10,9),L**2
    yield 'sheared support deep',L*hi(47)**2*C(4,76),A
    yield 'sheared support shallow',L*C(2,19),A
    yield 'left tilted deep',2*L*hi(47)**2*C(4,117),F(1)
    yield 'left tilted shallow',2*L*C(2,19),F(1)
    yield 'diagonal length',F(8),F(283,100)**2
    yield 'diagonal deep',F(283,100)*hi(47)**2*C(4,73),F(1)
    yield 'diagonal sibling',F(283,100)*C(1,14),F(1)
    yield 'contact below 1',L*hi(35),F(1)
    yield 'contact above 2/5',F(2,5),F(43,100)*(lo(59)/hi(31)+F(1,3))


def rows():
    for name,a,b in inequalities():
        check(a<b,name)
        yield f'{name}\t{a}\t<\t{b}\n'
    area=0
    for i in range(32):
        t=F(71*i,6400)
        u=F(71*(i+1),6400)
        H=3*(1-2*t)/(4*(1+t))
        G=F(301,500)*max(0,1-H*F(60,43))**2/(4*H)
        q=(primitive(u)-primitive(t))/(1+G)
        inc=-((-q.numerator*10**9)//q.denominator)
        yield f'cell {i}\t{H}\t{inc}\n'
        area+=inc
    check(area<10**9,'centroid')
    yield f'moment_le\t{area}/1000000000\n'


def replay(raw):
    expected=''.join(rows()).encode('ascii')
    check(expected==raw,'diameter certificate mismatch')
    return expected.decode().splitlines()[-1]


if __name__=='__main__':
    if len(sys.argv)!=3 or sys.argv[1] not in ('build','replay'):
        raise SystemExit('diameter6.py build|replay diameter6.tsv')
    p=Path(sys.argv[2])
    if sys.argv[1]=='build':p.write_bytes(''.join(rows()).encode('ascii'))
    print(replay(p.read_bytes()))
