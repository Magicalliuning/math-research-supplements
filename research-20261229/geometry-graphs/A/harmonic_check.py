"""Exact rational and integer checks for two polar and two algebraic domains.
These checks do not replace the mathematical change-of-variables argument.
Run without -O on the assigned notebook from the project root.
"""
from fractions import Fraction as Q
from math import comb, gcd


def show(s):
    return str(s) if isinstance(s, int) or len(str(s)) <= 36 else str(s.numerator*10**9 // s.denominator)+"/10^9 (floor)"


def run(q, m, A, phase_den, n, polar_e, algebra_e, room, l, qbound):
    for k in n:
        assert q % k == 0 and m % k
    assert m % 2 == 0 and q % 2 == 0
    a, b = m+1, (9 if m == 22 else 3)
    assert gcd(a,b) == 1
    for j, idx in [(2, []), (a,[1]), (b,[3])]:
        support = [i for i in range(j+1) if (j-(m+1)*i) % q == 0]
        assert support == idx
        print("moment",j,[(i,comb(j,i), j-i,m*i,(j-(m+1)*i)//q) for i in support])
    assert 2*(3*a-b)%phase_den == 0 and (2*(3*a-b)//phase_den)%2 == 1
    # Polar parametrization r(theta)=1+e*cos(q*theta)
    e = polar_e
    B = m*A*(1+e)**(m-1)
    C = m*(m-1)*A*(1+e)**(m-2)
    P = (1-e)**2 - (1+e)*q*q*e
    V = 1+e+q*e
    assert B < qbound[0] and C < qbound[1] and P > qbound[2] and V < qbound[3]
    assert (1-qbound[0])*qbound[2] > qbound[1]*qbound[3]**3
    assert (1-B)*P > C*V**3 and B<1
    print("polar",q,"strict determinant bound",show((1-B)*P-C*V**3))
    # Algebraic parametrization r^2-e*r^q*cos(q*theta)=1-e, r<=1.
    e = algebra_e
    assert 0<e<Q(1,4) and 0<room<Q(1,2) and e*q<2
    assert (2+e*q)*room <= 1-e*comb(q,2)
    assert m*A<1 and A*comb(m,2) < (1-m*A)*room
    assert A*m*m < 1
    assert 0 < l < 1 and l*l + e*l**q <= 1-e
    assert (q-2)*(q-1) < q*(q+1)*(1-e)
    print("zone",q,"domain slack",1-e*comb(q,2)-(2+e*q)*room,
          "image slack",(1-m*A)*room-A*comb(m,2),"radius",l)
    if m == 4:
        assert 13 - 304*A*A*(1+polar_e)**6 > 0
        assert 20 < 42*(1-e)
    for kind, lo, R in (("polar",1-polar_e,1+polar_e),("algebraic",l,Q(1))):
        z = A*lo**(m-1)
        ratio = (1+z)/(1-z)
        assert ratio > (Q(1001,1000) if m == 22 else Q(106,100))
        print(kind,"radius ratio lower",show(ratio))
        if m == 22:
            j = 1-(m*A*R**(m-1))**2
            lower = A*j*lo**(2*(m+1))/R**2
            sup = R+A*R**m
            assert lower > Q(199,100000)
            assert sup < Q(10021,10000)
            assert Q(10021,10000)**23 < Q(1051,1000)
            assert Q(199,100000)*557 > Q(1051,1000)
            print(kind,"M23 lower",show(lower),"discarded mass lower",show(lower/sup**23))


if __name__ == "__main__":
    run(60,22,Q(1,500),120,[3,4,5],Q(1,200000),Q(1,100000),Q(49,100),
        Q(99998,100000),(Q(45,1000),Q(925,1000),Q(981,1000),Q(1001,1000)))
    run(6,4,Q(1,30),8,[3],Q(1,200),Q(1,100),Q(2,5),
        Q(98,100),(Q(14,100),Q(41,100),Q(8,10),Q(104,100)))
    print("PASS exact constants, phase arithmetic, and moment support")
