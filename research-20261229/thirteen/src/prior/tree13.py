"""Exact geometric primitives and canonical rooted trees on exactly 13 vertices."""
from fractions import Fraction as F
from functools import cache
from itertools import accumulate
from math import factorial

N = 13
Z = 10**12


def levels():
    # Successor of a canonical depth-first level sequence.  No labelled search.
    a = list(range(N))
    while True:
        yield tuple(a)
        p = N - 1
        while p and a[p] == 1:
            p -= 1
        if not p:
            break
        q = p - 1
        while a[q] != a[p] - 1:
            q -= 1
        for j in range(p, N):
            a[j] = a[j - p + q]


def code(d):
    return ''.join('0123456789abc'[i] for i in d)


def paths(d):
    stack, ps = [], []
    for i, dep in enumerate(d):
        stack[dep:] = [i]
        ps.append(tuple(stack))
    return ps


def lcas(ps):
    def common(a, b):
        j = 0
        while j < min(len(a), len(b)) and a[j] == b[j]:
            j += 1
        return j - 1
    return [[common(a, b) for b in ps] for a in ps]


def top3(it):
    a = b = c = 0
    for x in it:
        if x > a:
            a, b, c = x, a, b
        elif x > b:
            b, c = x, b
        elif x > c:
            c = x
    return a + b + c


def atan_interval(n):
    # 1/n, alternating series; even number of terms gives a lower endpoint.
    s = sum(F((-1)**k, (2*k+1)*n**(2*k+1)) for k in range(18))
    return s, s + F(1, 37*n**37)


al, ah = atan_interval(5)
bl, bh = atan_interval(239)
PI_L = F(314159265358979323846, 10**20)
PI_H = PI_L + F(1, 10**20)
if not (PI_L < 16*al - 4*bh < 16*ah - 4*bl < PI_H):
    raise ArithmeticError('Machin interval')


def ceildiv(a, b):
    return -((-a)//b)


@cache
def cos_box(t):
    """Enclose cos(pi*t) for rational t in [0,1], scaled by Z."""
    if not 0 <= t <= 1:
        raise ValueError(t)
    if t == 0:
        return Z, Z
    if 2*t == 1:
        return 0, 0
    if 2*t > 1:
        a, b = cos_box(1-t)
        return -b, -a
    # Polynomial in a fixed-point argument. Single floor/ceiling, exact.
    def result(x, k):
        v, w = x.numerator**2, x.denominator**2
        f = factorial(2*k)
        num = sum((-1)**i*v**i*w**(k-i)*(f//factorial(2*i))
                  for i in range(k+1))
        return num*Z, f*w**k
    n, m = result(PI_H*t, 11)
    a, b = result(PI_L*t, 10)
    return max(0, n//m), min(Z, ceildiv(a, b))


@cache
def cost(d, t=F(0)):
    """Upper bound for the negative projection given d edges and offset pi*t."""
    if t >= 1:
        return Z
    k = d + 1
    x = (1-t) / k if isinstance(t, F) else F(1-t, k)
    if 2*x >= 1:
        return 0
    c = cos_box(x)[1]
    return ceildiv(c**k, Z**(k-1))


def canonical(d):
    ps = paths(d)
    children = [[] for _ in d]
    for row in ps[1:]:
        children[row[-2]].append(row[-1])
    keys = [None]*N
    for i in reversed(range(N)):
        keys[i] = tuple(sorted(keys[j] for j in children[i]))
    return keys[0]


def tree_count():
    # From T(x)=x exp(sum_{k>=1} T(x^k)/k), logarithmic derivative.
    a = [0, 1]
    for n in range(2, N + 1):
        b = sum(a[n-i]*sum(j*a[j] for j in range(1,i+1) if i%j == 0)
                for i in range(1, n))
        q, r = divmod(b, n-1)
        if r:
            raise ArithmeticError('tree count')
        a.append(q)
    return a[N]


def checked_levels():
    seen = set()
    for d in levels():
        if len(d) != N or d[0] or any(not 1 <= d[i] <= d[i-1]+1 for i in range(1,N)):
            raise ValueError('bad levels')
        key = canonical(d)
        if key in seen:
            raise ValueError('duplicate')
        seen.add(key)
        yield d
    if len(seen) != tree_count():
        raise ValueError('incomplete census')

