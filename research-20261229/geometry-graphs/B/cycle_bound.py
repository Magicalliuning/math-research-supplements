"""Finite rational bounds for the equal-cycle theorem. No graph lookup tables."""
from collections import Counter
from fractions import Fraction as Q
from itertools import product, combinations
from math import comb, factorial
from cycle_check import partitions


def mass(sizes):
    return sum(comb(u, 2) for u in sizes)


def coarse(limit):
    """RGS partitions with the two ends of every labelled pair in distinct blocks."""
    cnt = Counter({():1})
    for h in range(1, limit+1):
        d = Counter()
        for sizes, multiplicity in cnt.items():
            b = len(sizes)
            d[sizes + (1,1)] += multiplicity
            # Put the first end in a pre-existing block or the sole new block.
            for i in range(b):
                t = list(sizes)
                t[i] += 1
                d[tuple(sorted(t,reverse=True))+(1,)] += 2*multiplicity
                for j in range(i):
                    t[j] += 1
                    d[tuple(sorted(t,reverse=True))] += 2*multiplicity
                    t[j] -= 1
        cnt = d
        assert cnt[(h,h)] == 2**(h-1)
        assert all(sum(s)==2*h and max(s)<=h for s in cnt)
        if h < 3:
            continue
        bound = sum(Q(factorial(b-1)*v << mass(s), 1 << (h*h-1)) * Q(2,3)**(b-1)
                    for s,v in cnt.items() if (b:=len(s)) >= 3)
        print(f"h={h} types={len(cnt)} separated={sum(cnt.values())} abs<={bound}")
        if h >= 6:
            assert bound < 1, (h,bound)


def coarser(x, y):
    """Every block of x is contained in one block of y."""
    return all(x[i] != x[j] or y[i] == y[j] for i,j in combinations(range(len(x)),2))


def conditioned(h):
    """Sharpest lower bound here for terms compatible with a two-block partition."""
    ps = list(partitions(h))
    n = len(ps)
    bigger = [[i for i,y in enumerate(ps) if coarser(x,y)] for x in ps]
    denominator = 3**h << (h*(h-1))
    val = [[0]*n for _ in range(n)]
    for i,x in enumerate(ps):
        for j,y in enumerate(ps):
            b = 2 + max(x) + max(y)
            m = mass(Counter(x).values()) + mass(Counter(y).values())
            t = (-1)**b * factorial(b-1) << m
            for r in range(h):
                t *= (0,2,3)[int(x[r]==x[r-1])+int(y[r]==y[r-1])]
            val[i][j] = t
    assert val[0][0] == denominator
    # Sum on the product poset by two independent passes.
    rows = [[sum(row[j] for j in up) for up in bigger] for row in val]
    lo,i,j = min((sum(rows[i][j] for i in up),u,j)
                 for u,up in enumerate(bigger) for j in range(n))
    print(f"h={h} two-colour minima over={n*n} min={Q(lo,denominator)} at={ps[i]},{ps[j]}")
    return Q(lo, denominator)


def not_two_colour(h):
    """Discard all favourable nonbipartite terms. Each exterior weight <= leading one."""
    losses = Counter()
    positive = 0
    hits = 0
    for p in partitions(2*h):
        if any(p[i] == p[i+1] for i in range(0,2*h,2)):
            continue
        b = 1+max(p)
        colours = {0:0}
        t = (-1)**b * factorial(b-1)
        types = set()
        # Each transition with no shared colour has zero weight.
        for i in range(0,2*h,2):
            a,b0,c,d = p[i-2],p[i-1],p[i],p[i+1]
            z = (4 >> ((a==d)+(b0==c))) - (4 >> ((a==c)+(b0==d)))
            t *= z
            if not t:
                break
            assert abs(z) in (2,3)
            types.add((min(c,d),max(c,d)))
        if not t:
            continue
        hits += 1
        assert len(types)>=b-1
        for i in range(0,2*h,2):
            a,b0 = p[i],p[i+1]
            if a in colours:
                if b0 in colours and colours[b0] == colours[a]:
                    break
                colours[b0] = 1-colours[a]
            else:
                assert b0 in colours
                colours[a] = 1-colours[b0]
        else:
            continue
        if t >= 0:
            positive += 1
        else:
            losses[b] -= t << mass(Counter(p).values())
    den = 3**h << (h*h-1)
    loss = Q(sum(losses.values()), den)
    print(f"h={h} nonzero={hits} favourable discarded={positive} "
          f"adverse by blocks={dict(sorted(losses.items()))}/{den} loss={loss}")
    return loss


def small(h):
    floor = conditioned(h)-not_two_colour(h)
    print(f"h={h} normalized lower bound {floor}")
    assert floor > 0


if __name__ == "__main__":
    for h in (3,4,5):
        small(h)
    coarse(14)
    # h >= 15: z = 4h 2^(-h/2) <= 1/3 by squaring and the following ratio.
    assert 9*16*15**2 <= 2**15 and 16**2 < 2*15**2
    assert (1/(1-Q(1,3))**2-1)/2 == Q(5,8)
    print("PASS equal cycles, lower bounds for all h>=3; rational checks")

