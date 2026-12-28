"""Cross-check cycle surgery by two independent integer counts. Python 3.11+."""
from collections import Counter
from fractions import Fraction as Q
from itertools import combinations, product
from math import comb, factorial, prod


def connected(n, edges):
    """Root-component recurrence on the actual graph, including the exterior."""
    adj = [0] * n
    for u, v in edges:
        assert 0 <= u < n and 0 <= v < n and u != v and not adj[u] >> v & 1
        adj[u] |= 1 << v
        adj[v] |= 1 << u
    w = [1] * (1 << n)
    c = [0] * (1 << n)
    for s in range(1, 1 << n):
        bit = s & -s
        t = s ^ bit
        w[s] = w[t] << (adj[bit.bit_length() - 1] & t).bit_count()
        z = w[s]
        while t:
            z -= c[s ^ t] * w[t]
            t = (t - 1) & (s ^ bit)
        assert 0 <= z <= w[s]
        c[s] = z
    assert w[-1] == 1 << len(edges)
    return c[-1]


def partitions(n):
    assert n >= 1
    p = [0] * n
    def more(i, b):
        if i == n:
            yield tuple(p)
            return
        for j in range(b + 1):
            p[i] = j
            yield from more(i+1, max(b, j+1))
    yield from more(1, 1)


def layout(h, l, others):
    assert l >= h >= 3 and all(x >= 3 for x in others)
    n = h + l + sum(others)
    z = 1 if l == h else h + l - 1
    fixed = []
    last = 1
    for i in range(2*h, h+l):
        fixed.append((last, i))
        last = i
    j = h + l
    for d in others:
        fixed.extend((j+i, j+(i+1) % d) for i in range(d))
        j += d
    # The matching at i removes two out of four possible edges.
    pairs = [(2*i, 2*i+1) for i in range(h)] + [(0, z)]
    slots = []
    for (a, b), (c, d) in zip(pairs, pairs[1:]):
        slots.append((((a, c), (b, d)), ((a, d), (b, c))))
    assert len(fixed) == n - 2*h
    return n, z, fixed, slots


def outside(n, spokes, rim):
    """List of neighbours in the core, per external vertex, and edge list off core."""
    extra = [(u+n, v+n) for u, v in rim] + [
        (u+n, v) for u, row in enumerate(spokes) for v in row]
    states = []
    for y in range(1 << len(rim)):
        label = list(range(len(spokes)))
        for j, (u, v) in enumerate(rim):
            if y >> j & 1:
                label = [label[u] if c == label[v] else c for c in label]
        states.append([[i for j, row in enumerate(spokes) if label[j] == t for i in row]
                       for t in sorted(set(label))])
    def weight(p):
        return sum(prod(sum((1 << k)-1 for k in Counter(p[i] for i in row).values())
                        for row in state) for state in states)
    return extra, weight


def run(h, l, others=(), spokes=(), rim=()):
    n, z, fixed, slots = layout(h, l, others)
    u = n - 2*h
    m = comb(n, 2) - n
    full = set(combinations(range(n), 2))
    for row in spokes:
        assert len(set(row)) == len(row) and set(row) <= set(range(n))
        if u:
            assert not row or len(row) == n
        else:
            assert {i ^ 1 for i in row} == set(row)
    extra, weight = outside(n, spokes, rim)
    top = weight((0,1)*h + (1,)*u)
    assert top > 0
    raw = [set(), set()]
    for bits in product((0,1), repeat=h):
        miss = {tuple(sorted(e)) for e in fixed +
                [e for step, bit in zip(slots, bits) for e in step[bit]]}
        assert len(miss) == n and Counter(v for e in miss for v in e) == Counter({i:2 for i in range(n)})
        direct = connected(n+len(spokes), sorted(full - miss) + extra)
        raw[sum(bits) % 2].add(direct)
    assert all(len(c) == 1 for c in raw)
    split, merge = [next(iter(c)) for c in raw]
    mob = [0, 0]
    by_blocks = Counter()
    count = 0
    for p in partitions(n):
        count += 1
        sizes = Counter(p)
        b = len(sizes)
        w = weight(p)
        internal = sum(comb(k,2) for k in sizes.values())
        e0 = sum(p[i] == p[j] for i,j in fixed)
        term = (-1)**(b-1) * factorial(b-1) * w
        delta = 1
        plus = minus = 0
        for j, matches in enumerate(slots):
            a, c = (sum(p[i] == p[k] for i,k in matching) for matching in matches)
            plus += a
            minus += c if j == h-1 else a
            delta *= (4 >> a) - (4 >> c)
        mob[0] += term << (internal-e0-plus)
        mob[1] += term << (internal-e0-minus)
        if delta:
            assert all(p[2*i] != p[2*i+1] for i in range(h)) and p[0] != p[z]
            assert 0 <= w <= top
            if b == 2:
                assert delta == (-3)**h
            t = sorted(sizes.values(), reverse=True)
            a = n-h-t[0]
            v = n-t[0]-t[1]
            assert 2*(comb(n-h,2)+comb(h,2)-internal) >= u*a+h*v
            by_blocks[b] += (term * delta) << (internal-e0)
    assert mob == [split, merge]
    assert sum(by_blocks.values()) == (split - merge) << (3*h-1)
    lead = Q(0)
    for labels in product((0,1), repeat=u):
        p = (0,1)*h + labels
        if p[z] == 0:
            continue
        j = labels.count(0)
        e0 = sum(p[i] == p[k] for i,k in fixed)
        assert u-e0 <= 2*min(j, u-j)
        lead += Q(weight(p) << (u-e0), top << (j*(u-j)))
    scale = Q((-1)**(h+1) << (h*(n-h)), 3**h * top << m)
    assert lead == scale*Q(by_blocks[2], 1 << (3*h-1))
    err = scale*(split-merge) - lead
    assert 1 <= lead <= 2*3**8
    assert lead + err > 0
    print(f"h={h} l={l} rest={list(others)} outside={len(spokes)} n={n+len(spokes)} "
          f"m={m+len(extra)} words={2**h} partitions={count} "
          f"C={split},{merge} W={Q(top,1<<len(extra))} L={lead} E={err}")


if __name__ == "__main__":
    run(3,3)
    run(3,3,(),((0,1,4,5),(0,1,2,3),()),((0,2),(1,2)))
    run(3,4,(),(tuple(range(7)),(),tuple(range(7))),((0,1),(1,2)))
    run(3,5)
    run(3,3,(3,))
    run(3,4,(3,), (tuple(range(10)),))
    run(4,4)
    run(4,4,(),((2,3,6,7),(0,1,4,5,6,7)),((0,1),))
    run(4,5)
    run(4,6)
    run(5,5)
    print("PASS root-component / partition / matching / leading coefficient")

