"""Exact regression checks for the two-replica arguments, not graph searches."""
from fractions import Fraction
from collections import Counter
from itertools import product
from math import prod


def components(n, edges, mask, stop=None, omit=frozenset()):
    # Each vertex receives the least representative of its component.
    c = list(range(n))
    for i, (u,v) in enumerate(edges):
        if stop is not None and i >= stop:
            break
        if mask >> i & 1 and u not in omit and v not in omit:
            a,b = sorted((c[u],c[v]))
            if a != b:
                c = [a if val == b else val for val in c]
    return tuple(c)


def mass(n, edges, q, activities):
    # Common integer denominator den(q)^n * product den(z_i).
    out = []
    for m in range(1 << len(edges)):
        c = len(set(components(n, edges, m)))
        out.append(q.numerator**c * q.denominator**(n-c) * prod(
            z.numerator if m >> i & 1 else z.denominator
            for i,z in enumerate(activities)))
    return out


def majority(c):
    counts = Counter(c[:5])
    return next((u for u,n in counts.items() if n >= 3),None)


def exchange():
    # 0 is the mark, 2 and 4 the only contacts, 5 the exterior probe.
    edges = [(0,1),(0,2),(1,2),(1,3),(2,4),(3,4),(2,5),(4,5)]
    z = [Fraction(1+i%3, 2+i%2) for i in range(len(edges))]
    w = mass(6,edges,Fraction(3,7),z)
    inner = [components(5,edges,m,6) for m in range(64)]
    mark, probe, choices = [], [], []
    for m in range(256):
        c = inner[m&63]
        rep = majority(c)
        outer = components(6,edges,m)
        mark.append(int(rep is not None and c[0] == rep))
        probe.append(int(rep is not None and outer[rep] == outer[5]))
    for c in inner:
        rep = majority(c)
        if rep is None:
            choices.append(("no_majority",0))
        elif c[0] == rep:
            choices.append(("already",0))
        else:
            U = {i for i,u in enumerate(c) if u == rep}
            comp = components(5,edges,63,6,U)
            T = {i for i in range(5) if comp[i] == comp[0]}
            # Deliberately unsafe negative control: when touching a socket
            # exchange the internal edges only and observe the violation.
            flip = sum(1 << i for i,(u,v) in enumerate(edges[:6]) if {u,v}&T)
            choices.append(("touches" if T & {2,4} else "safe",flip))
    counts = Counter()
    delta = Counter()
    swapped = bad = 0
    for a,b in product(range(256), repeat=2):
        tag,flip = choices[a&b&63]
        counts[tag] += 1
        delta[tag] += (mark[a]-mark[b])*probe[a]*w[a]*w[b]
        if tag in ("safe","touches"):
            diff = (a^b)&flip
            i,j = a^diff,b^diff
            assert (a&b)==(i&j) and ((i^j)&flip)==diff
            ok = (w[a]*w[b]==w[i]*w[j] and mark[a]==mark[j] and
                  mark[b]==mark[i] and probe[a]==probe[i] and probe[b]==probe[j])
            if tag == "safe":
                assert ok
                swapped += mark[a]!=mark[b]
            else:
                bad += int(not ok)
    assert delta["already"] == delta["safe"] == 0 and swapped and bad
    assert counts["touches"] > bad > 0 and sum(counts.values()) == 256**2
    print("replica pair classes",dict(counts))
    print("mark swapped on safe pairs",swapped,"safe signed sum",delta["safe"])
    print("unsafe socket swap failures",bad)


def strips(L):
    # Two vertices per layer, a rung, two longitudinal rails, wired ends.
    E = []
    left = (0,0)
    for i in range(L):
        right = (2*i+1,2*i+2)
        E += list(zip(left,right)) + [right]
        left = right
    t = 2*L+1
    E += list(zip(left,(t,t)))
    w = mass(t+1,E,Fraction(2,5),[Fraction(7,3)]*len(E))
    records = Counter()
    for a,v in enumerate(w):
        c = components(t+1,E,a)
        data = []
        for j in (L-2,L-1):
            prefix = components(t+1,E,a,3*j+3)
            data.append(((a>>(3*j+2))&1, prefix[0] == prefix[2*j+1]))
        records[(tuple(data),int(c[0] == c[t]))] += v
    return records


def stopped():
    short,long = strips(2),strips(3)
    diff, total = Counter(),Counter()
    for (u,x),m in short.items():
        for (v,y),n in long.items():
            common = next((i for i in range(2) if u[i][0] and v[i][0]),None)
            if common is None:
                tag = "no_joint"
            elif not (u[common][1] and v[common][1]):
                tag = "broken_prefix"
            else:
                tag = "ok"+str(common)
            total[tag] += m*n
            diff[tag] += (x-y)*m*n
    z = sum(total.values())
    assert z==sum(short.values())*sum(long.values())
    for tag in ("ok0","ok1"):
        assert total[tag] and diff[tag]==0
    assert diff["broken_prefix"] != 0
    assert abs(sum(diff.values()))<=total["broken_prefix"]+total["no_joint"]
    print("window 1,2 exact success contributions",diff["ok0"],diff["ok1"])
    print("omitting prefix connectivity gives signed error",
          Fraction(diff["broken_prefix"],z))
    print("exact two lengths absolute difference",Fraction(abs(sum(diff.values())),z))


def wire():
    # A chain with two internal vertices and unequal edge weights,
    # embedded alongside a second path. Check all boundary partitions.
    q = Fraction(5,9)
    E = [(0,2),(0,3),(2,3),(2,1),(3,1)]
    H = [(0,4),(4,1),(0,1)]
    z = [Fraction(i+1,i+3) for i in range(8)]
    w = mass(4,E,q,z[:5])
    p = Fraction(sum(v for m,v in enumerate(w) if components(4,E,m)[1]==0),sum(w))
    effective = q*p/(1-p)
    def law(edges,zs):
        weights = mass(5,edges,q,zs)
        result = Counter()
        for m,v in enumerate(weights):
            c = components(5,edges,m)
            key = tuple(c[a]==c[b] for a,b in ((0,1),(0,4),(1,4)))
            result[key] += v
        return {key:Fraction(val,sum(weights)) for key,val in result.items()}
    a = law(E+H,z)
    b = law([(0,1)]+H,[effective]+z[5:])
    wrong = law([(0,1)]+H,[p/(1-p)]+z[5:])
    assert a==b and len(a)==5 and a!=wrong
    print("all 5 boundary masses agree, effective physical weight",effective)
    print("dropping q changes",sum(a[key]!=wrong[key] for key in a),"masses")


if __name__ == "__main__":
    exchange()
    stopped()
    wire()
    print("PASS: exact local checks only")

