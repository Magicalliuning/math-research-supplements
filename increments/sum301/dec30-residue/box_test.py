"""Exhaustive small alphabets, independent checks for the two counts.
Use python3 box_test.py with assertions enabled.
"""
from itertools import product
def trees(b, height):
    A = {0}
    def visit(x):
        if x >= b**height:
            yield frozenset(A)
        else:
            yield from visit(x+1)
            if x//b in A:
                A.add(x)
                yield from visit(x+1)
                A.remove(x)
    yield from visit(1)
def cost(P, b, d):
    A = {x for x in P if x < b**d}
    S = set()
    for x in A - {0}:
        base = 1
        while base*b <= x:
            base *= b
        if not any(y in P for y in range(x%base, x, base)):
            S.add(x)
    return A,S
def test(b, height):
    counts = [0,0,0]
    for P in trees(b, height):
        counts[0] += 1
        s = [cost(P,b,d) for d in range(height+1)]
        for t in range(1,height+1):
            for n in range(height+1-t):
                A,S=s[n]
                Y,U=s[n+t]
                B=b**t
                if len(s[t][0]) < B:
                    counts[1] += 1
                    assert len(Y) <= (B-1)*(len(A)+len(U))
                for q in range(1,B+1):
                    buckets=[0]*q
                    for u in U:
                        buckets[u%q]+=1
                    counts[2]+=q
                    assert len(Y)+len(S) <= B*len(A)+min(buckets)
    print(b,height,counts)
if __name__ == '__main__':
    test(2,4)
    test(3,2)
