"""Small exact checks for the simultaneous-symmetry manuscript. No packages needed."""
from itertools import combinations, permutations
from math import gcd, factorial
from random import Random

def pairs(n):
    return list(combinations(range(n), 2))

def table(n, entry):
    M=[[0]*n for _ in range(n)]
    for i,j in pairs(n):
        M[i][j]=M[j][i]=entry(i,j)
    return M

def weighted(n):
    return table(n,lambda i,j:gcd(i+1,j+1))

def relabel(A, p):
    return [[A[i][j] for j in p] for i in p]

def score(A, B, p):
    return sum(A[i][j]*B[p[i]][p[j]] for i,j in pairs(len(A)))

def split(A):
    n=len(A)
    assert all(A[i][j]==A[j][i] for i,j in pairs(n))
    r=list(map(sum,A))
    s=sum(r)
    a=[n*x-s for x in r]  # scaled by n(n-2)
    R=table(n,lambda i,j:(n-1)*(n-2)*A[i][j]-(n-1)*(r[i]+r[j])+s)
    assert sum(a)==0 and not any(map(sum,R))
    return a, R

def predicted(A,B,g,h):
    a,R=split(A)
    b,S=split(B)
    n=len(a)
    if any(a[i]*b[j]!=a[g[i]]*b[h[j]] for i in range(n) for j in range(n)):
        return False
    if any(map(any,R)) and any(map(any,S)):
        return any(all(R[g[i]][g[j]]==e*R[i][j] and S[h[i]][h[j]]==e*S[i][j]
                       for i,j in pairs(n)) for e in [-1,1])
    return True

def all_layouts(A,B,g,h):
    n=len(A)
    gi=[g.index(i) for i in range(n)]
    for p in permutations(range(n)):
        q=[h[p[gi[i]]] for i in range(n)]
        if score(A,B,q)!=score(A,B,p):
            return False
    return True

def gcd_cases():
    for n in range(4,9):
        A=weighted(n)
        _,R=split(A)
        edges=pairs(n)
        extra=neg=0
        for g in permutations(range(n)):
            if all(R[g[i]][g[j]]==R[i][j] for i,j in edges):
                extra+=int(A!=relabel(A,g))
            if all(R[g[i]][g[j]]==-R[i][j] for i,j in edges):
                neg+=1
        assert (extra,neg)==({4:4,6:4}.get(n,0),0)
        print(f'N={n}  label permutations={factorial(n)}  extra positive={extra}  negative={neg}')
    n=10
    A=weighted(n)
    twins=[(i+1,j+1) for i,j in pairs(n)
           if len({A[i][k]-A[j][k] for k in range(n) if k not in (i,j)})==1]
    assert twins==[(1,7),(3,9),(4,8)]
    for a,b in twins:
        i,j=a-1,b-1
        count=sum(A[u][v]+A[i][j]!=A[u][j]+A[i][v]
                  for u,v in pairs(n) if not {u,v}&{i,j})
        print(f'N=10  anchors={a,b}  nonzero rectangles={count}')
        assert (count==14 if a==1 else count>14)

def counterexamples():
    # Squared chord distances on the regular hexagon of circumradius 1.
    H=table(6,lambda i,j:(0,1,3,4,3,1)[j-i])
    A=weighted(6)
    g=(1,0,5,4,3,2)
    I=tuple(range(6))
    assert A!=relabel(A,g)
    assert all(2*(A[g[i]][g[j]]-A[i][j])==(-1)**i+(-1)**j for i,j in pairs(6))
    assert all_layouts(A,H,g,I)
    assert not all_layouts(A,table(6,lambda i,j:(j-i)**2),g,I)
    # Two aligned regular triangles of radii 1 and 2.
    def point_dist(i,j):
        a,b=1+i//3,1+j//3
        return a*a+b*b-a*b*(2 if i%3==j%3 else -1)
    D=table(6,point_dist)
    s=(3,4,5,0,1,2)
    assert D!=relabel(D,s) and len(set(map(sum,D)))==2
    assert all_layouts(D,D,s,s)
    assert not all_layouts(D,D,s,I) and not all_layouts(D,D,I,s)
    print('Two N=6 counterexamples: 720 layouts each. Negative controls also passed.')

def general_cases():
    # Compare with direct evaluation on every layout. Include additive,
    # row-constant and sign-reversing inputs, not just generic matrices.
    rng=Random(20261229)
    tested=good=0
    n=4
    T=[table(n,lambda i,j:1),table(n,lambda i,j:i+j),
       table(n,lambda i,j:int(j-i in (1,3))),
       table(n,lambda i,j:{(0,1):1,(2,3):1,(0,2):-1,(1,3):-1}.get((i,j),0)),weighted(n)]
    T.extend(table(n,lambda i,j:rng.randint(-3,3)) for _ in range(3))
    P=list(permutations(range(n)))
    for A,B in [(M,M) for M in T]+[(T[k],T[k+1]) for k in range(len(T)-1)]:
        for g in P:
            for h in P:
                ok=all_layouts(A,B,g,h)
                assert ok==predicted(A,B,g,h)
                good+=ok
                tested+=1
    print(f'N=4  theorem vs direct layout checks={tested}  symmetries={good}')

if __name__=='__main__':
    if not __debug__:
        raise SystemExit('Run without -O so checks are active.')
    gcd_cases()
    counterexamples()
    general_cases()

