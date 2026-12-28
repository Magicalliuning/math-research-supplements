"""Integer check of permutation response, including a full simple 21-vertex graph.
Use --full to also compute root connectivity directly from the 93-edge lists.
"""
from itertools import permutations, product, combinations
from collections import Counter
from math import comb, factorial, prod
from fractions import Fraction as Q
import sys
from cycle_check import partitions
from twist_check import connected


def sign(p):
    return (-1)**sum(x > y for i,x in enumerate(p) for y in p[i+1:])


def fixed(p):
    return sum(x==i for i,x in enumerate(p))


def formula(k,d,d0,r):
    T=1<<d
    L=k*(T-1)+2*T
    A=L+T
    B=A+T
    P=Q(T,A)
    a=k*(1+P)**2
    b=P*(1-3*P-P*P)/(1+P)
    z=(1<<d0)*A**(k-r)*B**r*(a+b*r)-k*(L+1)**(k-r)*(L+T+1)**r
    assert z.denominator==1 and z>0
    return z.numerator


def selection(perm,d,d0):
    """Sum over open star edges, explicitly count the options of each component."""
    k=len(perm)
    rows=[[d+int(i==j)+int(perm[i]==j) for j in range(k)] for i in range(k)]
    alone=[sum((1<<e)-1 for e in row) for row in rows]
    total=0
    for mask in range(1<<k):
        uses=[d0]*k
        z=1
        for i in range(k):
            if (mask>>i)&1:
                for j,v in enumerate(rows[i]):
                    uses[j]+=v
            else:
                z*=alone[i]
        total+=z*sum((1<<e)-1 for e in uses)
    return total


def difference(k):
    perms=list(permutations(range(k)))
    hist=Counter((fixed(p),sign(p)) for p in perms)
    for j in range(k+1):
        assert sum(s*c*comb(r,j) for (r,s),c in hist.items())==(comb(k,j) if j>=k-1 else 0)
    sufficient=(2*(k-1)*(20*k*k)**(k-1)).bit_length()
    for d,d0 in [(1,1),(3,sufficient)]:
        f=[formula(k,d,d0,r) for r in range(k+1)]
        for p in perms:
            assert f[fixed(p)]==selection(p,d,d0)
        a,b=(prod(f[r]**c for (r,e),c in hist.items() if e==s) for s in [1,-1])
        if d0==sufficient:
            assert (a-b)*(-1)**k>0
        elif k==3:
            print("small k=3 f0,f1,f3",f[0],f[1],f[3],"products",a,b)
        print(f"k={k} d={d} d0={d0} permutation checks={len(perms)} "
              f"sufficient={d0==sufficient} sign={(a>b)-(a<b)} "
              f"difference_bits={abs(a-b).bit_length()}",flush=True)


K=3
P=list(permutations(range(K)))
EVEN=[p for p in P if sign(p)==1]
ID=P[0]


def edge_list(x,y):
    missing={(i,3+x[i]) for i in range(K)} | {(3+i,6+y[i]) for i in range(K)}
    edges=set(combinations(range(9),2))-missing
    for j,s in enumerate(EVEN):
        centre=9+4*j
        for i in range(K):
            v=centre+i+1
            edges.update((t,v) for t in (centre,3,4,5,i,6+s[i]))
        edges.update((t,centre) for t in (3,4,5))
    assert len(edges)==93 and all(0<=i<j<21 for i,j in edges)
    return sorted(edges)


def tree_weight(labels,sigma):
    # d=d0=1; the middle column is the full-neighbour column.
    leaves=[(3,4,5,i,6+sigma[i]) for i in range(3)]
    def w(vertices):
        return sum((1<<v)-1 for v in Counter(labels[i] for i in vertices).values())
    aw=[w(row) for row in leaves]
    result=0
    for S in range(8):
        center=[3,4,5]
        z=1
        for i in range(3):
            if (S>>i)&1:
                center.extend(leaves[i])
            else:
                z*=aw[i]
        result+=z*w(center)
    return result


def det3(m):
    a,b,c=m
    return (a[0]*(b[1]*c[2]-b[2]*c[1])-a[1]*(b[0]*c[2]-b[2]*c[0])+
            a[2]*(b[0]*c[1]-b[1]*c[0]))


def small_graph(full):
    case=Counter()
    by_blocks=Counter()
    seen=0
    for pi in partitions(9):
        seen+=1
        sizes=Counter(pi)
        b=len(sizes)
        w=prod(tree_weight(pi,s) for s in EVEN)
        inside=sum(comb(v,2) for v in sizes.values())
        coeff=(-1)**(b-1)*factorial(b-1)*w << inside
        weights=[]
        det=1
        for j in (0,3):
            mat=[[1 if pi[j+i]==pi[j+3+t] else 2 for t in range(3)] for i in range(3)]
            factors={p:prod(mat[i][p[i]] for i in range(3)) for p in P}
            weights.append(factors)
            assert sum(sign(p)*factors[p] for p in P)==det3(mat)
            det*=det3(mat)
        if det:
            assert b>=3 and all(len(set(pi[i:i+3]))==3 for i in (0,3,6))
            t=sorted(sizes.values(),reverse=True)
            assert 2*(9-inside)>=3*sum(t[3:])
            by_blocks[b]+=coeff*det
        for x in P:
            for y in P:
                term=coeff*weights[0][x]*weights[1][y]
                assert term%64==0
                case[x,y]+=term//64
    assert seen==21147
    a,b=case[ID,ID],case[ID,P[1]]
    assert a!=b and sign(P[1])==-1
    for (x,y),c in case.items():
        assert c==(a if sign(x)==sign(y) else b)
    assert sum(by_blocks.values())==18*64*(a-b)
    actual=Q(by_blocks[3],18*64)
    we=prod(formula(3,1,1,fixed(p)) for p in EVEN)
    wo=prod(formula(3,1,1,fixed(p)) for p in P if sign(p)<0)
    target=2*5**2*(1<<(30-27))*(we-wo)
    assert actual==target
    e= edge_list(ID,ID)
    o= edge_list(ID,P[1])
    assert len(set(e)^set(o))==4
    assert Counter(i for x in e for i in x)==Counter(i for x in o for i in x)
    print(f"n=21 m=93 partitions={seen} lists={len(case)} C_even={a} C_odd={b} "
          f"gap={a-b} k-block={actual} tail={a-b-actual}",flush=True)
    if full:
        for edges,c in [(e,a),(o,b)]:
            c1=connected(21,[(i,j,1) for i,j in edges])
            assert c1==c
            print("PASS separate all-edge partition DP",c1,flush=True)


if __name__=="__main__":
    for k in range(3,8):
        difference(k)
    small_graph("--full" in sys.argv)
    print("PASS permutation-core checks")

