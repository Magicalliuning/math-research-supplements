"""Independent finite tests for the ten-shift and hundred-block estimates.
Pass the OEIS b301743 file to include snapshots of the actual greedy process.
"""
from pathlib import Path
from sys import argv
from hashlib import sha256
from itertools import product
from collections import Counter
from bisect import bisect_left

def check(E, P, n, debug=False, seed=frozenset()):
    """P contains all prefixes of the post-seed values. At most 12 exceptions."""
    T=sorted(E)
    D=sorted(P)
    X=10**n
    pairs=sum(x< X and x+d in E for x in E for d in range(1,11))
    F = {x for x in E if x<X and any(x+d in E for d in range(1,11))}
    assert len(F)<=pairs
    H=[bisect_left(T,10**j) for j in range(n+1)]
    A=[bisect_left(D,10**j) for j in range(n+1)]
    for j in range(n):
        assert A[j+1]<=A[j]+9*(H[j]+1)
    for j in range(n-1):
        S={x for x in E if 100<=x<10**(j+2) and x in P and x not in seed and x not in F}
        G={x for x in S if x//10 not in F}
        assert all(x//10 in E or x%10==0 for x in G)
        assert all(x//100 in E or (x//10)%10==0 for x in G)
        assert H[j+2] <= len(G)+112+2*pairs
        def label(x):
            t=x//100
            return t, (x//10%10)//2+1 if (t in E and x%10==0) else 0
        assert len(G)==len({label(x) for x in G})
        assert len(G)<=A[j]+5*H[j]
        assert H[j+2]<=A[j]+5*H[j]+112+2*pairs
    if pairs:
        m=len(str(pairs))-1
        for r in range(n-m+1):
            assert 10**r*(A[m+r]+2*pairs+113)<=135*31**r*10**m
            assert 10**r*(H[m+r]+1)<=30*31**r*10**m
        if X*pairs<=11*H[n]**2:
            assert X<=10**121*H[n]
    if debug:
        print('scale',n,'terms',H[n],'pairs',pairs,'ratio',round(X*pairs/H[n]**2,6) if H[n] else None)

def sparse(k):
    """Every positive digit is followed by zero. Use increasing numerical order."""
    P={0}
    for _ in range(k):
        P={10*x+i for x in P for i in range(10) if not x%10 or i==0}
    return {x for x in P if x and not x%10}

def witness():
    E=sparse(6)|{1,8}
    # Stored in increasing order, each positive guarded prefix is already used.
    for x in sorted(E):
        y=x
        while y:
            if y%10 and y//10:
                assert y//10 in E and y//10<x
            y//=10
    P={0}
    for x in E:
        while x:
            P.add(x)
            x//=10
    check(E,P,6)
    counts=[len(sparse(j)) for j in range(1,9)]
    assert all(counts[j]+1==counts[j-1]+1+9*(counts[j-2]+1) for j in range(2,8))
    print('guarded sparse family counts',counts)
    assert 2 not in E
    short=[sum(x+h in E for x in E) for h in range(1,11)]
    print('forward pairs by distance',short)
    assert sum(short[:9])==3 and short[9]>sum(short[:9])

def snapshots(path):
    raw=Path(path).read_bytes()
    assert sha256(raw).hexdigest()=='bb1240ff0d54f0f38308b50e1648a86bb117afcbe7da97b1143682dd807ba74c'
    rows=[tuple(map(int,l.split()))for l in raw.splitlines()if l.strip()]
    assert all(i==j for j,(i,_) in enumerate(rows,1))
    a=[x for i,x in rows]
    assert len(a)==10000 and a[:12]==[1,109,878,8,6,14,20,3,4,2,37,63]
    E=set(a[:12]);P={0}
    Q='9100'
    for M,x in enumerate(a[12:],13):
        for t in range(1,len(Q)+1):
            if t<len(Q) and Q[t]=='0':
                continue
            y=int(Q[:t])
            if y not in E:break
        assert y==x and x not in E
        Q=Q[t:]+str(x+a[M-2])
        E.add(x)
        while x:
            P.add(x)
            x//=10
        if M in (43,100,220,606,1000,6000,9153,10000):
            for n in range(1,8):check(E,P,n,M==10000,set(a[:12]))
    print('56 finite scales checked on the OEIS table')

if __name__=='__main__':
    assert 9900*961**240<1000**240
    witness()
    if len(argv)>1:snapshots(argv[1])
