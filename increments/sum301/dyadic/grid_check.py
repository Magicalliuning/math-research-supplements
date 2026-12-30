"""Integer tests for the alignment and transfer estimates in DirectDyadic.
Pass the OEIS b-file for A301743 as an optional argument. No sampling
argument here implies either of the two hypotheses for the infinite set.
"""
from bisect import bisect_left
from hashlib import sha256
from pathlib import Path
from sys import argv


def pair(p):
    # Any pair passing this exact check can be used, independent of
    # the constructive pigeonhole proof of existence in Lean.
    for v in range(1, 240):
        B = 10**v
        u = B.bit_length()-1
        if p*B*B <= (p+1)*4**u:
            return u, v
    raise ArithmeticError(p)


def align(p, n):
    u, v = pair(p)
    B, D = 10**v, 2**u
    X = (p+1)*10**n
    l = X.bit_length()
    m = 0
    a, b = 1, 1
    while a < 10*b:
        a *= B
        b *= D
        m += 1
    i = 0
    while 2**(l+u*i) > X*B**i:
        i += 1
    assert 1 <= i <= m
    j = l+u*i
    k = n+v*(i+1)
    w = p+v*m
    assert n <= j and 10**n <= 2**j <= 10**(n+w)
    assert p*10**k <= 2**(j+u) < 2**j*10**v <= (p+1)*10**k
    return j, k, u, v


def verify_data(filename):
    data = Path(filename).read_bytes()
    assert sha256(data).hexdigest() == 'bb1240ff0d54f0f38308b50e1648a86bb117afcbe7da97b1143682dd807ba74c'
    rows = [tuple(map(int,l.split())) for l in data.splitlines() if l.strip()]
    a = [x for i,x in rows]
    assert len(a)==10000 and all(i==j for j,(i,_) in enumerate(rows,1))
    assert a[:12]==[1,109,878,8,6,14,20,3,4,2,37,63]
    used, P = set(a[:12]), {0}
    lag = '9100'
    for N, x in enumerate(a[12:],13):
        for k in range(1,len(lag)+1):
            if k < len(lag) and lag[k]=='0':
                continue
            cand = int(lag[:k])
            if cand not in used:
                break
        assert cand==x and x not in used
        lag = lag[k:]+str(a[N-2]+x)
        used.add(x)
        while x:
            if x%10:
                assert x//10 in used or x//10==0
            P.add(x)
            x//=10
        if N not in (43,350,1000,6000,9153,10000):
            continue
        Hs,As = sorted(used),sorted(P)
        H=lambda t:bisect_left(Hs,t)
        A=lambda t:bisect_left(As,t)
        for Z in range(1,4001):
            assert H(Z) <= A(Z)+12
            assert A(10*Z) <= 9*A(Z)+H(Z)+1
            if Z>1:
                assert 10*A(Z)-A(10*Z) >= 10*A(Z-1)-A(10*(Z-1))
        if N==6000:
            assert (A(504), A(1008)) == (501,1004)
        if N==9153:
            assert H(1024)-2*H(512)==2
        jumps=[H(2**(j+1))-2*H(2**j) for j in range(16)]
        print('snapshot',N,'max H(2X)-2H(X) on X=2^j, j<16',max(jumps),
              'at j',jumps.index(max(jumps)), 'H(512),H(1024)',H(512),H(1024))


if __name__=='__main__':
    for p in range(1,33):
        for n in (0,1,2,9,25,101):
            align(p,n)
    print('192 alignments verified')
    if len(argv)>1:verify_data(argv[1])
