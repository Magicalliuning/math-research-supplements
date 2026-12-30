"""Check the proposed decomposition against published boards using exact integers."""
from pathlib import Path
from math import gcd,factorial
import sys,re
source=Path(sys.argv[1] if len(sys.argv)>1 else 'upstream/reductions/oeis-a261177.R1.lean').read_text()
def witness(n):
    part=source.split(f'theorem lower_{n} ')[1]
    score=int(part.split('≤')[0].strip()[1:])
    board=[int(w)+1 for w in part.split('#[')[1].split(']')[0].split(',')]
    assert sorted(board)==list(range(1,n*n+1))
    return score,{i:divmod(j,n) for j,i in enumerate(board)}
def d(a,b):return (a[0]-b[0])**2+(a[1]-b[1])**2
def isC(a):return any(a%k==0 for k in range(2,a))
def verify(n):
    score,q=witness(n)
    C=sorted(i for i in q if isC(i))
    P=sorted(i for i in q if not isC(i))
    full=sum(gcd(i,j)*d(q[i],q[j]) for i in q for j in q)
    base=sum(d(s,t) for s in q.values() for t in q.values())
    core=sum((gcd(i,j)-1)*d(q[i],q[j]) for i in C for j in C)
    w={(i,j):sum((gcd(i,k)-1)*d(q[j],q[k]) for k in C) for i in P for j in P}
    total=sum(w[i,i] for i in P)
    assert base+core+2*total==full==2*score
    v={j:0 for j in P}
    for _ in P:
        v={j:max(v[i]+w[i,j]-w[i,i] for i in P) for j in P}
    u={i:w[i,i]-v[i] for i in P}
    assert all(u[i]+v[j]>=w[i,j] for i in P for j in P)
    assert sum(u.values())+sum(v.values())==total
    print(n,score,len(C),len(P),base//2,core//2,total,'OK')
    if n==8:
        z={i:(7-b)*8+7-a for i,(a,b) in q.items()}
        print('8x8 reflected record:',{i:z[i] for i in [60,30,48,36,24,12,42,54,20,18,16,32,64]})
if __name__=='__main__':
    print('n score composites residual base core optimal_assignment')
    for n in range(8,14):verify(n)
