"""Necessary path conditions for the most negative root projection."""
from tree13 import N,Z,F,cos_box,cost,ceildiv,top3,lcas,paths
from functools import cache
from collections import Counter
from pivot13 import C,rad,trig
import sys

# All angle arguments below are integer degrees.
DY=6
DS=2
Q=Z//3  # rounded down


@cache
def R(a,s):
    if a==0:return Z if s==0 else 0
    return rad(a,s)


def mul(a,b):
    return ceildiv(a*b,Z)


def ratio(a,b):
    if not b:raise ArithmeticError('zero bound')
    return (a*Z)//b


@cache
def neg(x):
    return max(0,-trig(min(x,180)))


@cache
def foot(h,a,y,z):
    # Terminal S in [y,z], vertex a has S in [s,t].
    possible=[]
    for s in range(0,min(90*a,z)+1,DS):
        t=min(s+DS,90*a,z)
        if a==h and t<y:continue
        if a==0:t=0
        cmax=min(C(h-a,t),mul(R(h-a,max(0,y-t)),neg(z)))
        if R(a,s)*cmax < Q*Z:continue
        possible.append((s,t,ratio(Q,cmax)))
    if not possible:return None
    return possible[0][0],possible[-1][1],min(v[2] for v in possible)


@cache
def upper(a,k,l,u,x):
    # max_{s in [l,u]} cos(s/a)^a C_k(|s-x|)
    # Left of x it is nonincreasing. Right of x it rises to the equal-angle
    # critical point or stays zero, then falls.
    if a==0:return C(k,x)
    best=mul(R(a,l),C(k,abs(x-l)))
    if u>x:
        num,den=a*(180+x),a+k+1
        if num>=u*den:
            v=mul(R(a,u),C(k,u-x))
        elif num<=max(l,x)*den:
            v=0 # left endpoint already tested, or the positive part is empty
        else:
            v=C(a+k,-x)
        best=max(best,v)
    return best


def support(h,x,y,z,I):
    # Support at arc coordinate x. At the crossing, q <= H times the remaining
    # product and the final negative root cosine.
    j=next(j for j in range(1,h+1) if I[j][1]>=x)
    k=h-j+1
    cap=min(C(k,x),mul(R(k,y-x),neg(z)))
    if not cap:return Z+1
    val=max(trig(min(x,180)),ratio(Q,cap))
    for l,u,m in I:
        d=max(abs(x-l),abs(x-u))
        if d<90:val=max(val,m*trig(d)//Z)
    return val


def certificate_rows(h,y,z):
    I=[foot(h,a,y,z) for a in range(h+1)]
    if any(b is None for b in I):return None
    types=[(a,k) for a in range(h+1) for k in range(N-h)]
    # Signature includes the root as an extra element.
    out=[]
    for x in sorted(set([0,y,y//2]+list(range(8,y,8))),key=lambda u:abs(u-80)):
        H=support(h,x,y,z,I)
        bound={}
        for a,k in types:
            lo,hi,small=I[a]
            bound[a,k]=upper(a,k,lo,hi,x)
        out.append((x,H,bound))
    return out


@cache
def conditions(h):
    allrows=[]
    for y in range(90,h*90,DY):
        z=min(y+DY,90*h)
        if R(h,y)*neg(z)<Q*Z:continue
        rows=certificate_rows(h,y,z)
        if rows is not None:allrows.append((y,rows))
    return sorted(allrows,key=lambda v:abs(v[0]-165))


def possible(h,sig):
    for y,rows in conditions(h):
        for x,H,bound in rows:
            if top3(bound[v] for v in sig)<H:break
        else:return y
    return 0


def signatures(d):
    L=lcas(paths(d))
    seen=set()
    for c in sorted(range(1,N),key=lambda i:-d[i]):
        if d[c]<4:break
        sig=tuple(sorted((L[c][i],d[i]-L[c][i]) for i in range(N)))
        item=(d[c],sig)
        if item not in seen:
            seen.add(item)
            yield c,d[c],sig


def test(d):
    for c,h,sig in signatures(d):
        b=possible(h,sig)
        if b:return c,b
    return 0,0


if __name__=='__main__':
    counts=Counter();cH=Counter();w=Counter()
    with open('open02.tsv') as f,open('spine_trial.tsv','w') as out:
        for j,s in enumerate(f):
            key,h,diam=s.split()
            d=tuple(int(x,16) for x in key)
            c,b=test(d)
            counts[int(h),bool(c)]+=1
            if c:
                cH[int(diam)]+=1
                w[int(h)-d[c]]+=1
            print(key,'open' if c else 'spine',c,b,file=out,sep='\t')
            if j%1000==999:print('done',j+1,sorted(counts.items()),flush=True)
    print(sorted(counts.items()),sum(cH.values()))
    print('diameter',sorted(cH.items()))
    print('diff',w)
