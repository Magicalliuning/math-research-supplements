"""Rational tree relaxation at every pivot, including a laminar mass LP."""
from collections import Counter
from functools import cache
from itertools import accumulate
import sys
from tree13 import N, Z, F, paths, lcas, code, checked_levels, cost, cos_box, ceildiv, top3

STEP = 4
M = 10**6


@cache
def trig(t):
    return cos_box(F(t,180))[0]


@cache
def rad(h,t):
    if t>=90*h:
        return 0
    x = cos_box(F(t,180*h))[1]
    return ceildiv(x**h,Z**(h-1))


@cache
def C(k,t):
    return cost(k,F(t,180))


@cache
def sums(seq,t):
    return (0,*accumulate(C(k,t) for k in seq))


@cache
def outside4(k,y):
    # -c + i*d = (1+13i/20)^5. Norm <= 121/50, offset <= 15 degrees.
    x=C(k,y)
    return min(6*x, max(3*x,ceildiv(121*C(k,y+15),50)))


def interval(lo,hi,vs,need):
    # vs[j-lo] at integer j, interpolate linearly.  Return an outer interval
    # in units 1/M containing all masses for which that value >= need.
    if max(vs)<need:
        return 1,0
    l=lo
    while vs[l-lo]<need:
        l+=1
    r=hi
    while vs[r-lo]<need:
        r-=1
    a,b=l*M,r*M
    if l!=lo:
        a-=ceildiv(M*(vs[l-lo]-need),vs[l-lo]-vs[l-lo-1])
    if r!=hi:
        b+=ceildiv(M*(vs[r-lo]-need),vs[r-lo]-vs[r-lo+1])
    return a,b


@cache
def directed(h, a, b):
    # h = depth of pivot. a = three greatest distances down in its subtree.
    # b = three greatest side distances from lca for outsiders, including root.
    left=max(0,3-len(b))
    right=len(a)
    idx=range(left,right+1)
    imax=a[0]
    good=[]
    for y in range(0,min(90*h,180),STEP):
        t=min(y+STEP,90*h,180)
        R=rad(h,y)
        if imax<=4:
            R=min(R,outside4(b[0],t))
        if not R:continue
        ml,mh=left*M,right*M
        for x in (y, y//2, (2*y)//3, y//3):
            L=rad(h,y-x)
            A=sums(a,t-x)
            B=sums(b,max(x,t-x))
            limit=0
            for j in idx:
                den=Z*Z-L*A[j]
                if den<=0:
                    limit=R
                    break
                v=ceildiv(Z*L*B[3-j],den)
                if v>=R:
                    limit=R
                    break
                if v>limit:limit=v
            R=min(R,limit)
            if not R:break
            if x<90:
                row=[R*A[j]+Z*B[3-j] for j in idx]
                l0,h0=interval(left,right,row,Z*trig(x))
                ml=max(ml,l0)
                mh=min(mh,h0)
                if ml>mh:break
        if R and ml<=mh:
            good.append((t,R,ml,mh))
    if h>2:
        good.append((180,rad(h,180),left*M,right*M))
    return tuple(good)


@cache
def profile(h,a,b,e):
    # e = largest depths outside the subtree, excluding the root.
    left=max(0,3-len(e))
    right=len(a)
    outside=sums(e,0)
    cap=[0]*(a[0]+1)
    low,high=3*M+1,-1
    for t,R,ml,mh in directed(h,a,b):
        inside=sums(a,t)
        row=[R*inside[j]+Z*outside[3-j] for j in range(left,right+1)]
        l,r=interval(left,right,row,Z*Z)
        ml,mh=max(ml,l),min(mh,r)
        if ml>mh:continue
        low=min(ml,low)
        high=max(mh,high)
        for k in range(len(cap)):
            cap[k]=max(cap[k],ceildiv(R*C(k,t),Z))
    return low,high,tuple(cap)


def trim(blocks,n):
    # Consume the n best units, retain a sorted residual list.
    val=0
    for i,(v,k) in enumerate(blocks):
        if n<k:
            return val+n*v,[(v,k-n)]+blocks[i+1:]
        val+=k*v
        n-=k
    if n:raise ValueError('overrun')
    return val,[]


def mass_lp(ps,up,limits):
    kids=[[] for _ in range(N)]
    for p in ps[1:]:kids[p[-2]].append(p[-1])
    state=[None]*N
    for c in range(N-1,-1,-1):
        l,h=limits[c]
        forced=base=0
        blocks=[(up[c],M)] if c else []
        for i in kids[c]:
            m,v,bs=state[i]
            forced+=m
            base+=v
            blocks.extend(bs)
        l=max(l,forced)
        h=min(h,forced+sum(k for _,k in blocks))
        if l>h:return -1
        blocks.sort(reverse=True)
        need=l-forced
        value,tail=trim(blocks,need)
        avail=h-l
        variable=[]
        for v,k in tail:
            if not avail:break
            use=min(k,avail)
            variable.append((v,use))
            avail-=use
        state[c]=(l,base+value,variable)
    return state[0][1]


def check_local_constants():
    c=F(74639,32000)
    d=F(1983293,3200000)
    if c*c+d*d>F(121,50)**2 or 2-d/c<=0 or (2-d/c)**2<3:
        raise ArithmeticError('normal bound')


def screen(d):
    h=max(d)
    if h<=4:return 'height',0
    up=[C(k,0) for k in d]
    if top3(up)<Z:return 'root',0
    ps=paths(d)
    L=lcas(ps)
    limits=[(3*M,3*M)]
    for c in range(1,N):
        inner=[];side=[];other=[]
        for i in range(N):
            q=L[c][i]
            if q==d[c]:
                inner.append(i)
            else:
                side.append(d[i]-q)
                if i:other.append(d[i])
        a=tuple(sorted((d[i]-d[c] for i in inner),reverse=True)[:3])
        b=tuple(sorted(side,reverse=True)[:3])
        e=tuple(sorted(other,reverse=True)[:3])
        l,r,cap=profile(d[c],a,b,e)
        if l>r:return 'pivot',c
        limits.append((l,r))
        for i in inner:
            up[i]=min(up[i],cap[d[i]-d[c]])
        if top3(up)<Z:return 'envelope',c
    value=mass_lp(ps,up,limits)
    if value<Z*M:return 'mass',value
    return 'open',value


def run(write,path):
    check_local_constants()
    counts=Counter(); diam=Counter()
    with open(path,'w' if write else 'r',encoding='ascii',newline='') as output:
        for i,d in enumerate(checked_levels(),1):
            stat,val=screen(d)
            s=f'{code(d)}\t{stat}\t{val}\n'
            if write:output.write(s)
            elif output.readline()!=s:raise ValueError('pivot row '+str(i))
            counts[max(d),stat]+=1
            if stat=='open':
                L=lcas(paths(d))
                diam[max(d[r]+d[t]-2*L[r][t] for r in range(N) for t in range(r))]+=1
            if i%2000==0:print(i,directed.cache_info().misses,profile.cache_info().misses,flush=True)
        if not write and output.read(1):raise ValueError('trailing bytes')
    print('by height',sorted(counts.items()))
    print('open diameter',sorted(diam.items()),sum(diam.values()))


if __name__ == '__main__':
    if len(sys.argv)!=3 or sys.argv[1] not in ('build','replay'):
        raise SystemExit('pivot13.py build|replay pivot.tsv')
    run(sys.argv[1]=='build',sys.argv[2])
