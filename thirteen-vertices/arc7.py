"""Bound short central arcs by radial inequalities and a parallel segment."""
from functools import cache
from fractions import Fraction as F
from collections import Counter
from tree13 import Z,cos_box,ceildiv,cost
import sys

V=10**8
D=4
RIGHT=90*D
FULL=180*D


@cache
def lo(t):
    return cos_box(F(min(FULL,abs(t)),FULL))[0]*V//Z


@cache
def hi(t):
    return ceildiv(cos_box(F(min(FULL,abs(t)),FULL))[1]*V,Z)


@cache
def C(k,t):
    return ceildiv(cost(k,F(t,FULL))*V,Z)


@cache
def outside(k,t):
    x=C(k,t)
    return min(6*x,max(3*x,ceildiv(121*C(k,t+15*D),50)))


@cache
def tan(t):
    if t>=RIGHT:return 50*V
    return lo(RIGHT-t)*V//hi(t)


def up(a,b):return ceildiv(a*b,V)
def dn(a,b):return (a*b)//V


@cache
def row(widths,edge,p,shift=0):
    # widths are UPPER bounds on edge angles, except the split edge.
    # p=(left_low,left_high,right_low,right_high).  Rotate the normal by shift.
    m=len(widths)
    kseq=tuple(range(3-m,3))+(4,)
    d=[0]*(m+1)
    a,b,c,e=p
    d[edge-1]=max(abs(a+shift),abs(b+shift))
    d[edge]=max(abs(c-shift),abs(e-shift))
    for j in range(edge-2,-1,-1):d[j]=d[j+1]+widths[j]
    for j in range(edge+1,m+1):d[j]=d[j-1]+widths[j-1]
    return tuple(C(k,t) for k,t in zip(kseq,d)),tuple(max(0,lo(t)) for t in d)


def normal(box,edge,mode):
    l,u=box[edge-1]
    if mode=='end':
        return (l,u,0,0)
    if mode=='start':
        return (0,0,l,u)
    if mode=='half':
        return (l//2,(u+1)//2,l//2,(u+1)//2)
    if mode=='back':
        t=min(10*D,l)
        return (l-t,u-t,t,t)
    if mode=='two':
        return (l*2//3,ceildiv(u*2,3),l//3,ceildiv(u,3))
    if mode=='one':
        return (l//3,ceildiv(u,3),l*2//3,ceildiv(u*2,3))
    t=mode*D
    return (t,t,min(abs(l-t),abs(u-t)) if not l<=t<=u else 0,max(abs(l-t),abs(u-t)))


def rows(box,modes):
    widths=tuple(u for l,u in box)
    axes=[(1,'start')]+[(i,mode) for i in range(1,len(box)+1) for mode in modes]
    out=[]
    for i,mode in axes:
        p=normal(box,i,mode)
        d,h=row(widths,i,p)
        out.append((i,p,d,h,mode))
    return out


def radials(box,axes):
    m=len(box)
    mult=[hi(l) for l,u in box]
    a=[V]+[0]*m
    b=[V]
    for c in mult:b.append(up(b[-1],c))
    h=0
    outside_coeff=[]
    for i in range(m-1,-1,-1):
        h+=box[i][1]
        outside_coeff.append(outside(3-m+i,h))
    outside_coeff.reverse()
    for iteration in range(5):
        old=a+b
        for j in range(m-1,-1,-1):
            if a[j+1]:a[j]=max(a[j],a[j+1]*V//mult[j])
        if a[0]>V:return None
        for j in range(m):
            b[j+1]=min(b[j+1],up(b[j],mult[j]))
        b[-1]=min(b[-1],max(up(r,c) for r,c in zip(b,outside_coeff)))
        for i,p,c,h,mode in axes:
            n=[up(x,y) for x,y in zip(b,c)]
            d=max(n)
            pos=max(dn(x,y) for x,y in zip(a,h))
            if 3*d<pos:return None
            if m==3 and n[0]+2*max(n[1:])<pos and n[0]>=max(n[1:]):return None
            if pos:
                j=n.index(d)
                second=max(n[:j]+n[j+1:])
                if 3*second<pos and c[j]:
                    a[j]=max(a[j],pos*V//(3*c[j]))
            for j,hj in enumerate(h):
                if hj and 3*c[j]<hj:
                    q=3*max(n[:j]+n[j+1:])
                    if q<b[j]:b[j]=min(b[j],ceildiv(q*V,hj))
        if any(x>y for x,y in zip(a,b)):return None
        if old==a+b:break
    return a,b


def mixed(a,H,b,w):
    # h axis support normalized; a is maximal negative projection, same scale.
    # b,w scaled by V. Only invoked with proven lower endpoint values.
    if w<=0 or b<=0:return False
    if b>=V:raise ArithmeticError('contact')
    if 3*a<H:return True
    if 2*a>H:return False
    if 3*w+2*b<=2*V:return False
    # primitive(t)=6t^2+8t^3+3t^4.  Common scale H^4.
    k=8
    d=H*k
    inner=d*(V-b)
    base=0
    for j in range(k):
        x,y=j*a,(j+1)*a
        v=6*d*d*(y*y-x*x)+8*d*(y**3-x**3)+3*(y**4-x**4)
        W=w*(d+x)
        g=(V+b)*max(0,W-inner)**2
        norm=4*V*V*d*W
        base+=ceildiv(v*norm,norm+g)
        if base>=d**4:return False
    return True


def segment(D0,h,w,T,cosine,sine):
    # Width(v) sin(phi) <= T - 2 v cos(phi).
    # w,cosine,sine scaled by V. Concavity allows Jensen.
    if 3*D0<h:return True
    if w<=0 or h<=0:return False
    q=min(cosine,dn(w,sine))
    # Raise the affine bound if necessary, so it is nonnegative all the way.
    T=max(T,ceildiv(2*D0*cosine,V))
    A=6*h*h+8*h*D0+3*D0*D0
    L=5*A
    M=D0*(20*h*h+30*h*D0+12*D0*D0)
    gap=D0*D0*A-h**4
    return gap*(V*T*L-2*cosine*M)<h**4*q*(h*L+2*M)


def inspect(box,modes=('end','half','back','two',32,20)):
    axes=rows(box,modes)
    bounds=radials(box,axes)
    if bounds is None:return 'radial'
    low,high=bounds
    widths=tuple(u for l,u in box)
    for i,p,c,h,mode in axes:
        a=max(up(v,z) for v,z in zip(high,c))
        l,u=box[i-1]
        # Contact at child for a pivot on its parent.
        base=dn(low[i-1],h[i-1])
        if base and 2*a<=base and high[i-1] and low[i]:
            rb=dn(low[i],h[i])
            basehigh=up(high[i-1],hi(p[0]))
            if basehigh:
                b=rb*V//basehigh
                if b<V and mixed(a,base,b,dn(low[i],lo(RIGHT-l))):return 'mixed'
        # A radial segment between scaled endpoints. Both project to >= H.
        H=min(base,dn(low[i],h[i]))
        if H<=0 or 2*a>H:continue
        if isinstance(mode,int):continue
        w=tan(p[0])+tan(p[2])
        for phi in (40,60,25,50,70,15):
            phi*=D
            c1,_=row(widths,i,p,-phi)
            c2,_=row(widths,i,p,phi)
            T=max(up(v,z) for v,z in zip(high,c1))+max(up(v,z) for v,z in zip(high,c2))
            if segment(a,H,w,T,lo(phi),lo(RIGHT-phi)):return 'chord'
    return 'open'


def search(m,tol=1):
    counts=Counter();openlist=[]
    todo=[tuple((0,RIGHT) for _ in range(m))]
    while todo:
        box=todo.pop()
        stat=inspect(box)
        l,i=max((v-u,i) for i,(u,v) in enumerate(box))
        if stat=='open' and l>tol:
            u,v=box[i]
            w=(u+v)//2
            todo.append(box[:i]+((w,v),)+box[i+1:])
            todo.append(box[:i]+((u,w),)+box[i+1:])
        else:
            counts[stat]+=1
            if stat=='open':openlist.append(box)
    print('length',m,'tol',tol,counts,'samples',openlist[:3],openlist[-3:],flush=True)
    if openlist:print('range',[(min(a for a,b in q),max(b for a,b in q)) for q in zip(*openlist)],flush=True)
    return openlist


if __name__=='__main__':
    m,tol=map(int,sys.argv[1:])
    search(m,tol)
