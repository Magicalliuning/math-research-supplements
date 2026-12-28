"""Area comparison for multiple projected contacts. Unlimited precision only.
See the proof of the sectional area inequality. The output is an upper
bound on the negative first moment divided by the positive one.
"""
from fractions import Fraction as F
from math import isqrt
from itertools import pairwise
from functools import lru_cache

def need(b,s):
    if not b:raise ValueError(s)
def normalize(a):
    need(type(a) in (int,F),'nonrational coordinate')
    return F(a)
def ratpoints(rows):
    return [(normalize(x),normalize(y)) for x,y in rows]
def chains(points):
    pts=ratpoints(points)
    need(len(pts)>0 and max(pts)[0]>0,'positive contact')
    h,y=max(pts)
    def side(e):
        p=[(h,e*y)]
        rhs={}
        for a,b in pts:
            if not 0<=a<h:continue
            rhs[a]=max(rhs.get(a,e*b),e*b)
        for x,z in sorted(rhs.items(),reverse=True):
            while len(p)>=2:
                (a,b),(u,v)=p[-2:]
                if (v-b)*(u-x)>(z-v)*(a-u):break
                p.pop()
            p.append((x,z))
        return [(x,z,(z-b)/(a-x)) for (a,b),(x,z) in pairwise(p)]
    return h,side(1),side(-1)

def root_lower(a,unit):
    return F(isqrt(a.numerator*unit*unit//a.denominator),unit)
def height_cut(h,a,b,d,c):
    need(h>0 and a>=b>=d and d>=c>=0,'negative cap')
    return (h+a)*(h+b)*(h+d)*(a+b+d-h)/(h+c)**2-(h+c)*(3*c-h)
def trial(data,w,k,den=10**7):
    """Verify the lower area gain k >= 0 for this entire closed depth cell."""
    if not k:return True
    need(k>0,'gain')
    pay=F()
    for d,g in data:
        v=root_lower(1+g/k,den)
        pay+=d*(v-1)
    return pay>=w
def payload(geometry,banks,l,r):
    h,right,left=geometry
    def line_limit(lines):
        return min(max(a-b*l,a-b*r) for a,b in lines)
    U,L=map(line_limit,banks)
    W=U+L
    parts=[]
    if W<=0:return W,parts
    for p,e in ((right,U),(left,L)):
        prev=None;f=None
        for x,y,m in p:
            bound=min(y+m*(x+l),y+m*(x+r))-e
            dist=max(0,bound)
            if prev is not None:
                need(prev>=dist,'chord order')
                if prev>dist:parts.append((prev-dist,f))
            prev=dist
            f=1-(x*x*(h+l)/(h*h*(x+l)))**2 if x else F(1)
            need(0<=f<=1,'weight interval')
            if not dist:break
        if prev:parts.append((prev,f))
    return W,parts

def best(pairs,w,scale=100000):
    lo=0;hi=scale
    while hi<scale*1024 and trial(pairs,w,F(hi,scale)):lo,hi=hi,hi*2
    while lo+1<hi:
        m=(lo+hi)//2
        if trial(pairs,w,F(m,scale)):lo=m
        else:hi=m
    return F(lo,scale)

def analyze(points,upper,lower,depths,cut=None,n=32,plan=None):
    """upper,lower are certified bounds on Y and -Y over X=-u, a-b*u.
       depths bound the three largest actual vertex depths in this one axis."""
    h,right,left=geom=chains(points)
    banks=ratpoints(upper),ratpoints(lower)
    need(all(banks) and n>0,'area lines')
    a,b,d=map(normalize,depths)
    need(a>=b>=d,'vertex order')
    if 3*a<h:return F(0),[]
    c=a if cut is None else normalize(cut)
    need(0<=c<=a,'cutoff')
    out=[]
    def get(l,r):
        w,data=payload(geom,banks,l,r)
        k=best(data,w) if plan is None and w>0 else F(0) if plan is None else normalize(plan[len(out)])
        need(k>=0 and (w<=0 or trial(data,w,k)),'invalid area gain')
        out.append(k)
        return F(0) if w<=0 else 1/(1+k)
    def weight(t):
        v=t/h
        return v*v*(6+v*(8+3*v))
    cost=F(0)
    for j in range(n):
        l=c*j/n;r=c*(j+1)/n
        cost+=get(l,r)*(weight(r)-weight(l))
    if a>c:
        tau=height_cut(h,a,max(b,c),max(d,c),c)
        cost+=get(c,c)*tau*(h+c)**2/h**4
    if plan is not None:need(list(plan)==out,'excess gains')
    return cost,out
