"""Two height-four cones, center A and its child B. All arithmetic exact."""
from tree13 import Z,ceildiv,cost,cos_box
from fractions import Fraction as F
from functools import cache,lru_cache
from collections import Counter
from pathlib import Path
import sys

V=10**8
M=3*V
D=32
MID=3*D
RIGHT=90*D
FULL=2*RIGHT
PHIS=tuple(range(3*D,84*D,3*D))
def up(x,y):return ceildiv(x*y,V)
def dn(x,y):return x*y//V

@cache
def L(t):return cos_box(F(min(FULL,abs(t)),FULL))[0]*V//Z
@cache
def H(t):return ceildiv(cos_box(F(min(FULL,abs(t)),FULL))[1]*V,Z)
@cache
def cap(k,t):return ceildiv(cost(k,F(min(FULL,abs(t)),FULL))*V,Z)

def integral(l,h,a,d):
    u=h*h;v=l*l
    return 6*a*a*M*M*(u-v)+8*a*d*M*(u*h-v*l)+3*d*d*(u*u-v*v)
def line(lines,x):
    return min(lines,key=lambda z:z[0]*M-z[1]*x)
def ray(a,b,w,plus,minus,n=4):
    if not 0<b<V or w<=0:return False
    if 3*a<V:return True
    y=V-b;p=w*V
    left=0
    l=b
    for j in range(1,n+1):
        h=b+j*(V-b)//n
        u,s=line(plus,(l+h)//2)
        c=p-y*u;d=p+y*s
        x=max(l,ceildiv(-M*c,d))
        if x<h:left+=integral(x,h,c,d)
        l=h
    if not left:return False
    U,S=line(plus,V)
    if M*(p-y*U)+V*(p+y*S)<=0:return False
    tm=3*a
    for _ in range(3):
        c,d=line(plus,tm)
        e,f=line(minus,tm)
        if M*(c+e)>=(d+f)*tm:break
        tm=ceildiv(M*(c+e),d+f)
    if tm<=V:return True
    right=0;l=V
    for j in range(1,n+1):
        h=V+j*(tm-V)//n
        c,d=line(plus,(l+h)//2)
        e,f=line(minus,(l+h)//2)
        if M*(p-y*c)+(p+y*d)*l<=0:c,d=U,S
        e=max(e,ceildiv((d+f)*h,M)-c)
        right+=integral(l,h,p+y*e,p-y*f)-integral(l,h,p-y*c,p+y*d)
        if right>=left:return False
        l=h
    return True

@cache
def small_constants():
    x=L(MID);y=H(RIGHT-MID)
    half=[]
    for t in PHIS:
        sn=L(RIGHT-t)
        c=ceildiv(cap(4,MID+t)*V,sn)
        d=x*L(t)//H(RIGHT-t)-y
        if d>=0:half.append((c,d))
    return x,y,half,ceildiv(cap(4,MID)*V,x)

def small(box,action=None):
    (l,u),(a,h)=box
    x,y,lines,maxA=small_constants()
    c=cap(3,u)
    r=max(0,H(max(0,l-MID)))
    if r*c<a*x:return 'angle'
    if u>=RIGHT or l<=MID:return None
    b=min(V-1,a*L(u)//c)
    w=b*(x*L(RIGHT-l)//H(l)-y)//V
    if ray(h,b,w,lines,lines):return 'ray'
    return None

@lru_cache(maxsize=40000)
def line_values(l,u,t,sgn):
    v=[]
    for phi in PHIS:
        alpha=t+sgn*phi
        if abs(alpha)>RIGHT:continue
        c=cap(4,alpha)
        q=cap(4,max(abs(l-alpha),abs(u-alpha)))
        x=H(t)
        si=L(RIGHT-phi)
        d=L(t)*L(alpha)//H(RIGHT-phi)
        v.append((c,q,x,si,d))
    return v

def sides(l,u,t,s,r):
    return [(ceildiv(x*max(c,up(q,r)),si),d) for c,q,x,si,d in line_values(l,u,t,s)]

def large_angle(l,u,r,R,t,parts=4):
    if not 0<=t<=l or t>=RIGHT or u-t>=RIGHT:return False
    z=up(R,cap(4,u-t))
    A=ceildiv(max(cap(4,t),z)*V,L(t)) if t else z
    b=min(V-1,r*L(u-t)//H(t))
    w=b*L(t)*L(RIGHT-l)//(V*H(l-t))
    return ray(A,b,w,sides(l,u,t,-1,R),sides(l,u,t,1,R),parts)

def large(box,action=None):
    (l,u),(r,R)=box
    r=max(r,V*V//(3*cap(4,u)))
    R=min(R,H(l))
    if r>R:return 'angle'
    if action is not None:
        t,z=map(int,action.split(','))
        if z not in (2,4,8,16):raise ValueError('subdivision')
        if large_angle(l,u,r,R,t,z):return action
        return None
    left=0;right=min(l,18*D)
    while left<right:
        t=(left+right)//2
        if cap(4,t)<up(R,cap(4,u-t)):left=t+1
        else:right=t
    for t,z in ((left,2),(0,2),(left,4),(max(0,left-1),4),(0,4)):
        if large_angle(l,u,r,R,t,z):return f'{t},{z}'
    return None

def split(box,code):
    op,z=code.split()
    if op not in ('X','Y'):raise ValueError('axis')
    i=int(op=='Y')
    z=int(z);l,u=box[i]
    if not l<z<u:raise ValueError('range')
    return [box[:i]+((l,z),)+box[i+1:],box[:i]+((z,u),)+box[i+1:]]

def check(mode,f,build):
    if mode=='small':
        root=((0,FULL),(V//3,small_constants()[-1]))
        test=small
    elif mode=='large':
        root=((MID*2,RIGHT),(0,V))
        test=large
    else:raise ValueError('mode')
    todo=[root];co=Counter();leaves=0;area=0
    while todo:
        box=todo.pop()
        (l,u),(r,R)=box
        if build:
            c=test(box)
            if c is None:
                span=R-r
                if mode=='large':
                    q=max(r,V*V//(3*cap(4,u)))
                    p=min(R,H(l))
                    span=max(0,p-q)
                    splitY=span*160*D>V*(u-l)
                else:
                    splitY=span*1800*D>V*(u-l)
                    q,p=r,R
                if span>=100 and (splitY or u==l+1):
                    c=f'Y {(q+p)//2}'
                elif u>l+1:c=f'X {(l+u)//2}'
                elif mode=='large':
                    for t in range(0,min(l,15*D)+1,2):
                        if large_angle(l,u,q,p,t,16):
                            c=f'{t},16';break
                if not c:
                    print('unresolved',mode,box,flush=True)
                    raise ValueError('incomplete')
            f.write(c+'\n')
        else:
            row=f.readline()
            if not row.endswith('\n'):raise ValueError('missing')
            c=row[:-1]
        if c.startswith(('X ','Y ')):
            todo.extend(reversed(split(box,c)))
            continue
        if not build and test(box,c)!=c:raise ValueError(('false',box,c))
        area+=(u-l)*(R-r)
        co[c if ',' not in c else 'ray']+=1
        leaves+=1
        if build and leaves%1000==0:
            f.flush()
            print(mode,leaves,box,flush=True)
    if not build and f.read(1):raise ValueError('trailing data')
    if area!=(root[0][1]-root[0][0])*(root[1][1]-root[1][0]):raise ValueError('measure')
    print(mode,leaves,dict(co),'area',area,flush=True)

if __name__=='__main__':
    op,mode,path=sys.argv[1:]
    if op not in ('build','replay'):raise ValueError('operation')
    with open(path,'w' if op=='build' else 'r',encoding='ascii',newline='') as f:check(mode,f,op=='build')
