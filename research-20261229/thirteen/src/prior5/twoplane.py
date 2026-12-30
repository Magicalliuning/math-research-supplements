"""Exact replay for two signed arms with real radius amplitudes."""
from common import *
from extend44 import lower_cap

T4=4*D
T6=6*D
T8=8*D
T12=12*D
lowC=lower_cap(4,0)
V3=V//3
V5=27*V//64
ROOT=((0,RIGHT),(0,RIGHT),(V3,V5),(0,V5))
PHIS2=(4,8,12,16,20,25,30,36,42,50,60,70,80)

@cache
def shallow(z):
    if abs(z)>RIGHT:raise ValueError('angle')
    r=L(31*D)
    cosv=r*L(z)//V
    ang=min(RIGHT,bisect_left(inverses(),-cosv))
    return ceildiv(cap(2,ang)*V,r)
@cache
def optimum(z):
    a=cos_box(F(FULL+z,6*FULL))[1]
    return ceildiv(a**6*V,Z**6)
@lru_cache(maxsize=120000)
def prism(l,u,z):
    # Sup over cos(a)*C4(|a-z|) and sup over C4(|a-z|)/C4(a).
    x=cap(4,l-z);y=cap(4,u-z)
    hi=max(up(x,H(l)),up(y,H(u)))
    if z<=36*D and 6*l<=FULL+z<=6*u:hi=max(hi,optimum(z))
    fac=max(ceildiv(x*V,lower_cap(4,l)),ceildiv(y*V,lower_cap(4,u)))
    return hi,fac

@cache
def radial_interval(p):
    if p>V5:raise ValueError('amplitude')
    if p<=lowC:x=0
    else:
        lo,hi=0,30*D
        while lo+1<hi:
            q=(lo+hi)//2
            if up(H(q),cap(4,q))<p:lo=q
            else:hi=q
        x=lo
    lo,hi=30*D,RIGHT
    while lo+1<hi:
        q=(lo+hi)//2
        if up(H(q),cap(4,q))<p:hi=q
        else:lo=q
    return x,hi

def feasible(box):
    (l,u),(s,t),(g,h),(v,w)=box
    g=max(g,v)
    if g>h:return None
    a,b=radial_interval(g)
    l=max(l,a);u=min(u,b)
    a,b=radial_interval(v)
    s=max(s,a);t=min(t,b)
    if l>u or s>t:return None
    h=min(h,prism(l,u,0)[0])
    w=min(w,prism(s,t,0)[0],h)
    if g>h or v>w:return None
    return ((l,u),(s,t),(g,h),(v,w))

def special(data,sgn):
    if data is None:return 'empty'
    (l,u),(s,t),(g,h),(v,w)=data
    if l>=T6 and (w<=lowC or (sgn<0 and s>=T4)):return 'known'
    dist=max(u-s,t-l) if sgn>0 else u+t
    if dist<=T8 and max(u,t)<=T12:return 'near'
    return None

def bound(l,u,m,z):
    maxv,k=prism(l,u,z)
    return min(maxv,up(m,k))

def projection(data,sgn,z):
    if abs(z)>RIGHT:raise ValueError('tilt')
    (l,u),(s,t),(g,h),(v,w)=data
    A=bound(l,u,h,z)
    B=bound(s,t,w,z*sgn)
    if abs(z)<=T8:
        # If one arm is within 4 degrees and dominates as a shifted cone,
        # the other arm has to carry the minimum projection.
        if max(abs(l-z),abs(u-z))<=T4 and (s>=sgn*z+T4 or t<=sgn*z-T4):
            if B*cap(4,u)<=g*lower_cap(4,T4):return B
        if max(abs(s-sgn*z),abs(t-sgn*z))<=T4 and (l>=z+T4 or u<=z-T4):
            if A*cap(4,t)<=v*lower_cap(4,T4):return A
    return max(shallow(z),A,B)

def contact(l,u,m,z):
    dist=max(abs(l-z),abs(u-z))
    if not l or not m or dist>=RIGHT or abs(z)>=RIGHT:return 0,0
    b=min(V-1,m*L(dist)*V//(cap(4,u)*H(z)))
    w=b*L(z)*L(RIGHT-l)//(V*H(l-z))
    return b,w

@lru_cache(maxsize=30000)
def angle_rows(z,detail):
    vals=[]
    use=PHIS if detail else tuple(i*D for i in PHIS2)
    if 0<abs(z)<=RIGHT and abs(z) not in use:use=use+(abs(z),)
    for side in (-1,1):
        for phi in use:
            arg=z+side*phi
            if abs(arg)<=RIGHT:
                vals.append((int(side>0),arg,H(z),L(RIGHT-phi),L(z)*L(arg)//H(RIGHT-phi)))
    return vals

def evaluate(data,sgn,z,detail=False):
    if abs(z)>45*D:raise ValueError('central tilt')
    a=ceildiv(projection(data,sgn,z)*V,L(z))
    if 3*a<V:return a,None,None
    (l,u),(s,t),(g,h),(v,w)=data
    points=(contact(l,u,g,z),contact(s,t,v,z*sgn))
    yy=([],[])
    for side,arg,x,d,k in angle_rows(z,detail):
        c=projection(data,sgn,arg)
        yy[side].append((ceildiv(x*c,d),k))
    return a,points,yy

def check_ray(ev,sgn,i,n,y=None):
    if i not in (0,1) or n not in (1,2,4,8,16):raise ValueError('parameters')
    a,points,sides=ev
    if 3*a<V:return True
    b,w=points[i]
    if b<=0 or w<=0:return False
    u,l=sides if i==0 or sgn==1 else sides[::-1]
    if y is not None:
        if w*V<=(V-b)*y:return False
        l=l+[(-y,y)]
    return ray(a,b,w,u,l,n=n)

def validate(data,sign,code):
    basic=special(data,sign)
    if basic:return code==basic
    how,z,n,x,k=code.split(',')
    z,n,x,k=map(int,(z,n,x,k))
    if k not in (0,1):raise ValueError('direction count')
    ev=evaluate(data,sign,z,bool(k))
    if how=='one':return check_ray(ev,sign,x,n)
    if how=='two' and sign<0:
        return check_ray(ev,sign,0,n,x) and check_ray(ev,sign,1,n,-x)
    raise ValueError('rule')

def split_box(box,row):
    letter,point=row.split()
    if len(letter)!=1 or letter not in 'ABPQ':raise ValueError('variable')
    j='ABPQ'.index(letter)
    p=int(point);l,u=box[j]
    if not l<p<u:raise ValueError('point')
    return tuple(box[:j]+(r,)+box[j+1:] for r in ((l,p),(p,u)))

def volume(box):
    v=1
    for a,b in box:v*=b-a
    return v

def replay(sign,name):
    if sign not in ('same','cross'):raise ValueError('mode')
    sgn=1 if sign=='same' else -1
    stats=Counter();mass=n=0;todo=[ROOT]
    with open(name,encoding='ascii',newline='') as stream:
        while todo:
            box=todo.pop()
            raw=stream.readline()
            if not raw.endswith('\n') or '\r' in raw:raise ValueError('missing')
            row=raw[:-1]
            if row.startswith(('A ','B ','P ','Q ')):
                todo.extend(reversed(split_box(box,row)));continue
            if not validate(feasible(box),sgn,row):raise ValueError(('bad result',box,row))
            mass+=volume(box);n+=1;stats[row.split(',')[0]]+=1
        if stream.read(1):raise ValueError('extra')
    if mass!=volume(ROOT):raise ValueError('box volume')
    print('complete',sign,n,mass,dict(stats),flush=True)
if __name__=='__main__':replay(*sys.argv[1:])
