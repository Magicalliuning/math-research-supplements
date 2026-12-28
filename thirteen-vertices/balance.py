"""Exact one-side boxes at an arbitrary balancing angle, theta signed."""
from pair44 import *
from extend44 import lower_cap
from slice_ray import fails
from functools import lru_cache

# Only columns of the shared cut in shadow Y. Angular arguments use D ticks/degree.
RATE=3280000
def separation(t):
    return RATE*t//D

@cache
def upper5(t):
    return ceildiv(cos_box(F(FULL+t,6*FULL))[1]**6*V,Z**6)

def root(start):
    if not 0<start<RIGHT:raise ValueError('starting angle')
    return ((0,9*D),(start,RIGHT),(lower_cap(4,0),upper5(0)))

def shrink(box,side):
    (a,b),(l,u),(v,z)=box
    if side==1:
        l=max(l,2*a)
        b=min(b,u//2+u%2)
    v=max(v,lower_cap(4,a))
    z=min(z,upper5(a))
    if l>u or v>z or a>b:return None
    i,j=(a,b) if side==1 else (-b,-a)
    x=max(0,l-j);r=u-i
    z=min(z,up(H(l),cap(4,r)))
    if v>z:return None
    return ((a,b),(l,u),(v,z))

@lru_cache(maxsize=30000)
def phivals(i,j):
    h=H(min(abs(i),abs(j)))
    rows=[]
    for phi in PHIS:
        psi=max(abs(i-phi),abs(j-phi))
        if psi>RIGHT:continue
        rows.append((phi,cap(4,psi),h,L(RIGHT-phi),L(max(abs(i),abs(j)))*L(psi)//H(RIGHT-phi)))
    return tuple(rows)

@lru_cache(maxsize=20000)
def ratio4(x,phi):
    return ceildiv(cap(4,x+phi)*V,lower_cap(4,x))

def placed(a,b,side):
    if side==1:return -separation(b),-separation(a)
    return separation(a),separation(b)

def test(reduced,side,code=None):
    (a,b),(l,u),(v,z)=reduced
    i,j=(a,b) if side==1 else (-b,-a)
    x=max(0,l-j)
    xhi=u-i
    if xhi>=RIGHT or l>=RIGHT or l-j<=-RIGHT:return None
    # On this box, r >= v/C4(xhi) and X=r cos(angle-theta)/cos theta.
    B=min(V-1,v*L(xhi)*V//(cap(4,xhi)*H(a)))
    w=B*L(j)*L(RIGHT-l)//(V*H(l-j))
    y,ytop=placed(a,b,side)
    if not 0<B<V or w<=0 or w*V<=(V-B)*ytop:return None
    A=ceildiv(z*V,L(b))
    lines=[]
    for phi,baseline,h,s,d in phivals(i,j):
        q=min(up(z,ratio4(x,phi)),up(H(l),cap(4,xhi+phi)))
        lines.append((ceildiv(h*max(q,baseline),s),d))
    parts=(2,4,8) if code is None else (int(code),)
    for n in parts:
        if n not in (2,4,8,16,32):raise ValueError('parts')
        if fails(A,B,w,lines,y,n):return str(n)
    return None

def divide(box,code):
    op,pos=code.split()
    if op not in ('T','A','M'):raise ValueError('axis')
    k='TAM'.index(op)
    pos=int(pos);lo,hi=box[k]
    if not lo<pos<hi:raise ValueError('split')
    return [box[:k]+(p,)+box[k+1:] for p in ((lo,pos),(pos,hi))]

def choose(box,reduced):
    (a,b),(l,u),(v,z)=reduced
    scales=[(b-a)*3*V,(u-l)*V,(z-v)*225*D]
    picks=[(weight,k) for k,weight in enumerate(scales) if reduced[k][1]-reduced[k][0]>(1 if k<2 else 1500)]
    if not picks:return None
    _,k=max(picks)
    t=sum(reduced[k])//2
    return f'{"TAM"[k]} {t}'

def run(op,sign,start,path):
    if op not in ('build','replay'):raise ValueError('operation')
    if sign not in ('plus','minus'):raise ValueError('side')
    side=1 if sign=='plus' else -1
    domain=root(int(start)*D)
    def mass(b):
        z=1
        for l,h in b:z*=h-l
        return z
    todo=[domain];leaves=weight=0;co=Counter()
    with open(path,'w' if op=='build' else 'r',encoding='ascii',newline='') as f:
        while todo:
            box=todo.pop()
            reduced=shrink(box,side)
            if op=='build':
                code='empty' if reduced is None else test(reduced,side)
                if not code:code=choose(box,reduced)
                if not code:
                    for action in ('16','32'):
                        code=test(reduced,side,action)
                        if code:break
                if not code:
                    print('gap',leaves,box,reduced,flush=True);raise ValueError('not closed')
                f.write(code+'\n')
            else:
                line=f.readline()
                if not line.endswith('\n') or '\r' in line:raise ValueError('line ending')
                code=line[:-1]
            if code.startswith(('T ','A ','M ')):
                todo.extend(reversed(divide(box,code)))
                continue
            if op=='replay':
                result='empty' if reduced is None else test(reduced,side,code)
                if result!=code:raise ValueError(('invalid',box,code))
            leaves+=1;co[code]+=1;weight+=mass(box)
            if op=='build' and leaves%20000==0:
                print('step',sign,leaves,weight*1000//mass(domain),box,flush=True)
                f.flush()
        if op=='replay' and f.read(1):raise ValueError('extra')
    if weight!=mass(domain):raise ValueError('volume')
    print('complete',sign,start,leaves,weight,dict(co),flush=True)
if __name__=='__main__':run(*sys.argv[1:])
