"""Top-three ray moments on the remaining last-chord parameter window, V=13 only."""
from last import *
from atom import attempt
from rank13 import leading

START=(((56,112),(180,308)),((-64,64),))
MODEL=complement((0,0,0,0))
def axes():
    first=((2,0,16),(2,0,12),(1,1,0),(1,0,8),(1,0,0),(2,0,20),(1,1,-8),(1,0,16),(1,1,4),(2,0,8),(1,0,4),(2,0,24))
    other=tuple((i,f,x) for i,f in ((1,0),(1,1),(2,0),(2,1)) for x in range(-12,37,4))
    return tuple(dict.fromkeys(first+other))
AXES=axes()
@lru_cache(maxsize=100000)
def rt(box,sigs,i,flip,z):
    l,u=box[i-1]
    p=(l,u,0,0) if flip else (0,0,l,u)
    return tuple(turn_row(k,box,sigs,i,p,-z if flip else z)[0] for k in zip(*TRIPLES))

def ranked(obj,a,b,idx,n=2,gap=6):
    if not 1<=idx<=len(AXES):return False
    i,flip,z=AXES[idx-1]
    z*=D
    c,d=(i,i-1) if flip else (i-1,i)
    l,u=obj.box[i-1]
    if not l or not a[c] or not a[d] or max(abs(l-z),abs(u-z))>=RIGHT:return False
    r=a[d]*V//b[c]
    if flip:r=max(r,V*V//obj.cs[i-1])
    if not flip and i==2:r=max(lo(u),r)
    norm=norm2(obj.box,a,b,c)
    H=lo(z);h=hi(z)
    height=min(V-1,r*lo(max(abs(l-z),abs(u-z)))//h)
    w=height*H*lo(RIGHT-l)//(V*hi(max(0,l-z,z-u)))
    if not height or not w:return False
    def row(t):return rt(obj.box,obj.sigs,i,flip,t)
    top=leading(ceildiv(p*q,H) for v in row(z) for p,q in zip(norm,v))
    if sum(top)<V:return True
    lines=([],[])
    for side,sgn in enumerate((-1,1)):
        for step in range(gap,90,gap):
            phi=step*D;t=z+sgn*phi
            if abs(t)>RIGHT:continue
            k=direct(norm,row(t)[0])
            lines[side].append((ceildiv(k*h,lo(RIGHT-phi)),H*lo(t)//hi(RIGHT-phi)))
    return attempt(*top,height,w,*lines,n=n)

def initialize(obj,l,u):
    a=[V,0,l];b=[V,V,u]
    return obj.cap(a,b),a,b
def verify(obj,code):
    if not code.startswith('T '):return verify_actions(obj,code)
    ids=list(map(int,code[2:].split(',')))
    n=len(ids)
    if n not in (1,2,4,8,16,32,64):raise ValueError('count')
    ok,a,b=initialize(obj,0,V)
    if not ok:raise ValueError('empty')
    l,u=a[2],b[2]
    for j,v in enumerate(ids):
        ok,a,b=initialize(obj,l+j*(u-l)//n,l+(j+1)*(u-l)//n)
        if not ok:
            if v:raise ValueError('incorrect empty slice')
        elif not ranked(obj,a,b,v):raise ValueError(('false ranked ray',obj.box,obj.sigs,j,v,a,b))
def read_top(f):
    use_last()
    bounds=[START];area=count=0;co=Counter()
    while bounds:
        box,turn=bounds.pop()
        line=f.readline()
        if not line.endswith('\n') or '\r' in line:raise ValueError('end')
        code=line[:-1]
        if code.startswith(('A ','S ')):
            bounds.extend(reversed(children(box,turn,code)));continue
        verify(MODEL(box,LAST,turn),code)
        area+=prod(v-u for u,v in box+turn)
        count+=1
        co['top' if code.startswith('T ') else 'usual']+=1
    if area!=prod(v-u for u,v in START[0]+START[1]) or f.read(1):raise ValueError('coverage')
    print('top window',count,area,sorted(co.items()))
if __name__=='__main__':
    op,path=sys.argv[1:]
    if op!='replay':raise ValueError('operation')
    with open(path,encoding='ascii',newline='') as f:read_top(f)
