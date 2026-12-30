"""A linear envelope test for the last two height-three and height-four groups."""
from pair44 import *
BASE=25000000
RATE=1170000
START=6*D
ANGLES=tuple(range(D,84*D,3*D))

def upper(t):
    return BASE+ceildiv(RATE*abs(t),D)

@lru_cache(maxsize=60000)
def tilted(l,u,t,sgn):
    vals=[]
    for phi in ANGLES:
        alpha=t+sgn*phi
        if abs(alpha)>RIGHT:continue
        c=upper(alpha)
        g=cap(4,max(abs(l-alpha),abs(u-alpha)))
        si=L(RIGHT-phi)
        d=L(t)*L(alpha)//H(RIGHT-phi)
        vals.append((c,g,H(t),si,d))
    return vals

def one(l,u,z,r,R,n):
    if not 0<=z<=l or z>=RIGHT or u-z>=RIGHT:return False
    def lines(s):
        return [(ceildiv(m*max(c,up(g,R)),sn),d) for c,g,m,sn,d in tilted(l,u,z,s)]
    a=ceildiv(max(upper(z),up(R,cap(4,u-z)))*V,L(z))
    if 3*a<V:return True
    b=min(V-1,r*L(u-z)//H(z))
    w=b*L(z)*L(RIGHT-l)//(V*H(l-z))
    return ray(a,b,w,lines(-1),lines(1),n=n)

def model(box):
    (l,u),(r,R)=box
    return l,u,max(r,V*V//(3*cap(4,u))),min(R,H(l))

def test(box,cmd=None):
    l,u,r,R=model(box)
    if r>R:return 'angle'
    if cmd is not None:
        z,n=map(int,cmd.split(','))
        if n not in (2,4,8,16):raise ValueError('integration grid')
        return cmd if one(l,u,z,r,R,n) else None
    left=0;right=min(l,20*D)
    while left<right:
        t=(left+right)//2
        if upper(t)<up(R,cap(4,u-t)):left=t+1
        else:right=t
    for z,n in ((left,2),(left-1,2),(left,4),(left-1,4),(left,8),(max(0,left-D),4),(0,2)):
        if one(l,u,z,r,R,n):return f'{z},{n}'
    return None

def run(op,name):
    if op not in ('build','replay'):raise ValueError('operation')
    todo=[((START,RIGHT),(0,V))]
    co=Counter();area=0;count=0
    with open(name,'w' if op=='build' else 'r',encoding='ascii',newline='') as f:
        while todo:
            box=todo.pop()
            (l,u),(a,b)=box
            if op=='build':
                code=test(box)
                if not code:
                    _,_,r,R=model(box)
                    if u-l<=1 and R-r<40000:
                        for z in range(0,min(l,20*D)+1,4):
                            if one(l,u,z,r,R,8):code=f'{z},8';break
                        if not code:
                            print('gap',box,count,flush=True)
                            raise ValueError('coverage')
                    elif (R-r)*160*D>(u-l)*V or u==l+1:code=f'Y {(r+R)//2}'
                    else:code=f'X {(l+u)//2}'
                f.write(code+'\n')
            else:
                row=f.readline()
                if not row.endswith('\n'):raise ValueError('missing')
                code=row[:-1]
            if code.startswith(('X ','Y ')):
                todo.extend(reversed(split(box,code)));continue
            if op=='replay' and test(box,code)!=code:raise ValueError(('false',box,code))
            area+=(u-l)*(b-a)
            co['ray' if ',' in code else code]+=1;count+=1
            if op=='build' and count%2000==0:print('steps',count,box,flush=True)
        if op=='replay' and f.read(1):raise ValueError('extra')
    if area!=V*(RIGHT-START):raise ValueError('area')
    print('linear',count,dict(co),area,flush=True)
if __name__=='__main__':run(*sys.argv[1:])
