"""One explicit edge with a six-step subtree and a prescribed shallow support at its parent."""
from pair44 import *
from backprop import lifted_ratio

ROOT6=((0,RIGHT),(0,V))
def allowed(x,p):
    if not 0<=x<=45 or not 1<=p<=1000 or 3000*cap(1,x*D)>=p*V:raise ValueError('shallow parameters')
def light(x,p,t):
    return ceildiv(1000*cap(1,abs(t)+x*D),p)
def endpoints(x,p,box):
    (l,u),(g,h)=box
    d=min(720,4*x+ceildiv(u,8))
    h=min(h,H(l),ceildiv(1000*lifted_ratio(1,d),p))
    g=max(g,V*V//(3*cap(6,u)))
    return l,u,g,h

@lru_cache(maxsize=45000)
def values(x,p,l,u,t,s):
    out=[]
    for j in range(3,88,3):
        phi=j*D
        a=t+s*phi
        if abs(a)>RIGHT:continue
        c=light(x,p,a)
        v=cap(6,max(abs(l-a),abs(u-a)))
        out.append((c,v,H(t),L(RIGHT-phi),L(t)*L(a)//H(RIGHT-phi)))
    return out

def use(x,p,l,u,g,h,t,n):
    if not 0<=t<=l or u-t>=RIGHT or t>=RIGHT:return False
    a=ceildiv(max(light(x,p,t),up(h,cap(6,u-t)))*V,L(t))
    if 3*a<V:return True
    b=min(V-1,g*L(u-t)//H(t))
    w=b*L(t)*L(RIGHT-l)//(V*H(l-t))
    if w<=0:return False
    def bound(s):
        return [(ceildiv(max(c,up(h,v))*f,d),e) for c,v,f,d,e in values(x,p,l,u,t,s)]
    return ray(a,b,w,bound(-1),bound(1),n=n)
def validate(x,p,box,code):
    l,u,g,h=endpoints(x,p,box)
    if g>h:return code=='empty'
    t,n=map(int,code.split(','))
    return n in (2,4,8,16) and use(x,p,l,u,g,h,t,n)

def find(x,p,box):
    l,u,g,h=endpoints(x,p,box)
    if g>h:return 'empty'
    for t in dict.fromkeys([l,l*2//3,l//2,l*3//4,l//3,0,30*D,20*D,25*D,15*D,35*D,l-5*D,l-10*D]):
        if use(x,p,l,u,g,h,t,4):return f'{t},4'
    if (u-l<=2 and h-g<300000):
        for n,st in [(8,16),(16,4)]:
            for t in range(0,l+1,st):
                if use(x,p,l,u,g,h,t,n):return f'{t},{n}'
    if (h-g)*155*D>(u-l)*V or u-l<=1:
        if h-g>15000:return f'Y {(g+h)//2}'
    if u-l>1:return f'X {(l+u)//2}'
    return None

def run6(op,x,p,name):
    if op not in ('build','replay'):raise ValueError('operation')
    allowed(x,p)
    todo=[ROOT6];area=count=0
    co=Counter()
    with open(name,'w' if op=='build' else 'r',encoding='ascii',newline='') as f:
        while todo:
            box=todo.pop()
            if op=='build':
                code=find(x,p,box)
                if code is None:
                    print('gap',x,p,count,box,endpoints(x,p,box),flush=True);return False
                f.write(code+'\n')
            else:
                row=f.readline()
                if not row.endswith('\n') or '\r' in row:raise ValueError('missing data')
                code=row[:-1]
            if code.startswith(('X ','Y ')):
                todo.extend(reversed(split(box,code)));continue
            if not validate(x,p,box,code):raise ValueError(('invalid leaf',box,code))
            (a,b),(c,d)=box
            area+=(b-a)*(d-c)
            count+=1;co['ray' if ',' in code else code]+=1
            if op=='build' and count%2000==0:print('step',count,box,flush=True)
        if op=='replay' and f.read(1):raise ValueError('trailing data')
    if area!=RIGHT*V:raise ValueError('area')
    print('complete six',x,p,count,area,dict(co),flush=True)
    return True
if __name__=='__main__':
    op,x,p,name=sys.argv[1:]
    if not run6(op,int(x),int(p),name):raise ValueError('open')
