"""Endpoint of a two-edge bridge to a six-deep terminal group."""
from one6 import *

ROOTS=((0,FULL),(0,V))

def radius(box):
    (l,u),(g,h)=box
    d=min(720,ceildiv(u,8))
    g=max(g,L(u),V*V//(3*cap(6,u)))
    h=min(h,(V+H(l)+1)//2,lifted_ratio(1,d))
    return l,u,g,h

@lru_cache(maxsize=120000)
def data(l,u,z):
    # upper bounds for both of the shallow groups and the last group, separately
    c1=cap(1,z)
    c2=cap(2,z)
    c6=cap(6,max(abs(l-z),abs(u-z)))
    return c1,c2,c6

def support(l,u,g,h,z):
    if abs(z)>RIGHT:raise ValueError('normal angle')
    a,b,c=data(l,u,z)
    if z>=0:
        pre=V//8
        if z<u:pre=max(pre,(V-g+1)//2)
        b=min(b,max(a,pre))
    return max(a,b,up(h,c))

@cache
def tilt(t,sgn):
    out=[]
    for j in range(2,89,2):
        phi=j*D
        z=t+sgn*phi
        if abs(z)>RIGHT:continue
        out.append((z,H(t),L(RIGHT-phi),L(t)*L(z)//H(RIGHT-phi)))
    return out

def lines(l,u,g,h,t,sgn):
    return [(ceildiv(c*support(l,u,g,h,z),d),e) for z,c,d,e in tilt(t,sgn)]

def use_two(l,u,g,h,t,n):
    if not 0<=t<=l or t>=RIGHT:return False
    a=ceildiv(support(l,u,g,h,t)*V,L(t))
    if 3*a<V:return True
    if u-t>=RIGHT or not l:return False
    b=min(V-1,g*L(u-t)//H(t))
    w=b*L(t)*min(L(RIGHT-l),L(RIGHT-u))//(V*H(l-t))
    if w<=0:return False
    return ray(a,b,w,lines(l,u,g,h,t,-1),lines(l,u,g,h,t,1),n=n)
def validate_two(box,code):
    l,u,g,h=radius(box)
    if g>h:return code=='empty'
    t,n=map(int,code.split(','))
    return n in (2,4,8,16) and use_two(l,u,g,h,t,n)
def find_two(box):
    l,u,g,h=radius(box)
    if g>h:return 'empty'
    for t in dict.fromkeys([l,l*2//3,l//2,l*3//4,l//3,0,30*D,20*D,25*D,15*D,35*D,l-5*D,l-10*D,40*D,45*D,50*D]):
        if use_two(l,u,g,h,t,4):return f'{t},4'
    if u-l<=2 and h-g<250000:
        for n,st in [(8,16),(16,4)]:
            for t in range(max(0,u-RIGHT+1),min(l,RIGHT-1)+1,st):
                if use_two(l,u,g,h,t,n):return f'{t},{n}'
    if (h-g)*175*D>(u-l)*V or u-l<=1:
        if h-g>15000:return f'Y {(g+h)//2}'
    if u-l>1:return f'X {(l+u)//2}'
    return None

def check_two(op,path):
    if op not in ('build','replay'):raise ValueError('operation')
    todo=[ROOTS];area=count=0;co=Counter()
    with open(path,'w' if op=='build' else 'r',encoding='ascii',newline='') as f:
        while todo:
            box=todo.pop()
            if op=='build':
                code=find_two(box)
                if code is None:raise ValueError(('gap',box,radius(box),count))
                f.write(code+'\n')
            else:
                row=f.readline()
                if not row.endswith('\n') or '\r' in row:raise ValueError('end')
                code=row[:-1]
            if code.startswith(('X ','Y ')):
                todo.extend(reversed(split(box,code)));continue
            if not validate_two(box,code):raise ValueError(('leaf',box,code))
            (a,b),(c,d)=box
            area+=(b-a)*(d-c)
            co['ray' if ',' in code else 'empty']+=1
            count+=1
            if op=='build' and count%1000==0:print('step',count,area,box,flush=True)
        if op=='replay' and f.read(1):raise ValueError('extra')
    if area!=FULL*V:raise ValueError('volume')
    print('two six',count,area,dict(co),flush=True)
if __name__=='__main__':check_two(*sys.argv[1:])
