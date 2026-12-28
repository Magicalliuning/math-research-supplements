"""Two depth-five arms. Tilt towards the projection of the root onto their plane."""
from pair44 import *
from bisect import bisect_left

@cache
def inverses():
    return tuple(-H(x) for x in range(RIGHT+1))

@lru_cache(maxsize=100000)
def arm(q,delta):
    if delta>=RIGHT:return up(q,cap(4,delta))
    k=L(delta)
    if q*H(delta)<=V*L(30*D):
        z=q*k//V
        d=min(RIGHT,bisect_left(inverses(),-z))
        return up(q,cap(4,d))
    if k<=0:raise ValueError('zero denominator')
    return ceildiv(27*V*V,64*k)

@lru_cache(maxsize=120000)
def line_cap(l,u,q,t):
    delta=max(abs(l-t),abs(u-t))
    return max(cap(2,t),up(H(l),arm(q,delta)))

@lru_cache(maxsize=20000)
def envelopes(l,u,q,t):
    pos=[];neg=[]
    for phi in PHIS:
        for sgn,tab in ((-1,pos),(1,neg)):
            z=t+sgn*phi
            if abs(z)>RIGHT:continue
            c=ceildiv(H(t)*line_cap(l,u,q,z),L(RIGHT-phi))
            d=L(t)*L(z)//H(RIGHT-phi)
            tab.append((c,d))
    return pos,neg

def tilt(box,t,n):
    (l,u),(g,h)=box
    if not 0<=t<=l or t>=RIGHT:return False
    a=ceildiv(V*line_cap(l,u,h,t),L(t))
    if 3*a<V:return True
    b=min(V-1,L(u)*g*g*L(u-t)//(V*V*H(t)))
    if b<=0:return False
    w=b*L(t)*L(RIGHT-l)//(V*H(l-t))
    if w<=0:return False
    return ray(a,b,w,*envelopes(l,u,h,t),n=n)

def test(box,action=None):
    (l,u),(g,h)=box
    if 3*line_cap(l,u,h,0)<V:return 'axial'
    if action is not None:
        t,n=map(int,action.split(','))
        if n not in (2,4,8,16):raise ValueError('integration cells')
        return action if tilt(box,t,n) else None
    for y in (15,10,20,5,25,0,30,12,18,8,22,28,32,35,40):
        t=min(l,y*D)
        if tilt(box,t,2):return f'{t},2'
    return None

def run(op,deg,name):
    if op not in ('build','replay'):raise ValueError('operation')
    l=int(deg)*D
    if not 0<l<RIGHT:raise ValueError('range')
    todo=[((l,RIGHT),(0,V))]
    co=Counter();area=0;n=0
    with open(name,'w' if op=='build' else 'r',encoding='ascii',newline='') as f:
        while todo:
            box=todo.pop()
            (i,j),(g,h)=box
            if op=='build':
                z=test(box)
                if z is None:
                    if j-i<=1 and h-g<=100000:
                        for t in range(0,min(i,45*D)+1,8):
                            if tilt(box,t,8):
                                z=f'{t},8';break
                        if z is None:
                            print('gap',box,n,flush=True)
                            raise ValueError('no proof')
                    elif (h-g)*75*D>(j-i)*V or j==i+1:z=f'Y {(g+h)//2}'
                    else:z=f'X {(i+j)//2}'
                f.write(z+'\n')
            else:
                line=f.readline()
                if not line.endswith('\n'):raise ValueError('unexpected end')
                z=line[:-1]
            if z.startswith(('X ','Y ')):
                todo.extend(reversed(split(box,z)))
                continue
            if op=='replay' and test(box,z)!=z:raise ValueError(('not closed',box,z))
            area+=(j-i)*(h-g)
            co['ray' if ',' in z else z]+=1
            n+=1
            if op=='build' and n%1000==0:print('step',n,box,flush=True)
        if op=='replay' and f.read(1):raise ValueError('extra data')
    if area!=(RIGHT-l)*V:raise ValueError('area')
    print('common',deg,'leaves',n,dict(co),'area',area,flush=True)

if __name__=='__main__':run(*sys.argv[1:])
