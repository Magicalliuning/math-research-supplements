"""R and D retain depth four. R--D may consist of two weak blocking edges."""
from pair44 import *
LO=24*D
HI=102*D
INIT=((6*D,FULL),(0,V))
def bounds(box):
    (l,u),(g,h)=box
    return l,u,max(g,L(u),V*V//(3*cap(4,u))),min(h,(V+H(l)+1)//2)
def window(box):
    (l,u),_=box
    return LO<=l and u<=HI
def validate(box,z):
    if z=='window':return window(box)
    l,u,g,h=bounds(box)
    if z=='empty':return g>h
    if g>h:return False
    t,n=map(int,z.split(','))
    return n in (2,4,8,16) and u<=RIGHT and 0<=t<=min(l,86*D) and large_angle(l,u,g,h,t,n)
def decide(box):
    if window(box):return 'window'
    l,u,g,h=bounds(box)
    if g>h:return 'empty'
    for z in (LO,HI):
        if l<z<u:return f'X {z}'
    if u<=RIGHT:
        x=0;y=l
        while x<y:
            t=(x+y)//2
            if cap(4,t)<up(h,cap(4,u-t)):x=t+1
            else:y=t
        for t,n in ((x,2),(0,2),(x,4),(0,4),(max(0,x-1),4),(x,8),(l//3,4)):
            if validate(box,f'{t},{n}'):return f'{t},{n}'
    if (h-g)*140*D>(u-l)*V or u-l==1:
        if h-g>2500:return f'Y {(h+g)//2}'
    if u-l>1:return f'X {(l+u)//2}'
    if u<=RIGHT:
        for t in range(0,l+1,2):
            if validate(box,f'{t},16'):return f'{t},16'
    raise ValueError(('gap',box,bounds(box)))
def read(op,f):
    todo=[INIT]
    area=mass=0;count=Counter()
    while todo:
        box=todo.pop()
        if op=='build':
            z=decide(box);f.write(z+'\n')
        else:
            row=f.readline()
            if not row.endswith('\n') or '\r' in row:raise ValueError('end')
            z=row[:-1]
        if z.startswith(('X ','Y ')):
            todo.extend(reversed(split(box,z)))
            continue
        if not validate(box,z):raise ValueError(('false',box,z))
        (l,u),(g,h)=box
        p=(u-l)*(h-g);area+=p
        if z=='window':mass+=p
        count['ray' if ',' in z else z]+=1
        if op=='build' and sum(count.values())%1000==0:print('step',count,box,flush=True)
    if area!=(FULL-6*D)*V or mass>(HI-LO)*V:raise ValueError('coverage')
    if op=='replay' and f.read(1):raise ValueError('extra')
    print('cord44',sum(count.values()),area,dict(count),mass)
if __name__=='__main__':
    op,name=sys.argv[1:]
    if op not in ('build','replay'):raise ValueError('operation')
    with open(name,'w' if op=='build' else 'r',encoding='ascii',newline='') as f:read(op,f)
