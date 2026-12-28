"""Cover the exact complement of the high-amplitude interval left for further refinement."""
from two6 import *

LOW=37*D
HIGH=58*D
MINR=78000000

def escape(box):
    (l,u),(g,h)=box
    return l>=LOW and u<=HIGH and g>=MINR

def decide(box):
    if escape(box):return 'window'
    l,u,g,h=radius(box)
    if g>h:return 'empty'
    for t in dict.fromkeys([l,l*2//3,l//2,l*3//4,l//3,0,30*D,20*D,25*D,15*D,35*D,l-5*D,l-10*D,40*D,45*D,50*D]):
        if t<=88*D and use_two(l,u,g,h,t,4):return f'{t},4'
    (a,b),(p,q)=box
    for z in [LOW,HIGH]:
        if a<z<b:return 'X '+str(z)
    if p<MINR<q:return 'Y '+str(MINR)
    if u-l<=3 and h-g<250000:
        for n,st in [(8,16),(16,4)]:
            for t in range(max(0,u-RIGHT+1),min(l,88*D)+1,st):
                if use_two(l,u,g,h,t,n):return f'{t},{n}'
    if (h-g)*175*D>(u-l)*V or u-l<=1:
        if h-g>15000:return f'Y {(g+h)//2}'
    if u-l>1:return f'X {(l+u)//2}'
    raise ValueError(('gap',box,radius(box)))

def check_window(op,path):
    if op not in ('build','replay'):raise ValueError('operation')
    todo=[ROOTS];area=count=left=0;co=Counter()
    with open(path,'w' if op=='build' else 'r',encoding='ascii',newline='') as f:
        while todo:
            box=todo.pop()
            if op=='build':
                code=decide(box)
                f.write(code+'\n')
            else:
                row=f.readline()
                if not row.endswith('\n') or '\r' in row:raise ValueError('ending')
                code=row[:-1]
            if code.startswith(('X ','Y ')):
                todo.extend(reversed(split(box,code)));continue
            (a,b),(c,d)=box
            mass=(b-a)*(d-c)
            if code=='window':
                if not escape(box):raise ValueError('false window')
                left+=mass
            else:
                if ',' in code and int(code.split(',')[0])>88*D:raise ValueError('empty side')
                if not validate_two(box,code):raise ValueError(('false test',box,code))
            area+=mass
            co['ray' if ',' in code else code]+=1
            count+=1
            if op=='build' and count%500==0:print('step',count,area,box,flush=True)
        if op=='replay' and f.read(1):raise ValueError('extra')
    if area!=FULL*V or left>(HIGH-LOW)*(V-MINR):raise ValueError('volume')
    print('outer',count,area,dict(co),'window mass',left,flush=True)
if __name__=='__main__':check_window(*sys.argv[1:])
