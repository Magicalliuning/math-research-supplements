"""Dyadic angle partition with optional splits of shared turn intervals."""
from bends import *
from pathlib import Path
from collections import Counter
from contextlib import redirect_stdout
from io import StringIO

def split_box(x,i,z):
    if not 0<=i<len(x):raise ValueError('split index')
    l,u=x[i]
    if not l<z<u:raise ValueError('split point')
    return (x[:i]+((l,z),)+x[i+1:],x[:i]+((z,u),)+x[i+1:])

def children(box,turn,code):
    op,i,z=code.split()
    i,z=int(i),int(z)
    if op=='A':return [(b,turn) for b in split_box(box,i,z)]
    if op=='S':return [(box,s) for s in split_box(turn,i,z)]
    raise ValueError('split opcode')

def strategy(box,turn):
    size,i=max((u-l,j) for j,(l,u) in enumerate(box))
    if size<=12:
        poss=[]
        for j,(l,u) in enumerate(turn):
            weight=min(box[j][0],box[j+1][0])
            if u-l==8 and (weight>=max(8,3*size) or size<=4):
                poss.append((weight,j,1))
            elif size<=3 and u-l>=3 and (weight>8 or size==1):
                poss.append((weight-100,j,(l+u)//2))
            elif size<=1 and u-l>=2:
                poss.append((weight-200,j,(l+u)//2))
        if poss:
            _,i,z=max(poss)
            return f'S {i} {z}'
    if size>1:
        l,u=box[i]
        return f'A {i} {(l+u)//2}'
    return None

def run(K,f,make,model=Bend,start=None,splitter=strategy,depth=None,limit=None):
    m=len(K)-1
    if start is None:start=(((0,RIGHT),)*m,((-4,4),)*(m-1))
    todo=[start];stats=Counter();leaves=0;mass=0
    while todo:
        box,turn=todo.pop()
        if make:
            size=max(v-u for u,v in box)
            mo=model(box,K,turn)
            d=(1 if size>=24 else 3 if size>=12 else 6 if size>=5 else 10) if depth is None else depth
            sol=mo.solve(d)
            if sol is None:
                code=splitter(box,turn) or 'open'
            else:code=enc(sol)
            f.write(code+'\n')
        else:
            line=f.readline()
            if not line.endswith('\n'):raise ValueError('missing leaf')
            code=line[:-1]
        if code.startswith(('A ','S ')):
            todo.extend(reversed(children(box,turn,code)))
            stats[code[0]]+=1
            continue
        if not make:verify_actions(model(box,K,turn),code)
        leaves+=1
        mass+=prod(u-l for l,u in box+turn)
        stats[code if code in ('radial','open') else 'closed']+=1
        if make and leaves%200==0:
            f.flush()
            print('at',leaves,'permille',mass*1000//(RIGHT**m*8**(m-1)),dict(stats),box,turn,flush=True)
        if limit is not None and leaves>=limit:raise ValueError('trial limit')
    if not make and f.read(1):raise ValueError('extra data')
    if mass!=prod(u-l for l,u in start[0]+start[1]):raise ValueError('total volume')
    print('joint',K,leaves,mass,sorted(stats.items()),flush=True)
    if stats['open']:raise ValueError('unresolved')

def invoke(factory=Bend,method=strategy):
    op,k,file=sys.argv[1:4]
    if op not in ('build','replay'):raise ValueError('build or replay')
    K=tuple(map(int,k))
    with open(file,'w' if op=='build' else 'r',encoding='ascii',newline='') as f:
        run(K,f,op=='build',model=factory,splitter=method)

if __name__=='__main__':invoke()
