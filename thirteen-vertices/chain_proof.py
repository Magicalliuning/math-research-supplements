"""Build/replay compact lists of conditional radius cuts (no optimization needed to verify)."""
from tighten import *
from pathlib import Path
from itertools import chain

def enc(actions):
    if actions is None:return 'open'
    if not actions:return 'radial'
    return ';'.join(f'{i},{z},{j},{op}' for i,z,j,op in actions)


def verify_actions(model,code):
    m=model.m
    a=[V]+[0]*m; b=[V]*(m+1)
    if not model.cap(a,b):
        if code=='radial':return
        raise ValueError('inconsistent root')
    for counter,act in enumerate(code.split(';'),1):
        i,z,j,op=act.split(',')
        i,z,j=map(int,(i,z,j))
        if not (1<=i<=m and 0<=j<len(model.axes) and model.axes[j][0]==i and op in ('tail','core')):
            raise ValueError('invalid cut instruction')
        aa=a.copy()
        if z:
            if not aa[i]<=z<=b[i]:raise ValueError('bad radius')
            aa[i]=z
            for v in range(i-1,0,-1):
                aa[v]=max(aa[v],aa[v+1]*V//model.cs[v])
        if not model.test(j,aa,b,op):raise ValueError('cut not verified')
        if z:b[i]=z
        if not z or not model.cap(a,b):
            if counter!=len(code.split(';')):raise ValueError('after closure')
            return
    raise ValueError('unresolved leaf')


def visit(K,out,make,lim=1,factory=Model,depth=4):
    todo=[((0,RIGHT),)*(len(K)-1)]
    counts=Counter()
    finished=0
    while todo:
        box=todo.pop()
        size,i=max((v-u,i) for i,(u,v) in enumerate(box))
        if make:
            model=factory(box,K)
            # Use trial cuts mainly on narrower angle boxes.
            proof=model.solve(depth if size<=24 else 1)
            if proof is None and size>lim:
                out.write('+\n')
                u,v=box[i];mid=(u+v)//2
                todo.append(box[:i]+((mid,v),)+box[i+1:])
                todo.append(box[:i]+((u,mid),)+box[i+1:])
                continue
            code=enc(proof)
            out.write(code+'\n')
        else:
            line=out.readline()
            if line=='+\n' and size>1:
                u,v=box[i];mid=(u+v)//2
                todo.append(box[:i]+((mid,v),)+box[i+1:])
                todo.append(box[:i]+((u,mid),)+box[i+1:])
                continue
            if not line.endswith('\n'):raise ValueError('premature EOF')
            code=line[:-1]
            verify_actions(factory(box,K),code)
        counts[code if code in ('radial','open') else 'integral']+=1
        finished+=1
        if make and finished%100==0:
            print('at',finished,counts,box,flush=True);out.flush()
    if not make and out.read(1):raise ValueError('trailing bytes')
    print('total',K,sorted(counts.items()),flush=True)
    if counts['open']:raise ValueError('unresolved boxes')


def main(factory=Model):
    if len(sys.argv)<4 or sys.argv[1] not in ('build','replay'):raise SystemExit('chain_proof.py build|replay 234 proof.txt [tol]')
    K=tuple(map(int,sys.argv[2]))
    make=sys.argv[1]=='build'
    with open(sys.argv[3],'w' if make else 'r',encoding='ascii',newline='') as out:
        visit(K,out,make,int(sys.argv[4]) if len(sys.argv)>4 else 1,factory)


if __name__=='__main__':main()
