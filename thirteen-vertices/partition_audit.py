"""Deterministic sections of the same pure Python verifier. All sections are required."""
from mixed import Span,Linear,children,verify_actions,RIGHT,prod
from fine import Fine,install,UNIT
from pins import Pins
from pathlib import Path
import sys
from collections import Counter
from time import process_time

def part(name,token,path,parts,number):
    if name not in ('mixed','fine','pins') or parts<1 or not 0<=number<parts:
        raise ValueError('section')
    k=tuple(map(int,token))
    unit=4 if name=='mixed' else UNIT
    if unit!=4:install()
    m=len(k)-1
    if not 2<=m<=4 or max(k)>4 or k[-1]!=4:raise ValueError('profile')
    root=(((0,RIGHT),)*m,((-unit,unit),)*(m-1))
    seen=Counter();idx=area=subarea=0;todo=[root]
    with Path(path).open(encoding='ascii',newline='') as f:
        while todo:
            box,turn=todo.pop()
            raw=f.readline()
            if not raw.endswith('\n') or '\r' in raw:raise ValueError('line ending')
            z=raw[:-1]
            if z.startswith(('A ','S ')):
                todo.extend(reversed(children(box,turn,z)))
                continue
            if name=='mixed':
                linear=z.startswith('L ')
                model=Linear if linear else Span
                if linear:z=z[2:]
            else:model=Fine if name=='fine' else Pins
            if not z or z=='open':raise ValueError('gap')
            measure=prod(u-l for l,u in box+turn)
            area+=measure
            if idx%parts==number:
                try:verify_actions(model(box,k,turn),z)
                except Exception as e:raise ValueError(('invalid leaf',idx,box,turn,z)) from e
                subarea+=measure;seen[model.__name__]+=1
            idx+=1
        if f.read(1):raise ValueError('extra data')
    if area!=RIGHT**m*(2*unit)**(m-1) or idx<parts:raise ValueError('coverage')
    result=(name,token,'leaves',idx,'mass',area,'sections',parts,'section',number,'checked',sum(seen.values()),'submass',subarea,sorted(seen.items()))
    print(*result,flush=True)
    return idx,area,sum(seen.values()),subarea

if __name__=='__main__':
    mode,k,path,n,i=sys.argv[1:]
    part(mode,k,path,int(n),int(i))
