"""Replay a complete angle/turn partition with two allowed exact leaf checks."""
from linecut import *
from pathlib import Path

def check(k,stream,progress=False):
    m=len(k)-1
    todo=[(((0,RIGHT),)*m,((-4,4),)*(m-1))]
    area=0;leaves=0;co=Counter()
    while todo:
        box,turn=todo.pop()
        raw=stream.readline()
        if not raw.endswith('\n') or '\r' in raw:raise ValueError('incomplete or non-LF line')
        z=raw[:-1]
        if z.startswith(('A ','S ')):
            todo.extend(reversed(children(box,turn,z)))
            co[z[0]]+=1
            continue
        tight=z.startswith('L ')
        if tight:z=z[2:]
        mo=(Linear if tight else Span)(box,k,turn)
        verify_actions(mo,z)
        co['linear' if tight else 'baseline']+=1
        leaves+=1;area+=prod(u-l for l,u in box+turn)
        if progress and leaves%10000==0:print('verified',leaves,flush=True)
    if stream.read(1):raise ValueError('extra line')
    if area!=RIGHT**m*8**(m-1):raise ValueError('bad measure')
    print('closed',k,leaves,area,sorted(co.items()),flush=True)
if __name__=='__main__':
    op,token,name=sys.argv[1:]
    if op!='replay':raise ValueError('operation')
    with open(name,encoding='ascii',newline='') as f:check(tuple(map(int,token)),f)
