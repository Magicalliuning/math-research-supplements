"""Two-pass validation: immutable partition, fresh geometry caches in each pass."""
from globe import *
from pathlib import Path

def check(k,rows):
    m=len(k)-1
    start=(((0,RIGHT),)*m,((-UNIT,UNIT),)*(m-1))
    full=RIGHT**m*(2*UNIT)**(m-1)
    co=Counter();mass=0
    for mark,install_rule in ((False,install),(True,install_globe)):
        install_rule()
        todo=[start];count=weight=0
        for raw in rows:
            if not todo:raise ValueError('extra line')
            if not raw.endswith('\n') or '\r' in raw:raise ValueError('line ending')
            row=raw[:-1]
            box,s=todo.pop()
            if row.startswith(('A ','S ')):
                todo.extend(reversed(children(box,s,row)))
                continue
            size=prod(u-l for l,u in box+s)
            weight+=size;count+=1
            curved=row.startswith('G ')
            if curved!=mark:continue
            if curved:row=row[2:]
            verify_actions(Fine(box,k,s),row)
            co['sphere' if curved else 'tangent']+=1
            mass+=size
        if todo or weight!=full:raise ValueError('missing domain')
    if mass!=full or sum(co.values())!=count:raise ValueError('missing leaves')
    print('combo',k,count,mass,dict(co),flush=True)
if __name__=='__main__':
    op,k,name=sys.argv[1:]
    if op!='replay':raise ValueError('operation')
    with open(name,encoding='ascii',newline='') as f:check(tuple(map(int,k)),f.readlines())
