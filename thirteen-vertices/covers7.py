"""Verify full closed angular box partitions for roots of heights five and six."""
from arc7mix import test,RIGHT,D
from collections import Counter
from pathlib import Path


def verify(raw,m,checker=test,right=RIGHT):
    data=iter(raw.decode('ascii').splitlines())
    counts=Counter()
    def descend(box,line):
        key='\t'.join(f'{l}-{u}' for l,u in box)
        claim,stat=line.rsplit('\t',1)
        if claim==key:
            if stat=='open' or checker(box)!=stat:raise ValueError('bad leaf')
            counts[stat]+=1
            return
        size,i=max((v-u,i) for i,(u,v) in enumerate(box))
        if size<=1:raise ValueError('bad cover')
        u,v=box[i]
        mid=(u+v)//2
        descend(box[:i]+((u,mid),)+box[i+1:],line)
        descend(box[:i]+((mid,v),)+box[i+1:],next(data))
    try:descend(((0,right),)*m,next(data))
    except StopIteration as e:raise ValueError('missing leaf') from e
    if next(data,None) is not None:raise ValueError('extra leaf')
    return counts


def checks(raw,m,checker=test,right=RIGHT):
    print('height',m+4,sorted(verify(raw,m,checker,right).items()))
    first,tail=raw.split(b'\n',1)
    for name,val in [('remove',tail),('duplicate',first+b'\n'+raw),
                     ('angular-gap',b'1'+raw[1:]),
                     ('open',first.rsplit(b'\t',1)[0]+b'\topen\n'+tail),
                     ('truncated',raw[:4])]:
        if val==raw:raise ValueError('mutation failed')
        try:verify(val,m,checker,right)
        except ValueError:print('REJECT',m+4,name)
        else:raise ValueError('bad acceptance')


if __name__=='__main__':
    for m in (1,2):
        data=Path('trial'+str(m)+'.tsv').read_bytes()
        checks(data,m)
