"""Negative controls for the two new pieces of the last-chord decomposition."""
from pathlib import Path
from io import StringIO
import sys
def challenge(label,raw,parser,mask):
    def change(i,s):
        r=raw.splitlines(keepends=True)
        r[i]=s+'\n'
        return ''.join(r)
    count=0
    def bad(tag,data):
        nonlocal count
        if data==raw:raise ValueError('unchanged')
        try:parser(StringIO(data))
        except ValueError:
            count+=1
            print('REJECT',label,tag)
        else:raise ValueError('accepted '+tag)
    for tag,s in [('empty',''),('first','\n'),('root','Z 0 1\n'),('axis','A -1 100\n'),('depth','A 9 100\n'),('turn','S 7 0\n'),('newline','A 0 100\r\n')]:
        bad(tag,s)
    lines=raw.splitlines()
    j=next(i for i,x in enumerate(lines) if mask(x))
    bad('truncated','\n'.join(lines[:j])+'\n')
    for tag,s in [('skip','open'),('fake empty','radial'),('unknown','garbage')]:
        bad(tag,change(j,s))
    if label=='window':
        for tag,s in [('zero','T 0'),('negative','T -1'),('index','T 999'),('count','T 1,1,1'),('empty list','T '),('second','T 1,999'),('last','T 1,'),('deep','T '+','.join(['1']*128))]:
            bad(tag,change(j,s))
        k=next(i for i,x in enumerate(lines) if x.startswith('S '))
        bad('turn upper',change(k,'S 0 64'))
        bad('cut upper',change(0,'A 0 112'))
    else:
        for tag,s in [('edge','0,0,1,tail'),('mode','1,0,1,bad'),('dup',lines[j]+';'+lines[j]),('radius','1,100000001,1,tail'),('cut','A 0 360')]:
            bad(tag,change(j,s))
        bad('extra',raw+'radial\n')
        bad('eof',raw[:-1])
    print('total',label,count)
if __name__=='__main__':
    op,name=sys.argv[1:]
    raw=Path(name).read_bytes().decode('ascii')
    if op=='window':
        from topbox import read_top
        challenge(op,raw,read_top,lambda s:s.startswith('T '))
    elif op=='obtuse':
        from obtuse import read
        challenge(op,raw,read,lambda s:',' in s)
    else:raise ValueError('part')
