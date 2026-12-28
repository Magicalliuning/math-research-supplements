"""Format and local rejection tests, independent of the complete positive replay."""
from pathlib import Path
from io import StringIO
from wjoin import read
import sys
def test(tag,path):
    raw=Path(path).read_bytes().decode('ascii')
    lines=raw.splitlines(keepends=True)
    j=next(i for i,z in enumerate(lines) if z.startswith('T '))
    p=''.join(lines[:j])
    for label,s in [('empty',''),('bad split','A 0 360\n'),('bad turn','S 0 64\n'),('negative index','A -1 1\n'),('outside','S 0 -65\n'),('unknown','U 0 0\n'),('eol',lines[0].rstrip()+'\r\n')]:
        try:read(tag,StringIO(s))
        except ValueError:print('REJECT',label)
        else:raise ValueError('accepted '+label)
    for label,line in [('missing',''),('unclosed','open'),('count','T 1,1,1'),('too many','T '+','.join(['1']*128)),('zero','T 0'),('out of table','T 100000'),('negative','T -1')]:
        try:read(tag,StringIO(p+line+'\n'+''.join(lines[j+1:])))
        except ValueError:print('REJECT',label)
        else:raise ValueError('accepted '+label)
    print('14 negative cases')
if __name__=='__main__':test(*sys.argv[1:])
