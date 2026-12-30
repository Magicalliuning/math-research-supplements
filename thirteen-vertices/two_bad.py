"""Corrupt two-angle, two-amplitude records without regenerating the input proof."""
import twoplane as t
from unittest.mock import patch
from pathlib import Path
from io import StringIO
from contextlib import redirect_stdout
import sys

def attacks(sign,name):
    rows=Path(name).read_bytes().decode('ascii').splitlines(keepends=True)
    i=next(z for z,s in enumerate(rows) if s.startswith('one,'))
    def edit(j,row):
        return ''.join(rows[:j]+[row+'\n']+rows[j+1:])
    original=''.join(rows)
    bad=[('empty',''),('bad dir',edit(0,'Z 1')),('bad split',edit(0,'B 2880')),('negative',edit(0,'A -1')),('unknown',edit(i,'open')),('empty arm',edit(i,'empty')),('known',edit(i,'known')),('near',edit(i,'near')),('tilt',edit(i,'one,1441,2,0,0')),('arm',edit(i,'one,0,2,2,0')),('count',edit(i,'one,0,0,0,0')),('support',edit(i,'one,0,2,0,2')),('short',''.join(rows[:i])),('crlf',original.replace('\n','\r\n',1))]
    if sign=='same':bad.append(('wrong signs',edit(i,'two,0,2,0,1')))
    else:
        j=next(z for z,s in enumerate(rows) if s.startswith('two,'))
        _,z,n,y,k=rows[j].strip().split(',')
        bad.append(('displaced split',edit(j,f'two,{z},{n},{10**20},{k}')))
    for tag,x in bad:
        if x==original:raise ValueError('unchanged')
        try:
            with patch('builtins.open',lambda *a,**k:StringIO(x,newline='')),redirect_stdout(StringIO()):
                t.replay(sign,name)
        except ValueError:print('REJECT',tag)
        else:raise ValueError(('accepted',tag))
if __name__=='__main__':attacks(*sys.argv[1:])
