from outer6 import *
from pathlib import Path
from unittest.mock import patch
from io import StringIO

def bad(name):
    raw=Path(name).read_bytes().decode('ascii')
    rows=raw.splitlines()
    j=next(i for i,z in enumerate(rows) if ',' in z)
    k=rows.index('empty')
    v=rows.index('window')
    def change(j,z):
        return '\n'.join(rows[:j]+[z]+rows[j+1:])+'\n'
    for t,z in [('empty',''),('extra',raw+'1\n'),('truncated',raw[:-1]),('wrong axis',change(0,'A 45')),('lower',change(0,'Y 0')),('upper',change(0,'X 5761')),('negative',change(0,'X -1')),('tilt',change(j,'2880,4')),('pieces',change(j,'10,1')),('bad leaf',change(j,'empty')),('bad radial',change(k,'1,4')),('open',change(j,'open')),('crlf',raw.replace('\n','\r\n',1)),('root window', 'window\n'),('false window',change(j,'window')),('moved boundary',change(0,'X 1183')),('false discard',change(v,'empty'))]:
        if z==raw:raise ValueError('no edit')
        try:
            with patch('builtins.open',lambda *a,**kw:StringIO(z,newline='')):
                check_window('replay',name)
        except ValueError:print('REJECT',t)
        else:raise ValueError('accepted '+t)
if __name__=='__main__':bad(*sys.argv[1:])
