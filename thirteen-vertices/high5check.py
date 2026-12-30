"""Apply the two four-group proof only with uniformly low-tilt primary axes."""
import pair44 as p
from pathlib import Path
from io import StringIO
import highp,sys

def limited(text):
    angles=[]
    for s in text.splitlines():
        if ',' not in s:continue
        j,n=map(int,s.split(','))
        if j<0 or j>45*p.D:raise ValueError('primary tilt')
        angles.append(j)
    return len(angles),max(angles)

def check(small,large,table):
    highp.check(Path(table).read_bytes(),highp.result())
    a=Path(small).read_bytes().decode('ascii')
    b=Path(large).read_bytes().decode('ascii')
    p.check('small',StringIO(a),False)
    p.check('large',StringIO(b),False)
    n,z=limited(b)
    print('axes',n,'max',z,'ticks per degree',p.D)
    for tag,i in [('negative',-1),('above',45*p.D+1),('far',90*p.D)]:
        try:limited(b+f'{i},2\n')
        except ValueError:print('REJECT',tag)
        else:raise ValueError(tag)
if __name__=='__main__':check(*sys.argv[1:])
