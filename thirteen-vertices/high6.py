"""Transfer high sections to the C2 cap and replay the smaller transverse grid."""
from pathlib import Path
from fractions import Fraction as F
import sys
import highp,nearshift as shifted,near4
from tree13 import cos_box,Z,paths,lcas,checked_levels,code
from residue import signature

def limited(data,extra):
    angles=[]
    for line in data.decode('ascii').splitlines():
        if ',' not in line:continue
        t,n=map(int,line.split(','))
        if not 0<=t<=45*32:raise ValueError('main axis')
        if extra and n not in (2,4,8,16):raise ValueError('common subdivisions')
        angles.append(t)
    if not angles:raise ValueError('no axes')
    return len(angles),max(angles)

def table():
    out=[]
    for depth in checked_levels():
        if max(depth)!=6:continue
        L=lcas(paths(depth))
        k=signature(depth,L)
        if k!=(0,5,4):continue
        if sum(x==1 for x in depth)!=1:raise ValueError('not a single root child')
        j=[i for i,t in enumerate(depth) if t==6]
        groups={paths(depth)[i][2] for i in j}
        if len(groups)!=2:raise ValueError('arms')
        if max(depth[i]+depth[j]-2*v for i,row in enumerate(L) for j,v in enumerate(row))!=10:
            raise ValueError('diameter')
        out.append(f'{code(depth)}\t6\t10\t054\n')
    if len(out)!=5:raise ValueError('count')
    return ''.join(out).encode('ascii')

def check(raw,ref):
    if ref!=raw:raise ValueError('table')

def run(op,name):
    highp.check(Path('highp.tsv').read_bytes(),highp.result())
    if highp.at(F(24,25),F(27,64),F(9,10))>=F(3,5):raise ValueError('high section')
    if 25*27<=9*64:raise ValueError('C2')
    c=cos_box(F(31,180))[0]*cos_box(F(1,4))[0]
    if c**2*89<=25*Z**4:raise ValueError('cosines')
    print('main cos lower scaled Z^2',c,flush=True)
    data=Path('com31.txt').read_bytes()
    print('common',limited(data,True),'large',limited(Path('p44l.txt').read_bytes(),False))
    if shifted.D!=32:raise ValueError('angular grid')
    shifted.PHIS=near4.PHIS=tuple(range(3*32,58*32,3*32))
    if shifted.BIG+max(shifted.PHIS)>90*32:raise ValueError('tilt')
    shifted.run('replay','shifted.txt')
    ref=table()
    if op=='build':Path(name).write_bytes(ref)
    elif op!='replay':raise ValueError('operation')
    raw=Path(name).read_bytes()
    check(raw,ref)
    print('V13 054 rows',len(raw.splitlines()))
    for tag,v in [('empty',b''),('alter',b'1'+raw[1:]),('first',raw.split(b'\n',1)[1]),('extra',raw+b'\n'),('short',raw[:-1])]:
        if v==ref:raise ValueError('unchanged')
        try:check(v,ref)
        except ValueError:print('REJECT',tag)
        else:raise ValueError('accepted '+tag)
    for label,t in [('negative',-1),('above',45*32+1),('beyond',91*32)]:
        try:limited(data+f'{t},2\n'.encode('ascii'),True)
        except ValueError:print('REJECT',label)
        else:raise ValueError('accepted '+label)
if __name__=='__main__':run(*sys.argv[1:])
