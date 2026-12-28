"""Projection-plane cap for root-side groups through depth two, inclination <=31."""
from common import *
from pathlib import Path

def table():
    h=L(31*D)
    if h<=0:raise ValueError('inclination')
    rows=[]
    for angle in range(RIGHT):
        x=h*L(angle+1)//V
        d=min(RIGHT,bisect_left(inverses(),-x))
        e=ceildiv(cap(2,d)*V,h)
        ref=max(0,cos_box(F(FULL-angle,5*FULL))[0])**5*V//Z**5
        if e>=ref or angle==0 and 3*e>=V:raise ValueError(('cap',angle,e,ref))
        rows.append(f'{angle}\t{d}\t{e}\t{ref-e}\n')
    c5=ceildiv(cos_box(F(189,1080))[1]**6*V,Z**6)
    c4=cos_box(F(171,900))[0]**5*V//Z**5
    if c5>=c4:raise ValueError('balance angle')
    return ''.join(rows).encode('ascii'),c4-c5
def validate(data,standard):
    if data!=standard:raise ValueError('different cap')
if __name__=='__main__':
    op,path=sys.argv[1:]
    basis,gap=table()
    if op=='build':Path(path).write_bytes(basis)
    elif op!='replay':raise ValueError('operation')
    raw=Path(path).read_bytes()
    validate(raw,basis)
    print('cells',len(raw.splitlines()),'min_gap',min(int(s.split()[-1]) for s in raw.splitlines()),'tilt_gap',gap,'denom',V)
    for key,z in [('first',raw.split(b'\n',1)[1]),('end',raw[:-1]),('alter',b'1'+raw[1:]),('extra',raw+b'\n'),('duplicate',raw+raw.splitlines()[0]+b'\n')]:
        try:validate(z,basis)
        except ValueError:print('REJECT',key)
        else:raise ValueError('accepted '+key)
