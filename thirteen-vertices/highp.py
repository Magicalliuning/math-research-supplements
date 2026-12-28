"""Exact section radius on replacing a block of high vertices."""
from fractions import Fraction as Q
from tree13 import cos_box,Z
from pathlib import Path
import sys
def at(p,a,c):
    def j(t):return t**2/2+t**3/3
    def k(t):return t**3/3+t**4/4
    J=j(a)-j(p/3);K=k(a)-k(p/3)
    I=12*(a*J-K)/(a+p)
    bound=24*(c*J-K)
    den=(3+p)**3/54-I
    if den<=0:raise ValueError('coefficient')
    return bound/den
def result():
    h=Q(27,64);c=Q(9,10)
    if 2*cos_box(Q(1,8))[1]**12*100>=Z**12*81:raise ValueError('support')
    if 5*cos_box(Q(2,15))[0]**5<=3*Z**5:raise ValueError('cap')
    entries=[]
    for j in range(80,101):
        y=at(Q(j,100),h,c)
        entries.append(f'{j}\t{y}\t{int(y<Q(3,5))}\n')
    if at(Q(1),h,c)>=Q(3,5):raise ValueError('radius')
    return ''.join(entries).encode('ascii')
def check(raw,basis):
    if raw!=basis:raise ValueError('changed')
if __name__=='__main__':
    op,path=sys.argv[1:]
    ref=result()
    if op=='build':Path(path).write_bytes(ref)
    elif op!='replay':raise ValueError('operation')
    raw=Path(path).read_bytes()
    check(raw,ref)
    print(raw.decode('ascii'),end='')
    for name,data in [('empty',b''),('short',ref[:-1]),('extra',ref+b'\n'),('omit',ref.split(b'\n',1)[1]),('alter',b'6'+ref[1:])]:
        try:check(data,ref)
        except ValueError:print('REJECT',name)
        else:raise ValueError('accepted '+name)
