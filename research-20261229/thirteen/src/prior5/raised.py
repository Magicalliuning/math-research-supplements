"""Test a uniformly widened transverse profile. Original HEIGHT6 inputs copied read-only."""
import pair44 as old
from pair44 import V,D,RIGHT,H,L,ceildiv
from functools import cache
import sys
@cache
def wider(k,t):
    b=old.cap(k,t)
    if k!=2:return b
    x=abs(t)
    if x>RIGHT:raise ValueError(('hemisphere',t))
    return max(b,ceildiv(2*H(RIGHT-x),3)-26*L(x)//100)
import common,plane_cap,nearshift,near4,balance,twoplane
for module in (common,plane_cap,nearshift,near4,balance,twoplane):
    module.cap=wider
base='data/extra5/'
def trial(key):
    if key=='plane':
        b,c=plane_cap.table()
        print('plane',len(b.splitlines()),min(int(x.split()[-1]) for x in b.splitlines()),c,flush=True)
    elif key=='near':
        nearshift.PHIS=tuple(range(3*D,58*D,3*D));near4.PHIS=tuple(range(D,70*D+1,D//2))
        nearshift.run('replay','proof/nx1.txt')
    elif key=='common':common.run('replay','31',base+'com31.txt')
    elif key=='plus':balance.run('replay','plus','4',base+'bal4p.txt')
    elif key=='minus':balance.run('replay','minus','4',base+'bal4m.txt')
    elif key=='same':twoplane.replay('same',base+'ts1.txt')
    elif key=='cross':twoplane.replay('cross',base+'tx2.txt')
    else:raise ValueError('unknown step')
if __name__=='__main__':
    for name in ('plane','common','near','same','cross','plus','minus'):trial(name)
    print('PASS enlarged root envelope, common and both signed arms')
