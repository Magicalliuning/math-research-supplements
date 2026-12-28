"""Tail support max(C_j(t), C_s(d+t)/p), tailored to a prior shallow branch."""
import lift as lf
from lift import *

def env(j,s,d,p):
    if j not in (0,1,2,3) or s not in (0,1,2) or not 0<=d<=90 or not 334<=p<=1000:raise ValueError('parameters')
    def v(a,b,t):
        if t<0:raise ValueError('angle')
        return max(C(j,t),ceildiv(1000*C(s,d*D+t),p))
    if 3*v(0,0,0)>=V or 68*v(0,0,5*D)>=25*V or v(0,0,FULL)>3*V:raise ValueError('outside')
    return v

def read_profile(j,s,d,p,mid,stream):
    lf.upper=env(j,s,d,p)
    replay_lift(0,0,mid,stream)
if __name__=='__main__':
    op,a,s,d,p,m,name=sys.argv[1:]
    if op!='replay':raise ValueError('operation')
    with open(name,encoding='ascii',newline='') as f:read_profile(int(a),int(s),int(d),int(p),int(m),f)
