"""Regression for both signs in the quotient for a weighted unit tangent."""
from replay_rotor import yaw,need,ceilroot,Q,W
from collections import Counter
def old(a,b,l,r):
    p=ceilroot(Q*((a*a+b*b)*Q+2*a*b*l))-1
    q=ceilroot(Q*((a*a+b*b)*Q+2*a*b*r))
    v=(a*Q+b*r)*Q
    return min(Q,-(-v//(q if v>0 else p)))
def holds(u,v,d):
    # u >= v/sqrt(d), including the case in which both sides are negative.
    if v<0:return u>=0 or u*u*d<=v*v
    return u>=0 and u*u*d>=v*v
def check():
    count=Counter()
    for a in range(1,4):
        for b in range(1,4):
            for i in range(-W,W,32):
                for j in range(i+32,W+1,32):
                    L=i*Q//W;H=-(-j*Q//W)
                    d=Q*((a*a+b*b)*Q+2*a*b*L)
                    if d<=0:
                        need(yaw(a,b,(L,H))==(-Q,Q),'degenerate direction')
                        continue
                    u,v=yaw(a,b,(L,H));prev=old(a,b,L,H)
                    for t in (L,(L+H)//2,H):
                        n=(a*Q+b*t)*Q;den=Q*((a*a+b*b)*Q+2*a*b*t)
                        need(holds(v,n,den) and holds(-u,-n,den),'coefficient enclosure')
                        count['tested']+=1
                        if not holds(prev,n,den):count['reject old upper '+('negative' if n<0 else 'positive')]+=1
    need(count['reject old upper negative'] and count['reject old upper positive'],'regression signal')
    print('PASS weighted coefficients',dict(count))
if __name__=='__main__': check()
