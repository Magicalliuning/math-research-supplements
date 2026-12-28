"""The previous three-step link is controlled by its norm ratio."""
from replay_dvb import *

@lru_cache(65536)
def post(q,l,t,v):
    (unused,p),spheres=balls(l,q)
    c,d,u=lo(t),lo(v),hi(l)
    h=min(cap(3,t),up(p-center_min(c,d,spheres,1),2))
    det=Q*Q-u*u
    if v<N and q>0 and p>0 and det>500*Q:
        x=max(0,min(3*Q,(c*Q-d*u)*Q//det))
        y=max(0,min(3*Q,(d*Q-c*u)*Q//det))
        L=Q+x+ceilroot(max(0,Q**2+x*x+y*y+2*up(x*y*u,Q)-2*x*c-2*y*d))
        z=2*x
        k=up((L*Q-z*p)*p,Q*Q) if 2*z*p<=L*Q else up(L*L,4*z)
        h=min(h,up(k-y*q//Q,2))
    return max(0,h)

class Spare(VSide):
    def bounded(self,i,t,v):
        if i!=1:return self.H[i](t)
        return max(self.H[1](t),post(self.d_floor,self.L[2],t,v))

class LastOnly(DirectThree):
    def __init__(self,box,plan):
        H,self.steps,self.skip,self.wings,quarter=plan
        Check.__init__(self,Spare(box[:3],H),quarter)

def envelope_low(a,pr):
    r=lo(a)
    k=tuple(map(int,pr))
    need(r>0 and len(k)==6 and tuple(k[3:])==(2,1,1),'outer range')
    z=(a,inv(2*r-Q,True),a)
    @cache
    def H(t):
        return max(cap(2,t),up(max(cap(d,min(N,g+t)) for g,d in zip(z,k))*Q,r))
    need(max(H(0),cap(3,0))*3<Q,'three-step exterior')
    return H

def low(name):
    a,pr={'low40':(40,'000211'),'low30':(30,'001211'),'low20':(20,'011211')}[name]
    H=envelope_low(a*D,pr)
    plan=((bare(0),H,bare(4)),(1,3),10,(-1,-1),True)
    terminal(name,plan,LastOnly,pr)

def terminal(name,plan,checker,pr):
    stack=[((0,N),(0,Q))]
    total=0;stats=Counter()
    with open('proof/'+name+'.cert','rb') as f:
        for j,line in enumerate(f,1):
            need(stack,'excess sufficiency data')
            b=stack.pop()
            op,*v=line.decode('ascii').split()
            v=list(map(int,v))
            need((' '.join([op]+list(map(str,v)))+'\n').encode()==line,'syntax')
            if op=='S':
                i,k=v
                need(i in (0,1) and b[i][0]<k<b[i][1],'strict split')
                stack.extend(b[:i]+(u,)+b[i+1:] for u in ((k,b[i][1]),(b[i][0],k)))
            else:
                need(op=='C','operation')
                box=((0,0),b[0],(W,W),(Q,Q),b[1])
                try:checker(box,plan).leaf(box,plan[1],plan[2],v)
                except Exception as er:raise ValueError((j,b,v)) from er
                total+=(b[0][1]-b[0][0])*(b[1][1]-b[1][0])
            stats[op]+=1
    need(total==N*Q and not stack,'coverage')
    print('PASS',name,pr,dict(stats),'measure',total,flush=True)
if __name__=='__main__':
    for name in sys.argv[1:]:low(name)
