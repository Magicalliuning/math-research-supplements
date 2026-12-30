"""Independent certificate of absorption of two successive ancestors of a level-five center."""
from replay_154 import predecessor,bare
from replay_sequence import *
def constraints():
    link1=predecessor(Path('proof/outer0054.cert').read_bytes(),bare(0),bare(6))
    @cache
    def transfer(t):
        return max([cap(0,t)]+[up(cap(0,min(t+g,N))*Q,r) for g,r in link1])
    link2=predecessor(Path('proof/mid0054.cert').read_bytes(),transfer,bare(5))
    a=max(g for g,r in link1);b=max(g for g,r in link2)
    p=min(r for g,r in link1);z=min(r for g,r in link2)
    need(2*p*z>Q**2 and a+b<R and 5*lo(a+b)>2*Q,'outer radius and axial lower bound')
    need(5*hi(R-b)<=3*z,'inner transverse at most three fifths')
    need(5*cap(5,0)<=3*Q and 300*cap(5,0)<127*Q,'cone on center')
    need(5*lo((N-60*D)//6)**6>=3*Q**6,'five-step support near equator')
    need(16*Q//25<2*Q//3 and 2*Q//5>26*Q//100,'retained rectangle')
    print('PASS two consecutive links, angles in ticks',a,b,'ratio floors',p,z,flush=True)
def contact(box,t,h,w):
    (a,b),(c,d)=box
    need(0<=t<R and Q<h and 0<w<=c,'attainment bounds')
    # At transverse level w the tilted interval is [wx/y,1+w(x-1)/y]+w tan(t).
    need(h*c*lo(t)>=w*(b*lo(t)+c*hi(R-t)),'near radial side')
    r=d if a>=Q else c
    need((h-Q)*r*hi(t)<=w*((a-Q)*hi(t)+r*lo(R-t)),"far radial side")
    def S(z):
        need(abs(z)<=R,'hemisphere')
        r=lo(z)*a+lo(R-z)*(c if z>=0 else d)
        return max(cap(5,abs(z)),up(-r,Q))
    end,p,m=fanlines(S,t,12)
    partition([(h,-w),(Q,0)],end,m,p,12,[])
def verify():
    constraints()
    domain=((2*Q//5,127*Q//100),(16*Q//25,2*Q))
    pending=[domain];volume=0;stats=Counter()
    for line,row in enumerate(open('proof/mast64.cert','rb'),1):
        need(pending,'surplus line')
        b=pending.pop();op,*words=row.decode('ascii').split()
        s=list(map(int,words))
        need(row==(' '.join([op]+list(map(str,s)))+'\n').encode(),'syntax')
        stats[op]+=1
        if op=='S':
            i,x=s
            need(i in (0,1) and b[i][0]<x<b[i][1],'split')
            for r in [(x,b[i][1]),(b[i][0],x)]:
                pending.append(b[:i]+(r,)+b[i+1:])
        else:
            volume+=prod(h-l for l,h in b)
            if op=='K':
                need(not s and 4*Q*(Q-b[0][1])>b[1][1]**2,'two-step relation')
            else:
                need(op=='C' and len(s)==3,'moment opcode')
                contact(b,*s)
    need(not pending and volume==prod(h-l for l,h in domain),'incomplete rectangle')
    print('PASS mast: transverse < 16/25 relative to the center',dict(stats),'area',volume,flush=True)
if __name__=='__main__':verify()
