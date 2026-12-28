"""Integer-only two distinct precursor geometries for an exact 4+6 fork."""
from replay_154 import predecessor,bare
from replay_parent import verify as first
from replay_sequence import *
def contact6(box,t,h,w):
    (x0,x1),(y0,y1)=box
    need(0<=t<R and Q<h and 0<w<=y0,'contact radius')
    need(h*y0*lo(t)>=w*(x1*lo(t)+y0*hi(R-t)),'first side')
    v=y1 if x0>=Q else y0
    need((h-Q)*v*hi(t)<=w*((x0-Q)*hi(t)+v*lo(R-t)),'second side')
    def bound(z):
        need(abs(z)<=R,'angle')
        p=x0*lo(z)+(y0 if z>=0 else y1)*lo(R-z)
        return max(cap(6,abs(z)),up(-p,Q))
    end,plus,minus=fanlines(bound,t,12)
    partition([(h,-w),(Q,0)],end,minus,plus,12,[])

def grand(rows):
    root=((0,145*Q//100),(11*Q//10,5*Q//2))
    stack=[root];stats=Counter();v=0
    for row in rows:
        need(stack,'excess node')
        b=stack.pop()
        k,*s=row.decode('ascii').split()
        w=list(map(int,s))
        need((' '.join([k]+list(map(str,w)))+'\n').encode()==row,'canonical opcode')
        stats[k]+=1
        if k=='S':
            j,m=w
            need(j in (0,1) and b[j][0]<m<b[j][1],'binary split')
            for q in ((m,b[j][1]),(b[j][0],m)):stack.append(b[:j]+(q,)+b[j+1:])
        else:
            v+=prod(h-l for l,h in b)
            if k=='K':
                need(not w and 4*Q*(Q-b[0][1])>b[1][1]**2,'two-step norm')
            else:
                need(k=='C' and len(w)==3,'contact')
                contact6(b,*w)
    need(not stack and v==prod(h-l for l,h in root),'root area')
    print('PASS outer depth six, transverse <11/10',dict(stats),'area',v,flush=True)
def domains():
    first(Path('proof/parent7.cert').read_bytes())
    @cache
    def front(z):
        return max(cap(0,z),up(100*cap(0,min(N,z+48*D)),68),up(100*cap(0,min(N,z+36*D)),61))
    mid=predecessor(Path('proof/mid06A.cert').read_bytes(),front,bare(6))
    for a,p in mid:
        need(a+48*D<R and 5*61*p>=200*Q and 5*hi(R-a)<=4*p,'radius for two ancestors')
    for j in range(R):
        need(4*hi(R-j-1)*Q**6-5*lo(j+1)*Q**6<=5*lo(up(N-j,7))**7,'inner point in the forward hemisphere')
    need(300*cap(6,0)<=145*Q and 400*69<=40000-12100,'axial bounds')
    with open('proof/stem110.cert','rb') as f:grand(f)
    leaf=predecessor(Path('proof/pre16A.cert').read_bytes(),bare(1),bare(6))
    # Monotone support as a function of an upper angular bound. Retain the
    # Pareto frontier of the angle/norm rectangles, verifying every replacement.
    tips=[]
    for a,p in sorted(leaf,key=lambda t:(-t[0],t[1])):
        if not tips or p<tips[-1][1]:tips.append((a,p))
    need(all(any(b>=a and 0<q<=p for b,q in tips) for a,p in leaf),'Pareto dominance')
    ret=[];running=0
    for i in range(N+1):
        val=up(110*hi(R-i)-(69 if i<=R else 145)*lo(i),100)
        running=max(running,val,cap(1,i),*(up(Q*cap(1,min(N,i+b)),q) for b,q in tips))
        if i>R and 110*lo(i)+145*lo(R-i)<0:
            need((100*running)**2>=(110**2+145**2)*Q**2,"full circular bound beyond the maximum")
        ret.append(running)
    print('PASS common envelope pre16A/mid06A',len(tips),ret[::10*D],flush=True)
    return tuple(ret)
if __name__=='__main__':domains()
