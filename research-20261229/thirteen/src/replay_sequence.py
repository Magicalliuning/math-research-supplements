"""Projected chains. Check cuts starting at the farthest of the supplied contacts."""
from replay_over import *
def limit_tau(l,u,q,steps):
    need(0<l<=u<N and 0<q<=Q and steps in (2,3),'chain data')
    if steps==2:return required(l,u,q)
    k=2*q-Q//2
    a=2*q-Q-hi(l)
    m=sn(l,u)[1]
    need(k>0 and a>0,'three-step penultimate')
    b,c=0,min(2*Q,m*Q//(2*k))
    def test(z):return k*z*z-m*z*Q+a*Q**2
    for _ in range(18):
        z=(b+c+1)//2
        if test(z)<0:c=z-1
        else:b=z
    need(0<b and test(b)>=0 and 2*b*k<=m*Q,'quadratic')
    return b
def partition(chain,end,p,m,n,eta,cut=None):
    need(2<=len(chain)<=5 and len(eta)==len(chain)-2,'blade count')
    if chain[0]!=(Q,0):
        need(chain[0][0]>Q and chain[0][1]<0 and chain[1]==(Q,0) and cut is None,'upper predecessor')
        forward=chain[1:]
    else:forward=chain
    need(all(0<b<h and 0<w<=2*Q for (h,_),(b,w) in zip(forward,forward[1:])),'positive contacts')
    need(all(abs(e)<=2*Q for e in eta),'cut syntax')
    # The farthest patch is peeled off first, the next patch keeps all earlier points.
    for j,e in enumerate(eta,1):
        x,y=chain[j]
        for a,b in chain[:j]:need((a-x)*e<a*y-b*x,'keep proximal contact')
        a,b=chain[j+1];need((x-a)*e<x*b-y*a,'keep distal contact')
    if cut is not None:
        need(abs(cut)<=2*Q and all((Q-x)*cut+Q*y>=0 for x,y in chain),'left gate')
    def value(line,t):
        return M*line[0]-t*line[1]
    def best(lines,t):return min(lines,key=lambda u:value(u,t))
    def bound(index,x,upper):
        X,Y=chain[index]
        v=-cut if index==0 else eta[index-1]
        num=(v-Y)*x
        return v+(up(num,3*X) if upper else num//(3*X))
    for j,((H,F),(A,G)) in enumerate(zip(chain,chain[1:])):
        if end<H:continue
        last=j==len(chain)-2
        def signed(x,y,upper):
            num=(G-F)*x+3*(H*G-A*F-(H-A)*y)
            return up(num,M) if upper else num//M
        if last:
            z=best(p,H)
            for t in (H,end):
                need(signed(t,up(value(z,t),M),False)>0,'outer chord separation')
        def near(l,h,t):
            z=best(p,t)
            use=not last and M*bound(j+1,t,True)<value(z,t)
            return [signed(x,bound(j+1,x,True) if use else up(value(z,x),M),False) for x in (l,h)]
        def far(l,h,t):
            z=best(m,t)
            use=(j>0 or cut is not None) and M*bound(j,t,False)>-value(z,t)
            return [signed(x,bound(j,x,False) if use else -up(value(z,x),M),True) for x in (l,h)]
        def pieces(a,b):
            grid=[a+(b-a)*i//n for i in range(n+1)]
            for l,h in zip(grid,grid[1:]):
                if l<h:yield l,h,(l+h)//2
        money=0
        for l,h,t in pieces(A,H):
            a,b=near(l,h,t)
            if b<=0:continue
            if a<0:l+=up(-a*(h-l),b-a);a=0
            money+=integral(l,h,a,b)
        for l,h,t in pieces(H,end):
            a,b=near(l,h,t)
            if min(a,b)<0:a,b=near(l,h,l)
            if min(a,b)<0:a=b=0
            r,s=far(l,h,t)
            money+=integral(l,h,a,b)-integral(l,h,max(r,a),max(s,b))
        need(money>0,'chord moment '+str(j))
def add_sequence(base,mode):
 class Cascade(base):
    def leaf(self,box,steps,skip,w):
        self.trailing=None
        if len(w)>=12 and w[-5]==99 and len(w)%6==0:
            need(w[-6]==w[-12] and w[-1]==0,'chord instruction')
            if w[-11]>=100:
                need(mode=='over' and hasattr(self.shape,'upper_ancestor') and w[-2]>Q,'extension')
                self.hgt=w[-2]
            else:need(60<w[-11]<=90 and w[-2]==0,'cut id')
            self.trailing=w[-4:-2]
            w=w[:-6]
        super().leaf(box,steps,skip,w)
    def use(self,idx,t,n,tag,v):
        if idx<60:return super().use(idx,t,n,tag,v)
        need(self.trailing is not None and n in (2,4,6,12),'chord record')
        prior=idx>=100
        mask=idx-(100 if prior else 60)
        need(mask in ((4,8,12,24,28) if prior else (28,24,20,12)),'contact mask')
        d=self.shape;B=self.B
        l,u=d.L[0],d.U[0]
        need(abs(t)<R and max(B[0])<INF and B[1][0]<INF and B[2][0]<INF,'projection')
        need(prior or (0<=t<l and u-t<R),'forward tilt')
        def S(z):
            return up(max(x*y for x,y in zip(B[0],d.col(0,1,z)[0])),Q)
        end,p,m=fanlines(S,t,n)
        for _ in range(3):
            a,b=min(p,key=lambda e:e[0]*M-e[1]*end)
            c,h=min(m,key=lambda e:e[0]*M-e[1]*end)
            if b+h:end=min(end,up((a+c)*M,b+h))
        if end<Q:raise Contradiction
        q=Q**2//B[1][0];r=Q**2//B[2][0]
        def vertex(r,co,y):
            a,b=co
            need(0<a<=b and y>0,'candidate point sign')
            x=min(Q-1,r*a//hi(t))
            return x,(x*lo(t)//Q)*y//b
        def points():
            a,b=cs(l-t,u-t);y=sn(l,u)[0]
            if mask&4:
                tau=limit_tau(l,u,q,self.steps[0])
                c,h=sn(l-t,u-t)
                yield vertex(q,(a+tau*c//Q,b+up(tau*h,Q)),y-up(tau*hi(l),Q))
            if mask&8:yield vertex(q,(a,b),y)
            if mask&16:
                yield vertex(r,d.dot(l-t,u-t,d.L[2],d.U[2]),d.dot(l-R,u-R,d.L[2],d.U[2])[0])
        chain=[(Q,0)]
        for x,y in points():
            h=min(x,chain[-1][0]-Q//400)
            need(h>0,'spacing')
            chain.append((h,h*y//x))
        cut=None
        if prior:
            x,y=d.X;v0,v1=d.V
            need(self.steps[0]==2 and 0<tag<=v0<=v1 and Q<=x<=y,'intermediate level')
            low=up(tag*y,v0);high=Q+tag*(x-Q)//v1
            if t<0:
                low+=up(tag*hi(R+t),lo(t));high+=tag*lo(R+t)//hi(t)
            else:
                low-=tag*lo(R-t)//hi(t);high-=up(tag*hi(R-t),lo(t))
            need(low<=self.hgt<=high,'line segment between root and predecessor')
            chain.insert(0,(self.hgt,-tag))
        elif tag!=-3*Q:
            need(mode in ('over','arm') and (d.V[0]>0 or hasattr(d,'empty_side')),'left contact')
            cut=tag
            z0=lo(t)*(Q if mode=='over' else d.X[0])-hi(R-t)*(d.V[0] if mode=='over' else d.V[1])
            z1=hi(t)*d.X[1]-lo(R-t)*d.V[0]
            x=h=0
            if z0>0:
                x=min(Q-1,z0//hi(t))
                h=min(d.V[0],(x*lo(t)//Q)*d.V[0]//up(z1,Q))
            if hasattr(d,'lateral'):x,h=d.lateral(t)
            separation(end,x,h,m,n,cut)
        eta=[v]+self.trailing
        need(not any(eta[len(chain)-2:]),'extra cuts')
        partition(chain,end,p,m,n,eta[:len(chain)-2],cut)
        raise Contradiction
 return Cascade
def verify_seq(name):
    if name.startswith('arm3'):
        plan=((bare(3),bare(2),bare(4)),(2,1),5,(-1,-1),True)
        chk,band,extra=add_sequence(TrunkCheck,'arm'),None,((0,Q),(-Q//2,Q//2))
    elif name.startswith('over'):
        j=int(name[-1])
        a,b,v=BANDS[j]
        plan=((band_profile(2,v),bare(2),bare(4)),(2,2),7,(-1,-1),True)
        chk,band,extra=add_sequence(Over,'over'),(0,a,b),((Q,185*Q//100),(-v*Q//100,v*Q//100))
    else:raise ValueError(name)
    with open('proof/'+name+'.cert','rb') as f:replay(name,f,(plan,band,None),chk,extra)
if __name__=='__main__':
    for name in sys.argv[1:]:verify_seq(name)
