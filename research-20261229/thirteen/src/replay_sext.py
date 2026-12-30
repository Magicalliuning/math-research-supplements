"""Independent integer replay for two three-edge links and a bilateral fan.
No search module, compiled object, machine real or trigonometric table is used.
"""
from replay_sequence import *
_integer_support=None
_integer_strips=None
def ceilroot(x):
    need(x>=0,'radicand')
    return isqrt(x-1)+1 if x else 0

@lru_cache(2048)
def balls(l,q):
    need(0<=l<=N and 0<=q<=Q,'local step data')
    w=Q**2//hi(l//3);h=w*w//Q
    pairs=[(h,w),(h,7*w//10),(h,14*w//10)]
    pairs.extend((a*Q//10,b*Q//10) for a,b in
                 [(9,4),(13,8),(16,12),(10,15),(10,22),(17,18),(6,5),(22,10)])
    out=[]
    for a,b in pairs:
        if a<=Q//10 or 10*a>=36*Q:continue
        need(0<a<4*Q and b>=0,'multiplier')
        den=4*Q-a
        g=max(0,up((Q+up(b*hi(l),Q)+up(b*b,a))*Q,den)-b*q//Q)
        u=ceilroot(up(4*g*Q**2,den))
        v=ceilroot(up(4*g*Q**3,a*den))
        out.append((den,a,b,u,v))
    zu=hi(max(0,l-inv(2*q-Q,True)))
    zv=cap(1,N-max(0,l-inv(q,True)))
    return (zu,zv),tuple(out)
def center_min(c,d,caps,j):
    # Least projection allowed by each circumscribing ball. Maximize over balls.
    if j==0:return max((2*Q*c+b*d)//den-u for den,a,b,u,v in caps)
    return max((a*Q*c+2*Q*b*d)//(a*den)-v for den,a,b,u,v in caps)

class LinkShape(Limited):
    children=((0,1),(1,1))
    def prepare(self,box,B,wings):
        self.bounds={}
        self.spheres=[]
        for i in range(2):
            r=B[i+1][i]
            q=max(box[i+3][0],0 if r==INF else Q**2//r)
            self.spheres.append(balls(self.L[2*i],q))
    def bounded(self,i,t,v):
        if i==2:return self.H[i](t)
        key=(i,t,v)
        if key in self.bounds:return self.bounds[key]
        base=self.H[i](t);norm,caps=self.spheres[i]
        for j,k in enumerate(self.children[i]):
            b=cap(j+k+1,t)
            if b<=base:continue
            low=center_min(lo(t),lo(v),caps,j)
            need(k in (0,1),'off-path depth')
            b=min(b,up(norm[j]-low,2) if k else -low)
            base=max(base,b)
        self.bounds[key]=base
        return base

def initial_contact(l,u,q):
    # First intermediate point, in coordinates before tilt. Each tangent is rational.
    need(0<l<=u<N and 0<q<=Q,'initial link angle')
    c=hi(l);s=sn(l,u)[1];w=2*q-c
    need(w>Q and s>0,'initial lower wedge')
    lam=max(1,w-ceilroot(w*w-Q*Q)+2)
    need(lam*lam+Q*Q<=2*lam*w,'initial tangent')
    k=(2*q-up(lam,2))*Q//s
    x=Q;j=0
    for _ in range(3):
        v=ceilroot(x*Q)
        if not v:break
        a=2*q-up(v,2);b=c+up(Q*Q,2*v)
        if a<=0 or a<=b:break
        f=(a*Q//x-b)*Q//s
        if f<=j:break
        j=min(f,4*Q);x=up(Q**3,Q**2+j*j)
    need(min(j,k)>0,'first step contacts')
    x=k*Q//(j+k);y=x*j//Q
    need(x>0 and y>0 and y<=k*(Q-x)//Q,'first intersection')
    return x,y

def short_tail(end,p,m):
    for _ in range(3):
        a,b=min(p,key=lambda z:M*z[0]-end*z[1])
        c,d=min(m,key=lambda z:M*z[0]-end*z[1])
        if b+d<=0:break
        if M*(a+c)>=end*(b+d):break
        end=up(M*(a+c),b+d)
    return end

def support_fan(S,t,n):
    need(0<=t<R and n in (2,4,12),'pivot axes')
    p=[];m=[]
    for phi in (range(2,90,2) if n==12 else angles[:7 if n==2 else 15]):
        f=phi*D
        for sign,lines in [(-1,p),(1,m)]:
            z=t+sign*f
            if not -R<=z<=N:continue
            c=up(hi(t)*S(z),lo(R-f))
            d=lo(t)*lo(z)//hi(R-f) if lo(z)>=0 else hi(t)*lo(z)//lo(R-f)
            if max(c,abs(d))<=1000*Q:lines.append((c,d))
    need(p and m,'pivot supports')
    return short_tail(3*up(S(t)*Q,lo(t)),p,m),p,m

def triangle(x,y,t):
    # Every triangle 0,(1,0),(x,y) in these boxes contains the same projected point.
    a,b=x;c,d=y
    if a>b or c>d:raise Contradiction
    need(c>0 and 0<=t<80*D,'positive triangle')
    lk=(a-Q)*Q//(c if a<Q else d)+lo(R-t)*Q//hi(t)
    rk=up(b*Q,c if b>=0 else d)+up(hi(R-t)*Q,lo(t))
    need(rk>lk,'triangle envelope')
    w=min(c,Q*Q//(rk-lk))-4
    h=Q+lk*w//Q
    need(0<w<=c and h>0 and h*Q>=w*rk,'triangle point')
    return h,w

def blade_grid(chain,end,p,m,n,eta,cut,charge=None):
    need(1<=len(chain)<=7 and len(eta)==max(0,len(chain)-2),'strip data')
    need(all(a>x>0 for (a,b),(x,y) in zip(chain,chain[1:])),'strip order')
    need(abs(cut)<=2*Q and all(abs(v)<=2*Q for v in eta),'strip cuts')
    h,y=chain[0]
    for x,w in chain[1:]:
        need((h-x)*cut<h*w-x*y,'pivot gate')
    def value(l,u):return M*l[0]-u*l[1]
    def best(lines,u):return min(lines,key=lambda l:value(l,u))
    if len(chain)==1:
        if end>=h:
            line=best(p,h)
            for z in (h,end):
                need(3*h*value(line,z)<M*((3*h+z)*cut-y*z),'cone side')
        return
    for j,e in enumerate(eta,1):
        x,y=chain[j]
        for a,b in chain[:j]:need((a-x)*e<a*y-b*x,'proximal point')
        a,b=chain[j+1]
        need((x-a)*e<x*b-y*a,'distal point')
    def bound(i,x,upper):
        a,b=chain[i]
        c=cut if i==0 else eta[i-1]
        v=(c-b)*x
        return c+(up(v,3*a) if upper else v//(3*a))
    if charge is None and _integer_strips is not None and _integer_strips(chain,end,p,m,n,eta,cut):return
    stop,cost=charge or (end,0)
    need(0<=stop<=end and (not charge or stop>=h) and cost>=0,'common cutoff')
    for j,((h,f),(a,g)) in enumerate(zip(chain,chain[1:])):
        if end<h:continue
        last=j==len(chain)-2
        def distance(x,y,upper):
            num=3*(h*g-a*f-(h-a)*y)+x*(g-f)
            return up(num,M) if upper else num//M
        if last:
            z=best(p,h)
            for x in (h,end):
                need(distance(x,up(value(z,x),M),False)>0,'edge separation')
        def near(l,r,t):
            z=best(p,t)
            use=not last and M*bound(j+1,t,True)<value(z,t)
            return [distance(x,bound(j+1,x,True) if use else up(value(z,x),M),False)
                    for x in (l,r)]
        def far(l,r,t):
            z=best(m,t)
            use=M*bound(j,t,False)>-value(z,t)
            return [distance(x,bound(j,x,False) if use else -up(value(z,x),M),True)
                    for x in (l,r)]
        def pieces(start,stop):
            grid=[start+(stop-start)*v//n for v in range(n+1)]
            for l,r in zip(grid,grid[1:]):
                if l<r:yield l,r,(l+r)//2
        credit=0
        for l,r,t in pieces(a,h):
            b,c=near(l,r,t)
            if c<=0:continue
            if b<0:l+=up(-b*(r-l),c-b);b=0
            credit+=integral(l,r,b,c)
        for l,r,t in pieces(h,stop):
            b,c=near(l,r,t)
            if min(b,c)<0:b,c=near(l,r,l)
            if min(b,c)<0:b=c=0
            s,z=far(l,r,t)
            credit+=integral(l,r,b,c)-integral(l,r,max(s,b),max(z,c))
        if cost:
            y=max(0,near(stop,stop,stop)[0])
            z=max(y,far(stop,stop,stop)[0])
            credit-=cost*(z*z-y*y)
        need(credit>0,'strip moment '+str(j))

def blade(chain,end,p,m,n,eta,cut,charge=None):
    # The asserted cut, witnesses, end cap and supporting lines never change.
    # If one integral enclosure is too wide, recompute every comparison on a finer lattice.
    for fine in dict.fromkeys((n,2*n,4*n,12*n,48*n)):
        try:return blade_grid(chain,end,p,m,fine,eta,cut,charge)
        except ValueError as err:
            if not str(err).startswith("strip moment ") or fine==48*n:raise
    raise ValueError("failed strict integral")

def both_sides(seq,end,p,m,n,cut,aux,charge=None):
    need(2<=len(seq)<=7 and all(0<x<4*Q and abs(y)<=2*Q for x,y in seq),'bilateral contacts')
    k=max(range(len(seq)),key=lambda i:seq[i][0])
    left=[(x,-y) for x,y in reversed(seq[:k+1])];right=seq[k:]
    a=max(len(left)-2,0);b=max(len(right)-2,0)
    need(not any(aux[a+b:]),'unused intercepts')
    blade(left,end,m,p,n,aux[:a],-cut,charge)
    blade(right,end,p,m,n,aux[a:a+b],cut,charge)

class Sext(SplitCheck):
    shape_kind=LinkShape
    def __init__(self,box,plan):
        H,self.steps,self.skip,self.wings,quarter=plan
        Check.__init__(self,self.shape_kind(box[:3],H),quarter)
    def leaf(self,box,steps,skip,w):
        self.trail=None
        if len(w)>=12 and len(w)%6==0 and w[-5]==99:
            need(w[-12]==w[-6] and w[-11]>=200,'bilateral instruction')
            self.trail=w[-4:];w=w[:-6]
        super().leaf(box,steps,skip,w)
    def pivot(self,mask,t,n,cut,aux):
        d=self.shape;B=self.B
        need(0<mask<128 and 0<=t<80*D and n in (2,4,12),'pivot specification')
        need(max(B[0])<INF and max(B[1][0],B[2][0])<INF,'pivot bounds')
        q=Q**2//B[1][0];qq=Q**2//B[2][0]
        l,u=d.L[0],d.U[0]
        need(0<l<=u<N and 0<q<=Q and 0<qq<=Q,'pivot link')
        def S(z):
            return up(max(a*b for a,b in zip(B[0],d.col(0,1,z)[0])),Q)
        if _integer_support is not None:S=_integer_support(self,S,t,n)
        end,p,m=support_fan(S,t,n)
        x,y=cs(l,u),sn(l,u)
        a=d.dot(l,u,d.L[2],d.U[2])
        b=d.dot(l-R,u-R,d.L[2],d.U[2])
        def point(j):
            def add(r,g,h):return triangle(mul((r,r),g),mul((r,r),h),t)
            if j==0:return Q,0
            if j==1:
                need(self.steps[0]==3,"no first intermediate in two-step mode")
                X,Y=initial_contact(l,u,q)
                return triangle((X,X),(Y,Y),t)
            if j==2:
                v=limit_tau(l,u,q,self.steps[0])
                return add(q,(x[0]+v*y[0]//Q,x[1]+up(v*y[1],Q)),
                             (y[0]-up(v*x[1],Q),y[1]-v*x[0]//Q))
            if j==3:return add(q,x,y)
            if j==6:return add(qq,a,b)
            caps=d.spheres[1][1]
            def proj(z,w):
                low=center_min(z[0],w[0],caps,j-4)
                high=-center_min(-z[1],-w[1],caps,j-4)
                return max(-Q,low),min(Q,high)
            return add(q,proj(x,a),proj(y,b))
        seq=[point(j) for j in range(7) if mask>>j&1]
        both_sides(seq,end,p,m,n,cut,aux)
    def along_second(self,mask,t,n,cut,aux):
        d=self.shape;B=self.B;l,u=d.L[2],d.U[2]
        need(mask in (14,10,6,12) and 0<=t<min(l,R) and u-t<R and n in (2,4,12),'terminal angle')
        need(max(B[1])<INF and B[2][1]<INF,'terminal ratios')
        q=Q**2//B[2][1]
        def S(z):
            return up(max(a*b for a,b in zip(B[1],d.col(1,2,z)[0])),Q)
        end,p,m=fanlines(S,t,n)
        end=short_tail(end,p,m)
        if end<Q:raise Contradiction
        if cut==-3*Q:cut=None
        else:
            need(abs(cut)<=2*Q,'left tangent')
            def left():
                yield 0,0
                sa=d.bend[0];a,b=d.L[0],d.U[0]
                if sa<=0:return
                h,g=d.dot(t,t,a,b)
                if h>0 and B[0][1]<INF:
                    py=sn(a,b)[0]*sa//Q
                    x=min(Q-1,(Q**2//B[0][1])*h//hi(t))
                    if x>0:yield x,(x*lo(t)//Q)*py//g
                r=Q**2//B[1][0];sm=sn(a,b)[1]
                tau=0
                for f in (10,11,13,15):
                    A=2*r-up(5*Q,f);C=A-hi(a)-f*Q//20
                    if C<=0 or A<=0:continue
                    sq=sm*sm-4*A*C
                    if sq<0:raise Contradiction
                    tau=max(tau,(sm*sa-Q*ceilroot(sq))//(2*A))
                if tau>0:
                    x=min(Q-1,Q-up(tau*hi(R-t),lo(t)))
                    if x>0:yield x,x*tau//(Q-tau*lo(R-t)//hi(t))
            for x,w in left():
                try:separation(end,x,w,m,n,cut)
                except ValueError:continue
                break
            else:raise ValueError('no left contact')
        def pt(a,b,yy):
            need(0<a<=b and yy>0,'positive second projection')
            x=min(Q-1,q*a//hi(t))
            return x,(x*lo(t)//Q)*yy//b
        def pts():
            if mask&2:
                X,Y=initial_contact(l,u,q)
                x=min(Q-1,X+Y*lo(R-t)//hi(t));h=X+up(Y*hi(R-t),lo(t))
                yield x,x*Y//h
            a,b=cs(l-t,u-t);y=sn(l,u)[0]
            if mask&4:
                tau=limit_tau(l,u,q,3);h,g=sn(l-t,u-t)
                yield pt(a+tau*h//Q,b+up(tau*g,Q),y-up(tau*hi(l),Q))
            if mask&8:yield pt(a,b,y)
        seq=[(Q,0)]
        for x,y in pts():
            g=min(x,seq[-1][0]-Q//400)
            need(g>0,'ordered terminal pair')
            seq.append((g,g*y//x))
        count=len(seq)-2
        need(not any(aux[count:]),'unused terminal data')
        partition(seq,end,p,m,n,aux[:count],cut)
    def use(self,idx,t,n,tag,v):
        if idx<200:return super().use(idx,t,n,tag,v)
        need(self.trail is not None,'contact data')
        aux=[v]+self.trail
        if idx>=300:self.pivot(idx-300,t,n,tag,aux)
        else:self.along_second(idx-200,t,n,tag,aux)
        raise Contradiction

def sext_rule(name):
    if name in ('sext0','sext1'):
        plan=((bare(0),bare(2),bare(4)),(3,3),2,(-1,-1),True)
    else:raise ValueError('not a certified model')
    return (plan,None,None),Sext,()
if __name__=='__main__':
    for name in sys.argv[1:]:
        with open('proof/'+name+'.cert','rb') as rows:replay(name,rows,*sext_rule(name))
