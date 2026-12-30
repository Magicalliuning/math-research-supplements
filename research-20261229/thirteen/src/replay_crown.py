"""Exact lower supports of a projected three-step bridge, before the final shear."""
from replay_dvb import *
from replay_rank import surcharge
from types import SimpleNamespace

@lru_cache(320)
def frame_cloud(x,y,C,q,l,fine):
    need(not fine or fine==1,'angular mesh')
    need(0<q<=Q and 0<C[0]<=C[1]<=Q,'denominators')
    A=[(j-32)*(Q//16) for j in range(81)]
    H=[ceilroot(Q**2+a*a) for a in A]
    primitive=[[ -9*Q for _ in A] for _ in range(5)]
    gain=(Q**2//C[1],up(Q**2,C[0]))
    (xl,xh),(yl,yh)=mul(gain,x),mul(gain,y)
    primitive.append([q*(yl+a*(xl if a>=0 else xh)//Q)//Q for a in A])
    u=hi(l)
    def disk(a,b):
        if not Q//6<=a<=3*Q or not 0<=b<=5*Q:return
        need(0<a<4*Q and b>=0,'ellipsoid pair')
        den=4*Q-a
        g=max(0,up(Q*(Q+up(b*u,Q)+up(b*b,a)),den)-b*q//Q)
        u2=up(4*Q**2*g,den);v2=up(4*Q**3*g,den*a)
        f0=(2*Q*Q+b*xl)//den;f1=up(2*Q*Q+b*xh,den);f2=b*yl//den
        g0=(a*Q+2*b*xl)*Q//(a*den);g1=up((a*Q+2*b*xh)*Q,a*den);g2=2*b*yl*Q//(a*den)
        for e in range(5):
            # This is a bound on the one fixed convex combination e U/4+(4-e)V/4.
            d=4-e;rad=up(Q*ceilroot(up(4*e*u2+d*d*v2,16)),C[0])
            if rad>2*Q:continue
            lo0=(e*f0+d*g0)//4;hi0=up(e*f1+d*g1,4)
            m0=(e*f2+d*g2)//4
            row=primitive[e]
            for j,s in enumerate(A):
                z=m0+(s*(lo0 if s>=0 else hi0)-H[j]*rad)//Q
                if z>row[j]:row[j]=z
    for _,a,b,_,_ in balls(l,q)[1]:disk(a,b)
    for j in range(4,26,1 if fine else 2):
        a=j*Q//10;b=a*((4*Q-a)*q-u*Q)//(2*Q*Q)
        w=ceilroot(max(0,a*Q-b*b));disk(a,max(b,0))
        for k in (range(-5,6) if fine else range(-3,4)):
            if k:disk(a,max(0,b+w*k//(4 if fine else 3)))
    # Endpoints of each sector use a common actual point. Neighboring sectors may differ.
    l0=[max(0,a) for a in A];l1=l0.copy();l2=l0.copy()
    for j in range(80):
        a,b=l0[j],l0[j+1]
        for row in primitive:
            if row[j]+row[j+1]>a+b:a,b=row[j],row[j+1]
        l1[j],l2[j+1]=a,b
    for j in range(1,80):l0[j]=min(l1[j],l2[j])
    l0[0]=min(l0[0],l1[0]);l0[80]=min(l0[80],l2[80])
    need(l0[0]<=0 and l0[80]<=A[80],'outer normals')
    return tuple(A),tuple(l0)

@lru_cache(8192)
def cloud_point(A,l0,key):
    # Monotone stack only selects an abscissa. All sector inequalities are rechecked.
    st=[]
    for j,b in enumerate(l0):
        while st:
            k,n,d=st[-1]
            if len(st)==1 or (b-l0[k])*d>(A[j]-A[k])*n:break
            st.pop()
        if not st:st.append((j,-100*Q,1))
        else:st.append((j,b-l0[k],A[j]-A[k]))
        if j==key:
            i,a,d=st[-1];x=a*Q//d
            need(0<x<Q,'sector abscissa')
            y=min(h-up(v*x,Q) for v,h in zip(A,l0))
            need(y>0 and all(Q*y+v*x<=B*Q for v,B in zip(A,l0)),'common inner point')
            return x,y
    raise ValueError('sector index')
def clip_shear(x,y,t):
    if not y:
        need(x==Q,'only the root is horizontal')
        return x,y
    h=abs(y);j=t if y>0 else -t
    l=up(Q*x,h);r=up(Q*(Q-x),h)
    p=h-120
    need(p>0 and abs(j)<78*D,'contact length')
    if j>=0:
        a=-r+lo(R-j)*Q//hi(j);b=l+up(hi(R-j)*Q,lo(j))
    else:
        a=-r-up(hi(R+j)*Q,lo(j));b=l-lo(R+j)*Q//hi(j)
    high=Q+p*a//Q
    need(high*Q>=b*p and high>0,'shear within projected triangle')
    return high,p if y>0 else -p
class BothBridges(Limited):
    def prepare(self,box,B,wings):
        self.ranges=[]
        for j in (0,2):
            q=max(box[3+j//2][0],0 if B[j][1]==INF else Q**2//B[j][1])
            self.ranges.append(balls(self.L[j],q)[1])

def unit_interval(l,h):
    return cs(l,h),sn(l,h)

def reduce_angle(a):
    return (a+N)%(2*N)-N

@lru_cache(262144)
def path_limits(k,n,delta,scale,low,high):
    """Endpoint at level n. Enclose the depth and norm at level k."""
    need(1<=k<=n<=3 and 0<scale<=Q and -Q<=low<=high<=Q,'terminal data')
    L=Q+1;U=-Q-1;B=0
    for a in range(0,N,2*D):
        b=a+2*D
        # theta >= a. Its angular distance from J is at least a-delta.
        radius=up(scale*cap(k-1,N-max(0,a-delta)),Q)
        growth=cap(n-k,b)
        if radius*growth<low*Q:continue
        m=max(0,low*Q//growth) if growth else 0
        neg=mul((m,radius),(-hi(a),-lo(b)))
        if k==n and (neg[1]<low or neg[0]>high):continue
        L=min(L,neg[0]);U=max(U,neg[1]);B=max(B,radius)
    if k==n:L=max(low,L);U=min(high,U)
    return L,U,B

def bounded_end(d,B,gates,degree,extra,t0):
    """Use a single calibration normal even when testing many sheared axes."""
    need(-R<t0<R and len(gates)==2,'calibration')
    need(degree in (2,3) and extra in (0,1,2,3,4),'off-path point')
    m=yaw(1,1,d.bend)
    coords={}
    for i in (0,2):
        x,y=unit_interval(d.L[i],d.U[i])
        coords[i]=x,mul(m,y)
    @cache
    def delta(i,z):
        c,h=unit_interval(z,z)
        if not i:h=sn(-z,-z)
        x,y=coords[i]
        return inv(mul(x,c)[0]+mul(y,h)[0],True)
    gates2={}
    for i,n in ((0,2),(2,3)):
        for k in range(1,n+1):
            v=path_limits(k,n,delta(i,t0),B[1][i],*gates[i//2])
            if v[0]>v[1]:raise Contradiction
            gates2[i,k]=v
    @cache
    def any_point(i,k,z):
        return up(B[1][i]*cap(k,delta(i,z)),Q)
    def target(i,k,z):
        if k==0:return any_point(i,k,z)
        x,y,r=gates2[i,k]
        v=min(r,any_point(i,k,z));z0=reduce_angle(z-t0);t=abs(z0)
        if not t:return min(v,max(0,y))
        if t==N:return min(v,max(0,-x))
        g=hi(R-t)
        for j in range(4*D,N,4*D):
            w=reduce_angle(t0+(j if z0>0 else -j))
            b=y if j>=t else x
            a=min(r,any_point(i,k,w))
            l,h=sn(j-t,j-t)
            e=g*a+b*(h if b>=0 else l)
            if e<=0:return 0
            v=min(v,up(e,lo(R-j)))
        return v
    @cache
    def list_depth(z):
        need(-N<=z<=N,'test direction')
        w=[cap(degree,abs(z))]*3
        for j,(i,n) in enumerate(((0,2),(2,3)),1):
            w.extend(target(i,k,z) for k in range(n+1))
            if extra==j or extra==j+2:
                w.append(any_point(i,n-(extra==j),z))
        return tuple(w)
    return list_depth

class Terminal(Rotor):
    degree=2
    extra=0
    zero=7*D
    def __init__(self,box,plan):
        H,self.steps,self.skip,self.wings,quarter=plan
        Check.__init__(self,BothBridges(box[:3],H),quarter)
        self.ends=box[5:]
    def sweep(self):
        super().sweep()
        self.geometry=bounded_end(self.shape,self.B,self.ends,self.degree,self.extra,self.zero)
    def leaf(self,box,steps,skip,w):
        self.vector=None
        for j in range(0,len(w)-1,6):
            if w[j+1]>=1900:
                self.vector=w[j+6:];w=w[:j+6];break
        BranchCheck.leaf(self,box,steps,skip,w)
    def use(self,idx,t,n,cut,code):
        if idx<9:return Check.use(self,idx,t,n,cut,code)
        need(1900<=idx<=1904 and self.vector is not None and abs(t)<78*D,'composite arc')
        need(code==11 and t%D==0,'common calibration plane')
        mode=idx-1900
        fine,*ops=self.vector
        need(fine in (0,1) and self.steps==(3,3),'two triples')
        left=ops[0];need(1<=left<=7 and len(ops)>1+2*left,'left count')
        L=ops[1:1+2*left];right=ops[1+2*left];U=ops[2+2*left:]
        need(1<=right<=7 and len(U)==2*right and L[0]==U[0],'shared pivot')
        need((len(L)==2 or L[-1]==0) and (len(U)==2 or U[-1]==0),'unused cuts')
        need(-L[1]>=cut>=U[1],'common cut')
        B=self.B;d=self.shape
        need(max(B[1])<INF,'unknown radial upper')
        ca=gain=(Q,Q)
        v=yaw(1,1,d.bend);g={0:v,2:v}
        def project(i,x,y):return x,mul(y,v)
        axes={i:project(i,cs(d.L[i],d.U[i]),sn(d.L[i],d.U[i])) for i in (0,2)}
        def S(z):return max(self.geometry(z))
        end,plus,minus=wing_lines(S,t,n)
        sector={}
        def choose(key):
            if not key:return Q,0
            i=2 if key>0 else 0
            j=abs(key)
            l,h=d.L[i],d.U[i];need(B[i][1]<INF,'positive lower radius')
            q=Q**2//B[i][1]
            need(0<q<=Q,'known radius')
            x,y=axes[i];K=mul(gain,(q,q))
            if j<=80:
                if i not in sector:sector[i]=frame_cloud(x,y,ca,q,l,fine)
                return cloud_point(*sector[i],j)
            need(101<=j<=103 and 0<l<=h<N and g[i][0]>0,'point index')
            edge=Wedge()
            edge.rectangle(mul(K,x),mul(K,y))
            tip=edge.point(0,True)
            if j==103:return tip
            local=SimpleNamespace(L=(0,0,l),disks=d.ranges[i//2])
            wedge=bridge_balls(local,ca,x,y,gain,ca,q,tip,j-101)
            if j==102 and 2*q>Q+hi(l):
                sn0=sn(l,h);c=cs(l,h)
                A=2*q-Q//2;C=2*q-Q-c[1];den=4*A*C
                ratio=max(0,sn0[1]**2-den)
                if ratio<=20000*den:
                    tau=limit_tau(l,h,q,3)
                    amp=up(tau*ceilroot(up(ratio*Q**2,den)),Q)
                    a=(c[0]+tau*sn0[0]//Q,c[1]+up(tau*sn0[1],Q))
                    b=(sn0[0]-up(tau*c[1],Q),sn0[1]-tau*c[0]//Q)
                    p0,p1=project(i,a,b)
                    er=0
                    ew=up(amp*(ceilroot(Q**2-g[i][0]**2)),Q)
                    aux=Wedge()
                    aux.rectangle(mul(K,(p0[0]-er,p0[1]+er)),mul(K,(p1[0]-ew,p1[1]+ew)))
                    if aux.L+aux.R<wedge.L+wedge.R:wedge=aux
            return wedge.point(0)
        def point(key):
            x,y=choose(key)
            need(y>0 or key==0,'strict transverse')
            return clip_shear(x,y if key>0 else -y,t)
        chain_l=[point(k) for k in L[::2]]
        chain_r=[point(k) for k in U[::2]]
        allpts=chain_l+chain_r
        need(all(0<x<4*Q and abs(y)<=2*Q for x,y in allpts),'contacts')
        ranking=[up(q*Q,lo(t)) for q in self.geometry(t)]
        charge=surcharge(Q,allpts,ranking,mode)
        blade([(x,-y) for x,y in chain_l],end,minus,plus,n,L[3:-1:2],-cut,charge)
        blade(chain_r,end,plus,minus,n,U[3:-1:2],cut,charge)
        raise Contradiction

def model56(center=2,spare=0,t0=7):
    need(0<=spare<=4 and center in (2,3) and -60<t0<60,'arm support')
    class Reader(Terminal):
        degree=center
        extra=spare
        zero=t0*D
    plan=((bare(2),bare(center),bare(3)),(3,3),3,(-1,-1),False)
    return Reader,plan

def local56(outer,stream,model):
    reader,p=model
    need(len(outer)==7 and all(l<u for l,u in outer),'nondegenerate region')
    need(outer[-2:]==((-Q,Q),(-Q,Q)),'actual endpoint range')
    from math import prod
    def mass(b):return prod(h-l for l,h in b)
    todo=[outer];size=0;hist=Counter()
    for j,row in enumerate(stream,1):
        need(todo,'surplus data')
        b=todo.pop()
        try:
            op,*info=row.decode('ascii').split()
            v=list(map(int,info))
            need(row==(' '.join([op]+list(map(str,v)))+'\n').encode(),'command syntax')
            if op=='S':
                i,z=v
                need(0<=i<7 and b[i][0]<z<b[i][1],'strict split')
                for y in ((z,b[i][1]),(b[i][0],z)):todo.append(b[:i]+(y,)+b[i+1:])
                hist['split']+=1
            else:
                need(op=='C','operation')
                reader(b,p).leaf(b,p[1],p[2],v)
                hist[str(v[1]) if len(v)>1 else 'empty']+=1;size+=mass(b)
        except Exception as err:raise ValueError(('row',j,b,str(err))) from err
    need(size==mass(outer) and not todo,'gap in parameters')
    print('PASS seven coordinates',outer,'mass',size,'counts',dict(hist),flush=True)
