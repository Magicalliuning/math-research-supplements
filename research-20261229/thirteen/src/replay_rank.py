"""Integer-only check of the top-three cost for bilateral chord fans.

The negative depth cap of each original vertex is ordered *before* splitting
into cells. The far-section surcharge must use the same height and cutoff in
every cell of this projection.
"""
from replay_rotor import *
def surcharge(root_height,pts,bounds,mode):
    if not mode:return None
    need(1<=mode<=4 and len(bounds)>=3 and min(bounds)>=0,'tail data')
    h=max(root_height,max(x for x,y in pts))
    a,b,d=sorted(bounds,reverse=True)[:3]
    c=max(up(h,3),(0,d,up(b+d,2),b)[mode-1])
    a,b,d=(max(v,c) for v in (a,b,d))
    T=up((h+a)*(h+b)*(h+d)*(a+b+d-h),(h+c)**2)-(h+c)*(3*c-h)
    need(T>=0 and 3*c>=h>0,'tail cost')
    return 3*c,9*T

def twin(l,h,q):
    v=required(l,h,q)
    x=cs(l,h);y=sn(l,h)
    height=x[0]+v*y[0]//Q,x[1]+up(v*y[1],Q)
    edge=y[0]-up(v*x[1],Q),y[1]-v*x[0]//Q
    den=4*q*(q-x[1])
    err=up(v*ceilroot(up(max(0,y[1]**2-den)*Q**2,den)),Q)
    return height,edge,err

def addrange(a,b):
    return a[0]+b[0],a[1]+b[1]
def root_range(s,t):
    need(0<=s<=t<=2*Q,'square root interval')
    return max(0,ceilroot(s*Q//2)-1),min(Q,ceilroot(up(t*Q,2)))

class Ranked(Rotor):
    duplicated=False
    def leaf(self,box,steps,skip,w):
        self.strips=None
        if len(w)>=12 and len(w)%6==0 and w[-5]==99:
            need((540<w[-11]<572 or 600<w[-11]<632) and w[-6]==w[-12],'bilateral fan record')
            self.strips=w[-4:];w=w[:-6]
        BranchCheck.leaf(self,box,steps,skip,w)
    def use(self,idx,t,n,cut,encoded):
        if idx<9:return super().use(idx,t,n,cut,encoded)
        need(self.strips is not None and self.steps==(2,2) and -78*D<t<78*D,'ranked contacts')
        d,B=self.shape,self.B
        need(max(B[1])<INF,'arm ratios')
        inclined=idx>600
        if inclined:
            mode,iota=divmod(encoded,10000)
            need(0<iota<60*D and mode>0,'inward tilt')
            mask=idx-600
            l,r=d.bend
            m=root_range(Q+l,Q+r);w=root_range(Q-r,Q-l)
            ac=cs(iota,iota);ss=sn(iota,iota)
            gain=Q*Q//ac[1],up(Q*Q,ac[0])
            g={0:m,2:m}
        else:
            mode,code=divmod(encoded,100);a,b=divmod(code,10)
            mask=idx-540;ac=(Q,Q);ss=(0,0);gain=(Q,Q);w=(0,0)
            g={0:yaw(b,a,d.bend),2:yaw(a,b,d.bend)}
        need(0<mask<32,'arm selection')
        def project(i,x,y):
            return addrange(mul(x,ac),mul(mul(y,w),ss)),mul(y,g[i])
        axes={i:project(i,cs(d.L[i],d.U[i]),sn(d.L[i],d.U[i])) for i in (0,2)}
        def distance(i,z,exact=False):
            if i==1:return inv(mul(cs(z,z),ac)[0],True) if inclined else abs(z)
            x,y=axes[i];r=z if i else -z
            ans=inv(mul(cs(r,r),x)[0]+mul(sn(r,r),y)[0],True)
            if not inclined and exact and (b==0 if i else a==0):
                ans=min(ans,max(abs(d.L[i]-r),abs(d.U[i]-r)))
            return ans
        def S(z):
            return max(up(B[1][j]*d.H[j](distance(j,z,True)),ac[0]) for j in range(3))
        end,p,mns=wing_lines(S,t,n)
        pts=[]
        for k in range(5):
            if not (mask>>k&1):continue
            if k==2:
                pts.append((Q,0))
                continue
            i=2 if k>2 else 0
            s=1 if i else -1
            l,h=d.L[i],d.U[i]
            need(0<l<=h<N and B[i][1]<INF and g[i][0]>0,'projection ratios')
            q=Q*Q//B[i][1]
            need(0<q<=Q,'positive arm')
            if k in (0,4):x,y=axes[i]
            else:
                u,v,e=twin(l,h,q)
                x,y=project(i,u,v)
                if inclined:
                    ax=up(up(e*m[1],Q)*ss[1],Q);by=up(e*w[1],Q)
                else:ax=0;by=up(e*ceilroot(Q**2-g[i][0]**2),Q)
                x=(x[0]-ax,x[1]+ax);y=(y[0]-by,y[1]+by)
            factor=mul(gain,(q,q))
            h0,delta=wing_point(mul(factor,x),mul(factor,y),s*t)
            pts.append((h0,s*delta))
        def rank(i,depth):
            u=B[1][i]*cap(depth,distance(i,t))
            return up(up(u,ac[0])*Q,lo(t)) if inclined else up(u,lo(t))
        bounds=[rank(1,2)]*3
        high=[]
        for i,k in ((0,3),(2,4)):
            high.append(rank(i,k))
            bounds.extend([rank(i,k-1)]*3)
        bounds.extend(high)
        if self.duplicated:bounds.append(max(high))
        charge=surcharge(Q,pts,bounds,mode)
        both_sides(pts,end,p,mns,n,cut,self.strips,charge)
        raise Contradiction

def ranked_rule(name):
    need(name in ('oblique3','oblique19'),'ranked profile')
    class Reader(Ranked):
        duplicated=name=='oblique19'
    plan=((bare(3),bare(2),bare(4)),(2,2),3,(-1,-1),True)
    return (plan,None,None),Reader,()
if __name__=='__main__':
    for token in sys.argv[1:]:
        with open('proof/'+token+'.cert','rb') as stream:replay(token,stream,*ranked_rule(token))
