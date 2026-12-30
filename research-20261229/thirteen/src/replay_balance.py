"""Integer-only, independent checker for the two-arm area argument.

A proof contains two rectangle tilings, and arbitrary common rational
multipliers for the depth cells. It never supplies an upper bound on the
costs. All geometry, terminal subdivisions and all products are replayed.
"""
from replay_parent import lo,hi,up,trig,cap,Q,N,D,R,need
from replay_tri import mul,sn,cs,inv
from functools import cache,lru_cache
from math import isqrt,prod
from itertools import pairwise
from collections import defaultdict,Counter
from hashlib import sha256
from pathlib import Path
from time import monotonic_ns
import json,sys
BASE=10**9
SCALE=10**8

def ceilsqrt(x):
    need(x>=0,'square root')
    return isqrt(x-1)+1 if x else 0

def add(A,B):return A[0]+B[0],A[1]+B[1]
def inverse(A):
    l,h=A
    need(0<l<=h,'reciprocal')
    return Q*Q//h,up(Q*Q,l)
@cache
def tri_lower(a):
    return trig(a,3*N,3)[0]
@cache
def tri_upper(a):
    return trig(a,3*N,3)[1]
@cache
def frame(w0,w1,g):
    need(0<=w0<=w1<=Q and 0<=g<=60*D,'orientation')
    W=w0,w1
    M=isqrt(Q**2-w1**2),ceilsqrt(Q**2-w0**2)
    return cs(g,g),M,mul(W,sn(g,g))
def coordinates(box,bend):
    a,b,_,_=box
    C,M,L=frame(*bend)
    U,V=cs(a,b),sn(a,b)
    return add(mul(U,C),mul(V,L)),mul(V,M)

@lru_cache(200000)
def projection(a,b,z,bend):
    # n_z.J/|J| as a*cos(alpha) + b*sin(alpha).
    # Evaluate in interval form and by correcting cos(alpha-z).
    C,M,L=frame(*bend)
    U,V=cs(a,b),sn(a,b)
    T,S=cs(z,z),sn(z,z)
    A=mul(C,T)
    B=add(mul(M,S),mul(L,T))
    candidates=[mul(A,U)[0]+mul(B,V)[0]]
    if -3*R<=a-z<=b-z<=3*R:
        E=mul((C[0]-Q,C[1]-Q),T)
        F=add(mul((M[0]-Q,M[1]-Q),S),mul(L,T))
        candidates.append(cs(a-z,b-z)[0]+mul(U,E)[0]+mul(V,F)[0])
    if B[0]>=0:
        # For either fixed coefficient of cos, the only possible interior
        # extremum of the lower sinusoid is a maximum.
        candidates.append(min(mul(A,cs(t,t))[0]+mul(B,sn(t,t))[0] for t in (a,b)))
    return max(-Q,*candidates)

@lru_cache(100000)
def growth(a,b,z,bend,j):
    need(0<=a<=b<=N and 0<=j<=3 and -N<=z<=N,'support range')
    d=inv(projection(a,b,z,bend),True)
    # Direct product, total arc, and log-cos maximum with a fixed first turn.
    first=up(tri_upper(a)*cap(j,d),Q)
    axis=inv(mul(cs(z,z),frame(*bend)[0])[0],True)
    best=min(first,cap(3+j,axis))
    if b>a:
        ref=inv(projection(a,a,z,bend),True)
        span=N-ref+a
        if 3*span<(4+j)*a:
            y=up(tri_upper(a)*cap(j,ref),Q)
        elif 3*span>(4+j)*b:
            y=up(tri_upper(b)*cap(j,ref+b-a),Q)
        else:
            y=trig(span,N*(4+j),4+j)[1]
        best=min(best,y)
    return best
@cache
def other_arm(z,bend,k):
    if bend==(0,0,0):
        if z<=0:return cap(k+3,-z)
        # alpha below z contributes at most C_k(z).
        return max(cap(k,z),trig(N+z,N*(k+4),k+4)[1])
    return max(growth(a,a+2*D,z,bend,k) for a in range(0,N,2*D))

def penultimate(j,r,dz,dt,z,t,l):
    """Bound -n_z.P where P is j steps after J and the last step
    reaches depth l in the unit n_t direction."""
    need(j in (1,2) and 0<l and abs(z-t)<=N,'terminal mark')
    c=hi((N-inv(dt,True))//(j+2))
    v=c**j//Q**(j-1)
    limit=Q
    for u in (v,max(4*Q//10,v-7*Q//100),min(Q,v+6*Q//100)):
        if j==1:
            if not u:continue
            den=2*u
            rho=up(u,2)
        else:
            den=4*u-Q
            if den<=0:continue
            rho=up(2*u*u,den)
        chi=Q*Q//den
        # Compensate for the single unit lost in chi even if Jhat.P<0.
        rho+=1
        for k in (2,4,6,8,12,16,24,32,48,64,96):
            b=k*Q//16
            a=b*chi
            L=-Q*dz-b*dt
            square=(Q*Q+b*b)*Q*Q+a*a+2*b*Q*Q*hi(z-t)+2*a*L
            need(square>=0,'tilted normal norm')
            length=ceilsqrt(square)
            h=0
            if length:
                # The support is increasing in length and in the axial dot.
                d=inv(-up((a+L)*Q,length),True)
                h=up(r*length*cap(j,d),Q**3)
            h+=up(b*(rho*r-2*l*Q),Q*Q)
            limit=min(limit,h)
    return max(limit,0)

_extra_math=None
def sector_bounds(box,bend):
    a,b,lam,_=box
    X,Y=coordinates(box,bend)
    C=frame(*bend)[0]
    gain=inverse(C)
    X=mul(X,gain);Y=mul(Y,gain)
    slopes=tuple(i*(Q//16) for i in range(-32,49))
    dot=[Y[0]+z*(X[0] if z>=0 else X[1])//Q for z in slopes]
    square=[up(Q*(Q**2+z*z),C[0]**2) for z in slopes]
    radius=lam*tri_lower(b)//Q
    # Five fixed convex combinations, the uniformly contracted marker,
    # and the two ends of the base (slope 0 is a grid point).
    rows=[[-12*Q]*len(slopes) for _ in range(5)]
    rows.append([radius*y//Q for y in dot])
    rows.append([max(0,x) for x in slopes])
    aa={k*Q//10 for k in range(4,34,2)}|{Q**3//hi((a+b)//6)**2}
    if _extra_math is not None:
        _extra_math.sector(box,aa,slopes,dot,square,rows)
    else:
        for coeff in aa:
            if not Q//5<=coeff<4*Q:continue
            den=4*Q-coeff
            gap=min(den*lam*tri_lower(j)//Q**2-hi(j) for j in (a,b))
            B=coeff*gap//(2*Q)
            if B<0:continue
            G=Q-B*B//coeff
            need(G>=0,'gap multiplier')
            for e in range(5):
                row=rows[e]
                nu=e*coeff+2*(4-e)*Q
                T=e*Q+up((4-e)**2*Q**2,4*coeff)
                condition=4*B*B*(4*e*coeff+(4-e)**2*Q)*Q
                n2=nu*nu
                for i,(d,k) in enumerate(zip(dot,square)):
                    radial=up(T*k,Q)
                    # The unconstrained maximizer in the second multiplier
                    # must be nonnegative. Otherwise substitute B itself.
                    if d>=0 or condition*k>=coeff*n2*d*d:
                        radial-=n2*d*d//(16*coeff*Q**2)
                    need(radial>=0,'dual quadratic')
                    center=(4+e)*slopes[i]//4+nu*B*d//(4*coeff*Q)
                    val=(center-ceilsqrt(G*radial))*Q//den
                    if val>row[i]:row[i]=val
    # Certify each sector with one underlying point throughout. The
    # same point may be replaced only at a sector boundary.
    limits={}
    for i,(f,g) in enumerate(pairwise(slopes)):
        pairs=[(r[i],r[i+1]) for r in rows]
        L=max(range(len(rows)),key=lambda s:pairs[s][0])
        H=max(range(len(rows)),key=lambda s:pairs[s][1])
        n=1 if L==H else 16
        for j in range(n):
            u=f+(g-f)*j//n;v=f+(g-f)*(j+1)//n
            m,r=pairs[L] if n==1 else max(pairs,key=lambda t:t[0]*(2*g-u-v)+t[1]*(u+v-2*f))
            for z in (u,v):
                k=(m*(g-z)+r*(z-f))//(g-f)
                limits[z]=min(limits.get(z,k),k)
    limits[slopes[0]]=min(0,limits[slopes[0]])
    limits[slopes[-1]]=min(slopes[-1],limits[slopes[-1]])
    return list(limits.items())
def sheared_chain(box,bend,t):
    possible=[(Q,0),(0,0)]
    if not box[2]:return possible
    slabs=sector_bounds(box,bend)
    lines=[]
    for a,b in slabs:
        while len(lines)>1:
            (c,d),(e,f)=lines[-2:]
            if (b-f)*(e-c)>(f-d)*(a-e):break
            lines.pop()
        lines.append((a,b))
    tl,th=mul(sn(t,t),inverse(cs(t,t)))
    for (a,b),(c,d) in pairwise(lines):
        x=Q*(d-b)//(c-a)
        if not 0<=x<=Q:continue
        y=min(h-up(z*x,Q) for z,h in slabs)
        if y<=80:continue
        need(all(z*x+y*Q<=h*Q for z,h in slabs),'inner halfplane')
        r=y-80
        if th>0:r=min(r,(Q-10)*Q*y//(Q*x+th*y))
        if r<=0:continue
        # Invert the shear and check inclusion in the triangle on the base.
        s=min(Q-1,Q+r*((x-Q)*Q+y*tl)//(y*Q))
        if s<0 or s*y*Q<r*(x*Q+y*th):continue
        need(s*y*Q<=Q*Q*y+r*((x-Q)*Q+y*tl) and r<y,'shear')
        possible.append((s,r))
    unique={}
    for x,y in possible:unique[x]=max(unique.get(x,y),y)
    chain=[]
    for x in sorted(unique,reverse=True):
        y=unique[x]
        while len(chain)>1:
            (a,b),(c,d)=chain[-2:]
            if (d-b)*(c-x)>(y-d)*(a-c):break
            chain.pop()
        chain.append((x,y))
    return chain
def segments(chain,l,r):
    data=[]
    for (a,b),(x,y) in pairwise(chain):
        need(0<=x<a<=Q,'heights')
        p=y+(y-b)*(x+l)//(a-x)
        q=y+(y-b)*(x+r)//(a-x)
        if x:
            ratio=up(x*x*(Q+l),Q*(x+l))
            J=max(0,Q-up(ratio*ratio,Q))
            need((Q-J)*(x+l)**2*Q**3>=x**4*(Q+l)**2,'area weight')
        else:J=Q
        data.append((p,q,J))
    return data

def grid(c,n,h):
    need(0<c<Q and 2<=n<=512 and 1<=h<=min(n,16),'integration parameters')
    def V(x):return x*x*(6*Q**2+8*Q*x+3*x*x)
    def F(x):return x**3*(10*Q**2+10*Q*x+3*x*x)
    output=[];scale=[0]*h
    for j in range(n):
        a=c*j//n;b=c*(j+1)//n
        diff=F(b)-F(a)
        u=up((diff-5*(b-a)*V(a))*BASE,5*(b-a)*Q**4)
        v=up((5*(b-a)*V(b)-diff)*BASE,5*(b-a)*Q**4)
        need(u>=0 and v>=0,'positive chord quadrature')
        output.append((a,b,u,v,j*h//n))
        scale[j*h//n]+=u+v
    output.append((c,c,0,0,-1))
    need(all(w>0 for w in scale),'nonempty slices')
    return output,scale
@lru_cache(65536)
def coeff(v,J):
    C=isqrt(Q*Q*v//(v+J))
    R=isqrt(Q*J*J//(v+J))
    need(0<=C<=Q and R>=0 and C*C*J+R*R*Q<=J*Q**2,'minorant')
    return Q-C,R
def score(E,F,data,v):
    A=Q*E;B=0;H=Q*F;K=0
    a=b=0
    for x,y,w in reversed(data):
        p=x-E;q=y-F
        if p<0 or q<0:continue
        need(p>=a and q>=b,'order in an entire depth slice')
        if p!=a or q!=b:
            c,r=coeff(v,w)
            A+=(p-a)*c;B+=(p-a)*r
            H+=(q-b)*c;K+=(q-b)*r
            a,b=p,q
    return A,B,H,K
class Ledger:
    def __init__(self,bend,t,k,extra,core,delta,c,n,h,ng,params):
        self.t=t;self.k=k;self.bend=bend
        self.ng=ng;self.extra=extra
        self.parts,self.weights=grid(c,n,h)
        self.params=params;self.c=c
        need(k in (2,3) and core in (2,3) and extra in (0,1,2),'two-arm case')
        need(1<=ng<=16 and 2<=delta<=10 and abs(t)<=45*D,'support mesh')
        need(len(params)==n+1 and all(0<v<=100*Q and z>=0 for v,z in params),'area multipliers')
        C,M,L=frame(*bend)
        self.axis=C[0]*lo(t)//Q
        self.min_depth=-up(Q*Q,self.axis)
        self.core=up(Q*cap(core,inv(self.axis,True)),self.axis)
        self.axes=[]
        for f in range(2*D,168*D,D*delta):
            z=t-f
            if abs(z)>N:continue
            sinphi=sn(f,f)
            # The signed error of a slope at an actual vertex must
            # also cover positive heights (negative terminal depths).
            ds=mul(mul(cs(z,z),cs(t,t)),inverse(sinphi))
            pad=up((ds[1]-ds[0])*(-self.min_depth),Q)
            mult=up(hi(t)*Q**2,sinphi[0]*C[0])
            s=inv(mul(C,cs(z,z))[0],True)
            common=max(cap(core,s),other_arm(-z,bend,5-k))
            self.axes.append((z,ds[0],mult,pad,common))
        need(self.axes,'support directions')
    def profile(self,box):
        a,b,lam,u=box
        k=self.k;t=self.t;bend=self.bend
        r=up(tri_upper(a)*u,Q)
        poly=sheared_chain(box,bend,t)
        marks=[segments(poly,l,h) for l,h,*_ in self.parts]
        def ordinary(z,j):return up(u*growth(a,b,z,bend,j),Q)
        depths=[up(ordinary(t,j)*Q,self.axis) for j in range(k+1)]
        cap_end=depths[-1];d0=projection(a,b,t,bend)
        tab=[]
        for z,d,f,pad,common in self.axes:
            base=up(f*max(common,ordinary(z,k-2)),Q)
            pre=up(f*ordinary(z,k-1),Q)
            terminal=up(f*ordinary(z,k),Q)+pad
            tab.append((d,terminal,pre,base,z,f,projection(a,b,z,bend)))
        ticks=[self.min_depth,cap_end]
        if cap_end>self.c:
            ticks.extend(cap_end-(cap_end-self.c)*j*j//(self.ng*self.ng) for j in range(1,self.ng+1))
        ticks=sorted(set(ticks))
        need(ticks[0]==self.min_depth and ticks[-1]==cap_end,'terminal gate range')
        if _extra_math is not None:
            return _extra_math.terminal(self,depths,r,d0,ticks,tab,marks)
        results=[]
        for L,H in pairwise(ticks):
            el=L*self.axis//Q
            improve=self.extra!=1 and el>0
            ranks=depths[:-1]+[H]+[self.core]*3
            if improve:
                ranks[k-1]=min(ranks[k-1],up(Q*penultimate(k-1,r,d0,d0,t,t,el),self.axis))
            if self.extra==1:ranks.append(depths[k-1])
            if self.extra==2:ranks.append(H)
            # When two tips share a parent, the lower bound applies only
            # to their maximum, and the upper bound applies to both.
            l=self.min_depth if self.extra==2 else L
            all_lines=[]
            for d,end,pre,base,z,f,w in tab:
                bound=min(e+up((d-v)*(H if d>=v else l),Q) for v,e,*_ in tab)
                base=max(base,bound)
                if improve and pre>base:
                    pre=min(pre,up(f*penultimate(k-1,r,w,d0,z,t,el),Q))
                all_lines.append((max(base,pre),d))
            accum=[[0,0,0] for _ in self.weights]
            for (lo0,hi0,p,q,h),data,(v,z) in zip(self.parts,marks,self.params,strict=True):
                e,d=min(all_lines,key=lambda pair:2*Q*pair[0]-pair[1]*(lo0+hi0))
                E=e-d*lo0//Q;F=e-d*hi0//Q
                A,B,C,G=score(E,F,data,v)
                if h<0:
                    tailx=up(A*SCALE,Q**2)
                    taily=B*SCALE//Q**2
                    continue
                s=accum[h]
                for x,y,w in ((A,B,p),(C,G,q)):
                    X=up(x*z*SCALE,Q**2*BASE)
                    Y=y*z*SCALE//(Q**2*BASE)
                    s[0]+=w*X;s[1]+=w*Y;s[2]+=w*(X*X+Y*Y)
            row=[tailx,taily,*sorted(ranks,reverse=True)[:3]]
            for (x,y,m),W in zip(accum,self.weights):
                A=up(x,W);B=y//W
                low=min(A*A,(A-1)**2)
                sq=up(m,W)-low-B*B
                need(sq>=0,'deviation of the score')
                row.extend((A,B,ceilsqrt(sq)))
            results.append(tuple(row))
        return results


def verify_tiling(domain,rectangles):
    L,H,P,W=domain
    need(0<=L<H<=N and 0<=P<W<=Q,'arm domain')
    events=defaultdict(list)
    need(rectangles,'no profile rectangles')
    for i,(a,b,u,v) in enumerate(rectangles):
        need(L<=a<b<=H and P<=u<v<=W,'contained closed rectangle')
        events[a].append((i,u,v,1))
        events[b].append((i,u,v,-1))
    live={};prior=L
    for j in sorted(events):
        if prior<j:
            r=P
            for lo0,hi0 in sorted(live.values()):
                need(lo0==r,'overlap or gap in radial partition')
                r=hi0
            need(r==W,'end of radial partition')
        for i,u,v,kind in events[j]:
            if kind==1:live[i]=(u,v)
            else:need(live.pop(i,None)==(u,v),'retired at wrong edge')
        prior=j
    need(not live and prior==H,'end of angular partition')

def upper_shape(row,c):
    # Absolute values also cover the case where one side of a section
    # has a negative signed height bound.
    a,b,x,y,z,*bands=row
    need(b>=0 and x>=y>=z,'last cap and ordered depths')
    out=[abs(a),b,max(x,c),max(y,c),max(z,c)]
    for j in range(0,len(bands),3):
        u,v,d=bands[j:j+3]
        need(v>=0 and d>=0,'band signs')
        out.extend((1+abs(u-1),v,d))
    return tuple(out)
class ProductNode:
    __slots__=('top','size','span','children')
    def __init__(self,pts,weights):
        self.size=len(pts)
        self.children=None
        n=len(weights)
        coeff=[15,18,620,620,620]+[p//n for _ in weights for p in (75,90,16)]
        upper=[];spread=[]
        for i,values in enumerate(zip(*pts,strict=True)):
            a,b=min(values),max(values)
            islow=i==1 or (i>=6 and i%3==0)
            upper.append(a if islow else b)
            spread.append((coeff[i]*(b-a),i))
        self.top=tuple(upper)
        self.span,ax=max(spread)
        if self.span:
            m=len(pts)//2
            pts.sort(key=lambda r:r[ax])
            self.children=ProductNode(pts[:m],weights),ProductNode(pts[m:],weights)
def comparison(a,b,c,weights):
    # Each component except a lower bound on Y is monotone increasing.
    x=a[0]+b[0]
    y=a[1]+b[1]
    f=up(BASE*x*x,x*x+y*y) if y else BASE
    u,v,w=sorted(a[2:5]+b[2:5],reverse=True)[:3]
    T=(Q+u)*(Q+v)*(Q+w)*(u+v+w-Q)-(Q+c)**3*(3*c-Q)
    out=up(T*f,Q**4)
    j=5
    for scale in weights:
        X,Y,Z=a[j]+b[j],a[j+1]+b[j+1],a[j+2]+b[j+2]
        L=X*X+Z*Z
        out+=up(scale*L,L+Y*Y)
        j+=3
    return out
def check_products(L,R,c,weights):
    A,B=ProductNode(L,weights),ProductNode(R,weights)
    todo=[(A,B)]
    maximum=number=covered=0
    while todo:
        u,v=todo.pop()
        m=comparison(u.top,v.top,c,weights)
        if m<BASE:
            covered+=u.size*v.size
            maximum=max(m,maximum);number+=1
            continue
        need(u.span or v.span,('pair cost',m,u.top,v.top))
        if u.span>=v.span:
            for item in u.children:todo.append((item,v))
        else:
            for item in v.children:todo.append((u,item))
    need(covered==len(L)*len(R),'uncovered terminal profile')
    return covered,number,maximum

def integer_array(z,n):
    need(type(z) is list and len(z)==n and all(type(t)is int for t in z),'integer array')
    return tuple(z)
def impossible(_):raise ValueError('bad number')
def load_file(path):
    raw=Path(path).read_bytes()
    need(raw.endswith(b'\n'),'final newline')
    d=json.loads(raw,parse_float=impossible,parse_constant=impossible)
    need(raw==json.dumps(d,sort_keys=True,separators=(',',':')).encode()+b'\n','canonical JSON')
    need(set(d)=={'bounds','controls','parameters','left','right'},'certificate fields')
    domains=[integer_array(x,4) for x in d['bounds']]
    need(len(domains)==2,'two sides')
    args=integer_array(d['parameters'],12)
    x,y,g,t,c,h,j,n,ng,core,E,F=args
    data=[integer_array(row,2) for row in d['controls']]
    boxes=[[integer_array(r,4) for r in d[key]] for key in ('left','right')]
    for land,part in zip(domains,boxes):verify_tiling(land,part)
    return sha256(raw).hexdigest(),domains,args,data,boxes
def replay(path,expected=None,limit=None):
    st=monotonic_ns()
    digest,domains,args,data,boxes=load_file(path)
    x,y,g,t,c,h,j,n,ng,core,E,F=args
    if expected is not None:
        need((domains,args)==expected,'theorem scope')
    print('loaded',path,digest,domains,args,flush=True)
    bend=x,y,g*D
    records=[]
    for i,(extra,arm) in enumerate(zip((E,F),boxes)):
        rule=Ledger(bend,(2*i-1)*t*D,2+i,extra,core,j,c,n,h,ng,data)
        out=[]
        for z,box in enumerate(arm):
            if limit and z>=limit:break
            for row in rule.profile(box):out.append(upper_shape(row,c))
            if (z+1)%200==0:print('verified',i,z+1,'of',len(arm),'ms',(monotonic_ns()-st)//10**6,flush=True)
        print('side',i,'profiles',len(out),flush=True)
        records.append(out)
    if limit:
        print('sample only',limit);return
    result=check_products(*records,c,rule.weights)
    print('PASS balance',sum(map(len,boxes)),'rectangles',result,'ms',(monotonic_ns()-st)//10**6,flush=True)
    return result
if __name__=='__main__':
    for path in sys.argv[1:]:replay(path)

