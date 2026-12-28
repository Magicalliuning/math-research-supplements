"""Standalone rigorous checker for the complete parameter interval [0,1/2].
Input consists only of integer coefficients.  No optimizer, sampling or float.
Each root is enclosed by two rationals, or the inequality is squared exactly.
"""
import json
from pathlib import Path
from fractions import Fraction as Q
from math import isqrt
from copy import deepcopy

B=100000000
P=10**14
one=Q(1)
fifth=Q(1,5)
H=2*fifth
W=Q(7,20)
top=Q(13,50)

def require(ok,why):
    if not ok: raise ValueError(why)

def lo(q):
    return Q(isqrt(q.numerator*P*P//q.denominator),P)

def hi(q):
    return lo(q)+Q(1,P)

def tree(a):
    if type(a)==int: return True
    return type(a)==list and all(map(tree,a))

def quad_min(A,B,C,l,h):
    L=lo(l); U=hi(h)
    F=lambda s: A*s*s+B*s+C
    T=[F(L),F(U)]
    if A>0 and L < -B/(2*A) < U: T.append(F(-B/(2*A)))
    return min(T)

def arc_is_safe(a0,a1,l,h,w):
    # Distances for the rising branch at the opposite two heights.
    # First alternative has increasing minimum over a in [0,1/2], u in [0,.26].
    if w*w<=a0*(Q(1,10)+Q(3,10)*a0+(2-3*a0)*l/4): return True
    # Alternative D-w*s >= a*(1-s)^2. It is decreasing in a.
    return quad_min((1-3*a1)/2,2*a1-w,(1-7*a1)/10,l,h)>=0

def check_width(a0,a1,arcs):
    pos=Q(0)
    for l,h,w in arcs:
        require(pos==l<h<=top and 0<w<=W,'width partition')
        for j in range(26):
            x=max(l,Q(j,100)); z=min(h,Q(j+1,100))
            if x<z:require(arc_is_safe(a0,a1,x,z,w),'unsafe rising branch')
        pos=h
    require(pos==top,'missing tail')

def tail_table(b0,b1,R,arcs):
    # b is a on the negative tail, 1-a on the positive tail.
    # T(b) is the maximum squared radius on that tail.
    Tmax=fifth+(H-R)/b0 if b0 else fifth
    Tmin=fifth+(H-R)/b1
    require((b0 or R==H) and 0<Tmin<=Tmax<=top,'radius bound')
    removed=2*b0*Tmin*lo(Tmin)
    attainable=[(l,min(h,Tmax),w) for l,h,w in arcs if l<Tmax]
    def cap(X,Y):
        # Partner coordinate after sign change, in [X,Y].
        if Y<0:return Q(0)
        # Need b*s² - 2*w*s <= H+b/5-2*x <= b*s² + 2*w*s.
        # Take necessary inequalities using interval endpoints independently.
        min_rhs=H+fifth*b0-2*Y
        max_rhs=H+fifth*b1-2*X
        tot=Q(0)
        for l,h,w in attainable:
            L=Q(0); U=one
            if min_rhs>0:
                L=(lo(w*w+b1*min_rhs)-w)/b1
            if b0:
                disc=w*w+b0*max_rhs
                if disc<0:continue
                d=hi(disc)
                L=max(L,(w-d)/b0)
                U=(w+d)/b0
            else:
                L=max(L,-max_rhs/(2*w))
            L=max(L,Q(0))
            if U<L:continue
            width=min(h,U*U)-max(l,L*L)
            if width>0:tot+=b1*width/w
        return tot
    return cap,removed

def verify(j,row):
    require(set(row)=={'al','ah','r','M','N','width','base','tri'} and
            all(map(tree,row.values())),'integer record')
    a0,a1,R,c=(Q(row[k],B) for k in ('al','ah','r','base'))
    require(a0==Q(j,100) and a1==Q(j+1,100),'parameter partition')
    require(Q(3,8)<=R<=H and R>=H-Q(4,5)*a0,'core endpoints')
    if R==Q(3,8):
        # Jensen for sqrt(1/5 + (1/40)/a), see proof.
        require(fifth+H/(1-a1)<=1,'central radius')
    else:
        require(lo(fifth+(H-R)/a1)+lo(fifth+(H-R)/(1-a0))>=hi(fifth+H/(1-a1)),
                'central triangle')
    arcs=[tuple(Q(x,B) for x in t) for t in row['width']]
    check_width(a0,a1,arcs)
    plus,mp=tail_table(1-a1,1-a0,R,arcs)
    minus,mm=tail_table(a0,a1,R,[(Q(0),top,W)])
    M=row['M']; N=row['N']
    require(0<M<=250 and 0<N<=400 and c>0,'grid')
    hat=[c]*(2*M+1)
    total=2*R*c
    for i,k,l,num in row['tri']:
        require(i+k+l==0 and -M<i<=k<=l<M and num>0,'balanced hats')
        for u in (i,k,l):hat[u+M]+=Q(num,B)
        total+=3*R*Q(num,B)/M
    margin=total+R*c/4+mp+mm-Q(2,3)
    require(margin>0,'insufficient reserve')
    slack=one
    for i in range(2*M):
        for k in range(N):
            x=R*(Q(i*N+k,M*N)-1)
            y=x+R/(M*N)
            partner=plus(-y,-x)+minus(x,y)
            for p,t in ((x,k),(y,k+1)):
                demand=partner+((N-t)*hat[i]+t*hat[i+1])/N
                bound=fifth+min((H+p)/a1,(H-p)/(1-a0))
                slack=min(slack,bound-demand*demand)
                require(demand>=0 and demand*demand<=bound,'core density')
    return margin,slack

def changes(rows):
    cases=[
     (0,lambda r:r.update(ah=999999)),(42,lambda r:r.update(base=0)),
     (36,lambda r:r['tri'][0].__setitem__(2,0)),
     (24,lambda r:r.update(tri=[])),(4,lambda r:r.update(base=B)),
     (20,lambda r:r['width'][0].__setitem__(2,35000000)),
     (44,lambda r:r['width'][-1].__setitem__(1,24000000)),
     (35,lambda r:r['tri'][0].__setitem__(3,-317)),
     (46,lambda r:r.update(r=40000000)),(0,lambda r:r.update(M=True))]
    for j,edit in cases:
        r=deepcopy(rows[j])
        edit(r)
        try: verify(j,r)
        except ValueError:continue
        raise ValueError(('mutation accepted',j))
    return len(cases)

if __name__=='__main__':
    rows=[json.loads(line) for line in Path(__file__).with_name('lens.jsonl').read_text().splitlines()]
    require(len(rows)==50,'coverage')
    margins=[];slacks=[]
    for j,r in enumerate(rows):
        m,s=verify(j,r)
        print(j,'hats',len(r['tri']),'mass_margin_ppb',int(10**9*m),'squared_slack_ppb',int(10**9*s))
        margins.append(m);slacks.append(s)
    print('PASS intervals',len(rows),'microcells',sum(2*r['M']*r['N'] for r in rows),
          'hats',sum(len(r['tri']) for r in rows),'mutations rejected',changes(rows))
    print('min mass margin x 10^9 >=',int(10**9*min(margins)))
    print('min squared slack x 10^9 >=',int(10**9*min(slacks)))
