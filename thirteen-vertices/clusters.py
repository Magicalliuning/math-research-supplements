"""Angular clusters for general disjoint branch caps (exterior depths supplied)."""
from centralcap import *
from functools import lru_cache


@lru_cache(maxsize=50000)
def group_row(kseq,widths,i,p,shift=0):
    d=[0]*len(kseq)
    a,b,c,e=p
    d[i-1]=max(abs(a+shift),abs(b+shift))
    d[i]=max(abs(c-shift),abs(e-shift))
    for j in range(i-2,-1,-1):d[j]=d[j+1]+widths[j]
    for j in range(i+1,len(kseq)):d[j]=d[j-1]+widths[j-1]
    return tuple(C(k,t) for k,t in zip(kseq,d)),tuple(max(0,lo(t)) for t in d)


def group_rows(k,box,modes):
    widths=tuple(u for l,u in box)
    ans=[]
    for i in range(1,len(k)):
        for mode in (('start',)+modes if i==1 else modes):
            p=normal(box,i,mode)
            c,h=group_row(k,widths,i,p)
            ans.append((i,p,c,h,mode))
    return ans


def reach(n,c):
    return max(up(v,z) for v,z in zip(n,c))


def lower_upper(box,K,axes):
    m=len(box)
    mult=[hi(l) for l,u in box]
    a=[V]+[0]*m
    b=[V]
    for c in mult:b.append(up(b[-1],c))
    outside_coeff=[outside(K[j],sum(u for l,u in box[j:])) for j in range(m)]
    for iteration in range(4):
        old=a+b
        for j in range(m-1,-1,-1):
            if a[j+1]:a[j]=max(a[j],a[j+1]*V//mult[j])
        if a[0]>V:return None
        for j in range(m):
            b[j+1]=min(b[j+1],up(b[j],mult[j]))
        if K[-1]<=4:b[-1]=min(b[-1],reach(b,outside_coeff))
        for i,p,c,h,mode in axes:
            n=[up(x,y) for x,y in zip(b,c)]
            d=max(n)
            pos=max(dn(x,y) for x,y in zip(a,h))
            if 3*d<pos:return None
            j=n.index(d)
            second=max(n[:j]+n[j+1:])
            if K[j]==0 and d+2*second<pos:return None
            if 3*second<pos and c[j]:
                a[j]=max(a[j],pos*V//(3*c[j]))
            for x,hx in enumerate(h):
                if hx and 3*c[x]<hx:
                    q=3*(second if x==j else d)
                    if q*V<b[x]*hx:b[x]=ceildiv(q*V,hx)
        if any(x>y for x,y in zip(a,b)):return None
        if old==a+b:break
    return a,b


def lines(k,widths,n,i,p,H,phi_list):
    pos=[];neg=[]
    for phi in phi_list:
        co=lo(phi);si=lo(RIGHT-phi)
        for group,shift in [(pos,-phi),(neg,phi)]:
            c,_=group_row(k,widths,i,p,shift)
            M=reach(n,c)
            group.append((ceildiv(M*V,si),co*V//hi(RIGHT-phi)))
    return pos,neg


def integral_width(a,H,w,pos,neg,parts=1):
    # Optimize upper support lines separately on equal subintervals.
    if w<=0:return False
    if 3*a<=H:return True
    # Tighter possible negative cap from intersection of two lines.
    for _ in range(3):
        x=min(pos,key=lambda z:z[0]*V-z[1]*a)
        y=min(neg,key=lambda z:z[0]*V-z[1]*a)
        A=x[0]+y[0];B=x[1]+y[1]
        if A*V>=B*a:break
        a=ceildiv(A*V,B)
    if 3*a<=H:return True
    m=3*parts
    d=H*m
    last=H*parts
    total=0
    def U(x):return 6*d*x*x+4*x*x*x
    def T(x):return 4*d*x**3+3*x**4
    for i in range(1,parts+1):
        u=H*(parts-i)+3*i*a
        # Integral with factor 12*d^3; width lines M/dimension - slope*scaled x/m
        f=(U(u)-U(last))*m
        g=T(u)-T(last)
        r=min(pos,key=lambda z:z[0]*V*f-z[1]*g)
        s=min(neg,key=lambda z:z[0]*V*f-z[1]*g)
        A=V*(r[0]+s[0]);B=r[1]+s[1]
        E=max(A*m,B*u)
        total+=E*(f//m)-B*g
        last=u
    return 27*total<32*H*w*m*d**3


def test_cap(box,K,modes=('end','half','back','two',32),phi_list=(20,30,40,50,60,70),parts=1):
    widths=tuple(u for l,u in box)
    axes=group_rows(K,box,modes)
    bounds=lower_upper(box,K,axes)
    if not bounds:return 'radial'
    low,high=bounds
    norms=[normalize(box,low,high,i) for i in range(len(K))]
    for i,p,c,h,mode in axes:
        n=norms[i]
        if not n or isinstance(mode,int):continue
        a=reach(n,c);H=h[i]
        if H<=0 or 2*a>H:continue
        w=tan(p[0])+tan(p[2])
        if not w:continue
        pos,neg=lines(K,widths,n,i,p,H,[x*D for x in phi_list])
        if integral_width(a,H,w,pos,neg,parts):return 'tail'
    return 'open'


if __name__=='__main__':
    from itertools import product
    for m,step in [(1,1),(2,4),(3,10),(4,15)]:
        K=tuple(range(4-m,4))+(4,)
        st=Counter();o=[]
        for data in product(range(0,81,step),repeat=m):
            box=tuple((x*D,x*D) for x in data)
            status=test_cap(box,K,parts=2)
            st[status]+=1
            if status=='open':o.append(data)
        print(m,st,o[:4],o[len(o)//2:len(o)//2+4],o[-3:],flush=True)
        if o:print([(min(z),max(z)) for z in zip(*o)],flush=True)
