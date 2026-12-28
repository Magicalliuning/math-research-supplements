"""Continuous tilted cap test, rational arithmetic."""
from clusters import *


def projection_envelope(K,widths,n,i,p,phis=(10,20,30,40,50,60,70,80)):
    A=[(n[0],0)]
    B=[(n[0],0)]
    l,u=p[:2]
    for q in phis:
        v=q*D
        for sign,lines in ((-1,A),(1,B)):
            ang=max(abs(l+sign*v),abs(u+sign*v))
            if ang>RIGHT:continue
            c,_=group_row(K,widths,i,p,sign*v)
            T=reach(n,c)
            lines.append((ceildiv(hi(l)*T,lo(RIGHT-v)),lo(u)*lo(ang)//hi(RIGHT-v)))
    return tuple(A),tuple(B)


def f_int(x):return x*x*(6*V*V+8*V*x+3*x*x)


def tailmix(a,b,w,plus,minus,steps):
    if not 0<b<V or w<=0:return False
    if 3*a<V:return True
    if 3*a<=b:return False
    target=(V-b)*(3*V+b)**3
    running=0
    x=b//3
    P=w*V
    while x<a:
        y=min(a,x+ceildiv(a-b//3,steps))
        U=max(0,ceildiv(min(u*V-v*x for u,v in plus),V+x))
        L=max(0,ceildiv(min(u*V-v*x for u,v in minus),V+x))
        A=max(0,P-(V-b)*U)
        B=P+(V-b)*L
        running+=ceildiv(27*(f_int(y)-f_int(x))*(B*B-A*A),B*B)
        if running>=target:return False
        x=y
    return True


def condition(box,K,modes=('end','half','two','back',12,15,18,20,23,25,28,30,32),steps=12,parts=1):
    widths=tuple(u for l,u in box)
    axes=group_rows(K,box,modes)
    bounds=lower_upper(box,K,axes)
    if not bounds:return 'radial'
    low,high=bounds
    norms=[normalize(box,low,high,i) for i in range(len(K))]
    for i,p,c,h,mode in axes:
        n=norms[i]
        if n and not isinstance(mode,int):
            a=reach(n,c);H=h[i]
            if H and 2*a<=H:
                w=tan(p[0])+tan(p[2])
                if w and integral_width(a,H,w,*lines(K,widths,n,i,p,H,[D*q for q in (15,25,35,45,55,65,75)]),parts):
                    return 'tail'
        l,u=box[i-1]
        n=norms[i-1]
        if not n or not p[0] or p[1]>=RIGHT or (isinstance(mode,int) and mode*D>l):continue
        H=h[i-1]
        d=[up(v,z) for v,z in zip(n,c)]
        a=max(d)
        if not H or 2*a>H:continue
        ratio=low[i]*V//high[i-1]
        if max(d[:i]+d[i+1:])*3<H and c[i]:
            ratio=max(ratio,H*V//(3*c[i]))
        b=min(V-1,dn(ratio,h[i])*V//hi(p[0]))
        if b<=V//2:continue
        w=dn(dn(b,lo(p[1])),lo(RIGHT-l))*V//hi(p[2])
        if w<=0:continue
        plus,minus=projection_envelope(K,widths,n,i,p)
        if tailmix(ceildiv(a*V,H),b,w,plus,minus,steps):return 'core'
    return 'open'


if __name__=='__main__':
    from itertools import product
    for m,step in [(1,1),(2,5),(3,12),(4,18)]:
        K=tuple(range(4-m,4))+(4,)
        st=Counter();o=[]
        for data in product(range(0,81,step),repeat=m):
            box=tuple((x*D,x*D) for x in data)
            status=condition(box,K,steps=20,parts=2)
            st[status]+=1
            if status=='open':o.append(data)
        print(m,st,o[:5],o[len(o)//2:len(o)//2+4],o[-4:],flush=True)
        if o:print([(min(z),max(z)) for z in zip(*o)],flush=True)
