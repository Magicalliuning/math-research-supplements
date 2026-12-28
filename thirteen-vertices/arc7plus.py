from arc7mix import *


def gain_cells(D0,H,b,w,base,T,lc,steps=8):
    if b<=0 or b>=V or w<=0 or T<=0 or 2*D0>H or H<=0:return False
    if 3*D0<H:return True
    d=H*steps
    d4=d**4
    s=0
    for j in range(steps):
        x,y=j*D0,(j+1)*D0
        area=6*d*d*(y*y-x*x)+8*d*(y**3-x**3)+3*(y**4-x**4)
        L=min(ceildiv(max(0,a*d-x*k),d+x) for a,k in lc)
        U=min(ceildiv(lc[0][0]*d,d+x),ceildiv(max(0,base*d-x*V)*V,(d+x)*T))
        gain=(V+b)*max(0,V*w-(V-b)*U)**2
        denom=V*V*(L+U)*(2*w*V+(V-b)*L)
        # Lower bound for 1+t*(b/(b+t))^2*(2b/(1+b)+t)
        mult=V+(x*V*(b*d)**2*(2*b*d+(V+b)*x))//(d*d*(b*d+V*x)**2*(V+b))
        if not denom:return True
        s+=ceildiv(area*denom*V,denom*V+gain*mult)
        if s>=d4:return False
    return True


def extra_mix(n,box,widths,i,p,base,H,b,w,a):
    # t=p[0]..p[1] on an arc with signed distances in p.
    T=tan(p[0])
    if not w or not T or b<=0 or b>=V:return False
    lc=[(n[0],0)]
    for d in (30,45,55,20):
        phi=D*d
        if p[1]+phi>=RIGHT:continue
        cl,_=row(widths,i,p,phi)
        reach=max(up(r,k) for r,k in zip(n,cl))
        lc.append((ceildiv(hi(p[0])*reach,lo(RIGHT-phi)),
                   lo(p[1])*lo(p[1]+phi)//hi(RIGHT-phi)))
    return gain_cells(a,H,b,w,base,T,lc,12)


def advance(box,modes=('end','half',32,25,'back','two',20,23,28,30,18)):
    axes=rows(box,modes)
    bounds=radials(box,axes)
    if bounds is None:return 'radial'
    low,high=bounds
    widths=tuple(u for l,u in box)
    m=len(box)
    norms=[normalize(box,low,high,i) for i in range(m+1)]
    for i,p,c,h,mode in axes:
        l,u=box[i-1]
        n=norms[i]
        if n is not None and not isinstance(mode,int):
            a=max(up(v,z) for v,z in zip(n,c))
            H=h[i]
            if H and 2*a<=H:
                w=tan(p[0])+tan(p[2])
                if check_segment(n,a,H,w,planes(widths,i,p)):return 'chord'
        n=norms[i-1]
        if n is not None and low[i] and p[0] and p[1]<RIGHT and (not isinstance(mode,int) or mode*D<=l):
            H=h[i-1]
            d=[up(v,z) for v,z in zip(n,c)]
            a=max(d)
            if H and 2*a<=H:
                ratio=low[i]*V//high[i-1]
                if max(d[:i]+d[i+1:])*3<H and c[i]:
                    ratio=max(ratio,H*V//(3*c[i]))
                b=dn(ratio,h[i])*V//hi(p[0])
                if b>=V:continue
                w=dn(ratio,lo(RIGHT-l))
                cl,_=row(widths,i,(0,0,l,u))
                base=max(up(v,z) for v,z in zip(n,cl))
                if positive(a,H,b,w,n[0],base,tan(p[0])):return 'slice'
                if extra_mix(n,box,widths,i,p,base,H,b,w,a):return 'oblique'
    return 'open'


if __name__=='__main__':
    from itertools import product
    for n,step in [(3,5)]:
        todo=[];st=Counter()
        for a in product(range(0,71,step),repeat=n):
            b=tuple((x*D,x*D) for x in a)
            stat=advance(b)
            st[stat]+=1
            if stat=='open':todo.append(a)
        print(n,st,todo[:10],todo[-5:],flush=True)
        if todo:print([(min(z),max(z)) for z in zip(*todo)])
