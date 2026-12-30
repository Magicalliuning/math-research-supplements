from arc7ratio import *


def positive(a,H,b,w,left,base,T,steps=8):
    # H * X = u_t dot v, using parent-radius units.
    # left is the absolute transverse bound towards negative Y.
    if b<=0 or b>=V or w<=0 or T<=0 or 2*a>H or H<=0:return False
    if 3*a<H:return True
    d=H*steps
    d4=d**4
    s=0
    for j in range(steps):
        x,y=j*a,(j+1)*a
        area=6*d*d*(y*y-x*x)+8*d*(y**3-x**3)+3*(y**4-x**4)
        L=ceildiv(left*d,d+x)
        U=min(L,ceildiv(max(0,base*d-x*V)*V,(d+x)*T))
        gain=(V+b)*max(0,V*w-(V-b)*U)**2
        denom=V*V*(L+U)*(2*w*V+(V-b)*L)
        s+=ceildiv(area*denom,denom+gain)
        if s>=d4:return False
    return True


def test(box,modes=('end','half',32,25,'back','two',20)):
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
    return 'open'


if __name__=='__main__':
    from itertools import product
    for n,step in [(1,1),(2,2),(3,7)]:
        todo=[];st=Counter()
        for a in product(range(0,82,step),repeat=n):
            b=tuple((x*D,x*D) for x in a)
            stat=test(b)
            st[stat]+=1
            if stat=='open':todo.append(a)
        print(n,st,todo[:10],todo[-5:],flush=True)
        if todo:print([(min(z),max(z)) for z in zip(*todo)])
