from arc7 import *


def normalize(box,low,high,i):
    if not low[i]:return None
    bound=[ceildiv(r*V,low[i]) for r in high]
    bound[i]=V
    for j in range(i+1,len(bound)):
        bound[j]=min(bound[j],up(bound[j-1],hi(box[j-1][0])))
    return bound


def planes(widths,i,p):
    for phi in (40,60,25,50,70,15,30):
        phi*=D
        c1,_=row(widths,i,p,-phi)
        c2,_=row(widths,i,p,phi)
        yield c1,c2,lo(phi),lo(RIGHT-phi)


def check_segment(n,a,H,w,cs):
    for p,q,co,si in cs:
        T=max(up(v,z) for v,z in zip(n,p))+max(up(v,z) for v,z in zip(n,q))
        if segment(a,H,w,T,co,si):return True
    return False


def trial(box,modes=('end','half','back','two',32,20)):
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
        if n is not None and low[i]:
            a=max(up(v,z) for v,z in zip(n,c))
            H=h[i-1]
            if H and 2*a<=H:
                b=dn(low[i],h[i])*V//up(high[i-1],hi(p[0]))
                if b<V and mixed(a,H,b,dn(low[i],lo(RIGHT-l))):return 'mixed'
    return 'open'


if __name__=='__main__':
    from itertools import product
    for n,step in [(1,1),(2,4),(3,10)]:
        todo=[];st=Counter()
        for a in product(range(0,82,step),repeat=n):
            b=tuple((x*D,x*D) for x in a)
            stat=trial(b)
            st[stat]+=1
            if stat=='open':todo.append(a)
        print(n,st,todo[:10],todo[-5:],flush=True)
        if todo:print([(min(z),max(z)) for z in zip(*todo)])
