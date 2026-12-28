"""Top-three ranks, dual thresholds and radius cuts on a whole prefix box."""
from span import *
from rank_table import parse

def leading(rows):
    # Descending, always exactly three nonnegative entries.
    p=q=r=0
    for z in rows:
        if z<=r:continue
        if z>p:p,q,r=z,p,q
        elif z>q:q,r=z,q
        else:r=z
    return p,q,r

def total(x):
    p,q,r=x
    return (0,p,p+q,p+q+r)

def dual(x):
    cuts=leading(x)
    t=cuts[-1]
    return 3*t+sum(max(0,g-t) for g in x)

def right_sums(c,cs):
    result=[]
    prev=()
    for j in range(len(c)-1,-1,-1):
        if prev:
            prev=tuple(up(x,cs[j]) for x in prev)
        prev=leading(c[j]+prev)
        result.append(total(prev))
    return tuple(reversed(result))

def dual_step(c,h,g,a,b):
    pos=max(x*y for x,y in zip(a,h))
    pref=(0,0,0)
    for i,(w,v,R) in enumerate(zip(c,h,g)):
        A=total(pref)
        if A[3]<pos:
            if not R[3]:return False
            limit=min((pos-A[3-t])//R[t] for t in (1,2,3) if R[t])
            a[i]=max(a[i],limit)
        if v>R[3]:
            bound=max(ceildiv(A[3-t],v-R[t]) for t in range(4))
            b[i]=min(b[i],bound)
        if b[i]<a[i] or b[i]<=0:return False
        pref=leading(pref+tuple(b[i]*x for x in w))
    return sum(pref)>=pos

def combine(left,right):
    c,h=left;d,g=right
    return (tuple(tuple(x+y for x,y in zip(a,b)) for a,b in zip(c,d)),
            tuple(x+y if x>0 and y>0 else 0 for x,y in zip(h,g)))

def rows(model,levels,paired=False):
    if any(not a>=b>=c>=0 for a,b,c in levels):raise ValueError('depth order')
    if tuple(x[0] for x in levels)!=model.K:raise ValueError('profile')
    _,second,third=zip(*levels)
    values=[];endpoints=[]
    for j,p,z,h,t in model.axes:
        if t=='span':continue
        c1=turn_row(second,model.box,model.sigs,j,p)[0]
        c2=turn_row(third,model.box,model.sigs,j,p)[0]
        row=tuple(zip(z,c1,c2)),h
        values.append(row)
        if t in ('start','end'):endpoints.append(row)
    if paired:
        for i,l in enumerate(endpoints):
            for r in endpoints[:i]:
                values.append(combine(l,r))
    return tuple((c,h,right_sums(c,model.cs)) for c,h in values)

def factory(levels,paired=False):
    class Ranked(Span):
        def __init__(self,box,k,sigs):
            super().__init__(box,k,sigs)
            self.duals=rows(self,levels,paired)
        def cap(self,a,b):
            if not super().cap(a,b):return False
            for c,h,g in self.duals:
                if not dual_step(c,h,g,a,b):return False
            return True
    return Ranked

def main(op,token,path):
    if op not in ('build','replay'):raise ValueError('operation')
    ranks=parse(token)
    k=tuple(g[0] for g in ranks)
    with open(path,'w' if op=='build' else 'r',encoding='ascii',newline='') as f:
        run(k,f,op=='build',factory(ranks))
if __name__=='__main__':main(*sys.argv[1:])
