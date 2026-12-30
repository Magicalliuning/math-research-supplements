"""精确 Phase I. 输入 b>=0 及稀疏整数列，返回非负解或分离泛函。"""
from math import gcd


def solve(cols, b, *, limit=5000):
    if any(v<0 for v in b): raise ValueError("negative rhs")
    n,m=len(b),len(cols)
    # Each basis column is either an original column or an artificial +e_i.
    basis=list(range(m,m+n))
    U=[[int(i==j) for i in range(n)] for j in range(n)]
    r=list(b)
    D=1
    seen=set()
    bland=False
    for step in range(limit+1):
        art=[i for i,j in enumerate(basis) if j>=m]
        z=sum(r[i] for i in art)
        if not z:
            sol={j:r[i] for i,j in enumerate(basis) if j<m and r[i]}
            g=gcd(D,*sol.values())
            return dict(feasible=True,steps=step,den=D//g,sol={k:x//g for k,x in sol.items()})
        key=tuple(sorted(basis))
        if key in seen: bland=True
        if not bland: seen.add(key)
        y=[sum(U[t][i] for t in art) for i in range(n)]
        pcost,j=0,None
        for k,a in enumerate(cols):
            v=sum(y[i]*x for i,x in a)
            if v>pcost:
                pcost,j=v,k
                if bland: break
        if not (bland and j is not None):
            for i,v in enumerate(y):
                if v-D>pcost:
                    pcost,j=v-D,m+i
                    if bland: break
        if j is None:
            g=gcd(*y)
            return dict(feasible=False,steps=step,dual=[v//g for v in y])
        a=cols[j] if j<m else [(j-m,1)]
        d=[sum(row[i]*x for i,x in a) for row in U]
        p=None
        for i,v in enumerate(d):
            if v>0 and (p is None or r[i]*d[p]<r[p]*v or
                        (r[i]*d[p]==r[p]*v and basis[i]<basis[p])):
                p=i
        if p is None: raise RuntimeError("unbounded auxiliary problem")
        old=U[p]
        v=d[p]
        for i,w in enumerate(d):
            if i==p or (v==D and w==0): continue
            U[i]=[(v*x-w*t)//D for x,t in zip(U[i],old)]
            r[i]=(v*r[i]-w*r[p])//D
        D=v
        basis[p]=j
    raise RuntimeError("step limit")


def check(cols,b,res):
    if res["feasible"]:
        v=[0]*len(b)
        if res["den"]<=0: raise ValueError("den")
        for k,w in res["sol"].items():
            if w<=0 or not 0<=int(k)<len(cols): raise ValueError("weight/index")
            for i,x in cols[int(k)]: v[i]+=w*x
        if v!=[x*res['den'] for x in b]: raise ValueError("equations")
    else:
        y=res["dual"]
        if len(y)!=len(b) or sum(a*x for a,x in zip(y,b))<=0: raise ValueError("dual rhs")
        if any(sum(y[i]*x for i,x in col)>0 for col in cols): raise ValueError("dual column")
