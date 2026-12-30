"""D4 quotient LP. Prices are proposals only. All printed bounds recomputed in integers."""
from collections import Counter
import itertools as it
import math,json,sys,time
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import coo_matrix
def geometry(n):
    axis=range(1-n,n,2)
    counts=Counter(tuple(sorted((abs(x),abs(y)))) for x,y in it.product(axis, repeat=2))
    sites=sorted(counts,key=lambda a:sum(t*t for t in a))
    rs=[sum(t*t for t in a) for a in sites]
    return sites,rs,[counts[t] for t in sites]
def weights(n):
    N=n*n
    phi=[sum(math.gcd(i,d)==1 for i in range(1,d+1)) for d in range(N//2+1)]
    w=[sum(phi[d]*(N//d) for d in range(1,len(phi)) if i%d==0) for i in range(N+1)]
    w[0]=0
    base=2*sum(phi[d] for d in range(1,len(phi)) if N//d%2 and n%2==0)
    return phi,w,base
def pairs(n,split=False):
    N=n*n
    phi,w,base=weights(n)
    sites,rs,counts=geometry(n)
    m=len(sites)
    distance=lambda a,b:sum((x-y)**2 for x,y in zip(sites[a],sites[b]))
    ds=list(range(N//3+1,N//2+1))
    keys=[(d,d*2) if d in ds else (d,) for d in range(1,N+1) if d%2 or d//2 not in ds]
    terms=[]
    for group,idx in enumerate(keys):
        for z in it.product(range(m),repeat=len(idx)):
            reward=sum(w[i]*rs[a] for i,a in zip(idx,z))
            if len(z)==2:reward-=phi[idx[0]]*distance(*z)
            terms.append((group,z,reward))
    inds=[(r,c) for r,(g,z,t) in enumerate(terms) for c in (m+g,*z)]
    mat=coo_matrix((np.ones(len(inds)),list(zip(*inds))),shape=(len(terms),m+len(keys))).tocsr()
    goal=counts+[1]*len(keys)
    res=linprog(goal,A_ub=-mat,b_ub=[-r[2] for r in terms],bounds=(None,None),method='highs')
    assert res.success
    def exact(scale):
        z=list(map(round,res.x[:m]*scale)); u=[-10**14]*len(keys)
        for g,ss,t in terms:u[g]=max(u[g],scale*t-sum(z[a] for a in ss))
        R=sum(u)+sum(a*b for a,b in zip(counts,z))-scale*base
        return (R//(4*scale),R,scale,z,u)
    out=min((exact(s) for s in [1,2,3,4,6,8,12,16,48,1000,100000]),key=lambda t:(t[0],t[2]))
    print('pair',n,len(sites),round((res.fun-base)/4,4),out[:3], 'parity',base,flush=True)
    return dict(n=n,sites=sites,rs=rs,counts=counts,phi=phi,w=w,base=base,groups=keys,cap=out[0],num=out[1],scale=out[2],z=out[3],u=out[4])
if __name__=='__main__':
    for n in map(int,sys.argv[1:]):
        open(__import__('pathlib').Path(__file__).parent / f'pair{n}.json','w').write(json.dumps(pairs(n)))
