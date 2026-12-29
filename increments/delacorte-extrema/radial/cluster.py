"""Dual cutting planes in the chamber 0 <= x <= y, no floating point trust."""
from radial import geometry,weights
import numpy as np
import math,sys,json,itertools as it
from scipy.optimize import linprog
from scipy.sparse import coo_matrix
from functools import lru_cache
from pathlib import Path
@lru_cache(None)
def orbit(a):
    x,y=a
    return sorted(set((u*s,v*t) for u,v in [(x,y),(y,x)] for s,t in it.product([-1,1],repeat=2)))
def geom(n):
    sites,rs,counts=geometry(n)
    a=np.asarray(sites,dtype=int);M=len(a)
    dif=a[:,None,:]-a[None,:,:]
    two=(dif**2).sum(axis=2)
    three=np.full((M,M,M),10**6)
    # Keep the first representative. Range over its partner, and choose the third at minimum distance.
    for j,b in enumerate(sites):
        v=a[:,None,:]+np.array(orbit(b))[None,:,:]
        x=np.sort(np.abs(v),axis=-1)
        three[:,j,:]=((x[:,:,None,:]-a[None,None,:,:])**2).sum(axis=-1).min(axis=1)
    return sites,rs,counts,two,three
def pairs_triples(n):
    sites,rs,counts,two,three=geom(n); N=n*n;M=len(sites)
    phi,w,base=weights(n)
    pairs=list(range(N//3+1,N//2+1)); trips=list(range(N//4+1,N//3+1))
    # Pair and triple consistency is enforced on common labels.
    groups=[(d,tuple(range(d,N+1,d))) for d in pairs+trips]
    memberships=[[] for i in range(N+1)]
    for d,L in groups:
        for i in L: memberships[i].append(d)
    single=[i for i in range(1,N+1) if not memberships[i]]
    both=[i for i in range(1,N+1) if len(memberships[i])==2]
    assert all(len(m)<=2 for m in memberships)
    groups += [(0,(i,)) for i in single]
    offset=M+len(groups)
    dim=offset+M*len(both)
    c=counts+[1]*len(groups)+[0]*(len(both)*M)
    rows=[];cols=[];A=[];R=[]
    for g,(d,L) in enumerate(groups):
        for ss in it.product(range(M),repeat=len(L)):
            r=len(R)
            rows.append(r);cols.append(M+g);A.append(1)
            prize=0
            for i,s in zip(L,ss):
                if len(memberships[i])<=1 or memberships[i][0]==d:
                    rows.append(r);cols.append(s);A.append(1)
                    prize+=w[i]*rs[s]
                if len(memberships[i])==2:
                    rows.append(r);cols.append(offset+both.index(i)*M+s)
                    A.append(1 if memberships[i][0]==d else -1)
            if d:
                prize-=phi[d]*(two if len(L)==2 else three)[ss]
                if n%2==0 and len(L)==3:prize+=2*phi[d]
            R.append(int(prize))
    mat=coo_matrix((A,(rows,cols)),shape=(len(R),dim)).tocsr()
    sol=linprog(c,A_ub=-mat,b_ub=-np.array(R),bounds=(None,None),method='highs')
    assert sol.success,sol.message
    def check(k):
        v=np.rint(sol.x*k).astype(np.int64)
        v[M:offset]=0
        values=np.array(R)*k-mat.dot(v)
        idx=0
        for g,(d,L) in enumerate(groups):
            size=M**len(L)
            v[M+g]=values[idx:idx+size].max()
            idx+=size
        assert (mat.dot(v)>=np.array(R)*k).all()
        U=int(np.array(c)@v-base*k)
        return U//(4*k),k,U,v
    cap,k,u,v=min([check(s) for s in [1,2,4,8,16,32,64,128,256,1024]],key=lambda z:(z[0],z[1]))
    print(n,'pairs and triples',round((sol.fun-base)/4,6),cap,k,u,len(R),flush=True)
    data=dict(n=n,sites=sites,rs=rs,counts=counts,phi=phi,w=w,base=base,groups=groups,cap=cap,num=u,scale=k,z=v[:M].tolist(),u=v[M:offset].tolist(),extra={i:v[offset+a*M:offset+(a+1)*M].tolist() for a,i in enumerate(both)})
    (Path(__file__).parent/f'cluster{n}.json').write_text(json.dumps(data))
if __name__=='__main__':
 for n in map(int,sys.argv[1:]):pairs_triples(n)
