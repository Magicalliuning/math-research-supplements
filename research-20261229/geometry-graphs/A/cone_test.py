"""Exact balanced-grid necessary conditions for two interior rows and one cone row."""
from exact_grids import *
from itertools import product

def cone(p,rule):
    d=defaultdict(Q)
    for a,b in sides(p):
        q=cross(a,b)
        require(q>0)
        cuts={Q(0),Q(1)}
        for A,B in [(a[0],b[0]),(a[1],b[1])]+([(sum(a),sum(b))] if rule=='alcove' else []):
            if A<B or B<A:
                for t in range(min(A,B)//1+1,max(A,B)//1+1):
                    cuts.add((t-A)/(B-A))
        cuts=sorted(cuts)
        for l,r in zip(cuts,cuts[1:]):
            # Simpson exact for either rounding. At ties the adjacent values agree.
            for t,h in [(l,1),((l+r)/2,4),(r,1)]:
                x,y=((1-t)*z+t*w for z,w in zip(a,b))
                i,j=x//1,y//1
                u,v=x-i,y-j
                uv=u*v if rule=='tensor' else max(Q(0),u+v-1)
                for z,w in zip(((i,j),(i+1,j),(i,j+1),(i+1,j+1)),(1-u-v+uv,u-uv,v-uv,uv)):
                    require(w>=0)
                    if w: d[z]+=h*q*w*(r-l)/6
    require(sum(d.values())==sum(cross(x,y) for x,y in sides(p)),'boundary mass')
    require(all(sum(z[j]*t for z,t in d.items())==0 for j in range(2)),'cone mean')
    z=sorted(d)
    D=lcm(*(v.denominator for v in d.values()))
    b=[int(D*d[t]) for t in z]
    g=gcd(*b)
    return z,[w//g for w in b]

def trial(name,v,den,k,rule):
    p=poly(v,den,k)
    z,b=grid(p,rule)
    w,c=cone(p,rule)
    N=len(b)
    at={x:i for i,x in enumerate(z)}
    cols=[]
    for j,(s,t) in enumerate(w):
        for i,(x,y) in enumerate(z):
            h=at.get((-s-x,-t-y),-1)
            if h>=i:
                cols.append(list(Counter((i,h,N+j)).items()))
    rhs=[2*sum(c)*v for v in b]+[sum(b)*u for u in c]
    g=gcd(*rhs)
    rhs=[v//g for v in rhs]
    R=solve(cols,rhs,limit=30000)
    check(cols,rhs,R)
    data=dict(name=name,points=hull(v),den=den,k=k,rule=rule,nodes=z,rim=w,mass=rhs)
    if R['feasible']:
        data.update(scale=R['den'],coupling=[[i,u] for i,u in sorted(R['sol'].items())])
    else:
        data.update(cost=R['dual'])
    print(name,rule,k,'nodes',N,len(w),'words',len(cols),'steps',R['steps'],
           'solution' if R['feasible'] else 'SEPARATED',flush=True)
    return data

def main():
    ks=[int(i) for i in sys.argv[2:]]
    with open(Path(__file__).with_name(sys.argv[1]+'.jsonl'),'x') as out:
        for k in ks:
            for name,v,d in bodies+[('triangle',[(0,0),(1,0),(0,1)],1),('square',[(0,0),(1,0),(1,1),(0,1)],1)]:
                for rule in ('tensor','alcove'):
                    r=trial(name,v,d,k,rule)
                    out.write(json.dumps(r,separators=(',',':'))+'\n')
                    out.flush()
    print('FINISHED',ks)
if __name__=='__main__': main()
