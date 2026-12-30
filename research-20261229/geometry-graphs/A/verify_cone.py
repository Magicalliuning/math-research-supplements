"""Independent sparse certificate checker. Interior integration by Green flux.
Cone integration by moments of affine factors on segments, without quadrature.
Array indices of zero-sum triples are reconstructed rather than taken on trust.
"""
from verify_grids import need,nat,integer,read,F,oriented,around,shifted,flux,gcd,ceil,floor,deepcopy
from collections import Counter
import sys

def nodal(x,y,tri):
    if tri:
        return max(0,1-max(abs(x),abs(y),abs(x+y)))
    return max(0,1-abs(x))*max(0,1-abs(y))

def rimint(P,tri):
    d=Counter()
    for a,b in around(P):
        cuts={F(0),F(1)}
        for x,y in zip(a+(sum(a),),b+(sum(b),)):
            if x!=y:
                cuts.update((k-x)/(y-x) for k in range(floor(min(x,y))+1,ceil(max(x,y))))
        L=sorted(cuts)
        for p,q in zip(L,L[1:]):
            x,y=(z+p*(w-z) for z,w in zip(a,b))
            t,u=(z+q*(w-z) for z,w in zip(a,b))
            for i in range(floor(min(x,t)),ceil(max(x,t))+1):
                for j in range(floor(min(y,u)),ceil(max(y,u))+1):
                    if tri:
                        m=F(nodal(x-i,y-j,1)+nodal(t-i,u-j,1),2)
                    else:
                        s0,s1=max(0,1-abs(x-i)),max(0,1-abs(t-i))
                        r0,r1=max(0,1-abs(y-j)),max(0,1-abs(u-j))
                        m=F(s0*(2*r0+r1)+s1*(r0+2*r1),6)
                    if m:
                        need(type(m)==F,'rational')
                        d[i,j]+=m*oriented(a,b)*(q-p)
    need(sum(d.values())==sum(oriented(a,b) for a,b in around(P)),'cone mass')
    return d

def verify(r):
    names={'name','points','den','k','rule','nodes','rim','mass'}
    good='coupling' in r
    need(set(r)==names|({'scale','coupling'} if good else {'cost'}),'schema')
    need(type(r['name'])==str and r['rule'] in ('tensor','alcove'),'labels')
    d,k=r['den'],r['k']
    need(all(nat(t) and t>0 for t in (d,k)),'mesh')
    P=shifted(r['points'],k,d)
    tri=r['rule']=='alcove'
    interior=flux(P,tri)
    rim=rimint(P,tri)
    Z,W=sorted(interior),sorted(rim)
    for lab,T in (('nodes',Z),('rim',W)):
        need(all(type(p)==list and len(p)==2 and all(map(integer,p)) for p in r[lab]),'cell')
        need(r[lab]==list(map(list,T)),lab)
    w=[2*interior[p] for p in Z]+[rim[p] for p in W]
    b=r['mass']
    need(len(w)==len(b) and all(nat(t) and t>0 for t in b) and gcd(*b)==1,'integer masses')
    need(all(x*w[0]==y*b[0] for x,y in zip(b,w)),'exact masses')
    at={p:i for i,p in enumerate(W)}
    N=len(Z)
    triples=[]
    for i,(x,y) in enumerate(Z):
        for j in range(i,N):
            z=(-x-Z[j][0],-y-Z[j][1])
            if z in at: triples.append((N+at[z],i,j))
    triples.sort()
    if good:
        D=r['scale']
        need(nat(D) and D>0,'D')
        rest=[v*D for v in b]
        prev=-1
        for t,v in r['coupling']:
            need(nat(t) and prev<t<len(triples) and nat(v) and v>0,'coefficient')
            prev=t
            for j in triples[t]: rest[j]-=v
        need(not any(rest),'marginal')
    else:
        y=r['cost']
        need(len(y)==len(b) and all(map(integer,y)),'dual')
        need(sum(j*t for j,t in zip(y,b))>0,'rhs')
        need(all(sum(y[j] for j in z)<=0 for z in triples),'inequalities')
    return len(triples)

def neg(r):
    i=0
    for path in (('k',),('points',0,0),('mass',0),('nodes',0,0),('rim',0,0),('scale',),
                 ('coupling',0,1),('coupling',0,0)):
        x=deepcopy(r)
        y=x
        for t in path[:-1]: y=y[t]
        y[path[-1]]+=1
        try: verify(x)
        except ValueError: i+=1
        else: raise RuntimeError('tamper not caught')
    print('negative tests rejected',i)

def main():
    seen=set()
    sums=Counter()
    cols=0
    first=None
    for name in sys.argv[1:]:
        with open(name) as f:
            for line in f:
                r=read(line)
                key=(r['name'],r['k'],r['rule'])
                need(key not in seen,'duplicate')
                seen.add(key)
                cols+=verify(r)
                sums[r['k'],r['rule'],'solution' if 'coupling' in r else 'excluded']+=1
                if first is None and 'coupling' in r: first=r
                print('PASS',*key,flush=True)
    need(seen and first,'empty')
    neg(first)
    print(sorted(sums.items()))
    print('VERIFIED',len(seen),'cases',cols,'balanced triples')
if __name__=='__main__': main()
