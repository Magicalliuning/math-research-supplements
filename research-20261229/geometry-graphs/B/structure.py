"""Original wave-1 graph audit. Off-line exact integer DP, no third-party code."""
from collections import Counter
from itertools import combinations
from pathlib import Path
from math import gcd
from fractions import Fraction as F
import json

def require(x, why='check failed'):
    if not x:
        raise ValueError(why)

def bad(*_):
    raise ValueError('nonintegral JSON')
def strict(data):
    result={}
    for a,b in data:
        require(a not in result,'duplicate key')
        result[a]=b
    return result

def load(path):
    return json.loads(Path(path).read_text(), parse_float=bad, parse_constant=bad, object_pairs_hook=strict)

def graph(n, edges):
    require(type(n) is int and n>1 and type(edges) is list)
    g=[set() for _ in range(n)]
    for e in edges:
        require(type(e) is list and len(e)==2)
        a,b=e
        require(type(a) is type(b) is int and 0<=a<b<n and b not in g[a], 'edge list')
        g[a].add(b)
        g[b].add(a)
    return g

def comps(g, cut):
    todo=set(range(len(g)))-set(cut)
    parts=[]
    while todo:
        part=set()
        queue=[todo.pop()]
        while queue:
            i=queue.pop()
            part.add(i)
            queue.extend(todo & g[i])
            todo-=g[i]
        parts.append(tuple(sorted(part)))
    return sorted(parts,key=lambda x:(len(x),x))

def separators(g):
    n=len(g)
    for k in range(min(map(len,g))+1):
        cuts=[]
        for c in combinations(range(n),k):
            p=comps(g,c)
            if len(p)>1: cuts.append((c,p))
        if cuts: return k,cuts
    return n-1,[]

def profile(g):
    """Invariant: sorted pairs (degree, multiset of neighbor degrees)."""
    return tuple(sorted((len(a),tuple(sorted(len(g[v]) for v in a))) for a in g))

def count(vs,edges,poly=False,wire=None):
    """Spanning count by a frontier partition. Optional pre-union of two labels."""
    vs=set(vs)
    adj={i:set() for i in vs}
    for a,b in edges:
        require(a<b and a in vs and b in vs and b not in adj[a])
        adj[a].add(b)
        adj[b].add(a)
    if wire:
        a,b=wire
        require(a!=b and set(wire)<=vs)
    # Each state is a sorted tuple of disjoint nonempty bit masks on living labels.
    # Keep unseen vertices active as singleton blocks. Drop labels at their last edge.
    alive={1<<i for i in vs}
    if wire:
        alive-={1<<a,1<<b}
        alive.add((1<<a)|(1<<b))
    states={tuple(sorted(alive)):1}
    m=len(edges)
    shift=m+1 if poly else 0
    done=set()
    while vs:
        # Greedy vertex separation ordering, including vertices never incident for simplicity.
        x=min(vs,key=lambda i:(len(adj[i]-done),-len(adj[i]&done),i))
        for y in sorted(adj[x]):
            ax,ay=1<<x,1<<y
            out={}
            for s,p in states.items():
                b=next(z for z in s if z&ax)
                if b&ay:
                    out[s]=out.get(s,0)+p+(p<<shift)
                else:
                    d=next(z for z in s if z&ay)
                    t=tuple(sorted((set(s)-{b,d})|{b|d}))
                    out[s]=out.get(s,0)+p
                    out[t]=out.get(t,0)+(p<<shift)
            states=out
            adj[y].remove(x)
            done.add(y)
        vs.remove(x)
        done.discard(x)
        if vs:
            out={}
            mask=1<<x
            for s,p in states.items():
                if mask in s: continue # a separate component cannot be extended
                t=tuple(sorted(b&~mask for b in s))
                out[t]=out.get(t,0)+p
            states=out
    packed=sum(states.values())
    if not poly: return packed
    coeff=[(packed>>(i*shift))&((1<<shift)-1) for i in range(m+1)]
    require(packed>>((m+1)*shift)==0)
    return coeff

def valuation(x):
    require(x>0)
    return (x&-x).bit_length()-1

def side(a,b,inside,edges):
    vs=set(inside)|{a,b}
    es=[e for e in edges if set(e)<=vs and set(e)!={a,b}]
    m=len(es)
    c=count(vs,es)
    y=count(vs,es,wire=(a,b))
    d=y-c
    require((1<<(m-1))<y<(1<<m) and 0<d<y and 2*d<=1<<m)
    v=min(valuation(y),valuation(d))
    Y,B=y>>v,d>>v
    require(gcd(Y,B)==1)
    return dict(k=len(inside),m=m,Y=y,B=d,h=m-v,A=Y,D=B,s=valuation(d)-valuation(y))

def cut_score(cut, parts, es):
    a,b=cut
    t=int([a,b] in es)
    L=side(a,b,parts[0],es)
    R=side(a,b,sum(parts[1:],()),es)
    require(L['m']+R['m']+t==len(es))
    require((L['Y']*R['Y']<<t)-L['B']*R['B']==1<<(len(es)-1))
    require(L['s']+R['s']==t)
    return dict(cut=cut,parts=parts,t=t,L=L,R=R)

def audit(path,ix,row,allcoeff=True):
    n,m,es=row['n'],row['m'],row['edges']
    g=graph(n,es)
    require(m==len(es) and type(m)is int and type(row['connected'])is int)
    poly=count(range(n),es,poly=allcoeff)
    if allcoeff:
        require(poly==row['by_size'] and all(type(t)is int for t in row['by_size']),'coefficients')
        c=sum(poly)
    else: c=poly
    require(c==row['connected']==1<<(m-1),'half')
    k,cuts=separators(g)
    require(k>=2)
    joined=[cut_score(x,p,es) for x,p in cuts] if k==2 else []
    sig=profile(g)
    mu=sum(F(1,1<<len(a)) for a in g)
    same=sum(len(g[i]&g[j]) for i,j in es)
    require(same%3==0)
    return dict(name=f'{Path(path).stem}.{ix}',n=n,m=m,delta=min(map(len,g)),Delta=max(map(len,g)),
                vertex_connectivity=k,minimum_cuts=len(cuts),mu=str(mu),triangles=same//3,
                profile=sig,joins=joined,counts=poly)

def main():
    root=Path(__file__).resolve().parent
    used=set()
    rows=[]
    for path in sorted((root/'input').glob('*.json')):
        for i,r in enumerate(load(path)):
            key=(r['n'],tuple(sorted(map(tuple,r['edges']))))
            if key in used: continue
            used.add(key)
            rows.append(audit(path,i,r))
    rows.sort(key=lambda r:(r['n'],r['m'],r['name']))
    require(len(rows)==len({r['profile'] for r in rows})==22,'distinct graphs')
    print('name n m min/max kappa #mincuts triangles mu')
    for r in rows:
        print(r['name'],r['n'],r['m'],str(r['delta'])+'/'+str(r['Delta']),
              r['vertex_connectivity'],r['minimum_cuts'],r['triangles'],r['mu'])
        for t in r['joins']:
            print('  ',*t['cut'],'t=',t['t'],'k,m,h,s:',*(tuple(t[a][k] for k in ('k','m','h','s')) for a in ('L','R')))
    print('graphs',len(rows),'orders',sorted(Counter(r['n'] for r in rows).items()),'kappa',sorted(Counter(r['vertex_connectivity'] for r in rows).items()))
    (root/'structure.json').write_text(json.dumps(rows,indent=1)+'\n')
if __name__=='__main__': main()
