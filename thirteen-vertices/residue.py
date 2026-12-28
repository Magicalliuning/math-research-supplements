"""V=13 only. Exact rooted-tree inventory after an initial diameter cut."""
from tree13 import checked_levels,code,paths,lcas
from collections import Counter,defaultdict
from pathlib import Path
import sys

def profile(depth,L,endpoint,m):
    K=[0]*(m+1)
    for i,r in enumerate(depth):
        j=min(m,L[endpoint][i])
        K[j]=max(K[j],r-j)
    return tuple(K)

def signature(depth,L):
    h=max(depth)
    m=h-4
    if m<1:raise ValueError('short')
    K=min(profile(depth,L,e,m) for e,z in enumerate(depth) if z==h)
    return K

def leq(A,B):
    return len(A)==len(B) and all(x<=y for x,y in zip(A,B))

def maximal(table):
    return sorted(k for k in table if not any(k!=u and leq(k,u) for u in table))

def trees():
    for depth in checked_levels():
        h=max(depth)
        L=lcas(paths(depth))
        d=max(depth[i]+depth[j]-2*s for i,row in enumerate(L) for j,s in enumerate(row))
        if h>=5 and (d>=9 or (d==8 and h>=7)):
            K=signature(depth,L)
            if len(K)!=h-3 or K[-1]!=4 or len(K)+sum(K)>13:raise ValueError('budget')
            bound=tuple(min(h-j,d-h+j) for j in range(h-4))+(4,)
            if not leq(K,bound):raise ValueError('diameter')
            yield code(depth),h,d,K

def catalog():
    return ''.join(f'{ident}\t{h}\t{d}\t{code(K)}\n' for ident,h,d,K in trees())

def verify(data):
    expected=catalog()
    if data!=expected:raise ValueError('catalog differs')
    return len(data.splitlines())

def main():
    make,filename=sys.argv[1:]
    p=Path(filename)
    if make=='build':
        p.write_bytes(catalog().encode('ascii'))
    elif make!='check':raise ValueError('build or check')
    data=p.read_bytes().decode('ascii')
    print('remaining',verify(data))
    rows=defaultdict(Counter)
    for s,h,d,K in trees():rows[d,h][K]+=1
    for key,t in sorted(rows.items()):
        print('d,h',*key,'N',sum(t.values()),'codes',len(t),'maximal',[(code(k),sum(n for x,n in t.items() if leq(x,k))) for k in maximal(t)])
if __name__=='__main__':main()
