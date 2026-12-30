"""Read-only replay. No producer imports. Lists are independent of numeric labels."""
from pathlib import Path
from collections import Counter
from hashlib import sha256
import json
def need(test,msg):
    if not test:raise ValueError(msg)
def bad(x):raise ValueError('JSON number')
def obj(entries):
    need(len(dict(entries))==len(entries),'duplicate key')
    return dict(entries)
def load(name):
    return json.loads(Path('data/'+name+'.json').read_bytes(),parse_float=bad,parse_constant=bad,object_pairs_hook=obj)
def lines(path):
    w=Path(path).read_bytes()
    need(w.endswith(b'\n') and b'\r' not in w, 'line endings')
    return w.decode('ascii').splitlines()
def parent(s):
    need(len(s)==13 and s[0]=='0' and set(s[1:])<=set('123456789abc'),'code')
    d=[int(x,13) for x in s]
    need(all(y<=x+1 for x,y in zip(d,d[1:])), 'jump')
    return [-1]+[max(j for j in range(i) if d[j]==d[i]-1) for i in range(1,13)]
def key(p):
    # Iterative bottom-up canonicalization, checked only against literal strings.
    a=[[] for _ in p]
    for i in range(12,-1,-1):
        k='('+''.join(sorted(a[i]))+')'
        if i:a[p[i]].append(k)
    return k
def count():
    # Coefficients of product (1-x^j)^(-a_j), up to order 12.
    from math import comb
    v=[1]+[0]*12
    for j in range(1,13):
        w=v[j-1]
        v=[sum(comb(w+k-1,k)*v[i-j*k] for k in range(i//j+1)) for i in range(13)]
    return v[12]
def check_maps(rows,A,B):
    n=count()
    need(n==12486==len(A)==len(B)==len(rows)==len(set(A)), 'count')
    used=set(); seen=set(); ids={}
    for i,row in enumerate(rows):
        ind,s,j,perm,k=row.split('\t')
        j=int(j)
        need(ind==str(i) and s==A[i] and 0<=j<n and j not in used, 'indices')
        p=parent(s);q=B[j]
        need(type(q)==list and len(q)==13 and q[0]==-1 and all(type(v)is int and v<t and (t==0 or v>=0) for t,v in enumerate(q)),'parent map')
        r=list(map(int,perm.split(',')))
        need(sorted(r)==list(range(13)) and r[0]==0, 'permutation')
        need(all(q[r[x]]==r[p[x]] for x in range(1,13)),'edge image')
        need(k==key(q)==key(p) and k not in seen, 'isomorphism')
        used.add(j);seen.add(k);ids[s]=j
    need(used==set(range(n)) and len(seen)==n,'surjectivity')
    return ids
def signature(s):
    p=parent(s)
    paths=[(0,)]
    for a in p[1:]:paths.append(paths[a]+(len(paths),))
    h=max(map(len,paths))-1
    if h<6:return
    d=max(len(set(x)^set(y)) for x in paths for y in paths)
    if d<9 or (d==9 and h<8):return
    K=[]
    for x in paths:
        if len(x)!=h+1:continue
        z=[0]*(h-3)
        for y in paths:
            j=max(i for i in range(min(h-3,len(y))) if x[i]==y[i])
            z[j]=max(z[j],len(y)-1-j)
        K.append(''.join('0123456789abc'[t] for t in z))
    k=min(K)
    for rule in ['244','334','054','1144','1234','1334','2234','2304','11334','01234']:
        if len(k)==len(rule) and all(i<=j for i,j in zip(k,rule)):return
    return f'{s}\t{h}\t{d}\t{k}'
def main():
    for row in lines('data/manifest.sha256'):
        a,b=row.split()
        need(sha256(Path(b).read_bytes()).hexdigest()==a,'source digest')
    A=[s.split('\t')[0] for s in lines('data/census.tsv')];B=load('rooted13')
    rows=lines('proof/bijection.tsv')
    ids=check_maps(rows,A,B)
    print('PASS full bijection', len(ids), 'root-preserving edges',len(ids)*12,'common indices',sum(ids[s]==i for i,s in enumerate(A)),flush=True)
    for badrows in (rows[:-1],[rows[0],rows[0]]+rows[2:],[rows[0].replace('0,1,2','0,2,1')]+rows[1:],[rows[0].replace('\t0\t','\t10\t')]+rows[1:]):
        try:check_maps(badrows,A,B)
        except ValueError as e:print('REJECT',e)
        else:raise ValueError('negative test')
    S=lines('data/open593.tsv')
    need([r for s in A if (r:=signature(s))]==S and len(S)==593,'analytic profile set')
    print('PASS independent reconstruction of analytic set and profiles')
    prev=None
    for k,n in enumerate((4291,4115,2597,1838,1404),4):
        z=load('union'+str(k));lst=z['remaining']
        need(all(type(i)is int and 0<=i<len(B) for i in lst) and len(lst)==len(set(lst))==n,'survivor set')
        F=set(lst)
        rem=set(map(int,z['removed']))
        need(not rem&F and (prev is None or rem|F==prev),'frontier transition')
        prev=F
        target=[r+'\t'+str(ids[r[:13]]) for r in S if ids[r[:13]] in F]
        need(lines('proof/intersection%d.tsv'%k)==target,'intersection')
        print('PASS union',k,'from',n,'intersection',len(target),'incremental exclusions',593-len(target))
    print('diameter x height',sorted(Counter((int(t.split()[2]),int(t.split()[1])) for t in S).items()))
    print('INPUT SCOPE: checks tree membership and set arithmetic, assumes previous geometric theorems.')
if __name__=='__main__':main()
