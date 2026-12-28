"""Produce an explicit permutation and full rooted AHU code before any set joins."""
import json
from pathlib import Path
from collections import Counter
def require(b):
    if not b:raise ValueError('invalid input')
def from_levels(s):
    stack=[]
    p=[]
    for i,z in enumerate(s):
        d=int(z,13)
        require((i==0 and d==0) or 1<=d<=len(stack))
        stack=stack[:d]
        p.append(stack[-1] if d else -1)
        stack.append(i)
    return p
def canon(p):
    require(len(p)==13 and p[0]==-1 and all(type(x)==int and 0<=x<i for i,x in enumerate(p[1:],1)))
    def sub(i):
        pairs=sorted(sub(j) for j,v in enumerate(p) if v==i)
        return '('+''.join(x for x,_ in pairs)+')',[i]+sum((l for _,l in pairs),[])
    return sub(0)
def cardinality():
    a=[0,1]
    for n in range(2,14):
        q,r=divmod(sum(a[n-i]*sum(j*a[j] for j in range(1,i+1) if i%j==0) for i in range(1,n)),n-1)
        require(not r)
        a.append(q)
    return a[-1]
def main():
    n=cardinality()
    analytic=[l.split('\t')[0] for l in Path('data/census.tsv').read_text().splitlines()]
    front=json.loads(Path('data/rooted13.json').read_text())
    require(len(analytic)==len(front)==n==12486)
    a={};f={}
    for i,s in enumerate(analytic):
        key,v=canon(from_levels(s));a[key]=i,s,v
    for j,p in enumerate(front):
        key,v=canon(p);f[key]=j,v
    require(len(a)==len(f)==n and a.keys()==f.keys())
    out=[];ids={}
    for key,(i,s,x) in a.items():
        j,y=f[key]
        perm=[y[x.index(k)] for k in range(13)]
        p=from_levels(s)
        require(perm[0]==0 and sorted(perm)==list(range(13)) and all(front[j][perm[z]]==perm[p[z]] for z in range(1,13)))
        out.append(f"{i}\t{s}\t{j}\t{','.join(map(str,perm))}\t{key}\n")
        ids[s]=j
    require(len(set(ids.values()))==len(ids)==n)
    Path('proof/bijection.tsv').write_text(''.join(out))
    print('PASS all codes, every vertex and edge, bijection',n,'coincident indices',sum(ids[s]==i for i,s in enumerate(analytic)),flush=True)
    # Open the survivor sets only AFTER proving the full bijection.
    rows=Path('data/open593.tsv').read_text().splitlines()
    eligible={r.split()[0] for r in rows}
    require(len(eligible)==len(rows)==593 and eligible<=set(ids))
    for stage in range(4,9):
        packet=json.loads(Path('data/union%d.json'%stage).read_text())
        U=set(packet['remaining'])
        require(len(U)==len(packet['remaining']) and U<=set(range(n)))
        r=[s+'\t'+str(ids[s.split()[0]])+'\n' for s in rows if ids[s.split()[0]] in U]
        Path('proof/intersection%d.tsv'%stage).write_text(''.join(r))
        print(stage,len(U),'both',len(r),'lost',593-len(r),'d,h',sorted(Counter((t.split()[2],t.split()[1]) for t in r).items()))
if __name__=='__main__': main()
