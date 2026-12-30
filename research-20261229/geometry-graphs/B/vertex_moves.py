"""Inspect single-vertex predecessors and recompute reliability on all candidates."""
from pathlib import Path
from fractions import Fraction as F
from structure import count,load,graph,require,profile
from itertools import combinations
import json,sys
def graphs():
    r=Path(__file__).resolve().parent
    exact=next((int(q.split('=',1)[1]) for q in sys.argv if q.startswith('--exact=')),None)
    seen=set()
    for p in sorted((r/'input').glob('*.json'))+sorted(r.glob('paired*.json')):
        for j,z in enumerate(load(p)):
            if '--through24' in sys.argv and z['n']>24:continue
            if exact is not None and z['n']!=exact:continue
            key=z['n'],tuple(sorted(map(tuple,z['edges'])))
            if key in seen: continue
            seen.add(key)
            yield p.stem,j,z
if __name__=='__main__':
    found=eligible=total=0
    for p,j,z in graphs():
        n,m=z['n'],z['m']
        G=graph(n,z['edges'])
        P=[]
        for i in range(n):
            d=len(G[i])
            total+=1
            if any(len(G[v]) <= d for v in G[i]): continue
            if d<=2:continue
            eligible+=1
            E=[e for e in z['edges'] if i not in e]
            require(len(E)==m-d)
            c=count(set(range(n))-{i},E)
            gap=2*c-(1<<(m-d))
            if not gap:found+=1
            P.append([i,d,c,gap])
        print(p,j,n,m,'candidates',len(P),P,flush=True)
    print('vertices',total,'eligible',eligible,'matches',found)
