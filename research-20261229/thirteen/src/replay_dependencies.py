"""Full-library check of every counterfactual edge, independent of profile envelopes."""
from collections import Counter
from pathlib import Path
import sys
from replay_map import load,lines,need

def root_name(parent):
    # Sort child codes numerically by (size, base-four balanced word).
    def rec(root):
        w=[rec(i) for i in range(1,len(parent)) if parent[i]==root]
        return '1'+''.join(sorted(w,key=lambda s:(len(s),s)))+'0'
    s=rec(0)
    need(len(s)==2*len(parent),'tree disconnected')
    return s

def verify(tag):
    f=load('rooted13')
    index={root_name(p):i for i,p in enumerate(f)}
    need(len(index)==12486,'root code coverage')
    open0={int(t.split()[4]) for t in lines('proof/intersection4.tsv')}
    rem={int(t.split()[4]) for t in lines('proof/remaining'+tag+'.tsv')}
    table={}
    for line in lines('proof/removed'+tag+'.tsv'):
        s,h,d,k,v,r,w,a,*ops=line.split()
        i=int(v)
        need(i not in table and i in open0,'entry')
        table[i]=(r,list(map(int,w.split(','))),ops)
    need(set(table)==open0-rem and rem<=open0,'complement')
    def pathsum(p):
        d=[0]*len(p)
        for j,a in enumerate(p[1:],1):
            need(0<=a<j,'topological traversal')
            d[j]=d[a]+1
        return sum(d)
    level={};sources=Counter();target=Counter();n=0;arcs=[]
    for i in sorted(table,key=lambda x:(pathsum(f[x]),x)):
        r,w,ops=table[i]
        parent=f[i]
        level[i]=1
        for instr in ops:
            if instr.startswith('L'):continue
            b,a=map(int,instr.split('/')[0].split('>'))
            need(0<=a<b-1<len(w)-1,'strict shortcut')
            p=parent.copy();p[w[b]]=w[a]
            u=index[root_name(p)]
            need(pathsum(p)==pathsum(f[u])<pathsum(parent),'depth decrease')
            need(u not in rem and (u not in open0 or u in level),'circular/open target '+repr((i,r,instr,u)))
            level[i]=max(level[i],1+level.get(u,0))
            target[table[u][0] if u in table else 'baseline']+=1
            sources[r]+=1;n+=1
            arcs.append(f'{i}\t{r}\t{w[b]}\t{w[a]}\t{u}\t'+(table[u][0] if u in table else 'baseline'))
    print('PASS full rooted lookup',len(index),'shortcut witnesses',n,'max dependency depth',max(level.values()))
    print('sources',sorted(sources.items()))
    print('targets',sorted(target.items()))
    out=Path('proof/dependencies'+tag+'.tsv')
    if len(sys.argv)>2 and sys.argv[2]=='write':
        with out.open('x') as g:
            for r in arcs:print(r,file=g)
    need(lines(str(out))==arcs,'dependency ledger')
    print('PASS ledger + strict descent, unresolved or circular targets 0')
if __name__=='__main__':verify(sys.argv[1])
