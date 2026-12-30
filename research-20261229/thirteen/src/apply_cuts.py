"""Produce vertex-level transfers. Emit a parent map for each hypothetical shortcut."""
from pathlib import Path
from collections import Counter
from replay_map import load,lines
import sys
def route(p,i):
    t=[i]
    while i:
        i=p[i];t.append(i)
    return t[::-1]
def depth(p,c):
    k=[0]*len(c)
    for v in range(13):
        w=route(p,v)
        z=max(i for i,u in enumerate(c) if u in w)
        k[z]=max(k[z],len(w)-1-w.index(c[z]))
    return k
def leq(k,a):return len(k)==len(a) and all(v<=int(z) for v,z in zip(k,a))
def certificate(p,rule):
    for v in range(13):
        t=route(p,v)
        if rule=='c022':
            if len(t)!=5:continue
            k=depth(p,t)
            if not leq(k,'02214'):continue
            # 0:R, 1:P, 2:A, 3:B, 4:D. Replace B->D by A->D or P->D.
            jumps=((4,2,'1234'),(4,1,'244'))
        elif rule=='c9':
            if len(t)!=6:continue
            k=depth(p,t)
            if not leq(k,'010214'):continue
            jumps=((3,1,'11334'),(3,0,'2234'),(5,3,'11334'),(5,1,'244'))
        elif rule in ('w024','wing','t2'):
            maxes=dict(w024='02024',wing='011214',t2='011124')
            if len(t)!=len(maxes[rule]):continue
            k=depth(p,t)
            if not leq(k,maxes[rule]):continue
            if rule=='w024':jumps=((4,2,'1234'),(4,1,'244'))
            elif rule=='wing':jumps=((3,1,'02214'),(5,3,'11334'),(5,1,'244'))
            else:
                if k[2] and k[3] and k[4]==2:continue
                jumps=((3,1,'11334' if k[2]==0 else ('02024' if k[4]==2 else '02214')),(5,3,'11334'),(5,1,'054'))
        elif rule in ('duo','halo6'):
            j=int(rule=='halo6')
            if len(t)!=3+j:continue
            k=depth(p,t)
            if k[j]!=4 or not leq(k,'0'*j+'424'):continue
            jumps=((j+2,j,'0'*j+'44'),)
        elif rule in ('arm110','halo7'):
            j=int(rule=='halo7')
            if len(t)!=4+j:continue
            k=depth(p,t)
            if k[j]!=3 or not leq(k,'0'*j+'3124'):continue
            jumps=((j+3,j,'0'*j+'44'),)
        elif rule in ('fork16','stem06'):
            j=1 if rule=='fork16' else 2
            if len(t)!=j+3:continue
            k=depth(p,t)
            if k!=([1,4,0,4] if j==1 else [0,0,4,0,4]):continue
            jumps=((j+2,j,'144' if j==1 else '0044'),)
        elif rule in ('pair22A','pair22T'):
            if len(t)!=5:continue
            k=depth(p,t)
            if k!=([2,0,0,2,4] if rule=='pair22A' else [2,2,0,0,4]):continue
            jumps=((2,0,'3224'),(4,2,'2234'),(4,0,'54'))
        elif rule=='armU':
            if len(t)!=4:continue
            k=depth(p,t)
            if k!=[3,2,0,4]:continue
            jumps=((3,0,'44'),)
        elif rule=='dvarm':
            if len(t)!=4:continue
            k=depth(p,t)
            if k[0]!=3 or not leq(k,'3124'):continue
            jumps=((3,0,'44'),)
        elif rule=='link23':
            if len(t)!=6:continue
            k=depth(p,t)
            if not leq(k,'112114') or (k[1] and k[2]==2):continue
            jumps=((2,0,'21114' if k[2]<2 else '12114'),(5,2,'1234'),(5,0,'54'))
        elif rule=='m120':
            if len(t)!=5:continue
            k=depth(p,t)
            if not leq(k,'12104'):continue
            jumps=((4,2,'1234'),(4,1,'334'),(4,0,'44'))
        elif rule=='p120':
            if len(t)!=5:continue
            k=depth(p,t)
            if not leq(k,'12114'):continue
            jumps=((4,2,'1234'),(4,1,'334'),(4,0,'44'))
        elif rule in ('f002','p002'):
            if len(t)!=6:continue
            k=depth(p,t)
            if not leq(k,'002104' if rule=='f002' else '002114'):continue
            jumps=((5,3,'11334'),(5,2,'1234'),(5,0,'54'))
        elif rule in ('b88','b107','b320','arm3','fork'):
            prof=dict(b88='000304',b107='000034',b320='00044',arm3='3124',fork='424')[rule]
            if len(t)!=len(prof):continue
            k=depth(p,t)
            if not leq(k,prof):continue
            if rule=='b88':jumps=((3,1,'11334'),(5,3,'11334'),(5,1,'054'))
            if rule=='b107':jumps=((2,0,'11334'),(4,2,'11334'),(4,0,'334'))
            if rule=='b320':jumps=((3,1,'1144'),(3,0,'244'))
            if rule=='arm3':
                if k[0]!=3:continue
                jumps=((2,0,'334'),(3,0,'44'))
            if rule=='fork':
                if k[0]!=4:continue
                jumps=((2,0,'44'),)
        elif rule=='mast':
            if len(t)!=4:continue
            k=depth(p,t)
            if k!=[0,0,5,4]:continue
            jumps=()
        elif rule=='side154':
            if len(t)!=3:continue
            k=depth(p,t)
            if k!=[1,5,4]:continue
            jumps=()
        elif rule=='e02':
            if len(t)!=7:continue
            k=depth(p,t)
            if not leq(k,'0111114'):continue
            jumps=((3,1,'021114'),(6,3,'01134'))
        elif rule=='cleanQ':
            if len(t)!=7:continue
            k=depth(p,t)
            if k!=[0,0,0,2,0,0,4]:continue
            jumps=((3,0,'22004'),(6,3,'00024'))
        elif rule=='wingT':
            if len(t)!=7:continue
            k=depth(p,t)
            if not leq(k,'0101114'):continue
            jumps=((3,0,'21114'),(6,3,'01034'))
        elif rule=='clean33':
            if len(t)!=7:continue
            k=depth(p,t)
            if not leq(k,'0001114'):continue
            jumps=((3,0,'21114'),(6,3,'00034'))
        elif rule=='sext':
            if len(t)!=7:continue
            k=depth(p,t)
            if not leq(k,'0012114'):continue
            jumps=((6,3,'00134'),)
        elif rule in ('anchor','anchor0'):
            if len(t)!=6:continue
            k=depth(p,t)
            if not leq(k,'111114' if rule=='anchor' else '110114'):continue
            jumps=((3,1,'12114'),(5,3,'11334'),(5,1,'244'),(3,0,'3124' if k[2] else '2234'))
        elif rule=='jump':
            if len(t)!=6:continue
            k=depth(p,t)
            if not leq(k,'111114'):continue
            jumps=((3,1,'12114'),(5,3,'11334'),(5,1,'244'))
        elif rule=='over':
            if len(t)!=6:continue
            k=depth(p,t)
            if not leq(k,'021114'):continue
            if k[2] and k[4]:continue
            jumps=((3,1,'02214'),(5,3,'02024' if k[4] else '02214'),(5,1,'244'))
        elif rule=='b72':
            if len(t)!=6:continue
            k=depth(p,t)
            if not leq(k,'012004'):continue
            jumps=((5,3,'11334'),(5,2,'1234'),(5,1,'244'),(5,0,'44'))
        elif rule in ('fan200','fan222'):
            if len(t)!=5:continue
            k=depth(p,t)
            if not leq(k,'21104' if rule=='fan200' else '21214'):continue
            jumps=((2,0,'2234'),(4,2,'2234'),(4,0,'44'))
        else:raise ValueError
        w=[rule,','.join(map(str,t)),''.join(map(str,k))]
        if rule in ('duo','halo6','arm110','halo7'):
            j=int(rule in ('halo6','halo7'))
            for u in range(1,13):
                if p[u]!=t[j] or u==t[j+1]:continue
                z=depth(p,t[:j+1]+[u]+t[j+1:])
                if z[j+1]==k[j]-1 and z[j]<=2:break
            else:raise ValueError('side with three more edges')
            w.append('L'+str(u)+'/'+''.join(map(str,z)))
        if rule in ('arm3','fork','dvarm','armU'):
            for w1 in range(1,13):
                if p[w1]!=0 or w1==t[1]:continue
                z=depth(p,[0,w1]+t[1:])
                if z[1]==k[0]-1 and z[0]<=(0 if rule=='armU' else 2):break
            else:raise ValueError('lateral subtree')
            w.append('L'+str(w1)+'/'+''.join(map(str,z)))
        for j,i,cap in jumps:
            q=p[:];q[t[j]]=t[i]
            y=depth(q,route(q,t[-1]))
            if not leq(y,cap):raise ValueError(('reconnection',rule,t,k,y,cap))
            w.append(f'{j}>{i}/'+''.join(map(str,y))+'/'+cap)
        return '\t'.join(w)
def main(order,tag):
    F=load('rooted13');a=[];s=[];stats=Counter();h=Counter()
    for row in lines('proof/intersection4.tsv'):
        i=int(row.split()[-1]);p=F[i]
        for rule in order:
            z=certificate(p,rule)
            if z:a.append(row+'\t'+z);stats[rule]+=1;break
        else:s.append(row);h[tuple(map(int,row.split()[1:3][::-1]))]+=1
    for name,r in [('removed',a),('remaining',s)]:
        Path('proof/'+name+tag+'.tsv').write_text(''.join(t+'\n' for t in r))
    print(dict(stats),'removed',len(a),'open',len(s),'d,h',sorted(h.items()))
if __name__=='__main__':main(sys.argv[2:],sys.argv[1])
