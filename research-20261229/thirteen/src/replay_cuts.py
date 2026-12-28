"""Check marked vertices using analytic DFS sequences and the independent isomorphisms."""
from replay_map import need,load,parent,lines
from collections import Counter
from pathlib import Path
import sys
families={'c022':('02214',((4,2,'1234'),(4,1,'244')))}
families['c9']=('010214',((3,1,'11334'),(3,0,'2234'),(5,3,'11334'),(5,1,'244')))
families.update(w024=('02024',((4,2,'1234'),(4,1,'244'))),
                wing=('011214',((3,1,'02214'),(5,3,'11334'),(5,1,'244'))),
                t2=('011124',((3,1,None),(5,3,'11334'),(5,1,'054'))))
families['m120']=('12104',((4,2,'1234'),(4,1,'334'),(4,0,'44')))
families['p120']=('12114',((4,2,'1234'),(4,1,'334'),(4,0,'44')))
families['f002']=('002104',((5,3,'11334'),(5,2,'1234'),(5,0,'54')))
families['p002']=('002114',families['f002'][1])
families['fan200']=('21104',((2,0,'2234'),(4,2,'2234'),(4,0,'44')))
families['fan222']=('21214',families['fan200'][1])
families['b88']=('000304',((3,1,'11334'),(5,3,'11334'),(5,1,'054')))
families['b107']=('000034',((2,0,'11334'),(4,2,'11334'),(4,0,'334')))
families['b320']=('00044',((3,1,'1144'),(3,0,'244')))
families['arm3']=('3124',((2,0,'334'),(3,0,'44')))
families['fork']=('424',((2,0,'44'),))
families['b72']=('012004',((5,3,'11334'),(5,2,'1234'),(5,1,'244'),(5,0,'44')))
families['over']=('021114',((3,1,'02214'),(5,3,None),(5,1,'244')))
families['jump']=('111114',((3,1,'12114'),(5,3,'11334'),(5,1,'244')))
families['anchor']=('111114',families['jump'][1]+((3,0,'3124'),))
families['anchor0']=('110114',families['jump'][1]+((3,0,'2234'),))
families['e02']=('0111114',((3,1,'021114'),(6,3,'01134')))
families['wingT']=('0101114',((3,0,'21114'),(6,3,'01034')))
families['clean33']=('0001114',((3,0,'21114'),(6,3,'00034')))
families['sext']=('0012114',((6,3,'00134'),))
families['side154']=('154',())
families['mast']=('0054',())
families['armU']=('3204',((3,0,'44'),))
families['dvarm']=('3124',((3,0,'44'),))
families['link23']=('112114',((2,0,'21114'),(5,2,'1234'),(5,0,'54')))
families['duo']=('424',((2,0,'44'),))
families['halo6']=('0424',((3,1,'044'),))
families['arm110']=('3124',((3,0,'44'),))
families['halo7']=('03124',((4,1,'044'),))
families['pair22A']=('20024',((2,0,'3224'),(4,2,'2234'),(4,0,'54')))
families['pair22T']=('22004',families['pair22A'][1])
families['cleanQ']=('0002004',((3,0,'22004'),(6,3,'00024')))
families['fork16']=('1404',((3,1,'144'),))
families['stem06']=('00404',((4,2,'0044'),))
def check_row(f,p,w):
    tag,V,orig,*skips=w
    dom,moves=families[tag];q=list(map(int,V.split(',')))
    need(len(q)==len(dom) and q[0]==0 and len(set(q))==len(q) and all(0<=x<13 for x in q),'chain')
    need(all(p[b]==a for a,b in zip(q,q[1:])),'actual parent')
    def inventory(cur,c):
        rank=[0]*len(c)
        for v in range(13):
            d=0
            while v not in c:
                v=cur[v];d+=1
                need(d<13 and v>=0,'path')
            i=c.index(v);rank[i]=max(rank[i],d)
        return ''.join('0123456789abc'[d] for d in rank)
    def ok(s,x):
        need(len(x)==len(s) and all(i<=j for i,j in zip(s,x)), 'depth bound')
    if tag in ('duo','halo6','arm110','halo7'):
        j=int(tag in ('halo6','halo7'))
        u,st=skips.pop(0).split('/')
        i=int(u[1:])
        need(u=='L'+str(i) and 1<=i<13 and i not in q and p[i]==q[j],'short branch')
        need(inventory(p,q[:j+1]+[i]+q[j+1:])==st,'complete fork')
        need(orig[j]==dom[j] and int(st[j+1])+1==int(orig[j]) and st[j]<='2','lateral height')
        ok(st[j+2:],dom[j+1:])
    if tag in ('arm3','fork','dvarm','armU'):
        u,st=skips.pop(0).split('/')
        i=int(u[1:])
        need(u=='L'+str(i) and 1<=i<13 and i not in q and p[i]==0,'first vertex of long side')
        need(inventory(p,[0,i]+q[1:])==st and st[1]==str(int(dom[0])-1) and st[0]<='2','side depths')
        if tag=='armU':need(st[0]=='0' and orig=='3204','empty local group')
        ok(st[2:],dom[1:])
    need(inventory(p,q)==orig and len(skips)==len(moves),'branch set')
    ok(orig,dom)
    if tag in ('fork16','stem06'):
        need(orig==dom and sum(map(int,orig))+len(q)==13,'exact 4+6 and two extra vertices')
    if tag=='cleanQ':need(orig==dom,'only the central arm')
    if tag in ('pair22A','pair22T'):need(orig==dom,'two paired intermediate steps')
    if tag in ('mast','side154'):need(orig==dom,'two actual depth-five arms')
    for (v,u,bound),z in zip(moves,skips):
        tmp=p[:];tmp[q[v]]=q[u]
        sh=inventory(tmp,q[:u+1]+q[v:])
        if bound is None:
            bound=z.split('/')[-1]
            need(bound in ('11334','02024','02214'),'transfer target')
        if tag=='link23' and v==2 and orig[2]=='2':bound='12114'
        if tag=='anchor' and v==3 and u==0 and orig[2]=='0':bound='2234'
        ok(sh,bound)
        need(z==f'{v}>{u}/{sh}/{bound}','reconnect')
def verify(tag):
    need(tag=='Pd', "unbound certificate set")
    rows=lines('proof/intersection4.tsv')
    ids={}
    for r in lines('proof/bijection.tsv'):
        _,s,j,p,_=r.split('\t')
        ids[s]=(int(j),list(map(int,p.split(','))))
    rem=lines('proof/removed'+tag+'.tsv')
    keep=lines('proof/remaining'+tag+'.tsv')
    f=load('rooted13');seen=set();stats=Counter();dh=Counter()
    for r in rem:
        v=r.split('\t')
        a='\t'.join(v[:5]);s=v[0];j=int(v[4])
        need(a in rows and a not in seen and ids[s][0]==j,'input binding')
        p=parent(s);q=ids[s][1]
        pp=[-1]*13
        for i in range(1,13):pp[q[i]]=q[p[i]]
        need(pp==f[j],'vertex images')
        check_row(j,pp,v[5:]);stats[v[5]]+=1;seen.add(a)
    need([r for r in rows if r not in seen]==keep and len(seen)+len(keep)==593,'residual complement')
    for r in keep:
        s,h,d,k,j=r.split()
        dh[int(d),int(h)]+=1
    need(stats=={'clean33': 31, 'c9': 117, 'wing': 40, 'link23': 49, 't2': 9, 'p002': 8, 'over': 9, 'b107': 1, 'b88': 1, 'b72': 1, 'c022': 41, 'fan222': 50, 'p120': 9, 'b320': 1, 'w024': 1, 'pair22A': 1, 'stem06': 1, 'halo6': 9, 'mast': 1, 'fork16': 1, 'duo': 52, 'side154': 1}, 'unverified rule census')
    print('PASS membership + shortcut maps',dict(stats),'added',len(seen),'cumulative',12486-len(keep),'open',len(keep))
    for d in range(9,13):
        a=[dh[d,h] for h in range(6,13)]
        print('d',d,'heights 6..12',*a,'total',sum(a))
if __name__=='__main__':verify(sys.argv[1])
