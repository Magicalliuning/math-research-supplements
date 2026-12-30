"""Only exact rationals are read. All contacts, outer supports, gain
inequalities, total costs and the three original depth ranks are checked."""
from replay_area import analyze,F,need
from pathlib import Path
from collections import Counter
from itertools import pairwise,product
from hashlib import sha256
from copy import deepcopy
import json

def err(x):raise ValueError('noninteger token in data')
def read(p):return json.loads(Path(p).read_bytes(),parse_float=err,parse_constant=err)
def outline(v):
    def hull(P):
        ret=[]
        for x,y in P:
            while len(ret)>1:
                (a,b),(c,d)=ret[-2:]
                if (x-c)*(d-b)<(y-d)*(c-a):break
                ret.pop()
            ret.append((x,y))
        return ret[:-1]
    items=sorted(set(v))
    q=hull(items)+hull(items[::-1])
    need(len(q)>=3,'area of footprint')
    return list(pairwise(q+[q[0]]))

def verify(row):
    name=row['name']
    need(name in ('beam66','beam75','beam84'),'input')
    path='data/area/'+name+'.json'
    need(sha256(Path(path).read_bytes()).hexdigest()==row['sha256'],'fixed polygon')
    p=[tuple(map(F,xy)) for xy in read(path)['xy']]
    need(len(p)==13 and all(len(point)==2 for point in p),'point count')
    radius,shift,w,c=map(F,(row['radius'],row['shift'],row['slope'],row['stop']))
    need(radius>=0 and shift>=0,'radius and translation')
    contacts=[tuple(map(F,x)) for x in row['points']]
    boundary=outline(p)
    # A box about each proposed contact must lie in the unperturbed footprint.
    for t,z in contacts:
        x=t+shift-z*w
        for a,b in product((-radius,radius),repeat=2):
            y1,y2=x+a,z+b
            for (u,v),(j,k) in boundary:
                need((j-u)*(y2-v)>=(k-v)*(y1-u),'eroded point')
    # Rebuild enclosing lines from all 13 actual coordinate intervals.
    up=[];down=[]
    for (x,y),(u,v) in boundary:
        beta=v-y
        delta=x-u
        d=delta-w*beta
        if not d:continue
        m=max(beta*t+delta*z for t,z in p)
        value=m+radius*(abs(beta)+abs(delta))-shift*beta
        (up if d>0 else down).append((value/abs(d),-beta/abs(d)))
    ranks=sorted([shift-x-w*y+(1+abs(w))*radius for x,y in p],reverse=True)[:3]
    n=row['n'];need(type(n)is int and 1<=n<=4096,'number of intervals')
    plan=row['gains'];need(all(type(i)is int and i>=0 for i in plan),'gain scale')
    v,_=analyze(contacts,up,down,ranks,c,n,[F(x,100000) for x in plan])
    need(v<1,'area cost')
    return name,radius,w,shift,-(-v.numerator*10**8//v.denominator),n

def main():
    rows=read('proof/beam_area.json')
    summary=Counter()
    for a in rows:
        name,r,w,g,q,n=verify(a)
        summary[name]+=1
        print('PASS projected box',name,'radius',r,'slope',w,'Gx+sGy >',g,'cost up to',q,'/ 100000000 cells',n,flush=True)
    need(len(summary)>=2 and all(v>=1 for v in summary.values()),'certificate set')
    for op in ['point','gain','count','swap','digest','radius']:
        q=deepcopy(rows[0])
        if op=='point':q['points'][0][0]='17'
        if op=='gain':q['gains'][0]=10**24
        if op=='count':q['gains'].append(0)
        if op=='swap':q['gains'][0]=-1
        if op=='digest':q['sha256']='f'*64
        if op=='radius':q['radius']='4'
        try:verify(q)
        except ValueError as e:print('REJECT',op,str(e))
        else:raise ValueError('mutation accepted')
    print('PASS all projected boxes',dict(summary))
if __name__=='__main__':main()
