"""A local, closed, seven-variable theorem. No whole-tree cut is inferred."""
from replay_crown import local56,model56,Q,D,need,Path
from replay_map import lines,load
from collections import Counter

REGION=((1357,1363),(1357,1363),(1021,1024),(6375000,6425000),(6375000,6425000),(-Q,Q),(-Q,Q))
CASE={'core':(3,0),'left':(2,1),'right':(2,2)}

def targets():
    f=load('rooted13')
    out=[]
    for r in lines('proof/intersection4.tsv'):
        _,h,d,_,num=r.split()
        if (h,d)!=('6','11'):continue
        p=f[int(num)]
        def chain(j):
            q=[j]
            while q[-1]:q.append(p[q[-1]])
            return tuple(reversed(q))
        v=[chain(j) for j in range(1,13)]
        cases=[]
        for left in v:
            if len(left)!=6:continue
            for right in v:
                if len(right)!=7 or left[1]==right[1]:continue
                reserve=set(range(13))-set(left+right)
                need(len(reserve)==1,'5 + 6 and one more vertex')
                a,=reserve
                if p[a] in left[:3]+right[:3]:tag='core'
                elif p[a]==left[3]:tag='left'
                elif p[a] in right[3:5]:tag='right'
                else:
                    need(p[a] in (left[4],right[5]),'remaining terminal')
                    tag='uncovered'
                cases.append((tag,left,right,a))
        need(cases and len({q[0] for q in cases})==1,'choice of longest paths')
        mode,l,r,x=min(cases)
        out.append((int(num),mode,','.join(map(str,l)),','.join(map(str,r)),x,p[x]))
    hist=Counter(u[1] for u in out)
    need(hist=={'core':5,'left':1,'right':2,'uncovered':2},'full path census')
    return ['\t'.join(map(str,u)) for u in sorted(out)]

def module(tag):
    center,other=CASE[tag]
    raw=Path('proof/region_'+tag+'.cert').read_bytes()
    # In this region both endpoint radii exceed the cosines of the
    # calibrated angles. Replay with both shortcut flags disabled.
    reader,p=model56(center,other,7)
    H,s,_,w,q=p
    mdl=(reader,(H,s,0,w,q))
    print('class',tag,'center',center,'extra',other,'shortcuts 0',flush=True)
    local56(REGION,raw.splitlines(True),mdl)
    for kind,data in (('truncated',raw.splitlines(True)[:-1]),('dimension',[b'S 7 0\n']),('fake empty',[b'C -1\n'])):
        try:local56(REGION,data,mdl)
        except ValueError as err:print('REJECT',kind,str(err)[:95],flush=True)
        else:raise ValueError('accepted mutation')
if __name__=='__main__':
    rows=targets()
    need(rows==lines('proof/region56.tsv'),'tree to local theorem map')
    for tag in CASE:module(tag)
    print('PASS region on 8 of 10 height-six diameter-eleven trees; no global cut')
