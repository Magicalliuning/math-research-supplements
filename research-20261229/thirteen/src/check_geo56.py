"""Attach completed product sheets to the precise rooted-tree hypotheses."""
from replay_geo56 import *
from replay_region import targets
from copy import deepcopy
from fractions import Fraction
SHEETS={'geoA':((3,0,0),0,500000)}
def ids(ctrl):
    central,extraL,extraH=ctrl
    rows=[]
    for row in targets():
        i,tag,first,second,leaf,p=row.split()
        a,b=(list(map(int,u.split(','))) for u in (first,second))
        q=int(p)
        if q in a[:central]+b[:central]:
            rows.append(int(i));continue
        for path,v in zip((a,b),(extraL,extraH)):
            if q in path[3:-2] and v==1:rows.append(int(i))
            if v==2 and q==path[-2]:rows.append(int(i))
    need(len(rows)==len(set(rows)) and rows,'strong alignment')
    return rows
def test(key):
    ctrl,u,v=SHEETS[key]
    rows=ids(ctrl)
    if ctrl==(3,0,0):need(rows==[5520,5521,5533,5587,9214],'central leaf cases')
    raw=Path('proof/'+key+'.json').read_bytes()
    digest=sha256(raw).hexdigest()
    data=json.loads(raw,parse_float=impossible,parse_constant=impossible)
    need(tuple(data['model'])==ctrl and data['range']==[u,v],'turn scope')
    last=u
    regions=0
    for x in data['sheets']:
        a,b=x['turn']
        need(last==a<b,'sheet intervals')
        last=b
        groups=[scope_groups(z) for z in x['banks']]
        keep=set(product(*(range(len(z)) for z in groups)))
        for d in x['entries']:
            sets=[masks(len(g),p) for g,p in zip(groups,d['sets'],strict=True)]
            for h in product(*sets):
                need(h in keep,'product belongs to one group only')
                keep.remove(h)
            regions+=1
        need(not keep,'whole product')
    need(last==v,'full theorem range')
    bank=data['sheets'][0]['banks'][0]
    a=scope_groups(bank)[0]
    L,H,P,T=a[0]
    bad=deepcopy(bank);bad[0].pop(0)
    cover=[(0,N,0,Q)]
    for name,check in [
         ('missing tile',lambda:scope_groups(bad)),
         ('duplicate tile',lambda:scope_groups(bank+[bank[0]])),
         ('unpaid interval',lambda:partition(a[1:],a)),
         ('repeated interval',lambda:partition(a+a,a)),
         ('negative box',lambda:partition([(L,H,T,P)],a)),
         ('transposed gap',lambda:partition([(0,N//2,0,Q),(N//2,N,1,Q)],cover)),
         ('empty group',lambda:masks(3,0)),
         ('surplus flag',lambda:masks(3,8)),
         ('rank substitution',lambda:rankcheck((0,0,0),0,ctrl,(cover,cover))),
         ('noninteger endpoints',lambda:integer_array([1,False],2))]:
        try:check()
        except ValueError:print('REJECT',name)
        else:raise AssertionError(name)
    print('PASS model',key,digest,ctrl,rows,'turn',u,v,'s',1-Fraction(2*v*v,Q**2),1-Fraction(2*u*u,Q**2),'domains',regions,flush=True)
if __name__=='__main__':
    for key in sys.argv[1:]:test(key)

