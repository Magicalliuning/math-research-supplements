"""Verify the tree hypotheses, complete turn interval and files attached to cuts."""
from replay_banks import *
import check_geo56 as model
from fractions import Fraction
from collections import defaultdict
def run(manifest):
    items=json.loads(Path(manifest).read_bytes(),parse_float=impossible,parse_constant=impossible)
    seen=set()
    covered=defaultdict(list)
    need(items,'nonempty list of proofs')
    for rec in items:
        name,ctrl,l,h,digest=rec
        ctrl=integer_array(ctrl,3)
        l,h=integer_array([l,h],2)
        need(name.isalnum() and name not in seen,'unique proof reference')
        seen.add(name)
        path=Path('proof')/(name+'.json')
        need(digest==sha256(path.read_bytes()).hexdigest(),'sheet hash')
        if name=='geoA':
            need((ctrl,l,h)==model.SHEETS['geoA'],'original first interval')
        else:
            data=json.loads(path.read_bytes(),parse_float=impossible,parse_constant=impossible)
            need(all(z['method'] in ('ranks','bank_moments','two_vertex_tail') for s in data['sheets'] for z in s['entries']),'table kind')
            model.SHEETS[name]=(ctrl,l,h)
        model.test(name)
        for u in model.ids(ctrl):covered[u].append((l,h))
        print('BOUND',name,digest,ctrl,l,h,flush=True)
    result={}
    for num,spans in sorted(covered.items()):
        a=0
        for l,h in sorted(spans):
            need(0<=l<h<=Q,'orientation slice')
            if l<=a:a=max(a,h)
        result[num]=a
        print('CONTINUOUS',num,0,a,'of',Q,'tangent dot above',Fraction(2*a*a,Q**2)-1 if a else 'none')
    whole=[i for i,h in result.items() if h==Q]
    print('PASS interval index',len(seen),'full trees',len(whole),whole,flush=True)
    return result
if __name__=='__main__':run('proof/turns.json')

