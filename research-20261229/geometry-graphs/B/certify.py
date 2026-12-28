"""Construct and cross-check exact graph and Lean certificates from a focused run.
Run from the project root. Missing output files only in generation mode."""
from pathlib import Path
import json, sys
from verify_join import fromlog, typed_equal, parse, tests
from swap_witness import check, emit
from join_instance import render
from structure import audit, require

def main():
    k,tag = int(sys.argv[1]),sys.argv[2]
    write = '--write' in sys.argv[3:]
    with open(f'logs/{tag}.log') as f:
        sys.stdin=f
        hits=list(fromlog(k))
    require(hits,'no hits')
    checked=[]
    for j,z in enumerate(hits):
        n=z['n']
        suffix=chr(ord('a')+j)
        key=str(n)+suffix
        v,d,w=check(z)
        a,b=audit(key,0,z),audit(key,1,w)
        require(a['profile']!=b['profile'])
        require(a['counts']==b['counts'])
        checked.extend([a,b])
        print('FULL exact',n,z['m'],z['connected'],'trees',z['by_size'][n-1], 'cut',z['k'],'t',z['t'])
        print('L/R',(z['left']['Y'],z['left']['B']),(z['right']['Y'],z['right']['B']))
        for q in [z,w]:
            print('degrees', sorted(sum(i in e for e in q['edges']) for i in range(n)))
        swap=emit(z,v,d).replace(f'import Joined{n}',f'import Joined{key}').replace(f'Case{n}',f'Case{key}')
        files=[(f'lean/Joined{key}.lean',render(z,suffix)), (f'lean/Swap{key}.lean',swap),
               (f'B/paired{key}.json',json.dumps([z,w]))]
        for name,data in files:
            if write:
                with open(name,'x') as f: f.write(data+'\n')
            require(Path(name).read_text()==data+'\n','file mismatch: '+name)
        require(typed_equal(parse(f'B/paired{key}.json'),[z,w]))
        print('PASS',key,flush=True)
    require(len(checked)==len({x['profile'] for x in checked}),'duplicate graphs')
    tests(hits[0])
    print('DISTINCT by neighbor profile:',len(checked))
if __name__=='__main__': main()
