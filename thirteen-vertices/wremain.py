"""Check the union of relaxed merged rank covers without ever calling 2234."""
from pathlib import Path
from joinrank import join,within,parse,produce,check,LIM
from collections import Counter
import sys
def accepts(t,levels):
    if len(t)==4:
        a,b,c,d=t
        return within((a,join(b,c),d),levels)
    if len(t)==5 and all(q[0]<=m for q,m in zip(t,(1,1,3,3,4))):
        a,b,c,d,e=t
        return within((join(a,b),join(c,d),e),levels)
    return False
def run(op,tokens,base):
    lvls=[(tag,parse(tag)) for tag in tokens.split(',')]
    if len(set(tokens.split(',')))!=len(lvls):raise ValueError('dup')
    if any(tuple(z[0] for z in cols)!=(2,3,4) for tag,cols in lvls):raise ValueError('shape')
    catalog=Path('rank09.tsv').read_bytes()
    src=Path('open946.tsv').read_bytes()
    ref=produce(src,catalog,'bridge')[0]
    check(Path('join1.tsv').read_bytes(),ref)
    ranks={s.split()[0]:parse(s.split()[4]) for s in catalog.decode('ascii').splitlines()}
    yes=[];rest=[];co=Counter();dh=Counter()
    for s in ref.decode('ascii').splitlines(keepends=True):
        key,h,d,prof=s.split()
        hit=tuple(tag for tag,v in lvls if accepts(ranks[key],v))
        if hit:
            co[hit,int(h)]+=1
            yes.append(s[:-1]+'\t'+','.join(hit)+'\n')
        else:
            rest.append(s)
            dh[int(d),int(h)]+=1
    if len(rest)+len(yes)!=777:raise ValueError('base')
    print('additional',len(yes),sorted(co.items()),'remaining',len(rest),sorted(dh.items()))
    for end,lines in [('.tsv',rest),('.removed',yes)]:
        obj=Path(base+end);raw=''.join(lines).encode('ascii')
        if op=='build':obj.write_bytes(raw)
        elif op!='replay':raise ValueError('operation')
        z=obj.read_bytes()
        check(z,raw)
        for code,mal in [('short',z[:-1]),('extra',z+b'\n'),('deleted',z.split(b'\n',1)[1]),('dup',z+z),('altered',b'1'+z[1:])]:
            try:check(mal,raw)
            except ValueError:print('REJECT',end,code)
            else:raise ValueError('accepted '+code)
if __name__=='__main__':run(*sys.argv[1:])
