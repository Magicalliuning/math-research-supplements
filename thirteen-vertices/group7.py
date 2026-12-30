"""Exact overlap of the two outstanding height-seven, diameter-nine caps."""
from tree13 import checked_levels,paths,lcas,code
from residue import signature,leq
from collections import Counter
from pathlib import Path
import sys
def rows(reference):
    data=[];co=Counter()
    for v in checked_levels():
        if max(v)!=7:continue
        mat=lcas(paths(v))
        d=max(v[i]+v[j]-2*t for i,row in enumerate(mat) for j,t in enumerate(row))
        if d!=9:continue
        k=signature(v,mat)
        if not leq(k,(2,3,4,4)) or sum(k[:-1])>5:raise ValueError('tree budget')
        if leq(k,(1,1,4,4)) or leq(k,(1,2,3,4)):continue
        mask=int(leq(k,(2,2,3,4)))+2*int(leq(k,(2,3,2,4)))
        if not mask:raise ValueError('uncovered')
        co[mask]+=1
        data.append(f'{code(v)}\t7\t9\t{code(k)}\t{mask}\n')
    check=[s for s in Path(reference).read_bytes().decode('ascii').splitlines() if s.split()[1:3]==['7','9']]
    if [s.rsplit('\t',1)[0] for s in data]!=check:raise ValueError('reference')
    return ''.join(data).encode('ascii'),co
def validate(data,ref):
    if data!=ref:raise ValueError('membership')
if __name__=='__main__':
    op,old,name=sys.argv[1:]
    ref,co=rows(old)
    if op=='build':Path(name).write_bytes(ref)
    elif op!='replay':raise ValueError('operation')
    data=Path(name).read_bytes()
    validate(data,ref)
    print('2234 only',co[1],'2324 only',co[2],'both',co[3],'union',sum(co.values()))
    for key,z in [('empty',b''),('extra',ref+b'\n'),('short',ref[:-1]),('alter',b'1'+ref[1:]),('omit',ref.split(b'\n',1)[1])]:
        try:validate(z,ref)
        except ValueError:print('REJECT',key)
        else:raise ValueError('accepted '+key)
