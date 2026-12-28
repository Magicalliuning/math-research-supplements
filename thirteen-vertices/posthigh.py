"""V=13 exact subtraction of previously audited 054 and optional depth caps."""
from pathlib import Path
from collections import Counter
from residue import leq
from cumulative import create
import sys

def subtract(base,removed,rules):
    allrows=base.decode('ascii').splitlines(keepends=True)
    if len(set(allrows))!=1002 or len(allrows)!=1002:raise ValueError('base inventory')
    high=[s for s in allrows if s.split()[1:]==['6','10','054']]
    if len(high)!=5 or ''.join(high).encode('ascii')!=removed:raise ValueError('high set')
    keep=[];mask=Counter();dh=Counter()
    for row in allrows:
        tree,h,d,k=row.split()
        if row in high:continue
        a=tuple(int(x,13) for x in k)
        hits=tuple(token for token in rules if leq(a,tuple(map(int,token))))
        if hits:
            mask[hits]+=1
        else:
            dh[int(d),int(h)]+=1
            keep.append(row)
    if len(keep)+sum(mask.values())!=997:raise ValueError('union')
    return ''.join(keep).encode('ascii'),mask,dh

def check(raw,ref):
    if raw!=ref:raise ValueError('different set')

def main(op,tag,name):
    rules=tuple(tag.split(',')) if tag!='-' else ()
    for q in rules:
        if len(q)<3 or len(q)>6 or not q.endswith('4') or any(t not in '01234' for t in q):raise ValueError('rule')
    if len(set(rules))!=len(rules):raise ValueError('duplicate')
    base=Path('open09b.tsv').read_bytes()
    check(base,create('b')[0])
    high=Path('high6.tsv').read_bytes()
    ref,mask,counts=subtract(base,high,rules)
    if op=='build':Path(name).write_bytes(ref)
    elif op!='replay':raise ValueError('operation')
    raw=Path(name).read_bytes()
    check(raw,ref)
    print('rules',rules,'overlap',sorted(mask.items()))
    print('V13 remaining',sum(counts.values()),'diameter and height',sorted(counts.items()))
    print('diameter',sorted(Counter(int(s.split()[2]) for s in raw.splitlines()).items()))
    for side,data in [('empty',b''),('first',raw.split(b'\n',1)[1]),('short',raw[:-1]),('extra',raw+b'\n'),('edited',b'1'+raw[1:]),('reinsert',raw+high)]:
        if raw==data:raise ValueError('unchanged')
        try:check(data,ref)
        except ValueError:print('REJECT',side)
        else:raise ValueError('accepted '+side)
    for tag,data in [('high miss',high[:-1]),('high extra',high+high),('wrong group',high.replace(b'054',b'154'))]:
        try:subtract(base,data,rules)
        except ValueError:print('REJECT',tag)
        else:raise ValueError('accepted '+tag)
if __name__=='__main__':main(*sys.argv[1:])
