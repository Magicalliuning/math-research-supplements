"""Cross-check full sets and the residual diameter/height matrix, V=13 only."""
from collections import Counter
from pathlib import Path
import sys
def table(name,n):
    data=Path(name+'.tsv').read_bytes()
    rows=data.decode('ascii').splitlines()
    if data!=(''.join(s+'\n' for s in rows)).encode('ascii'):raise ValueError('encoding')
    if len(rows)!=n or len(set(z.split()[0] for z in rows))!=n:raise ValueError(name)
    out=set()
    for s in rows:
        key,h,d,k=s.split('\t')
        if len(key)!=13 or len(k)!=int(h)-3:raise ValueError('fields')
        out.add((key,int(h),int(d),k))
    return out
def check(rows):
    f=table('open593',593)
    if rows!=f:raise ValueError('set')
def result():
    a,b,c,d,e,f,g=(table(*q) for q in [('open09',1031),('open09b',1002),('open997',997),('open946',946),('open771',771),('open770',770),('open593',593)])
    x,y=table('branch8a',811),table('branch8b',595)
    j,k,l=table('join0',913),table('join1',777),table('wret1',653)
    if not (g<f<e<d<c<b<a and g<y<x<d and g<l<k<j<d and k<x):raise ValueError('nesting')
    more={r for r in x&e if len(r[3])==5 and all(int(q)<=int(t) for q,t in zip(r[3],'11234'))}
    if len(more)!=41 or (x&e)-more!=y:raise ValueError('intersection')
    if c!=b-table('high6',5):raise ValueError('054')
    last=('0123456723412',7,9,'2304')
    middle=('0123456783452',8,9,'01304')
    if e-f!={last} or y-g!={last,middle}:raise ValueError('exception')
    if (y-{last,middle})!=(f-{r for r in f if len(r[3])==5 and all(int(q)<=int(t) for q,t in zip(r[3],'11334'))}):raise ValueError('two paths')
    print('two paths 1031 1002 997 946 771 770 593 / 946 811 595 593')
    print('independent nesting 946 913 777 653 593')
    dh=Counter((r[2],r[1]) for r in g)
    if any(not (9<=v<=12 and 6<=h<=v and (v>9 or h>=8)) for v,h in dh):raise ValueError('bounds')
    print('diameter height6 height7 height8 height9 height10 height11 height12 total')
    for v in range(9,13):
        vals=[dh[v,t] for t in range(6,13)]
        print(v,*vals,sum(vals))
    print('sum',sum(dh.values()),'excluded',12486-len(g))
    for z,rows in [('last',g|{last}),('bridge',g|{middle}),('one lost',g-{min(g)}),('same size',(g-{min(g)})|{last})]:
        try:check(rows)
        except ValueError:print('REJECT',z)
        else:raise ValueError('accepted '+z)
if __name__=='__main__':result()
