"""Short fail-closed tests for the three additional complete proof readers."""
from pathlib import Path
from io import StringIO
from contextlib import redirect_stdout
import sys

def attacks(mode,name):
    if mode=='front':
        from last import read_last
        check=lambda f:read_last('14,28,45,77',f)
    elif mode=='inside':
        from lastinside import read_inside
        check=lambda f:read_inside('14,28,45,77',f)
    elif mode=='rc':
        from reverse_cut import read_cut as check
    else:raise ValueError('mode')
    raw=Path(name).read_bytes().decode('ascii')
    rows=raw.splitlines()
    n=next(i for i,z in enumerate(rows) if ',' in z)
    k=next(i for i,z in enumerate(rows) if z.startswith('S '))
    def change(i,z):
        return '\n'.join(rows[:i]+[z])+'\n'
    def edit(j,p,z):
        a=rows[j].split(';')
        v=a[0].split(',')
        v[p]=z
        a[0]=','.join(v)
        return change(j,';'.join(a))
    tests=[('empty',''),('invalid','/\n'),('extra root','radial\n1\n'),('missing',''.join(z+'\n' for z in rows[:n])),('root lower','A 0 0\n'),('root upper','A 0 360\n'),('negative index','A -1 1\n'),('large index','A 77 1\n'),('turn lower','S 0 -64\n'),('turn upper','S 0 64\n'),('turn displaced',change(k,'S 4 2')),('false empty',change(n,'radial')),('missing action',change(n,'open')),('bad edge',edit(n,0,'0')),('large cut',edit(n,1,'100000001')),('negative cut',edit(n,1,'-1')),('large axis',edit(n,2,'900')),('bad operation',edit(n,3,'window')),('after proof',change(n,rows[n]+';'+rows[n])),('ending',change(n,rows[n])[:-1])]
    if mode!='inside':
        limit=18 if mode=='rc' else 12
        j=next(i for i,z in enumerate(rows) if ',' in z and any(int(a.split(',')[2])>=limit for a in z.split(';')))
        a=rows[j].split(';')
        ix=next(i for i,v in enumerate(a) if int(v.split(',')[2])>=limit)
        for t,p,v in [('wrong reverse',3,'tail'),('moved reverse',0,'1' if a[ix][0]!='1' else '2')]:
            u=a[ix].split(',')
            u[p]=v
            tests.append((t,change(j,';'.join(a[:ix]+[','.join(u)]+a[ix+1:]))))
    for tag,s in tests:
        if s==raw:raise ValueError('unchanged')
        try:
            with redirect_stdout(StringIO()):check(StringIO(s))
        except ValueError as e:
            if tag in ('bad edge','large cut','negative cut','large axis','bad operation','after proof','wrong reverse','moved reverse','false empty') and str(e)=='missing leaf':
                raise ValueError('failure was only truncation')
            print('REJECT',tag,flush=True)
        else:raise ValueError('accepted '+tag)
if __name__=='__main__':attacks(*sys.argv[1:])
