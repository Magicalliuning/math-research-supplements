"""Exhaustive residual d=9 cases. No search over spatial realizations."""
from collections import Counter
from pathlib import Path
def check(raw):
    rows=raw.decode('ascii').splitlines()
    if len(set(rows))!=593 or len(rows)!=593:raise ValueError('row count')
    tally=Counter()
    for row in rows:
        key,h,d,k=row.split()
        if d!='9':continue
        s=tuple(int(z) for z in k)
        if s[-1]!=4:raise ValueError('end')
        if h=='8' and len(s)==5:
            if k=='00044':
                if key!='0123456784567':raise ValueError('broom')
                tally['00044']+=1
            elif s[1]==2 and s[0]<=1 and s[0]+s[2]+s[3]<=2:tally['second depth 2']+=1
            else:raise ValueError('unclassified')
        elif h=='9' and len(s)==6 and s[0]==0 and sum(s[:-1])<=3 and key.count('1')==1:
            tally['root leaf']+=1
        else:raise ValueError('height')
    if tally!=Counter({'root leaf':177,'second depth 2':51,'00044':1}):raise ValueError('totals')
    return sorted(tally.items())
if __name__=='__main__':
    src=Path('open593.tsv').read_bytes()
    print('d=9',check(src))
    for label,a,b in [('deep',b'\t00044\n',b'\t00144\n'),('second',b'\t02004\n',b'\t01004\n'),('key',b'0123456784567',b'0123456784566'),('height',b'\t8\t9\t',b'\t7\t9\t')]:
        bad=src.replace(a,b,1)
        if bad==src:raise ValueError('no edit')
        try:check(bad)
        except ValueError:print('REJECT',label)
        else:raise ValueError('accepted '+label)
