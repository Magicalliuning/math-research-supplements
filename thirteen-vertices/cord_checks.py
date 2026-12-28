from pathlib import Path
from io import StringIO
from collections import Counter
import sys
import cord44 as c
def test(phase,name):
    if phase=='tight':
        c.LO=35*c.D;c.HI=101*c.D+c.D//2
    elif phase!='base':raise ValueError('phase')
    raw=Path(name).read_bytes().decode('ascii')
    c.read('replay',StringIO(raw))
    rows=raw.splitlines(keepends=True)
    i=next(j for j,s in enumerate(rows) if ',' in s)
    w=next(j for j,s in enumerate(rows) if s=='window\n')
    def mod(j,s):return ''.join(rows[:j]+[s+'\n']+rows[j+1:])
    for label,s in [('empty',''),('head',mod(0,'')),('root window',mod(0,'window')),('x',mod(0,'X 192')),('y',mod(0,'Y 100000000')),('cut',mod(0,'Z 100')),('theta',mod(i,'-1,2')),('offset',mod(i,'2800,2')),('parts',mod(i,'0,3')),('false empty',mod(i,'empty')),('early window',mod(i,'window')),('erase',mod(w,'empty')),('extra',raw+'empty\n'),('last',raw[:-1]),('eol',raw.replace('\n','\r\n',1))]:
        if s==raw:raise ValueError('unchanged')
        try:c.read('replay',StringIO(s))
        except ValueError:print('REJECT',phase,label)
        else:raise ValueError('accepted '+label)
def scope():
    rows=Path('open946.tsv').read_text().splitlines()
    if len(rows)!=946 or len(set(rows))!=946:raise ValueError('reference')
    tally=Counter(z.split()[3] for z in rows if z.split()[1:3]==['6','10'])
    if tally!=Counter({'404':42,'414':9,'424':1,'154':1}):raise ValueError('scope')
    print('h6 d10',sorted(tally.items()),'covered by 424',sum(tally.values())-tally['154'])
if __name__=='__main__':
    scope()
    test('base','cord44a.txt')
    test('tight','low44b.txt')
