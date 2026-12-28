from chain_proof import visit,Model
from io import StringIO
from contextlib import redirect_stdout
from pathlib import Path
import sys


def negative_tests(K,data,factory=Model):
    rows=data.splitlines(True)
    j=next(i for i,v in enumerate(rows) if ',' in v)
    instr=rows[j].rstrip().split(';')
    i,z,a,kind=instr[0].split(',')
    def replace_first(x):
        return ''.join(rows[:j])+';'.join([x]+instr[1:])+'\n'+''.join(rows[j+1:])
    tests=[
        ('gap',''.join(rows[1:])),
        ('extra',data+'radial\n'),
        ('unknown',replace_first(','.join((i,z,a,'none')))),
        ('bad_index',replace_first(','.join((i,z,'-1',kind)))),
        ('bad_edge',replace_first(','.join(('99',z,a,kind)))),
        ('radius',replace_first(','.join((i,'100000001',a,kind)))),
        ('fake_open',replace_first('open')),
        ('false_radial',replace_first('radial')),
        ('empty',''),
        ('duplicate_closure',''.join(rows[:j])+rows[j].rstrip()+';'+instr[0]+'\n'+''.join(rows[j+1:]))]
    for name,val in tests:
        if val==data:raise ValueError('unchanged')
        try:
            with redirect_stdout(StringIO()):visit(K,StringIO(val),False,factory=factory)
        except ValueError:
            print('REJECT',name)
        else:raise ValueError('accepted '+name)


if __name__=='__main__':
    K=tuple(map(int,sys.argv[1]))
    data=Path(sys.argv[2]).read_text(encoding='ascii')
    negative_tests(K,data)
