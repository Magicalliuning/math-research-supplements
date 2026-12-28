"""Optional integer implementation. The ordinary replay is self-contained Python."""
import sys
from replay_kernel import install
from replay_high import low,high_rule
from replay_minimal import read
if __name__=='__main__':
    if len(sys.argv)!=2:raise SystemExit('supply the locally compiled integer kernel')
    counts=install(sys.argv[1])
    low('low40')
    read('high40',*high_rule('high40'))
    print('PASS integer backend',counts)
