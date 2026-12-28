"""Optional C strip replay for the 4+6 certificate. Non-strip work stays in Python."""
from replay_kernel import install
from replay_duo import halo,duo_rule
from replay_minimal import read
import sys
if __name__=='__main__':
    if len(sys.argv)!=2:raise SystemExit('expected compiled integer kernel')
    stats=install(sys.argv[1])
    halo()
    read('duo82',*duo_rule('duo82'))
    print('PASS integer backend',stats)
