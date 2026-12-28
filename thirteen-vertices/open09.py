"""V=13 only. Conditional list after full K=01234."""
from open06 import run,RULES
from residue import trees,leq
from collections import Counter
import sys
NEW=RULES+('244','1144','01234')
if __name__=='__main__':
    run(*sys.argv[1:],NEW)
    levels=Counter()
    for _,h,d,k in trees():
        n=sum(leq(k,tuple(map(int,s))) for s in NEW)
        levels[n]+=1
    print('matches per tree',sorted(levels.items()))
