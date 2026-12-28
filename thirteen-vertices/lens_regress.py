"""A radial proposal from a generator with a missing C1 table must fail closed."""
from lens import *
install_lens()
box=((199,203),(146,154),(308,310))
turn=((56,64),(11,17))
for row,junk in [('radial',True),('1,0,1,core',False)]:
    ref=Bridge(box,BR,turn)
    feasible=ref.cap([V,0,0,0],[V]*4)
    if not feasible:raise ValueError('radial counterexample lost')
    try:verify_actions(ref,row)
    except ValueError:
        if not junk:raise
        print('REJECT',box,turn,row)
    else:
        if junk:raise ValueError('bad radial accepted')
        print('alternative',box,turn,row)
