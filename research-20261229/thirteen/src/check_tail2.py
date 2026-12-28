"""Independent check of the clipped moment formula via the distribution of
a linear function on a tetrahedron and integer monotonicity on a separate grid."""
from replay_tail2 import price,Q,up,need
from fractions import Fraction as F
from itertools import combinations,combinations_with_replacement
from math import prod

def slice_formula(a,b,d,c):
    knots=list(map(lambda x:F(x,Q),(-Q,a,b,d)))
    c=F(c,Q)
    # Uniform barycentric coordinates. The truncated powers are the integrated
    # area, the volume beyond c, and one further integral of the volume.
    volume=density=excess=F(0)
    for x in knots:
        if x<=c:continue
        r=prod(x-y for y in knots if y!=x)
        volume+=(x-c)**3/r
        density+=3*(x-c)**2/r
        excess+=(x-c)**4/(4*r)
    if not density:
        need(not volume and not excess,'zero area')
        return 0
    t=12*(1+c)**2*(c*volume+excess)/density
    need(t>=0,'nonnegative sliced integral')
    return up(t.numerator*Q**4,t.denominator)
def original(a,b,d,c):
    A,B,D=[max(c,t) for t in (a,b,d)]
    return (Q+A)*(Q+B)*(Q+D)*(A+B+D-Q)-(Q+c)**3*(3*c-Q)
def check():
    vals=[-2*Q,-16666666,-Q-1,-Q+1,-410000,-1,0,1,1729392,2680000,3214571,3300000,3333333,3333334,3587879,3720000,4120000,4271032,4750000,10000001]
    count=tight=0
    for c in (0,1,2174613,3300000,3333333,3333334,3500000,4042103):
        for d,b,a in combinations(vals,3):
            ans=price(a,b,d,c)
            need(ans==slice_formula(a,b,d,c),'truncated power identity')
            reference=original(a,b,d,c)
            need(0<=ans<=reference,'old cap dominates')
            if ans<reference:tight+=1
            count+=1
    print('PASS independent simplex moments',count,'strict improvements',tight)
    points=vals+[-Q,Q//4,2*Q//3,3*Q//2]
    n=m=0
    for c in (0,3333333,3500000,4300000):
        for seq in combinations_with_replacement(sorted(points),3):
            f=price(*seq[::-1],c)
            need(f>=0,'negative price')
            for i in range(3):
                x=list(seq)
                x[i]+=1
                need(price(*sorted(x,reverse=True),c)>=f,'lost monotonicity')
                n+=1
            m+=1
    print('PASS ordered faces',m,'monotonicity comparisons',n)
    need(tight>0,'no change observed')
    for args in ((0,1,0,0),(0,0,1,0),(1,1,1,-1)):
        try:price(*args)
        except ValueError:pass
        else:raise ValueError('invalid rank order or section accepted')
    print('PASS reject negative section and both rank inversions')
if __name__=='__main__':check()

