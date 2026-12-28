"""Small exact checks for the comparison and the equal-capacity reduction."""
from fractions import Fraction as F
from itertools import product
from math import floor


def require(test, name):
    if not test:
        raise AssertionError(name)


def quadrilateral(a, b):
    # Vertices 0, e1, (a,b), e2 in this order, a > 1 and 0 < b < 1.
    # f = x + y. Integrate endpoint evaluations by exact degree-2 quadrature.
    def integrate(l, r, function):
        return (r-l)*(function(l)+4*function((l+r)/2)+function(r))/6
    def row(lo, hi, low, high):
        return integrate(lo, hi, lambda x: (high(x)-low(x))*(x+high(x)))
    z, o = F(0), F(1)
    dx = (row(z,b,lambda y:z,lambda y:1+(a-1)*y/b)
          + row(b,o,lambda y:z,lambda y:a*(1-y)/(1-b)))
    dy = (row(z,o,lambda x:z,lambda x:1+(b-1)*x/a)
          + row(o,a,lambda x:b*(x-1)/(a-1),lambda x:1+(b-1)*x/a))
    lhs = (a+b)*(1+a+b)/2  # sum of two independent triangle moment integrals, times 3
    gap = b*(a+b-1)*(a-1)/(6*a)
    require(lhs-dx-dy == gap > 0, "missing lower endpoints not detected")
    for i,j in product(range(1,5),repeat=2):
        x,y=F(i,7),F(j,7)
        p=max(x+(1-a)*y/b,(1-b)*x/a+y)
        require(p == x+(1-a)*y/b+max(0,(a+b-1)*(y/b-x/a)), "linear parts")
    print("non-downward domain",a,b,"strict flux gap",gap)


def rounding():
    # Rational common-threshold rounding. Test negative inputs and discontinuities too.
    count=0
    failed_independent=False
    for n,den in [(3,5),(4,3),(5,2)]:
        for nums in product(range(-den,den+1),repeat=n-1):
            vals=[F(i,den) for i in nums+(-sum(nums),)]
            means=[F(0)]*n
            for k in range(den):
                v=F(2*k+1,2*den)
                out=[]
                for i,x in enumerate(vals):
                    y=floor(v+x)-floor(v)
                    out.append(y)
                    means[i]+=F(y,den)
                    require(abs(y-x)<1,"step radius")
                    v+=x
                require(sum(out)==0,"row sum")
            require(vals==means,"rounded marginals")
            failed_independent |= sum(floor(x+F(1,2)) for x in vals)!=0
            count+=1
    require(failed_independent,"unbalanced rounding mutation was not detected")
    print("rounding cases",count,"nearest-integer mutation rejected")


def positive_grid():
    def perm(m,j):
        k=(j+m)%(2*m+1)
        l=3*m-j-k
        return j-m,k-m,l-m
    for a,b in [(2,3),(5,4),(8,7)]:
        A=set(product(range(-a,a+1),range(-b,b+1)))
        words=[list(zip(perm(a,i),perm(b,j))) for i,j in product(range(2*a+1),range(2*b+1))]
        require(all(tuple(map(sum,zip(*w)))==(0,0) for w in words),"grid sum")
        require(all({w[i] for w in words}==A for i in range(3)),"grid capacity")
        # Each word gets mass one. Dual f=1 has the same cost.
        require(len(A)==len(words),"duality")
        print("n=3 box",a,b,"matched",len(words),"dual",len(A))


def negative_grid():
    # Out-of-scope n=2 in dimension 2. K = { -4 <= x <= 5, |y| <= 14-x }.
    # Pair feasibility is exactly membership in A intersect -A.
    require(14*F(25-16,2)==F(125+64,3),"trapezoid centroid")
    volume=2*(14*9-F(25-16,2))
    overlap=4*(14*4-F(16,2))
    require((volume,overlap)==(243,192),"trapezoid area")
    for k in (1,4,12,25):
        h=F(1,k)
        matched=sum(2*(14*k-abs(j))+1 for j in range(-4*k,4*k+1))
        m=h*h*matched
        low=(1-h/4)**2*overlap
        high=(1+h/8)**2*overlap
        require(low<=m<=high,"packing estimate")
        if k>=4:
            require(m<(1-h/4)**2*volume,"negative certificate")
        print("n=2 control",k,"lower",low,"scaled matching",m,"upper",high,
              "strict refutation",m<(1-h/4)**2*volume)


def square():
    # ∫_0^(1/6) (1-6u) du, ∫_0^(1/6) 2u(1-6u) du.
    s=F(1,6)
    require(s-3*s*s==F(1,12) and s*s-4*s**3==F(1,108),"moment gaps")
    for u in (F(1,30),F(1,6),F(1,2)):
        require((F(1,2)+u)**2-(F(1,2)-u)**2==2*u,"union bound")
    print("square moment lower bounds",F(1,12),F(1,108))


if __name__=="__main__":
    quadrilateral(F(3,2),F(2,3))
    quadrilateral(F(9,7),F(4,5))
    square()
    rounding()
    positive_grid()
    negative_grid()
    print("PASS exact local controls only")
