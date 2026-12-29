"""Independent rational part of the fourth trace argument and sharp endpoints.
Rays indexed by rank P. k=rank Q is used only inside the witness argument.
"""
from fractions import Fraction as F
from math import isqrt
from itertools import product
from form import req
from verify import SCHEDULE,Verifier
ONE=F(1)
T0=F(0)
PREV={4:F(1253,1000),5:F(147,100),6:F(241,125)}
def root_up(a):
    req(a>=0,'radicand')
    r=isqrt(a.numerator*10**44//a.denominator)
    req((F(r,10**22))**2<=a<F(r+1,10**22)**2,'root enclosure')
    return F(r+1,10**22)
def isolate(z,N=20):
    p={4:lambda t:2*t*t-t-2,5:lambda t:t**3+2*t*t-4*t-4,6:lambda t:t-2}[z]
    a,b=10**N,2*10**N
    while b-a>1:
        c=(a+b)//2
        if p(F(c,10**N))<0:a=c
        else:b=c
    a,b=F(a,10**N),F(b,10**N)
    req(p(a)<0<=p(b) and a>PREV[z],'root')
    if p(b)==0:a=b
    return a,b
def decimal(q,N=20):
    a=q*10**N
    req(a.denominator==1,'nonterminating input')
    s=str(int(a)).rjust(N+1,'0')
    return s[:-N]+'.'+s[-N:]
def constants(z):
    k=9-z;l=F({4:178077,5:158500,6:150000}[z],100000)
    m=l/k;n=(1-l)/4
    a={4:ONE,5:F(577351,10**6),6:F(408249,10**6)}[z]
    b={4:ONE,5:F(7,12),6:F(1,2)}[z]
    c=F(4,25) if z==5 else ONE
    t=k*m*m+4*n*n
    return k,l,m,n,a,b,c,t
def scalar(z,adjust=0):
    k,l,m,n,a,b,c,t=constants(z)
    L,U=isolate(z)
    req(l<=1+1/U and F(1,2)<t<1 and n<0<m,'anchor')
    req(4*c*(2*l-1)**2>=3,'defect')
    req(a*a>=b-F(1,k) and a>0 and b>0,'third trace')
    req(1-t<3*k*m*m and (6-2*k*b)*(1-t)<4*k*m*m,'transfer of top mean')
    req(F(1,4)-n+3*n*n<=6*m*m and 2*n*n<=6*m*m,'tails')
    def lower(T):
        d=T-t
        fu=k*m**4+4*n**4+6*m*m*d+4*m*a*d*root_up(d)+b*d*d
        return F(10,9)*T*T-2*(1-T)**2+2*c*max(0,1-T-c)-fu
    def test(h,start,kind):
        # On each interval the lower bound minus the requested upper bound
        # is concave in T. Radical evaluation is needed only at its ends.
        h+=adjust
        def gap(T):
            y=h*h
            if kind=='plain':v=y*y+(T-y)**2
            elif kind=='small':v=y*y+F(53,100)**2*(T-y)
            else:
                g=F(16,1000)
                v=y*y+(T-y-g)**2+g*g
            return lower(T)-v
        S=sorted({start,ONE}|({1-c} if start<1-c<1 else set()))
        floor=min(map(gap,S))
        req(floor>0,('spectral gap',z,h,start,kind,floor))
        print('PASS zeta',z,'T >=',start,'=> lambda >',h,kind,'endpoints',len(S),
              'rational gap >=',F(int(floor*10**12),10**12))
    if z==6:
        test(F(81,100),t,'plain')
        b0=F(53,100);g=F(16,1000);h0=F(81,100)
        req((h0+b0-1)**2>7*g and b0*b0>g and 2*h0*h0>max(b0*b0,1-g),'refinement')
        for kind in ['small','split']:test(F(826,1000),F(902,1000),kind)
        return [(F(81,100),t),(F(826,1000),F(902,1000))]
    if z==5:
        claims=[(750,t),(780,F(755,1000)),(795,F(788,1000)),(801,F(806,1000)),
              (805,F(821,1000)),(808,F(835,1000)),(811,F(847,1000)),(813,F(854,1000))]
        for h,start in claims:test(F(h,1000),start,'plain')
        return [(F(h,1000),start) for h,start in claims]
    test(F(82,100),t,'plain')
    return [(F(82,100),t)]
def connect(z,params=None):
    claims=scalar(z)
    grid,pur=params or SCHEDULE[z]
    f=Verifier(z,'round').f
    req(F(f.ell,10**24)==constants(z)[1] and claims[0][1]==constants(z)[-1],'anchor')
    req(len(grid)==len(pur)+1 and grid[-2]==f.fiber and grid[-1]==f.d and F(grid[0],f.d)<=claims[0][0],'chain')
    for (l,h),v in zip(zip(grid,grid[1:]),pur,strict=True):
        p=F(v,1 if z==4 else 1000)
        req(0<l<h<=f.d and 0<p<=1,'range')
        req(p==1 or any(F(h,f.d)<=q and (w<=p or w==claims[0][1]) for q,w in claims),'missing cap')
    print('PASS zeta',z,'all lambda intervals and purity conditions linked')
def table():
    print('rankP\tprevious\tnew_exact\tendpoint_lo\tendpoint_hi\tincrement_lo\tincrement_hi\tremaining')
    for z in [4,5,6]:
        a,b=isolate(z);p=PREV[z]
        print(z,p,{4:'(1+sqrt(17))/4',5:'root[1,2](x^3+2x^2-4x-4)',6:'2'}[z],decimal(a),decimal(b),
              decimal(a-p),decimal(b-p),0,sep='\t')
if __name__=='__main__':
    table()
    for z in (4,5,6):connect(z)

