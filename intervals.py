"""Rational cross-check of the extension from rank-k projections to effects.
No data from the Lean computation are imported. Only integer and Fraction
arithmetic. Signs of radical inequalities are decided by squaring.
Run in the dedicated WSL2 directory, with -B -E -s -S.
"""
from fractions import Fraction as F
from pathlib import Path
import ast,csv,sys
ROOT=Path(__file__).resolve().parents[1]
OUT=ROOT/'certificates'/'intervals.tsv'
ONE=F(1)
RANGES={
    # (k, ell, lower eigenvalue, upper eigenvalue, range of t, guaranteed tube)
    4:(5,F(178077,100000),F(78077,1102693),F(178077,1102693),F(100000,78077),F(21,10**8)),
    5:(4,F(317,200),F(117,2053),F(317,2053),F(200,117),F(16,10**7)),
    6:(3,F(149999,100000),F(49999,1049991),F(149999,1049991),F(100000,49999),F(27,10**8)),
}
def check(test,name):
    if not test:raise ValueError(name)
def audit():
    tree=ast.parse(Path(__file__).read_text())
    for x in ast.walk(tree):
        if isinstance(x,ast.Constant):
            check(type(x.value) not in (float,complex),'numeric literal')
        if isinstance(x,ast.Call):
            check(not isinstance(x.func,ast.Name) or x.func.id not in ('float','complex','eval','exec'),'call')
def enclosure(x,n=20):
    m=10**n
    def show(v):
        s=str(v).zfill(n+1)
        return s[:-n]+'.'+s[-n:]
    l=x.numerator*m//x.denominator
    u=-((-x.numerator*m)//x.denominator)
    return show(l),show(u)
def read():
    with (ROOT/'bounds.tsv').open() as f:
        rows={int(r['rankP']):r for r in csv.DictReader(f,delimiter='\t')}
    check(rows.keys()==RANGES.keys(),'ranks')
    return rows
def bounds(p,v,row):
    k,ell,lo,hi,end,width=v
    check(k+p==9 and 1<ell<2,'parameter')
    a,b=F(row['endpoint_lo']),F(row['endpoint_hi'])
    def f(x):
        if p==4:return (2*x-1)*x-2
        if p==5:return ((x+2)*x-4)*x-4
        return x-2
    check(1<a<=b<=2 and f(a)<=0<=f(b) and b-a<=F(1,10**20),'root bracket')
    # Scalar polynomial is strictly increasing on [1,2].
    check(ell<1+ONE/b,'strict price')
    check(0<lo<hi and p*hi+k*lo==1,'trace')
    check(hi-lo==ONE/(9*ell-k) and hi/(hi-lo)==ell,'stated intervals')
    check(end==(hi-lo)/lo and end>b,'PPT-only extension')
    check(lo==ONE/(9+p*end) and hi==(1+end)/(9+p*end),'end')
    lower_slack=ONE/(9+p*b)-lo
    upper_slack=hi-(1+b)/(9+p*b)
    check(F(21,10**8)<=width<=min(lower_slack,upper_slack),'tube')
    # Exact sign after clearing denominators. This is the box margin, not
    # the radius of the largest neighbourhood with no PPT entanglement.
    for slack,q in ((lower_slack,p),(upper_slack,k)):
        check(slack*(9+p*b)*(9*ell-k)==q*(1-b*(ell-1)),'cleared slack')
    # Add s*Y^Gamma with Y any density matrix. Its spectrum lies in
    # [-s,s]. After normalizing by 9+p*t+s, the two residuals after
    # clearing D are p*(1-t*(ell-1))-(D+ell-1)*s and
    # k*(1-t*(ell-1))-(D-ell)*s, affine in both t and s.
    D=9*ell-k
    q=F(1,3)
    check((D+ell-1)*q<p and (D-ell)*q<k,'uniform perturbation slopes')
    for t in (F(0),a,b,end):
        c=q*(1-t*(ell-1))
        check(c>=0,'perturbation')
        for s in (F(0),c):
            n=9+p*t+s
            check((1-s-lo*n)*D==p*(1-t*(ell-1))-(D+ell-1)*s>=0,'buffer below')
            check((hi*n-1-t-s)*D==k*(1-t*(ell-1))-(D-ell)*s>=0,'buffer above')
    check(q*(1-b*(ell-1))>0,'positive endpoint buffer')
    return (p,k,ell,lo,hi,end,width,lower_slack,upper_slack,
        enclosure(q*(1-b*(ell-1)))[0],enclosure(q*(1-a*(ell-1)))[1],
        enclosure(end-b)[0],enclosure(end-a)[1])
def levels(p,v,wrong=False):
    k,L,_,_,_,_=v
    m=L/k
    y=(1-L)/4
    a,b,c={4:(ONE,ONE,ONE),5:(F(577351,10**6),F(7,12),F(4,25)),
           6:(F(408249,10**6),F(1,2),ONE)}[p]
    T0=k*m*m+4*y*y
    check(k*m+4*y==1 and m>0>y and F(1,2)<T0<1,'moment parameters')
    check(a>0 and b*k>=1 and b-ONE/k<=a*a,'third moment')
    check(3<=4*c*(2*L-1)**2,'fixed effect stationarity')
    check(1-T0<=3*k*m*m and (6-2*k*b)*(1-T0)<=4*k*m*m,'transfer')
    check(F(1,4)-y+3*y*y<=6*m*m and 2*y*y<=6*m*m,'tail')
    if p==6:
        check((m,y)==(F(149999,300000),-F(49999,400000)),'lowered spectral target')
        lines=(ROOT/'logs'/'strict6_python.log').read_text()
        for tag in ['round','det']:
            check('reduced objective '+tag+' price '+str(L)+' families 2018 matrices 22198 ' in lines,
                  'Gram prices')
    gaps=[]
    def compare(q,start,branch='ordinary'):
        q=ONE if wrong else F(q,1000)
        check(F(1,2)<=q<=1 and T0<=start<1,'window')
        pts={start,ONE}
        if start<1-c<1:pts.add(1-c)
        for T in sorted(pts):
            d=T-T0
            A=F(10,9)*T*T-2*(1-T)**2+2*c*max(1-T-c,0)
            B=k*m**4+4*y**4+6*m*m*d+b*d*d
            if branch=='ordinary':G=q**4+(T-q*q)**2
            if branch=='small':G=q**4+F(53,100)**2*(T-q*q)
            if branch=='split':G=q**4+(T-q*q-F(2,125))**2+F(2,125)**2
            free=A-B-G
            disc=free**2-16*m*m*a*a*d**3
            check(free>0 and disc>0,('gap',p,q,T,branch))
            gaps.append(disc)
            if branch!='ordinary':
                # Independently check the quadratic majorant used in Lean.
                c1=F(217,500)
                c2=F(2,25)
                check(c1*c1>=1-T0 and c1<=F(1,2) and d>=c2,'majorant domain')
                check(free>4*m*a*(c1*d-c2*(1-T)),'quadratic majorant')
    if p==4:compare(820,T0)
    if p==5:
        compare(750,T0)
        for q,j in [(780,755),(795,788),(801,806),(805,821),
                    (808,835),(811,847),(813,854)]:
            compare(q,F(j,1000))
    if p==6:
        compare(810,T0)
        q,z,g=F(81,100),F(53,100),F(2,125)
        check((q+z-1)**2>=7*g and z*z>=g and 2*q*q>=max(z*z,1-g),'seven tails')
        for branch in ('small','split'):compare(826,F(451,500),branch)
    return T0,len(gaps),min(gaps)
def run():
    audit()
    rows=read()
    result=['rankP\trankQ\tell\tlo\thi\tstop\twidth\tlo_slack_lb\thi_slack_lb\tbuffer_lo\tbuffer_hi\tstop_minus_root_lo\tstop_minus_root_hi']
    rejects=0
    for p,v in RANGES.items():
        data=bounds(p,v,rows[p])
        result.append('\t'.join(map(str,data)))
        T0,n,minimum=levels(p,v)
        print('PASS rank',p,'ell',v[1],'T0',T0,'endpoint tests',n,'min squared comparison',minimum)
        print('PASS rank',p,'bounds',v[2],v[3],'stop',v[4],'width',v[5],
              'extra parameter enclosure',data[-2],data[-1])
        print('PASS rank',p,'uniform partial-transpose buffer enclosure',data[-4],data[-3])
        for i,name in [(2,'lower'),(3,'upper'),(4,'stop'),(5,'width'),(6,'threshold')]:
            t=list(v)
            if i<6:t[i]+=F(1,1000)
            try:
                if i==6:levels(p,tuple(t),wrong=True)
                else:bounds(p,tuple(t),rows[p])
            except ValueError:
                rejects+=1
                print('PASS rejected rank',p,name)
            else:raise AssertionError(('accepted fault',p,name))
    b=('\n'.join(result)+'\n').encode()
    if '--write' in sys.argv and not OUT.exists():
        with OUT.open('xb') as dest:dest.write(b)
    check(OUT.read_bytes()==b and rejects==15,'file or control mismatch')
    print('PASS 3 rational spectral boxes, 3 strict tube bounds, 15 negative controls')
if __name__=='__main__':run()
