"""Rational checks for the analytic proof of (7.4). No subdivisions.
The preceding matrix reduction and the endpoint example are in PROOF7.md.
"""
from exact import F, need, reject_change

LEFT=F(1,4)
RIGHT=F(11,20)
BLO=F(207,1000)
BHI=F(208,1000)
KAPPA=F(207,500)
QLO=F(1414,1000)
QHI=F(1415,1000)
RATIO=F(9,10)


def constants(tail=RIGHT):
    need(QLO>0 and QLO**2<2<QHI**2,'radical bracket')
    need(1+2*BLO<=QLO<QHI<=1+2*BHI,'B bracket')
    need(0<LEFT<tail<1 and 2-tail<(1+BLO)**2,'large d cutoff')
    need(3*BHI<1 and F(6,5)*BHI<F(1,4),'positive admissible tilt')
    need(3<8*QLO*F(266,1000),'Taylor coefficient')


def small_identity(cubic=21):
    # 2t(1+rt) times the Young margin, degree at most 6.
    # Seven distinct rational arguments prove the polynomial identity.
    for j in range(7):
        d=F(j,6)
        t=1+3*d/4
        r=d*(1-d)
        lhs=(4*t-2-2*r*t-t*t)*(1+r*t)-t*t*(1-d)
        rhs=d*d*(8+88*d+121*d*d-cubic*d**3-72*d**4)/64
        need(lhs==rhs,'small d polynomial')
    need(cubic>=0 and 121-cubic-72>=0,'coefficient positivity')


def small_caps(x=RATIO):
    need(LEFT<F(1,2) and 3*LEFT<=1,'small d location of z')
    r=LEFT*(1-LEFT)
    need(F(1,2)<x<1 and r*x<3-2*QHI,'small d square')
    # (sqrt(x)+sqrt(1-x))^2 < (1265/1000)^2 by squaring.
    s=F(1265,1000)
    need(s>1 and (s*s-1)**2>4*x*(1-x),'large a cap')
    need(BLO>r and s>1+BLO and (s-1-BLO)**2<BLO*(BLO-r),'large a square')


def end_values(k=KAPPA,first=F(83,100)):
    need(k>0,'positive coefficient')
    rows=[]
    for n,weight,d,u in ((2,k,LEFT,first),(2,k,RIGHT,F(94,100)),
                         (1,F(1,4),LEFT,F(4,5)),(1,F(1,4),RIGHT,F(9,10))):
        need(u>0,'Young parameter')
        v=u/(1+2*n*weight*d*u)
        need(v>0 and 1/v-1/u==2*n*weight*d,'Young cancellation')
        U=(1/u+u+(1-d)*v)/2+weight*d
        target=1+BLO+(weight*QLO/4 if n==2 else F(4,5)*BLO)
        need(U<target,'middle endpoint n='+str(n)+' d='+str(d))
        rows.append((n,d,U,target))
    return rows


def combine(k=KAPPA,direction=F(3,5)):
    need(F(4,5)**2+direction**2==1 and 3*(1-direction)==F(6,5),
         'Cauchy direction')
    need(k*(1+9*BHI*F(266,1000))<3*BLO,'Taylor lift')


def certify():
    constants()
    small_identity()
    small_caps()
    rows=end_values()
    combine()
    print('PASS k=7 analytic (7.4) for t=2+2*sqrt(2), no box search')
    print('PASS small d degree 6, seven exact values, sign and two squared caps')
    for n,d,U,target in rows:
        print('PASS endpoint n=%d d=%s U=%s < %s'%(n,d,U,target))
    print('PASS h=3*(c-A) both branches, Taylor slack >=',
          3*BLO-KAPPA*(1+9*BHI*F(266,1000)))


def tampers():
    reject_change('analytic k7 start tail early',constants,F(27,50))
    reject_change('analytic k7 perturb coefficient',small_identity,22)
    reject_change('analytic k7 relax first square',small_caps,F(23,25))
    reject_change('analytic k7 reduce support',end_values,F(41,100))
    reject_change('analytic k7 perturb Young parameter',end_values,first=F(9,10))
    reject_change('analytic k7 increase support',combine,F(21,50))
    reject_change('analytic k7 change unit vector',combine,direction=F(2,3))


if __name__=='__main__':
    certify()
    tampers()
