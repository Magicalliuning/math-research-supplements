"""Rank 7. Exact verification of the tilted two-row estimate and endpoint.
Only Fraction, int and outward-rounded integer square roots enter the proof.
The Hilbert-space reductions and endpoint sharpness are proved in PROOF7.md.
"""
from collections import Counter
from exact import F, need, lower, upper, decimal, reject_change

A = (1 + lower(2)) / 2  # lower enclosure; h=0 always gives gamma <= exact A
CUT = F(1, 16)
TAIL = F(11, 20)
TILTS = tuple(F(i, 40) for i in range(21))


def end_check(t_num=2, t_rad=2):
    # Exact quadratic-field multiplication (a+b sqrt(2))*(c+d sqrt(2)).
    # (A-1)t = ((-1+sqrt(2))/2)t must equal 1.
    a, b = F(t_num), F(t_rad)
    need(a > 0 and b > 0, "endpoint sign")
    need((-a+2*b)/2 == 1 and (a-b)/2 == 0, "endpoint mismatch")
    # Schmidt ratio sqrt(2)-1 yields 1/(1+r^2)+r/(1+r^2)=A.
    # 2(1+r) = (1+sqrt(2))(1+r^2).
    def mul(x, y):
        return (x[0]*y[0]+2*x[1]*y[1], x[0]*y[1]+x[1]*y[0])
    ratio = (F(-1), F(1))
    sq = mul(ratio, ratio)
    lhs = mul((2, 0), (1+ratio[0], ratio[1]))
    rhs = mul((1, 1), (1+sq[0], sq[1]))
    need(lhs == rhs and lower(2)>1 and upper(2)<2, "PPT obstruction identity")


def analytic_checks(cut=CUT, tail=TAIL, coeff=F(3, 5)):
    B = A-1
    need(0 < cut <= F(1, 2) < tail < 1, "partition")
    need(2-tail < A*A, "large-delta Cauchy bound")
    # For delta <= cut choose h=1/2.  gamma <= 1 + w,
    # w=delta*(1+m)/2.  sqrt(B*(B-w)) >= B-coeff*w.
    need(2*coeff > 1 and B > cut and B-coeff*cut > 0
         and (2*coeff-1)*B >= coeff**2*cut, "small-delta radical tangent")
    # c^2 <= 2 - D by the two concave square-root tangents.
    # D = delta*(1-m/2)+(1-delta/2)*m^2/2.
    # D >= 2 sqrt(2)*coeff*w via a quadratic with negative discriminant.
    a = F(17, 20)
    need(a*a >= 2*coeff**2 and a < 1, "small-delta slope")
    need((F(1, 2)+a)**2*cut < 2*(1-a)*(1-cut/2), "small-delta quadratic")
    # h=0 uses 0<=z<=1 and z(1-z)<=1/4.


def c_upper(d, ml, mh):
    # c decreases with delta.  Its unconstrained maximum in m occurs at
    # m = d/(2-d) by Cauchy, with monotonicity on each side.
    m = max(ml, min(mh, d/(2-d)))
    return upper((1+m)/2) + upper((1-d)*(1-m)/2)


def gamma_upper(dl, dh, mh, h):
    need(0 <= h <= 1, "tilt outside [0,1]")
    z = min(dh, 1/(2*(1+h)))
    # Largest allowed Schmidt 2x2 eigenvalue at a fixed row bias z.
    v = F(1, 4) + (1-h)*z - (1-h*h)*z*z
    g = max(1+h*dh, F(1, 2)+upper(v))
    return g + h*mh*(dh if mh >= 0 else dl)


def boxes(cut=CUT, tail=TAIL, tilts=TILTS, extra=F(0)):
    # Exact closed boxes. Children share their boundary, with no excluded face.
    stack = [(cut, tail, F(-1), F(1), 0)]
    count, deepest, worst = Counter(), 0, F(2)
    while stack:
        dl, dh, ml, mh, dep = stack.pop()
        c = c_upper(dl, ml, mh) + extra
        margin = A-c
        key = "c<=A"
        if margin <= 0:
            for h in tilts:
                g = gamma_upper(dl, dh, mh, h)
                if g < A:
                    margin = A + lower((A-1)*(A-g)) - c
                    if margin > 0:
                        key = str(h)
                        break
        if margin > 0:
            count[key] += 1
            deepest = max(dep, deepest)
            worst = min(worst, margin)
            continue
        need(dep < 32, "unproved middle box delta=%s..%s m=%s..%s" % (dl, dh, ml, mh))
        if 3*(dh-dl) >= mh-ml:
            t = (dh+dl)/2
            stack.extend(((dl, t, ml, mh, dep+1), (t, dh, ml, mh, dep+1)))
        else:
            t = (ml+mh)/2
            stack.extend(((dl, dh, ml, t, dep+1), (dl, dh, t, mh, dep+1)))
    return count, deepest, worst


def certify():
    end_check()
    analytic_checks()
    count, depth, worst = boxes()
    print("PASS k=7 t=2+2*sqrt(2), A=(1+sqrt(2))/2",
          "A_lower="+decimal(A, 20))
    print("PASS analytic [0,1/16] and [11/20,1]; middle leaves=%d depth=%d min_margin>=%s"
          % (sum(count.values()), depth, decimal(worst, 18)))
    print("tilt counts", sorted(count.items()))


def tampers():
    reject_change("k7 t+1/10^9", end_check, 2+F(1, 10**9))
    reject_change("k7 shorten middle to 51/100", analytic_checks, tail=F(1, 2)+F(1, 100))
    reject_change("k7 reduce radical slope", analytic_checks, coeff=F(1, 2))
    reject_change("k7 remove all nonzero tilts", boxes, tilts=(F(0),))
    reject_change("k7 increase cross term", boxes, extra=F(1, 20))


if __name__ == "__main__":
    certify()
    tampers()

