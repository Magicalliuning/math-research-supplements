#!/usr/bin/env python3
"""Zero-float arbitrary-precision Python integer verifier for Topic 23 Wave-1 exclusions.

NO floating-point operations anywhere in verification logic:
  - Uses ONLY Python arbitrary-precision `int` and `math.isqrt` (no int64 overflow possible).
  - Scale S = 1 << 60 (~1.15e18, ~18 decimal digits).
  - Machin formula for pi with exact alternating-series remainder bounds.
  - Exact Taylor series for sin/cos on [0, pi/2] with alternating-series remainder bounds.
  - Exact Chebyshev minor check for eq (3) containing balls (O(k) exact integer ratios).
  - Exact eq (2) backward transfer verification for t_req bounds.
  - Exact eq (5)-(7) earlier-arc enclosure (true peak th = (i/n)*phi, exact monotonic M_hi/x_lo/x_hi).
  - Exact eq (8) cap rule with 2-point refinement F(s) = sqrt((s-a)^3 * (s+3a)).
  - Exact 0thomas convex-layer direct comparison (gain on [Q/3, P/3], loss on [P/3, a] + atom).
  - Exact 0thomas one-side slope certificate (5-coeff cubic Bernstein on [P/3, a] + quadratic atom)
    and 2-side joined slope / outer-cut certificates.
  - Exact 0thomas `combos` projected lower support with chord-intersection `pack` for n=3,4.
  - Built-in self-tests and negative/tamper tests.
"""
import argparse
import functools
import hashlib
import json
import math
import sys
import time

# Fixed-point scale: 2^60. All arithmetic uses arbitrary-precision Python int.
SHIFT = 60
S = 1 << SHIFT
S2 = S * S
S3 = S2 * S
S4 = S3 * S
PSHIFT = 24
SP = S << PSHIFT  # extra precision for pi and trig series


def fl_div(a, b):
    """Exact floor(a / b) for integers a, b with b != 0."""
    if b < 0:
        a, b = -a, -b
    return a // b


def ce_div(a, b):
    """Exact ceil(a / b) for integers a, b with b != 0."""
    if b < 0:
        a, b = -a, -b
    return -((-a) // b)


def mul_lo(a, b, sc=S):
    if sc == S:
        return (a * b) >> 60
    return fl_div(a * b, sc)


def mul_hi(a, b, sc=S):
    if sc == S:
        return -((-(a * b)) >> 60)
    return ce_div(a * b, sc)


def sqrt_lo(x):
    if x < 0:
        raise ValueError("sqrt_lo of negative")
    return math.isqrt(x)


def sqrt_hi(x):
    if x < 0:
        raise ValueError("sqrt_hi of negative")
    s = math.isqrt(x)
    return s if s * s == x else s + 1


def iv_mul(al, ah, bl, bh, sc=S):
    p1 = al * bl
    p2 = al * bh
    p3 = ah * bl
    p4 = ah * bh
    return fl_div(min(p1, p2, p3, p4), sc), ce_div(max(p1, p2, p3, p4), sc)


def iv_pow_nn(al, ah, k):
    """Exact interval [al, ah]^k for 0 <= al <= ah, integer k >= 0 (scale S)."""
    rl, rh = S, S
    for _ in range(k):
        rl = mul_lo(rl, al)
        rh = mul_hi(rh, ah)
    return rl, rh


def _atan_inv_iv(m, sc):
    """Exact [lo, hi] for sc * atan(1/m), integer m >= 5, alternating series."""
    lo_sum = 0
    hi_sum = 0
    m2 = m * m
    denom_pow = m
    k = 0
    while True:
        d = (2 * k + 1) * denom_pow
        t_lo = sc // d
        t_hi = ce_div(sc, d)
        if k % 2 == 0:
            lo_sum += t_lo
            hi_sum += t_hi
        else:
            lo_sum -= t_hi
            hi_sum -= t_lo
        if t_hi <= 1 and k >= 3:
            if k % 2 == 1:
                return lo_sum, hi_sum + 2
            else:
                return lo_sum - 2, hi_sum
        denom_pow *= m2
        k += 1


def _compute_pi():
    # pi = 16*atan(1/5) - 4*atan(1/239)
    a5l, a5h = _atan_inv_iv(5, SP)
    a239l, a239h = _atan_inv_iv(239, SP)
    pl = 16 * a5l - 4 * a239h
    ph = 16 * a5h - 4 * a239l
    return fl_div(pl, 1 << PSHIFT), ce_div(ph, 1 << PSHIFT)


PI_LO, PI_HI = _compute_pi()
PI2_LO = PI_LO // 2
PI2_HI = ce_div(PI_HI, 2)
TAU_LO = 2 * PI_LO
TAU_HI = 2 * PI_HI


def _cos_unit_pt_iv(u):
    """Exact [lo, hi] for S * cos(u/S), where 0 <= u <= PI2_HI + 4."""
    if u == 0:
        return S, S
    # Track exact interval for u^{2k} / (2k)! scaled by SP.
    # Start with t_0 = SP. Recurrence: t_{k} = t_{k-1} * u^2 / (S^2 * (2k-1)*(2k)).
    u2 = u * u
    lo_sum = SP
    hi_sum = SP
    t_lo = SP
    t_hi = SP
    k = 1
    while True:
        den = S2 * (2 * k - 1) * (2 * k)
        t_lo = fl_div(t_lo * u2, den)
        t_hi = ce_div(t_hi * u2, den)
        if k % 2 == 1:
            lo_sum -= t_hi
            hi_sum -= t_lo
        else:
            lo_sum += t_lo
            hi_sum += t_hi
        # For k >= 2, u^2/(S^2*(2k-1)*(2k)) < 2.5/12 < 0.25, so series strictly alternates & shrinks.
        if k >= 4 and t_hi <= 1:
            if k % 2 == 1:
                # Odd k subtracted -> exact >= lo_sum - 1, exact <= hi_sum + t_hi + 1
                return max(-S, fl_div(lo_sum - 1, 1 << PSHIFT)), min(S, ce_div(hi_sum + t_hi + 1, 1 << PSHIFT))
            else:
                return max(-S, fl_div(lo_sum - t_hi - 1, 1 << PSHIFT)), min(S, ce_div(hi_sum + 1, 1 << PSHIFT))
        k += 1


def _sin_unit_pt_iv(u):
    """Exact [lo, hi] for S * sin(u/S), where 0 <= u <= PI2_HI + 4."""
    if u == 0:
        return 0, 0
    u2 = u * u
    t_lo = u << PSHIFT
    t_hi = u << PSHIFT
    lo_sum = t_lo
    hi_sum = t_hi
    k = 1
    while True:
        den = S2 * (2 * k) * (2 * k + 1)
        t_lo = fl_div(t_lo * u2, den)
        t_hi = ce_div(t_hi * u2, den)
        if k % 2 == 1:
            lo_sum -= t_hi
            hi_sum -= t_lo
        else:
            lo_sum += t_lo
            hi_sum += t_hi
        if k >= 4 and t_hi <= 1:
            if k % 2 == 1:
                return max(-S, fl_div(lo_sum - 1, 1 << PSHIFT)), min(S, ce_div(hi_sum + t_hi + 1, 1 << PSHIFT))
            else:
                return max(-S, fl_div(lo_sum - t_hi - 1, 1 << PSHIFT)), min(S, ce_div(hi_sum + 1, 1 << PSHIFT))
        k += 1


@functools.lru_cache(maxsize=65536)
def cos_pt_iv(u):
    """Exact [lo, hi] for S * cos(u/S), valid for any int u with |u| <= 4*PI_HI."""
    if u < 0:
        u = -u
    while u >= TAU_HI:
        # Reduce by 2*pi: u' in [u - TAU_HI, u - TAU_LO]
        return cos_iv(u - TAU_HI, u - TAU_LO)
    if u > PI_HI:
        # cos(u) = cos(2*pi - u)
        return cos_iv(TAU_LO - u, TAU_HI - u)
    if u >= PI_LO:
        return -S, min(S, -S + (u - PI_LO) * (u - PI_LO) // S + 4)
    if u <= PI2_LO:
        cl, ch = _cos_unit_pt_iv(u)
        return max(0, cl), ch
    if u <= PI2_HI:
        # Within a few ULPs of pi/2: |cos(u)| <= max(PI2_HI - u, u - PI2_LO) + 1
        d = max(PI2_HI - u, u - PI2_LO) + 1
        return -d, d
    # u in (PI2_HI, PI_LO): cos(u) = -cos(pi - u), pi - u in [PI_LO - u, PI_HI - u] subset (0, pi/2)
    r_lo = max(0, PI_LO - u)
    r_hi = min(PI2_HI, PI_HI - u)
    cl, _ = _cos_unit_pt_iv(r_hi)
    _, ch = _cos_unit_pt_iv(r_lo)
    return -ch, min(0, -cl)


def cos_iv(al, ah):
    """Exact [lo, hi] for S * cos(u/S) over all u in [al, ah], |u| <= 4*PI_HI."""
    if al > ah:
        raise ValueError("cos_iv empty")
    if al < 0 and ah < 0:
        return cos_iv(-ah, -al)
    if al < 0 <= ah:
        r = max(-al, ah)
        if r >= PI_LO:
            return -S, S
        cl, _ = cos_pt_iv(r)
        return cl, S
    if ah - al >= TAU_LO:
        return -S, S
    # Shift into [0, TAU_HI] conservatively
    while al >= TAU_HI:
        al, ah = al - TAU_HI, ah - TAU_LO
    if al <= PI_LO and ah <= PI_LO:
        # cos strictly decreasing on [0, pi]
        cl, _ = cos_pt_iv(ah)
        _, ch = cos_pt_iv(al)
        return cl, ch
    if al >= PI_HI and ah <= TAU_LO:
        # cos strictly increasing on [pi, 2*pi]
        cl, _ = cos_pt_iv(al)
        _, ch = cos_pt_iv(ah)
        return cl, ch
    # Interval crosses pi or 2*pi (or seam): split conservatively
    lo_res, hi_res = S, -S
    if al <= PI_HI:
        cl, _ = cos_pt_iv(min(ah, PI_LO))
        _, ch = cos_pt_iv(al)
        lo_res = min(lo_res, cl)
        hi_res = max(hi_res, ch)
    if al <= PI_HI and ah >= PI_LO:
        lo_res = -S
    if ah >= PI_LO and al <= TAU_HI:
        a2 = max(al, PI_HI)
        b2 = min(ah, TAU_LO)
        if a2 <= b2:
            cl, _ = cos_pt_iv(a2)
            _, ch = cos_pt_iv(b2)
            lo_res = min(lo_res, cl)
            hi_res = max(hi_res, ch)
    if ah >= TAU_LO:
        hi_res = S
        if ah > TAU_LO:
            cl, ch = cos_iv(0, ah - TAU_LO)
            lo_res = min(lo_res, cl)
            hi_res = max(hi_res, ch)
    return max(-S, lo_res), min(S, hi_res)


def sin_iv(al, ah):
    """Exact [lo, hi] for S * sin(u/S) = S * cos(u/S - pi/2)."""
    return cos_iv(al - PI2_HI, ah - PI2_LO)


def cos_reach_hi_exact(k, g_lo):
    """Exact upper bound on cos^{k+1}(g/(k+1)) for g >= g_lo >= 0 (scale S)."""
    if g_lo <= 0:
        return S
    if k == 0:
        if g_lo >= PI2_LO:
            return 0
        _, ch = cos_iv(g_lo, g_lo)
        return max(0, ch)
    limit = (k + 1) * PI2_LO
    if g_lo >= limit:
        return 0
    arg_lo = fl_div(g_lo, k + 1)
    _, ch = cos_iv(arg_lo, arg_lo)
    ch = max(0, min(S, ch))
    _, rh = iv_pow_nn(ch, ch, k + 1)
    return min(S, rh)


def reach_ball_exact(k, u_num, u_den):
    """Exact eq (3): given u = u_num/u_den > 0, check U_1,...,U_k > 0 in exact integer ratio.
    Returns (beta_lo, beta_hi, gamma_hi) at scale S, or None if any minor <= 0.
    """
    if u_num <= 0 or u_den <= 0:
        return None
    if k == 0:
        return S, S, 0
    if k == 1:
        h = S // 2
        return h, ce_div(S, 2), ce_div(S, 2)
    # Exact Chebyshev U_j(u_num/u_den) * u_den^j (pure int!):
    # V_0 = 1, V_1 = 2*u_num, V_j = 2*u_num*V_{j-1} - u_den^2 * V_{j-2}
    # Check V_j > 0 for j = 1..k.
    # beta = u^k / U_k = u_num^k / V_k, gamma = beta * U_{k-1} = u_num^k * V_{k-1} / (V_k * u_den)?
    # Wait: check scaling! U_j(u) = V_j / u_den^j.
    # So beta = (u_num^k / u_den^k) / (V_k / u_den^k) = u_num^k / V_k!
    # And gamma = beta * (V_{k-1} / u_den^{k-1})!
    # Test k=2: V_0=1, V_1=2p, V_2=4p^2-q^2. beta = p^2/(4p^2-q^2). gamma = p^2*(2p)/(q*(4p^2-q^2)) = 2p^3/(q*(4p^2-q^2)). Exact!
    Vp, Vc = 1, 2 * u_num
    if Vc <= 0:
        return None
    q2 = u_den * u_den
    for _ in range(2, k + 1):
        Vn = 2 * u_num * Vc - q2 * Vp
        if Vn <= 0:
            return None
        Vp, Vc = Vc, Vn
    pk = u_num ** k
    qk1 = u_den ** (k - 1)
    # beta = pk / Vc
    b_lo = fl_div(pk * S, Vc)
    b_hi = ce_div(pk * S, Vc)
    # gamma = (pk * Vp) / (Vc * qk1)
    g_hi = ce_div(pk * Vp * S, Vc * qk1)
    return b_lo, b_hi, g_hi


BALL_RATIOS = [(52, 100), (58, 100), (65, 100), (72, 100), (80, 100), (90, 100),
               (1, 1), (115, 100), (135, 100), (165, 100), (21, 10), (28, 10), (4, 1)]
BALL_CACHE = {k: [r for r in (reach_ball_exact(k, a, b) for a, b in BALL_RATIOS) if r is not None] for k in range(1, 13)}


def angle_lb_R_exact(nx, ny):
    """Certified lower bound g_lo in [0, PI_LO] on angle((nx, ny), (1, 0))."""
    n2 = nx * nx + ny * ny
    if n2 == 0:
        return 0
    nl_lo = sqrt_lo(n2)
    nl_hi = sqrt_hi(n2)
    # Check cos_lo(g) * (nl_lo if cos_lo(g) >= 0 else nl_hi) >= nx
    def ok(g):
        cl, _ = cos_iv(g, g)
        rhs = fl_div(cl * (nl_lo if cl >= 0 else nl_hi), S)
        return rhs >= nx
    if ok(PI_LO):
        return PI_LO
    lo, hi = 0, PI_LO
    for _ in range(32):
        mid = (lo + hi) // 2
        if ok(mid):
            lo = mid
        else:
            hi = mid
    return lo


def angle_lb_arc_exact(nx, ny, pl, ph):
    """Certified lower bound g_lo in [0, PI_LO] on min_{phi in [pl, ph]} angle((nx, ny), (cos phi, sin phi)).
    Assumes 0 <= pl <= ph <= PI_HI.
    """
    n2 = nx * nx + ny * ny
    if n2 == 0:
        return 0
    # Verify n is strictly outside the cone [pl, ph]:
    # cross(e(pl), n) = cos(pl)*ny - sin(pl)*nx < 0  OR  cross(n, e(ph)) = nx*sin(ph) - ny*cos(ph) < 0
    # (Also require ph - pl < PI_LO so the cone is strictly convex.)
    if ph - pl >= PI_LO:
        return 0
    cpl_l, cpl_h = cos_iv(pl, pl)
    spl_l, spl_h = sin_iv(pl, pl)
    cph_l, cph_h = cos_iv(ph, ph)
    sph_l, sph_h = sin_iv(ph, ph)
    c1_hi = max(cpl_l * ny, cpl_h * ny) - min(spl_l * nx, spl_h * nx)
    c2_hi = max(sph_l * nx, sph_h * nx) - min(cph_l * ny, cph_h * ny)
    if c1_hi >= 0 and c2_hi >= 0:
        return 0
    # Now max_{phi in [pl, ph]} (n . e(phi)) = max(n . e(pl), n . e(ph))!
    dp1 = ce_div(max(cpl_l * nx, cpl_h * nx) + max(spl_l * ny, spl_h * ny), S)
    dp2 = ce_div(max(cph_l * nx, cph_h * nx) + max(sph_l * ny, sph_h * ny), S)
    dp_hi = max(dp1, dp2)
    nl_lo = sqrt_lo(n2)
    nl_hi = sqrt_hi(n2)

    def ok(g):
        cl, _ = cos_iv(g, g)
        rhs = fl_div(cl * (nl_lo if cl >= 0 else nl_hi), S)
        return rhs >= dp_hi

    if ok(PI_LO):
        return PI_LO
    if not ok(0):
        return 0
    lo, hi = 0, PI_LO
    for _ in range(32):
        mid = (lo + hi) // 2
        if ok(mid):
            lo = mid
        else:
            hi = mid
    return lo


def box_Q_exact(n_pos, pl, ph, gl, gh):
    """Exact outward enclosure (r_lo, r_hi, x_lo, x_hi, y_lo, y_hi) at scale S."""
    cl_pl, ch_pl = cos_iv(fl_div(pl, n_pos), ce_div(pl, n_pos))
    cl_ph, ch_ph = cos_iv(fl_div(ph, n_pos), ce_div(ph, n_pos))
    _, r_pl_hi = iv_pow_nn(max(0, cl_pl), max(0, ch_pl), n_pos)
    r_ph_lo, _ = iv_pow_nn(max(0, cl_ph), max(0, ch_ph), n_pos)
    cg_l, _ = cos_iv(gh, gh)
    _, cg_h = cos_iv(gl, gl)
    r_lo = max(0, mul_lo(r_ph_lo, max(0, cg_l)))
    r_hi = min(S, mul_hi(r_pl_hi, max(0, cg_h)))

    cp_l, cp_h = cos_iv(pl, ph)
    x_lo, x_hi = iv_mul(r_lo, r_hi, cp_l, cp_h)
    sp_l, sp_h = sin_iv(pl, ph)
    y_lo, y_hi = iv_mul(r_lo, r_hi, sp_l, sp_h)
    return r_lo, r_hi, x_lo, x_hi, y_lo, y_hi


def sup_from_box_exact(k, nx, ny, pl, ph, r_lo, r_hi, x_lo, x_hi, y_lo, y_hi):
    """Exact upper bound (scale S) on max_{P in S_k(box)} (nx, ny).P for (nx, ny) at scale S."""
    if nx == 0 and ny == 0:
        return 0
    dp_hi = ce_div((nx * x_hi if nx >= 0 else nx * x_lo) + (ny * y_hi if ny >= 0 else ny * y_lo), S)
    if k == 0:
        return dp_hi
    if r_hi <= 0:
        return 0
    nl_hi = sqrt_hi(nx * nx + ny * ny)
    g_lo = angle_lb_arc_exact(nx, ny, pl, ph)
    best = mul_hi(mul_hi(nl_hi, r_hi), cos_reach_hi_exact(k, g_lo))
    for b_lo, b_hi, g_hi in BALL_CACHE[k]:
        bt = ce_div(max(b_lo * dp_hi, b_hi * dp_hi), S)
        gt = mul_hi(g_hi, mul_hi(nl_hi, r_hi))
        v = bt + gt
        if v < best:
            best = v
    return max(0, best)


def sup_from_R_exact(k, nx, ny):
    if nx == 0 and ny == 0:
        return 0
    if k == 0:
        return nx
    nl_hi = sqrt_hi(nx * nx + ny * ny)
    g_lo = angle_lb_R_exact(nx, ny)
    best = mul_hi(nl_hi, cos_reach_hi_exact(k, g_lo))
    for b_lo, b_hi, g_hi in BALL_CACHE[k]:
        bt = ce_div(max(b_lo * nx, b_hi * nx), S)
        gt = mul_hi(g_hi, nl_hi)
        v = bt + gt
        if v < best:
            best = v
    return max(0, best)


def earlier_arc_exact(n_pos, i, pl, ph, gl, gh, x_lb, M_seg=24):
    """Exact 0thomas eq (5)-(7) enclosure with true peak th = (i/n)*phi.
    Returns None ONLY when emptiness is strictly proved in pure integer arithmetic!
    """
    b = n_pos - i
    th_max_lo = fl_div(i * PI_LO, i + 1)
    th_max_hi = ce_div(i * PI_HI, i + 1)
    pk_l_lo = fl_div(i * pl, n_pos)
    pk_h_hi = ce_div(i * ph, n_pos)
    cg_l, _ = cos_iv(gh, gh)
    cg_l = max(0, cg_l)
    # cn_pl_lo <= cos^n(pl/n)
    cl1, _ = cos_iv(fl_div(pl, n_pos), ce_div(pl, n_pos))
    cn_pl_lo, _ = iv_pow_nn(max(0, cl1), max(0, cl1), n_pos)
    cl2, _ = cos_iv(fl_div(ph, n_pos), ce_div(ph, n_pos))
    cn_ph_lo, _ = iv_pow_nn(max(0, cl2), max(0, cl2), n_pos)
    r_lo = mul_lo(cn_ph_lo, cg_l)
    lhs_l = mul_lo(cn_pl_lo, cg_l)
    lhs_r = mul_lo(cn_ph_lo, cg_l)

    def M_hi_at(th_lo):
        # M is strictly decreasing on [0, th_max]
        _, ch = cos_iv(fl_div(th_lo, i), ce_div(th_lo, i))
        _, Mh = iv_pow_nn(max(0, ch), max(0, ch), i)
        return min(S, Mh)

    def M_lo_at(th_hi):
        cl, _ = cos_iv(fl_div(th_hi, i), ce_div(th_hi, i))
        Ml, _ = iv_pow_nn(max(0, cl), max(0, cl), i)
        return max(0, Ml)

    def strict_fail_left(th_hi):
        # Prove EVERY th in [0, th_hi] fails eq(6) on left of pk_l_lo.
        # Since M(th)*cos^b((pl-th)/b) is strictly increasing on [0, pk_l], max on [0, th_hi] is at th_hi!
        if th_hi > pk_l_lo:
            return False
        ad_lo = pl - th_hi
        if ad_lo >= b * PI2_LO:
            return True
        if ad_lo < 0:
            return False
        Mh = M_hi_at(th_hi)
        _, cb_h = cos_iv(fl_div(ad_lo, b), ce_div(ad_lo, b))
        _, cbp = iv_pow_nn(max(0, cb_h), max(0, cb_h), b)
        return mul_hi(Mh, cbp) < lhs_l

    def strict_fail_right(th_lo):
        # Prove EVERY th in [th_lo, th_max] fails eq(6) on right of pk_h_hi = (i/n)*ph.
        # Since d/dth ln(cos^i(th/i)*cos^b((ph-th)/b)) = -tan(th/i) + tan((ph-th)/b) < 0
        # strictly for ALL th > (i/n)*ph (both th < ph and th >= ph!), max on [th_lo, th_max] is at th_lo!
        if th_lo < pk_h_hi:
            return False
        ad_exact = abs(th_lo - ph)
        if ad_exact >= b * PI2_LO:
            return True
        Mh = M_hi_at(th_lo)
        _, cb_h = cos_iv(fl_div(ad_exact, b), ce_div(ad_exact, b))
        _, cbp = iv_pow_nn(max(0, cb_h), max(0, cb_h), b)
        return mul_hi(Mh, cbp) < lhs_r

    def strict_fail_x(th_lo):
        # Prove M(th)*cos(th) < x_lb for ALL th >= th_lo (strictly decreasing on [0, th_max])
        Mh = M_hi_at(th_lo)
        _, ch = cos_iv(th_lo, th_lo)
        return (mul_hi(Mh, ch) if ch >= 0 else mul_hi(M_lo_at(th_lo), ch)) < x_lb

    # Bisect tlo in [0, min(th_max_lo, pk_l_lo)]
    tlo = 0
    hi_l = min(th_max_lo, pk_l_lo)
    if hi_l > 0:
        if strict_fail_left(hi_l):
            return None
        if not strict_fail_left(0):
            tlo = 0
        else:
            lo, hi = 0, hi_l
            for _ in range(32):
                mid = (lo + hi) // 2
                if strict_fail_left(mid):
                    lo = mid
                else:
                    hi = mid
            tlo = lo

    # Bisect thi in [max(0, pk_h_hi), th_max_hi]
    thi = th_max_hi
    lo_r = max(0, pk_h_hi)
    if lo_r <= th_max_hi:
        if strict_fail_right(lo_r):
            return None
        if strict_fail_right(th_max_hi):
            lo, hi = lo_r, th_max_hi
            for _ in range(32):
                mid = (lo + hi) // 2
                if strict_fail_right(mid):
                    hi = mid
                else:
                    lo = mid
            thi = hi

    # Also enforce x(th) >= x_lb (Wait: x(th) decreases on [0, th_max]; check tlo!)
    if strict_fail_x(tlo):
        return None
    if strict_fail_x(thi):
        lo, hi = tlo, thi
        for _ in range(32):
            mid = (lo + hi) // 2
            if strict_fail_x(mid):
                hi = mid
            else:
                lo = mid
        thi = hi
    if tlo > thi:
        return None

    # Build M_seg exact monotone segments covering [tlo, thi]
    phi_mid_lo = fl_div(pl + ph, 2)
    phi_mid_hi = ce_div(pl + ph, 2)
    dphi_hi = ce_div(ph - pl, 2)
    cp_l, cp_h = cos_iv(phi_mid_lo, phi_mid_hi)
    sp_l, sp_h = sin_iv(phi_mid_lo, phi_mid_hi)
    # Exact unique peak of f(t) = cos^i(t/i)*sin(t) on [0, i*pi/(i+1)]:
    # f'(t) = cos^{i-1}(t/i) * cos((i+1)*t/i) = 0 at t* = i*pi / (2*(i+1))!
    # Strictly increasing on [0, t*], strictly decreasing on [t*, th_max].
    t_star_lo = fl_div(i * PI2_LO, i + 1)
    t_star_hi = ce_div(i * PI2_HI, i + 1)
    # Upper bound on peak value f(t*):
    _, c_star_h = cos_iv(fl_div(t_star_lo, i), ce_div(t_star_hi, i))
    _, M_star_h = iv_pow_nn(max(0, c_star_h), max(0, c_star_h), i)
    _, s_star_h = sin_iv(t_star_lo, t_star_hi)
    f_star_hi = min(M_star_h, mul_hi(M_star_h, max(0, s_star_h)))

    segs = []
    x_min_all = S
    x_max_all = -S
    y_lo_all = S
    y_hi_all = -S
    for k in range(M_seg):
        ta = tlo + fl_div((thi - tlo) * k, M_seg)
        tb = tlo + ce_div((thi - tlo) * (k + 1), M_seg)
        tb = min(tb, th_max_hi)
        Ma_hi = M_hi_at(ta)
        Ma_lo = M_lo_at(ta)
        Mb_hi = M_hi_at(tb)
        Mb_lo = M_lo_at(tb)
        ca_l, ca_h = cos_iv(ta, ta)
        cb_l, cb_h = cos_iv(tb, tb)
        # Exact iv_mul handles all signs trivially:
        _, xa_hi = iv_mul(Ma_lo, Ma_hi, ca_l, ca_h)
        xb_lo, _ = iv_mul(Mb_lo, Mb_hi, cb_l, cb_h)
        # Also clamp xa_hi <= S, xb_lo >= max(-S, x_lb)
        xb_lo = max(xb_lo, x_lb)
        xa_hi = min(xa_hi, S)
        if xb_lo > xa_hi:
            continue
        # Exact monotone maximum of f(t) = cos^i(t/i)*sin(t) on [ta, tb]:
        if tb <= t_star_lo:
            _, s_b_h = sin_iv(tb, tb)
            ym_seg = min(Mb_hi, mul_hi(Mb_hi, max(0, s_b_h)))
        elif ta >= t_star_hi:
            _, s_a_h = sin_iv(ta, ta)
            ym_seg = min(Ma_hi, mul_hi(Ma_hi, max(0, s_a_h)))
        else:
            ym_seg = min(Ma_hi, f_star_hi)
        # eq (7): cp*x + sp*y >= b*r_lo - (b - 1 + dphi)*M(th) >= b*r_lo - (b - 1 + dphi)*Ma_hi
        if sp_l > S // 1000:
            # cp*x upper bound over cp in [cp_l, cp_h], x in [xb_lo, xa_hi]
            _, cpx_hi = iv_mul(cp_l, cp_h, xb_lo, xa_hi)
            rhs = b * r_lo - mul_hi((b - 1) * S + dphi_hi, Ma_hi) - cpx_hi
            # Divide by sp_l (if rhs >= 0) or sp_h (if rhs < 0)
            if rhs >= 0:
                yl_seg = fl_div(rhs * S, sp_h)
            else:
                yl_seg = fl_div(rhs * S, sp_l)
            yl_seg = max(-ym_seg, yl_seg)
        else:
            yl_seg = -ym_seg
        segs.append((xb_lo, xa_hi, Ma_hi, yl_seg, ym_seg))
        x_min_all = min(x_min_all, xb_lo)
        x_max_all = max(x_max_all, xa_hi)
        y_lo_all = min(y_lo_all, yl_seg)
        y_hi_all = max(y_hi_all, ym_seg)
    if not segs:
        return None
    return {
        "segs": segs,
        "x_lo": max(x_lb, x_min_all),
        "x_hi": min(S, x_max_all),
        "y_lo": max(-S, y_lo_all),
        "y_hi": min(S, y_hi_all),
    }


def arc_support_exact(enc, nx, ny):
    best = None
    for xl, xh, _, yl, yh in enc["segs"]:
        v = ce_div((nx * xh if nx >= 0 else nx * xl) + (ny * yh if ny >= 0 else ny * yl), S)
        if best is None or v > best:
            best = v
    return best


def verify_path_bt_exact(L, active_set, B_ratios, claimed_hi):
    """Verify exact 0thomas eq (2) backward transfer bound for sum_{i in active_set} (-x(V_i)) <= claimed_hi.
    B_ratios maps i in 2..L to (p, q) with p/q > 1/2 (or None when A == 0 -> exact B = 1/2).
    """
    # Maintain exact upper bounds: A_hi >= A >= 0, c_hi >= c (note c <= 0 typically).
    # In recurrence: A'|X| + c'*(R.X) >= A|Y| + c*(R.Y).
    # At step i (going backward from L to 1):
    #   If i in active_set: c -= S.
    #   If i == 1:
    #     Use R.V_1 >= |V_1|^2 => A|V_1| + c*R.V_1 <= A^2 / (-4*c) when c < 0 (else c + A).
    #   Else:
    #     If A == 0: c, A = c/2, |c|/2.
    #     Else: B = p/q > 1/2 => c_new = B*c, A_new = B * sqrt(c^2 + A^2 / (2B - 1)).
    A_hi = 0
    c_lo = 0
    c_hi = 0
    for i in range(L, 0, -1):
        if i in active_set:
            c_lo -= S
            c_hi -= S
        if i == 1:
            if A_hi == 0:
                ub = max(0, c_hi)
            elif c_hi < 0:
                # A^2 / (-4*c), upper bound uses A_hi and -4*c_hi (> 0)!
                ub = ce_div(A_hi * A_hi, -4 * c_hi)
            else:
                ub = max(0, c_hi) + A_hi
            return ub <= claimed_hi
        if A_hi == 0:
            # exact ball center X/2, radius |X|/2: c*Y <= (c/2)*X + (|c|/2)*|X|
            abs_c_hi = max(abs(c_lo), abs(c_hi))
            c_lo, c_hi = fl_div(c_lo, 2), ce_div(c_hi, 2)
            A_hi = ce_div(abs_c_hi, 2)
        else:
            p, q = B_ratios[i]
            if 2 * p <= q:
                return False
            # max |c| is max(abs(c_lo), abs(c_hi))
            abs_c_hi = max(abs(c_lo), abs(c_hi))
            # A_new = (p/q) * sqrt(c^2 + q*A^2 / (2p - q))
            rad_hi = abs_c_hi * abs_c_hi + ce_div(q * A_hi * A_hi, 2 * p - q)
            A_hi = ce_div(p * sqrt_hi(rad_hi), q)
            c_lo = fl_div(p * c_lo, q)
            c_hi = ce_div(p * c_hi, q)
    return False


def cap_zmax_exact(d_max, e_max, a_cap):
    """Exact upper bound on z_max (scale S) matching 0thomas eq (8) + 2-point refinement."""
    if a_cap >= d_max:
        return S
    if e_max <= a_cap:
        return S
    zm = ce_div(2 * (d_max + 2 * a_cap) * S, d_max + 3 * a_cap)
    if e_max < d_max:
        # F(s) = sqrt((s-a)^3 * (s+3a))
        Fe2 = ((e_max - a_cap) ** 3) * (e_max + 3 * a_cap)
        Fd2 = ((d_max - a_cap) ** 3) * (d_max + 3 * a_cap)
        Fe_lo = sqrt_lo(Fe2)
        Fd_hi = sqrt_hi(Fd2)
        if Fd_hi > 0:
            # 1 - Fe_lo / Fd_hi >= 1 - F(e)/F(d)
            num = (d_max - a_cap) * (Fd_hi - Fe_lo) * S
            den = (d_max - e_max) * Fd_hi
            zm2 = ce_div(num, den)
            zm = min(zm, max(S, zm2))
    return zm


def _L_corner_bounds_fixed_jk(A_lo, A_hi, a_lo, a_hi, B_lo, B_hi, b_lo, b_hi, t, j_n, j_d, sp_hi, k_n, k_d, sm_hi):
    """Exact integer bounds (mn_lo, mx_hi) at scale S for L(t, y) over all corners of mark boxes,
    using ONE fixed upper line U(t) <= (sp_hi - t) * j_d / j_n and W(t) <= (sm_hi - t) * k_d / k_n.
    """
    u_hi = ce_div((sp_hi - t) * j_d, j_n)
    w_hi = ce_div((sm_hi - t) * k_d, k_n)
    mn = None
    mx = None
    for P in (A_lo, A_hi):
        for Q in (B_lo, B_hi):
            D = P - Q
            for p in (a_lo, a_hi):
                for q in (b_lo, b_hi):
                    base = P * q - Q * p + (q - p) * t
                    vl = fl_div(base - D * u_hi, S)
                    vh = ce_div(base + D * w_hi, S)
                    if mn is None or vl < mn:
                        mn = vl
                    if mx is None or vh > mx:
                        mx = vh
    return mn, mx


def _int12_lo(tl, th, u, v):
    """Exact lower bound on 12 * int_{tl}^{th} t * ((1-s)*u + s*v)^2 dt (scale S^4), u, v >= 0."""
    L = th - tl
    return L * ((3 * tl + th) * u * u + 2 * (tl + th) * u * v + (tl + 3 * th) * v * v)


def _int12_hi(tl, th, u, v):
    """Same exact integer formula (exact for integer inputs; no rounding needed!)."""
    return _int12_lo(tl, th, u, v)


def direct_test_exact(A_lo, A_hi, a_lo, a_hi, B_lo, B_hi, b_lo, b_hi,
                      d_max, e_max, a_cap_base, sp_p, sp_m, n_grid=20):
    """Zero-float exact verification of 0thomas direct convex-layer comparison:
      - Gain ONLY on [B_hi/3, A_lo/3] (NO double-counting on [P/3, d]!).
      - Loss on [A_lo/3, a_cap] + quadratic Bernstein check on atom z in [1, zm].
      - Every subinterval uses ONE fixed (j, k) supporting line pair (exact concave/convex chords!).
    """
    if A_lo <= B_hi or B_lo < 0:
        return False
    t_p_lo = fl_div(A_lo, 3)
    t_p_hi = ce_div(A_hi, 3)
    if d_max <= t_p_lo:
        return True
    a_cap = max(a_cap_base, t_p_hi)
    cap_on = a_cap < d_max
    t_end = a_cap if cap_on else d_max

    def best_jk(t_ref):
        # Choose j minimizing (sp - t_ref)/j, k minimizing (sm - t_ref)/k
        bj = min(sp_p, key=lambda x: ce_div((x[2] - t_ref) * x[1], x[0]))
        bk = min(sp_m, key=lambda x: ce_div((x[2] - t_ref) * x[1], x[0]))
        return bj, bk

    # 1. Strict clearance on [t_p_lo, d_max] using concave chord per subinterval
    n_clr = 24
    for idx in range(n_clr):
        tl = t_p_lo + fl_div((d_max - t_p_lo) * idx, n_clr)
        th = t_p_lo + ce_div((d_max - t_p_lo) * (idx + 1), n_clr)
        th = min(th, d_max)
        if tl >= th:
            continue
        tm = (tl + th) // 2
        (jn, jd, sp), (kn, kd, sm) = best_jk(tm)
        mn1, _ = _L_corner_bounds_fixed_jk(A_lo, A_hi, a_lo, a_hi, B_lo, B_hi, b_lo, b_hi, tl, jn, jd, sp, kn, kd, sm)
        mn2, _ = _L_corner_bounds_fixed_jk(A_lo, A_hi, a_lo, a_hi, B_lo, B_hi, b_lo, b_hi, th, jn, jd, sp, kn, kd, sm)
        if mn1 <= 0 or mn2 <= 0:
            return False

    # 2. Exact Gain (scaled by 12 * S^4) on [B_hi/3, A_lo/3]
    g_lo = 0
    t_g0 = min(t_p_lo, ce_div(B_hi, 3))
    if t_p_lo > t_g0:
        for idx in range(n_grid):
            tl = t_g0 + fl_div((t_p_lo - t_g0) * idx, n_grid)
            th = t_g0 + fl_div((t_p_lo - t_g0) * (idx + 1), n_grid)
            if tl >= th:
                continue
            tm = (tl + th) // 2
            (jn, jd, sp), (kn, kd, sm) = best_jk(tm)
            mn1, _ = _L_corner_bounds_fixed_jk(A_lo, A_hi, a_lo, a_hi, B_lo, B_hi, b_lo, b_hi, tl, jn, jd, sp, kn, kd, sm)
            mn2, _ = _L_corner_bounds_fixed_jk(A_lo, A_hi, a_lo, a_hi, B_lo, B_hi, b_lo, b_hi, th, jn, jd, sp, kn, kd, sm)
            if mn1 > 0 and mn2 > 0:
                g_lo += _int12_lo(tl, th, mn1, mn2)

    # 3. Exact Loss (scaled by 12 * S^4) on [A_lo/3, t_end]
    l_hi = 0
    if t_end > t_p_lo:
        for idx in range(n_grid):
            tl = t_p_lo + fl_div((t_end - t_p_lo) * idx, n_grid)
            th = t_p_lo + fl_div((t_end - t_p_lo) * (idx + 1), n_grid)
            if tl >= th:
                continue
            tm = (tl + th) // 2
            (jn, jd, sp), (kn, kd, sm) = best_jk(tm)
            mn1, mx1 = _L_corner_bounds_fixed_jk(A_lo, A_hi, a_lo, a_hi, B_lo, B_hi, b_lo, b_hi, tl, jn, jd, sp, kn, kd, sm)
            mn2, mx2 = _L_corner_bounds_fixed_jk(A_lo, A_hi, a_lo, a_hi, B_lo, B_hi, b_lo, b_hi, th, jn, jd, sp, kn, kd, sm)
            # Only use affine lower bound u(s) when BOTH endpoints >= 0
            u1, u2 = (mn1, mn2) if (mn1 >= 0 and mn2 >= 0) else (0, 0)
            # max(0, .) is convex -> upper chord from max(0, mx1), max(0, mx2), raised to >= u so w >= u >= 0!
            w1 = max(u1, 0, mx1)
            w2 = max(u2, 0, mx2)
            l_hi += _int12_hi(tl, th, w1, w2) - _int12_lo(tl, th, u1, u2)

    if not cap_on:
        return g_lo > l_hi

    # 4. Exact Atom Check on z in [1, zm] (scaled by 12 * S^4):
    #    12 * w * max(0, H(f)^2 - L(f)^2) <= wb * z^2 * (H(f)^2 - L(f)^2) = wb * ((z*H(f))^2 - (z*L(f))^2)
    #    where z*f = d_max*z - (d_max - a_cap) is AFFINE in z!
    zm = cap_zmax_exact(d_max, e_max, a_cap)
    wb = (d_max - a_cap) * (d_max + 3 * a_cap)  # scale S^2
    # Note: g_lo, l_hi are at scale S^4; wb * (z*H)^2 where z is at S, H at S -> z*H at S^2 -> (z*H)^2 at S^4!
    # So wb * (z*H)^2 is at S^6 -> divide by S^2 with ce_div!
    def zL_bounds(z, jn, jd, sp, kn, kd, sm):
        # z*f = (d_max * z - (d_max - a_cap) * S) / S (kept unscaled at S^2 as zf2!)
        zf2 = d_max * z - (d_max - a_cap) * S
        # z * U(f) <= (sp * z - zf2) * jd / jn (scale S^2)
        zu_hi2 = ce_div((sp * z - zf2) * jd, jn)
        zw_hi2 = ce_div((sm * z - zf2) * kd, kn)
        mn = None
        mx = None
        for P in (A_lo, A_hi):
            for Q in (B_lo, B_hi):
                D = P - Q
                for p in (a_lo, a_hi):
                    for q in (b_lo, b_hi):
                        # z * base = (P*q - Q*p) * z + (q - p) * zf2 (scale S^3!)
                        # Wait: check scales! P, q at S => P*q at S^2; *z at S^3!
                        # q-p at S, zf2 at S^2 => (q-p)*zf2 at S^3!
                        # D at S, zu_hi2 at S^2 => D*zu_hi2 at S^3!
                        zb3 = (P * q - Q * p) * z + (q - p) * zf2
                        vl = fl_div(zb3 - D * zu_hi2, S)  # scale S^2!
                        vh = ce_div(zb3 + D * zw_hi2, S)  # scale S^2!
                        if mn is None or vl < mn:
                            mn = vl
                        if mx is None or vh > mx:
                            mx = vh
        return mn, mx

    n_z = 16
    for idx in range(n_z):
        zl = S + fl_div((zm - S) * idx, n_z)
        zh = S + ce_div((zm - S) * (idx + 1), n_z)
        zh = min(zh, zm)
        zm_mid = (zl + zh) // 2
        fm = d_max - fl_div((d_max - a_cap) * S, zm_mid)
        (jn, jd, sp), (kn, kd, sm) = best_jk(fm)
        mn1, mx1 = zL_bounds(zl, jn, jd, sp, kn, kd, sm)
        mn2, mx2 = zL_bounds(zh, jn, jd, sp, kn, kd, sm)
        u0, u1 = (mn1, mn2) if (mn1 >= 0 and mn2 >= 0) else (0, 0)
        w0 = max(u0, 0, mx1)
        w1 = max(u1, 0, mx2)
        c0 = w0 * w0 - u0 * u0
        c1 = w0 * w1 - u0 * u1
        c2 = w1 * w1 - u1 * u1
        atom_hi = ce_div(wb * max(c0, c1, c2), S2)
        if g_lo <= l_hi + atom_hi:
            return False
    return True


def combos_marks_exact(n_pos, pl, ph, gl, gh):
    """Exact zero-float 0thomas combos + chord-intersection `pack` for n=3, 4."""
    if n_pos not in (3, 4):
        return []
    sp_l, _ = sin_iv(pl, pl)
    sp_h, _ = sin_iv(ph, ph)
    if sp_l <= S // 1000 or sp_h <= S // 1000:
        return []
    Delta = ph - pl
    cl_ph, _ = cos_iv(fl_div(ph, n_pos), ce_div(ph, n_pos))
    cn_lo, _ = iv_pow_nn(max(0, cl_ph), max(0, cl_ph), n_pos)
    cg_lo, _ = cos_iv(gh, gh)
    r_lo = mul_lo(cn_lo, max(0, cg_lo))
    r_eff = r_lo - ce_div(Delta * Delta, 4 * S)
    if r_eff <= 0:
        return []

    def y_at(x_pt):
        res = None
        for p in (pl, ph):
            cp_l, cp_h = cos_iv(p, p)
            sp_l2, sp_h2 = sin_iv(p, p)
            if sp_l2 <= 0:
                return None
            # Lower bound on (r_eff - x_pt * cos(p)) / sin(p)
            num = r_eff * S - max(x_pt * cp_l, x_pt * cp_h)
            val = fl_div(num, sp_h2 if num >= 0 else sp_l2)
            res = val if res is None else min(res, val)
        return res

    yl = y_at(-S // 8)
    yr = y_at(S)
    if yl is None or yr is None or yl < -5 * S or yr < -5 * S:
        return []
    # delta = (yl - yr) / (9/8), rounded DOWN; a = yr + delta (no higher than chord!)
    delta = fl_div((yl - yr) * 8, 9)
    a = yr + delta
    if abs(delta) > 5 * S or abs(a) > 6 * S:
        return []

    _, _, x_lo_q, x_hi_q, y_lo_q, _ = box_Q_exact(n_pos, pl, ph, gl, gh)
    js = [k * (S // 2) for k in range(-12, 13)]
    qs = [(m, 64) for m in (4, 8, 12, 16, 20, 24, 28, 32)]

    def row_lo(rid, j):
        if rid == 0:
            return j  # R=(1,0)
        if rid == 1:
            return fl_div(-j, 3)  # -R/3
        if rid == 2:
            return fl_div(j * x_lo_q if j >= 0 else j * x_hi_q, S) + y_lo_q  # Q
        qm, qd = qs[rid - 3]
        kv = j - delta
        if kv <= 0:
            return -12 * S
        if n_pos == 3:
            # v = (a - kv/8 + q*j/2 - q^2*(1+j^2)/(2*kv)) / (1-q)
            t1 = a - ce_div(kv, 8) + fl_div(qm * j, 2 * qd)
            pen = ce_div(qm * qm * (S2 + j * j), 2 * qd * qd * kv)
            num = t1 - pen
        else:
            # g = sqrt((kv - 2*q*j)^2 + (2*q)^2)
            dx = kv - fl_div(2 * qm * j, qd)  # Wait: need UPPER bound on |dx|!
            dx_lo = kv - ce_div(2 * qm * j, qd)
            dx_hi = kv - fl_div(2 * qm * j, qd)
            dx_abs = max(abs(dx_lo), abs(dx_hi))
            dy_hi = ce_div(2 * qm * S, qd)
            g_hi = sqrt_hi(dx_abs * dx_abs + dy_hi * dy_hi)
            s_hi = kv + g_hi
            num = a - ce_div(s_hi * s_hi, 16 * kv)
        return max(-260 * S, fl_div(num * qd, qd - qm))

    n_rows = 3 + len(qs)
    wins = []
    for j in js:
        best_r = 0
        best_v = row_lo(0, j)
        for rid in range(1, n_rows):
            v = row_lo(rid, j)
            if v > best_v:
                best_v = v
                best_r = rid
        wins.append((j, best_v, best_r))

    # Build exact knot list with intersection knots taking min of the two chords!
    knots = []
    for idx in range(len(wins) - 1):
        j0, v0, r0 = wins[idx]
        j1, v1, r1 = wins[idx + 1]
        knots.append((j0, v0))
        if r0 != r1:
            r0_j1 = row_lo(r0, j1)
            r1_j0 = row_lo(r1, j0)
            # Intersection parameter t in (0, 1) of chords (j0,v0)-(j1,r0_j1) and (j0,r1_j0)-(j1,v1):
            den = (v0 - r0_j1) - (r1_j0 - v1)
            if den != 0:
                num = v0 - r1_j0
                if (den > 0 and 0 < num < den) or (den < 0 and den < num < 0):
                    if den < 0:
                        num, den = -num, -den
                    # Use both floor and ceil t? Even simpler: floor t gives lower chord r1 or r0;
                    # take EXACT min of chord_r0 and chord_r1 at jm_lo (and at jm_hi if needed)!
                    jm_lo = j0 + fl_div(num * (j1 - j0), den)
                    c0 = v0 + fl_div((r0_j1 - v0) * (jm_lo - j0), j1 - j0)
                    c1 = r1_j0 + fl_div((v1 - r1_j0) * (jm_lo - j0), j1 - j0)
                    knots.append((jm_lo, min(c0, c1)))
                    # Wait: check! What about on [jm_lo, j1] vs [j0, jm_lo]?
                    # If jm is exact intersection, min(c0, c1) works at jm; off by <= 1 ULP,
                    # subtract 2*max slope * 1/S = 16 ULPs? Better: insert exact (jm_lo, c0_at_jm_lo_minus_pad)
                    # Wait: line through (j0, v0) and (jm, min(c0, c1)) lies <= r0 on [j0, jm] iff
                    # min(c0, c1) <= r0(jm)! Since r0(jm) is linear between j0 and j1, c0 <= r0(jm) AND
                    # c1 <= r1(jm), so min(c0, c1) <= r0(jm) AND min(c0, c1) <= r1(jm) ALWAYS holds!!
                    # By exact integer floor division, c0 <= r0(jm_lo) and c1 <= r1(jm_lo), so
                    # the point (jm_lo, min(c0, c1)) lies BELOW BOTH chords simultaneously!!
                else:
                    jm = (j0 + j1) // 2
                    c0 = v0 + fl_div((r0_j1 - v0) * (jm - j0), j1 - j0)
                    c1 = r1_j0 + fl_div((v1 - r1_j0) * (jm - j0), j1 - j0)
                    knots.append((jm, min(c0, c1)))
            else:
                jm = (j0 + j1) // 2
                c0 = v0 + fl_div((r0_j1 - v0) * (jm - j0), j1 - j0)
                c1 = r1_j0 + fl_div((v1 - r1_j0) * (jm - j0), j1 - j0)
                knots.append((jm, min(c0, c1)))
    knots.append((wins[-1][0], wins[-1][1]))

    marks = []
    for xs_p in (0, 15, 30, 45, 60, 75):
        xs = fl_div(xs_p * S, 100)
        yl_b = min(6 * (S - xs), 2 * S + 6 * xs)
        for j, s in knots:
            v = s - mul_hi(j, xs)
            if v < yl_b:
                yl_b = v
        if yl_b > S // 200:
            marks.append((xs, xs, yl_b, S))
    return marks


def two_line_landmarks_exact(arcs, x_lo_q, x_hi_q, y_lo_q):
    """Zero-float exact 0thomas two-line landmarks (every (x, y) is an exact multiple of GRID_STEP=768,
    guaranteed to lie in proj_{x,y}(K), with 0 <= x < 1 and y >= 0).
    """
    GRID_STEP = 768  # 3 * 256 -> sheared X = x + m_num*y/256 is an exact multiple of 3!

    def snap_dn(v):
        return (v // GRID_STEP) * GRID_STEP

    def snap_up(v):
        return -((-v) // GRID_STEP) * GRID_STEP

    # Unified exact interpolation of Q toward R=(1,0) to p = max(0, snap_up(x_hi_q)):
    # Since x_lo_q <= x_Q <= x_hi_q <= p <= x_R < 1, alpha = (x_R - p)/(x_R - x_Q) in (0, 1],
    # so (p, alpha*y_Q) in conv(R, Q) subset K, and alpha*y_Q >= y_lo_q*(x_R - p)/(x_R - x_lo_q)!
    x_R = snap_dn(S)
    res = [(x_R, 0)]
    p, q = 0, 0
    if y_lo_q > 0 and x_hi_q < x_R:
        p = max(0, snap_up(x_hi_q))
        if p < x_R:
            q = snap_dn(fl_div(y_lo_q * (x_R - p), x_R - x_lo_q))
            if q > 0:
                res.append((p, q))

    # Backward two-line intersection across arcs i = n_pos-1 .. 1 (0thomas lines 4717-4736)
    for i in sorted(arcs.keys(), reverse=True):
        segs = arcs[i]["segs"]
        if any(S - xl <= S // 100000 for xl, _, _, _, _ in segs):
            continue
        # s = min (yl / (1 - xl)), rounded DOWN, clamped to [0, 10]
        s = 10 * S
        for xl, _, _, yl, _ in segs:
            sv = fl_div(yl * S, S - xl)
            if sv < s:
                s = sv
        s = max(0, min(10 * S, s))
        if s <= S // 100000:
            continue
        for L, H in ((p, q), (0, 0)):
            # k = min ((yl - H) / ((xh if yl>=H else xl) - L)), rounded DOWN, clamped to [-10, 10]
            k = 10 * S
            for xl, xh, _, yl, _ in segs:
                dy = yl - H
                sp = (xh if dy >= 0 else xl) - L
                if sp > 0:
                    kv = fl_div(dy * S, sp)
                    if kv < k:
                        k = kv
            k = max(-10 * S, min(10 * S, k))
            if s + k > S // 1000:
                v_raw = fl_div((s - H) * S + k * L, s + k)
                v = snap_dn(v_raw)
                # Verify BOTH lower lines hold at v!
                if v <= p + S // 2000 or v >= S - S // 2000:
                    continue
                w1 = fl_div(s * (S - v), S)
                w2 = H + fl_div(k * (v - L), S)
                w = snap_dn(min(w1, w2))
                if 0 < w <= S and w * (S - p) > q * (S - v):
                    # Verify rigorously: for every possible P_i=(x, y) in ANY seg of arc_i:
                    # - if x <= v: chord [P_i, R] at v has height >= s*(1 - v) >= w iff s*(1 - x) <= y (checked at x=xl!)
                    # - if x >= v: chord [(L, H), P_i] at v has height >= H + k*(v - L) >= w iff H + k*(x - L) <= y for x in [max(v, xl), xh]!
                    ok_all = True
                    for xl, xh, _, yl, _ in segs:
                        # s*(1 - xl) <= yl
                        if ce_div(s * (S - xl), S) > yl:
                            ok_all = False
                            break
                        # Only points with x >= v (> L) need the left chord bound!
                        if xh > v:
                            dx_w = (xh - L) if k >= 0 else (max(v, xl) - L)
                            if H + ce_div(k * dx_w, S) > yl:
                                ok_all = False
                                break
                    if ok_all:
                        p, q = v, w
                        res.append((p, q))
                        break
    res.sort(key=lambda t: t[0])
    return res


def mixed_bound_tau_exact(k_steps, nx, ny, m_num, tl, th, pl, ph, r_lo, r_hi, x_lo, x_hi, y_lo, y_hi):
    """Exact eq (1)/(3) mixed bound on sup_{P_al} (nx, ny).P_al given tl <= (-1, -m_num/256).P_al <= th."""
    m_s = (m_num * S) // 256
    best = sup_from_box_exact(k_steps, nx, ny, pl, ph, r_lo, r_hi, x_lo, x_hi, y_lo, y_hi)
    if tl > -S:
        for wn in (1, 2, 4, 8, 16):  # w = wn/4
            v = sup_from_box_exact(k_steps, nx - fl_div(wn * S, 4), ny - fl_div(wn * m_s, 4),
                                   pl, ph, r_lo, r_hi, x_lo, x_hi, y_lo, y_hi) - fl_div(wn * tl, 4)
            if v < best:
                best = v
    if th < 2 * S:
        for un in (1, 2, 4, 8, 16):
            v = sup_from_box_exact(k_steps, nx + fl_div(un * S, 4), ny + fl_div(un * m_s, 4),
                                   pl, ph, r_lo, r_hi, x_lo, x_hi, y_lo, y_hi) + ce_div(un * th, 4)
            if v < best:
                best = v
    return best


def verify_sectors_node_exact(n_pos, al, ash, pl, ph, gl, gh, r_lo, r_hi, x_lo, x_hi, y_lo, y_hi,
                              arcs, marks_xy, m_num, tl, th, node):
    """Zero-float exact verification of a sectors / tau_split node."""
    b_long = al - n_pos
    m_s = (m_num * S) // 256
    if node["kind"] == "tau_split":
        mid = int(node["mid"])
        if not (tl < mid < th):
            return False
        return (verify_sectors_node_exact(n_pos, al, ash, pl, ph, gl, gh, r_lo, r_hi, x_lo, x_hi, y_lo, y_hi,
                                          arcs, marks_xy, m_num, tl, mid, node["lo"])
                and verify_sectors_node_exact(n_pos, al, ash, pl, ph, gl, gh, r_lo, r_hi, x_lo, x_hi, y_lo, y_hi,
                                              arcs, marks_xy, m_num, mid, th, node["hi"]))

    # Compute exact per-vertex axial slots (Catch #5 fix: 1 slot per distinct vertex!)
    d_suf_raw = sup_from_box_exact(b_long, -S, -m_s, pl, ph, r_lo, r_hi, x_lo, x_hi, y_lo, y_hi)
    if tl > d_suf_raw:
        return True  # tau interval strictly empty!
    d_suf = min(d_suf_raw, th)
    suf_slots = [d_suf]
    if b_long >= 1:
        d_suf2 = sup_from_box_exact(b_long - 1, -S, -m_s, pl, ph, r_lo, r_hi, x_lo, x_hi, y_lo, y_hi)
        if tl > 0:
            for wn in (2, 4, 8, 16):
                # B_rats constant 0.75, 0.9, 1.15, 1.5
                for bp, bq in ((6, 10), (75, 100), (9, 10), (115, 100), (15, 10), (22, 10)):
                    jh = joint_penult_hi_exact(b_long - 1, wn, 4, [(bp, bq)] * (b_long - 1),
                                               -S, -m_s, r_hi, x_lo, x_hi, y_lo, y_hi)
                    if jh is not None:
                        v = jh - fl_div(wn * tl, 4)
                        if v < d_suf2:
                            d_suf2 = v
        suf_slots.append(d_suf2)
    for kk in range(b_long - 2, -1, -1):
        suf_slots.append(sup_from_box_exact(kk, -S, -m_s, pl, ph, r_lo, r_hi, x_lo, x_hi, y_lo, y_hi))
    sho_slots = [sup_from_R_exact(kk, -S, -m_s) for kk in range(ash, 0, -1)]
    d_pre_list = [arc_support_exact(arcs[i], -S, -m_s) for i in range(1, n_pos)]
    slots = sorted(suf_slots + sho_slots + d_pre_list, reverse=True)
    d_max = slots[0]
    e_max = slots[1] if len(slots) > 1 else -S
    a_slot = slots[2] if len(slots) > 2 else -S

    # Shear exact points: since x, y are exact multiples of 768=3*256, X = x + m_num*y//256 is an EXACT multiple of 3!
    M = [(x + (m_num * y) // 256, y) for x, y in marks_xy]
    for X, _ in M:
        assert X % 3 == 0, f"X not multiple of 3: {X}"
    upidx = max(range(len(M)), key=lambda i: M[i][0])
    A, p = M[upidx]
    if node["kind"] == "cone":
        return d_max + e_max + a_slot < A
    if node["kind"] != "sec":
        return False
    if d_max + e_max + a_slot < A:
        return True
    ac = max(a_slot, A // 3)

    # Exact linear upper bounds U(t), W(t) using dyadic j in 1/16
    J_DYAD = (2, 4, 6, 8, 10, 12, 16, 20, 24, 32, 40, 48, 64, 96, 128)
    def sup_dir(nx, ny):
        s_al = mixed_bound_tau_exact(b_long, nx, ny, m_num, tl, th, pl, ph, r_lo, r_hi, x_lo, x_hi, y_lo, y_hi)
        s_r = sup_from_box_exact(b_long - 1, nx, ny, pl, ph, r_lo, r_hi, x_lo, x_hi, y_lo, y_hi) if b_long >= 1 else s_al
        s = max(s_al, s_r)
        if ash > 0:
            s = max(s, sup_from_R_exact(ash, nx, ny))
        for i in range(1, n_pos):
            s = max(s, arc_support_exact(arcs[i], nx, ny))
        return s
    sp_p = [(jn, 16, sup_dir(-S, (jn * S) // 16 - m_s)) for jn in J_DYAD]
    sp_m = [(jn, 16, sup_dir(-S, -(jn * S) // 16 - m_s)) for jn in J_DYAD]

    # Build reflected mark W = (0, max_{X>=0} y/(3+X)) snapped down to exact multiple of 3!
    wy_best = 0
    for X, y in M:
        if X >= 0 and y > 0:
            wy = fl_div(y * S, 3 * S + X)
            if wy > wy_best:
                wy_best = wy
    wy_best = (wy_best // 3) * 3

    def get_comp(cid, sign):
        if cid == "W":
            if sign >= 0 or wy_best <= 0:
                return None
            return (0, wy_best)
        idx_c = int(cid)
        if idx_c == upidx or idx_c < 0 or idx_c >= len(M):
            return None
        X, y = M[idx_c]
        if X < 0 or X >= A:
            return None
        return (X, y if sign >= 0 else -y)

    def eval_side(a_p, side_spec, sign, sp_list):
        cB = get_comp(side_spec["B"], sign)
        if cB is None:
            return None, None
        B, q = cB
        u = fl_div((q - a_p) * S, A - B)
        if side_spec["t"] == 1:
            g = slope_pt_exact(A, a_p, B, q, d_max, e_max, ac, sp_list)
            if g is None or g * (A - B) > (q - a_p) * S:
                return None, None
            return g, u
        elif side_spec["t"] == 2:
            cC = get_comp(side_spec["C"], sign)
            if cC is None:
                return None, None
            C, r = cC
            if B <= C:
                return None, None
            go = slope_pt_exact(B, q, C, r, d_max, e_max, max(ac, B // 3), sp_list)
            if go is None or go * (B - C) > (r - q) * S:
                return None, None
            # Check primary (A, a_p) on remaining side: a_p <= q + go*(B - A)
            if a_p > q + fl_div(go * (B - A), S):
                return None, None
            gi = slope_pt_exact(A, a_p, B, q, d_max, e_max, ac, sp_list, cut=(B, q, go))
            if gi is None or gi * (A - B) > (q - a_p) * S:
                return None, None
            # Also require gi <= upper(P, C)
            uC = fl_div((r - a_p) * S, A - C)
            u_lim = min(u, uC)
            if gi * (A - C) > (r - a_p) * S:
                return None, None
            return gi, u_lim
        return None, None

    gt, ut = eval_side(p, node["top"], 1, sp_p)
    wb, zb = eval_side(-p, node["bot"], -1, sp_m)
    if gt is None or wb is None:
        return False
    return (gt + wb < 0) and (gt <= ut) and (wb <= zb) and (ut + zb >= 0)


def verify_leaf_exact(n_pos, al, ash, pl, ph, gl, gh, t_req, x_lbs, cert):
    """Verify a single leaf box [pl, ph] x [gl, gh] using the proposer's hint `cert`.
    Returns True iff the leaf is strictly proved dead in pure integer arithmetic!
    """
    r_lo, r_hi, x_lo, x_hi, y_lo, y_hi = box_Q_exact(n_pos, pl, ph, gl, gh)
    kind = cert["kind"]
    if kind == "thr":
        return x_lo >= cert["thr"]
    b_long = al - n_pos
    if kind == "reach":
        return sup_from_box_exact(b_long, -S, 0, pl, ph, r_lo, r_hi, x_lo, x_hi, y_lo, y_hi) < t_req

    # Build exact arcs for i = 1..n_pos-1
    arcs = {}
    for i in range(1, n_pos):
        enc = earlier_arc_exact(n_pos, i, pl, ph, gl, gh, x_lbs[i])
        if enc is None:
            return kind == "arc_empty"
        arcs[i] = enc
    if kind == "arc_empty":
        return False

    if kind == "sectors":
        m_num = int(cert["m_num"])
        m_s = (m_num * S) // 256
        marks_xy = two_line_landmarks_exact(arcs, x_lo, x_hi, y_lo)
        d_suf_raw = sup_from_box_exact(b_long, -S, -m_s, pl, ph, r_lo, r_hi, x_lo, x_hi, y_lo, y_hi)
        return verify_sectors_node_exact(
            n_pos, al, ash, pl, ph, gl, gh, r_lo, r_hi, x_lo, x_hi, y_lo, y_hi,
            arcs, marks_xy, m_num, -3 * S, d_suf_raw, cert["node"]
        )

    m_num, m_den = cert["m_num"], cert["m_den"]
    # Shear X = x + (m_num/m_den)*y; direction (-1, -m) scaled to (-m_den, -m_num) -> at scale S:
    # Keep (-1, -m) at scale S:
    if m_den != 256:
        raise ValueError("shear must use exact binary denominator 256")
    m_s = (m_num * S) // 256  # EXACT integer! No rounding at all!

    def sup_dir(nx, ny):
        s = sup_from_box_exact(b_long, nx, ny, pl, ph, r_lo, r_hi, x_lo, x_hi, y_lo, y_hi)
        if ash > 0:
            s = max(s, sup_from_R_exact(ash, nx, ny))
        for i in range(1, n_pos):
            s = max(s, arc_support_exact(arcs[i], nx, ny))
        return s

    d_suf = sup_from_box_exact(b_long, -S, -m_s, pl, ph, r_lo, r_hi, x_lo, x_hi, y_lo, y_hi)
    d_suf2 = sup_from_box_exact(b_long - 1, -S, -m_s, pl, ph, r_lo, r_hi, x_lo, x_hi, y_lo, y_hi) if b_long >= 1 else d_suf
    d_suf3 = sup_from_box_exact(b_long - 2, -S, -m_s, pl, ph, r_lo, r_hi, x_lo, x_hi, y_lo, y_hi) if b_long >= 2 else d_suf
    d_sho = sup_from_R_exact(ash, -S, -m_s) if ash > 0 else 0
    d_sho2 = sup_from_R_exact(ash - 1, -S, -m_s) if ash >= 1 else 0
    d_pre_list = [arc_support_exact(arcs[i], -S, -m_s) for i in range(1, n_pos)]
    slots = sorted([d_suf, d_suf2, d_suf3, d_sho, d_sho2] + d_pre_list, reverse=True)
    d_max, e_max = slots[0], slots[1]
    XQ_hi = x_hi + (ce_div(m_num * y_hi, 256) if m_num >= 0 else ce_div(m_num * y_lo, 256))
    a_cap_base = max(slots[2], ce_div(S, 3), ce_div(XQ_hi, 3))

    if kind == "cap13":
        return d_max <= fl_div(S, 3)

    # Exact linear upper bounds U(t) <= (sp - t)/j, W(t) <= (sm - t)/j using exact dyadic j in 1/16.
    j_dyad = ((2, 16), (5, 16), (8, 16), (13, 16), (21, 16), (35, 16), (64, 16), (112, 16))
    sp_p = [(jn, jd, sup_dir(-S, (jn * S) // jd - m_s)) for jn, jd in j_dyad]
    sp_m = [(jn, jd, sup_dir(-S, -(jn * S) // jd - m_s)) for jn, jd in j_dyad]

    def mark_box_sheared(bx0, bx1, by0, by1):
        if m_num >= 0:
            return bx0 + fl_div(m_num * by0, 256), bx1 + ce_div(m_num * by1, 256), by0, by1
        return bx0 + fl_div(m_num * by1, 256), bx1 + ce_div(m_num * by0, 256), by0, by1

    # Select mark box from cert
    mtype = cert["mark"]
    if mtype == "Q":
        bx0, bx1, by0, by1 = x_lo, x_hi, y_lo, y_hi
    elif mtype.startswith("P"):
        pi_idx = int(mtype[1:])
        enc = arcs[pi_idx]
        bx0, bx1, by0, by1 = enc["x_lo"], enc["x_hi"], enc["y_lo"], enc["y_hi"]
    elif mtype == "C":
        if m_num != 0:
            return False
        cmarks = combos_marks_exact(n_pos, pl, ph, gl, gh)
        cidx = cert["cidx"]
        if cidx < 0 or cidx >= len(cmarks):
            return False
        bx0, bx1, by0, by1 = cmarks[cidx]
    else:
        return False

    Xlo, Xhi, ylo, yhi = mark_box_sheared(bx0, bx1, by0, by1)
    flip_y = cert.get("flip_y", False)
    if flip_y:
        ylo, yhi = -yhi, -ylo
        sp_u, sp_w = sp_m, sp_p
    else:
        sp_u, sp_w = sp_p, sp_m

    mode = cert["mode"]
    if mode == "RM":
        return direct_test_exact(S, S, 0, 0, Xlo, Xhi, ylo, yhi, d_max, e_max, a_cap_base, sp_u, sp_w)
    if mode == "RM0":
        if Xhi >= 0 or ylo <= 0:
            return False
        yp_lo = fl_div(ylo * S, S - Xlo)
        yp_hi = ce_div(yhi * S, S - Xhi)
        return direct_test_exact(S, S, 0, 0, 0, 0, yp_lo, yp_hi, d_max, e_max, a_cap_base, sp_u, sp_w)
    if mode == "RMs":
        if not (Xlo < 0 < Xhi and ylo > 0 and Xhi < S):
            return False
        yp_lo = fl_div(ylo * S, S - Xlo)
        return direct_test_exact(S, S, 0, 0, 0, Xhi, yp_lo, yhi, d_max, e_max, a_cap_base, sp_u, sp_w)
    if mode == "MR":
        return direct_test_exact(Xlo, Xhi, ylo, yhi, S, S, 0, 0, d_max, e_max, a_cap_base, sp_u, sp_w)
    if mode == "M0":
        return direct_test_exact(Xlo, Xhi, ylo, yhi, 0, 0, 0, 0, d_max, e_max, a_cap_base, sp_u, sp_w)
    if mode == "RM3":
        if Xlo < 0 or ylo <= 0:
            return False
        yp_lo = fl_div(ylo * S, S + 3 * Xhi)
        yp_hi = ce_div(yhi * S, S + 3 * Xlo)
        return direct_test_exact(S, S, 0, 0, 0, 0, yp_lo, yp_hi, d_max, e_max, a_cap_base, sp_u, sp_w)
    return False


def verify_tree_exact(cert_data):
    """Verify an entire tree certificate JSON:
      1. Exact eq (2) proof for every t_req used!
      2. Exact partition coverage of [0, PI_HI] x [0, 1.3*S] at every induction step!
      3. Exact leaf check for every leaf!
      4. Final threshold >= 1.0 (i.e. > S) proving contradiction!
    """
    t0 = time.time()
    al = cert_data["al"]
    ash = cert_data["ash"]
    steps = cert_data["steps"]
    x_lbs = {1: 0, 2: -ce_div(S, 8)}
    # Double-check x_lbs[2] >= -1/8: R=(1,0)->P1->P2 gives cos^2(pi/2)=0 (x(P1)>=0) and -cos^3(pi/3)=-1/8 (x(P2)>=-1/8).
    assert cos_reach_hi_exact(1, PI_LO) == 0, "x(P1)>=0 check failed"
    assert cos_reach_hi_exact(2, PI_LO) <= ce_div(S, 8), "x(P2)>=-1/8 check failed"

    total_leaves = 0
    step_summaries = []
    for st in steps:
        n_pos = st["n_pos"]
        thr_lo = fl_div(int(st["thr_num"]) * S, int(st["thr_den"]))
        thr_hi = ce_div(int(st["thr_num"]) * S, int(st["thr_den"]))
        t_req = fl_div(int(st["t_req_num"]) * S, int(st["t_req_den"]))
        # Verify t_req rigorously using exact eq (2) certificates for all (s1, s2, m_in) with s1+s2+m_in=3!
        b_long = al - n_pos
        for bt_proof in st["bt_proofs"]:
            m_in = bt_proof["m_in"]
            s1 = bt_proof["s1"]
            s2 = bt_proof["s2"]
            assert m_in in (1, 2, 3) and s1 + s2 + m_in == 3
            assert 0 <= s1 <= n_pos - 1 and 0 <= s2 <= ash
            assert m_in <= b_long + 1
            # Verify upper bound on sum of s1 distinct vertices on P_1..P_{n_pos-1}:
            if s1 == 0:
                ub1 = 0
            else:
                ub1 = int(bt_proof["ub1_hi"])
                for act in bt_proof["act1_all"]:
                    # Each subset act of size s1 in {1..n_pos-1}
                    assert len(act) == s1 and all(1 <= v <= n_pos - 1 for v in act) and len(set(act)) == s1
                    # Verify using B_ratios OR single-vertex cos bounds!
                    key = ",".join(map(str, sorted(act)))
                    pr = bt_proof["p1"][key]
                    if pr["kind"] == "sum_cos":
                        sum_c = sum(cos_reach_hi_exact(v, PI_LO) for v in act)
                        assert sum_c <= ub1, f"sum_cos failed n={n_pos} act={act}: {sum_c} > {ub1}"
                    else:
                        B_r = {int(k): tuple(v) for k, v in pr["B"].items()}
                        assert verify_path_bt_exact(n_pos - 1, set(act), B_r, ub1), f"bt1 failed {act}"
            if s2 == 0:
                ub2 = 0
            else:
                ub2 = int(bt_proof["ub2_hi"])
                for act in bt_proof["act2_all"]:
                    assert len(act) == s2 and all(1 <= v <= ash for v in act) and len(set(act)) == s2
                    key = ",".join(map(str, sorted(act)))
                    pr = bt_proof["p2"][key]
                    if pr["kind"] == "sum_cos":
                        sum_c = sum(cos_reach_hi_exact(v, PI_LO) for v in act)
                        assert sum_c <= ub2, f"sum_cos2 failed ash={ash} act={act}: {sum_c} > {ub2}"
                    else:
                        B_r = {int(k): tuple(v) for k, v in pr["B"].items()}
                        assert verify_path_bt_exact(ash, set(act), B_r, ub2), f"bt2 failed {act}"
            assert ub1 + ub2 + m_in * t_req <= S, f"t_req too high: {ub1}+{ub2}+{m_in}*{t_req} > {S}"

        # Check all (s1, s2) pairs are actually covered!
        covered_pairs = {(p["m_in"], p["s1"], p["s2"]) for p in st["bt_proofs"]}
        for m_in in (1, 2, 3):
            if m_in > b_long + 1:
                continue
            rem = 3 - m_in
            for s1 in range(rem + 1):
                s2 = rem - s1
                if s1 <= n_pos - 1 and s2 <= ash:
                    assert (m_in, s1, s2) in covered_pairs, f"missing ({m_in},{s1},{s2})"

        # Verify exact tree partition covers [0, PI_HI] x [0, ceil(1.3*S)]
        g_init_hi = ce_div(13 * S, 10)
        # Note: cos(1.3) < 1/3 check!
        _, c13 = cos_iv(fl_div(13 * S, 10), ce_div(13 * S, 10))
        assert c13 < fl_div(S, 3), "cos(1.3) < 1/3 check failed"

        n_leaves = 0

        def walk(node, pl, ph, gl, gh):
            nonlocal n_leaves
            if "split" in node:
                axis = node["split"]
                mid = int(node["mid"])
                if axis == "phi":
                    assert pl < mid < ph, f"bad phi split {pl} < {mid} < {ph}"
                    walk(node["lo"], pl, mid, gl, gh)
                    walk(node["hi"], mid, ph, gl, gh)
                elif axis == "G":
                    assert gl < mid < gh, f"bad G split {gl} < {mid} < {gh}"
                    walk(node["lo"], pl, ph, gl, mid)
                    walk(node["hi"], pl, ph, mid, gh)
                else:
                    raise ValueError(f"bad axis {axis}")
            else:
                n_leaves += 1
                cert = node["cert"]
                if cert["kind"] == "thr":
                    cert = dict(cert, thr=thr_hi)
                ok = verify_leaf_exact(n_pos, al, ash, pl, ph, gl, gh, t_req, x_lbs, cert)
                if not ok:
                    raise AssertionError(f"LEAF FAILED n={n_pos} box=({pl},{ph},{gl},{gh}) cert={cert}")

        walk(st["tree"], 0, PI_HI, 0, g_init_hi)
        total_leaves += n_leaves
        x_lbs[n_pos] = thr_lo
        step_summaries.append({"n_pos": n_pos, "thr": f"{st['thr_num']}/{st['thr_den']}",
                               "t_req": f"{st['t_req_num']}/{st['t_req_den']}", "leaves": n_leaves})
        if int(st["thr_num"]) > int(st["thr_den"]):
            return {
                "ok": True,
                "label": cert_data.get("label"),
                "al": al,
                "ash": ash,
                "total_leaves": total_leaves,
                "steps": step_summaries,
                "elapsed_s": round(time.time() - t0, 3),
            }
    raise AssertionError("Final threshold did not exceed 1")


def pack_guaranteed_marks_exact(n_pos, pl, ph, gl, gh, x_lo_q, x_hi_q, y_lo_q, arcs, x_samples_s):
    """Exact zero-float 0thomas `pack`: returns exact single-point marks (xs, ys) at scale S,
    every xs, ys an exact multiple of 3*256 so sheared X = xs + m_num*ys/256 is an EXACT multiple of 3!
    Every (xs, ys) satisfies -S/3 <= xs < S, ys >= 0, and is strictly proved to lie inside proj_{x,y}(K).
    """
    GRID_STEP = 3 * 256  # 768

    def snap_down(v):
        return (v // GRID_STEP) * GRID_STEP

    rows = [
        lambda j: j,                                                                # R = (1, 0)
        lambda j: fl_div(-j, 3),                                                    # -R/3
        lambda j: fl_div(j * x_lo_q if j >= 0 else j * x_hi_q, S) + y_lo_q,         # Q
    ]
    for i in sorted(arcs.keys()):
        segs = arcs[i]["segs"]
        def make_arc_row(segs=segs):
            def fn(j):
                return min(fl_div(j * xl if j >= 0 else j * xh, S) + yl for xl, xh, _, yl, _ in segs)
            return fn
        rows.append(make_arc_row())

    # 0thomas combos for n_pos in (3, 4)
    if n_pos in (3, 4):
        sp_l, _ = sin_iv(pl, pl)
        sp_h, _ = sin_iv(ph, ph)
        if sp_l > S // 1000 and sp_h > S // 1000:
            Delta = ph - pl
            cl_ph, _ = cos_iv(fl_div(ph, n_pos), ce_div(ph, n_pos))
            cn_lo, _ = iv_pow_nn(max(0, cl_ph), max(0, cl_ph), n_pos)
            cg_lo, _ = cos_iv(gh, gh)
            r_lo = mul_lo(cn_lo, max(0, cg_lo))
            r_eff = r_lo - ce_div(Delta * Delta, 4 * S)
            if r_eff > 0:
                def y_at(x_pt):
                    res = None
                    for p in (pl, ph):
                        cp_l, cp_h = cos_iv(p, p)
                        sl2, sh2 = sin_iv(p, p)
                        if sl2 <= 0:
                            return None
                        num = r_eff * S - max(x_pt * cp_l, x_pt * cp_h)
                        val = fl_div(num, sh2 if num >= 0 else sl2)
                        res = val if res is None else min(res, val)
                    return res
                yl = y_at(-S // 8)
                yr = y_at(S)
                if yl is not None and yr is not None and yl >= -5 * S and yr >= -5 * S:
                    delta = fl_div((yl - yr) * 8, 9)
                    a = yr + delta
                    if abs(delta) <= 5 * S and abs(a) <= 6 * S:
                        for qm in (4, 8, 12, 16, 20, 24, 28, 32):
                            def make_c(qm=qm, delta=delta, a=a):
                                def fn(j):
                                    kv = j - delta
                                    if kv <= 0:
                                        return -12 * S
                                    if n_pos == 3:
                                        t1 = a - ce_div(kv, 8) + fl_div(qm * j, 128)
                                        pen = ce_div(qm * qm * (S2 + j * j), 8192 * kv)
                                        num = t1 - pen
                                    else:
                                        dx_lo = kv - ce_div(qm * j, 32)
                                        dx_hi = kv - fl_div(qm * j, 32)
                                        dx_abs = max(abs(dx_lo), abs(dx_hi))
                                        dy_hi = ce_div(qm * S, 32)
                                        g_hi = sqrt_hi(dx_abs * dx_abs + dy_hi * dy_hi)
                                        s_hi = kv + g_hi
                                        num = a - ce_div(s_hi * s_hi, 16 * kv)
                                    return max(-260 * S, fl_div(num * 64, 64 - qm))
                                return fn
                            rows.append(make_c())

    js = [k * (S // 2) for k in range(-12, 13)]
    wins = []
    for j in js:
        best_r = 0
        best_v = rows[0](j)
        for rid in range(1, len(rows)):
            v = rows[rid](j)
            if v > best_v:
                best_v = v
                best_r = rid
        wins.append((j, best_v, best_r))

    knots = []
    for idx in range(len(wins) - 1):
        j0, v0, r0 = wins[idx]
        j1, v1, r1 = wins[idx + 1]
        knots.append((j0, v0))
        if r0 != r1:
            r0_j1 = rows[r0](j1)
            r1_j0 = rows[r1](j0)
            den = (v0 - r0_j1) - (r1_j0 - v1)
            if den != 0:
                num = v0 - r1_j0
                if (den > 0 and 0 < num < den) or (den < 0 and den < num < 0):
                    if den < 0:
                        num, den = -num, -den
                    jm_lo = j0 + fl_div(num * (j1 - j0), den)
                    c0 = v0 + fl_div((r0_j1 - v0) * (jm_lo - j0), j1 - j0)
                    c1 = r1_j0 + fl_div((v1 - r1_j0) * (jm_lo - j0), j1 - j0)
                    knots.append((jm_lo, min(c0, c1)))
                else:
                    jm = (j0 + j1) // 2
                    c0 = v0 + fl_div((r0_j1 - v0) * (jm - j0), j1 - j0)
                    c1 = r1_j0 + fl_div((v1 - r1_j0) * (jm - j0), j1 - j0)
                    knots.append((jm, min(c0, c1)))
            else:
                jm = (j0 + j1) // 2
                c0 = v0 + fl_div((r0_j1 - v0) * (jm - j0), j1 - j0)
                c1 = r1_j0 + fl_div((v1 - r1_j0) * (jm - j0), j1 - j0)
                knots.append((jm, min(c0, c1)))
    knots.append((wins[-1][0], wins[-1][1]))

    # R = (1, 0) snapped down to exact multiple of GRID_STEP (guaranteed on [0, 1] x {0}!)
    marks = [(snap_down(S), 0)]
    min_x = ce_div(-S, 3)
    for xs_raw in x_samples_s:
        xs = snap_down(xs_raw)
        if xs < min_x or xs >= S:
            continue
        yl_b = min(6 * (S - xs), 2 * S + 6 * xs)
        for j, s in knots:
            v = s - mul_hi(j, xs)
            if v < yl_b:
                yl_b = v
        yl_sn = snap_down(yl_b)
        if yl_sn > 0:
            marks.append((xs, yl_sn))
    marks.sort(key=lambda t: t[0])
    return marks


def joint_penult_hi_exact(k_steps, w_num, w_den, B_rats, nx, ny, r_hi, x_lo, x_hi, y_lo, y_hi):
    """Exact eq (2) joint bound on sup(N.P_{al-1} + (w_num/w_den)*N.P_{al}) given Q box."""
    if k_steps <= 0:
        dp = ce_div((nx * x_hi if nx >= 0 else nx * x_lo) + (ny * y_hi if ny >= 0 else ny * y_lo), S)
        return ce_div((w_den + w_num) * dp, w_den)
    nl_hi = sqrt_hi(nx * nx + ny * ny)
    # At P_{al-1}: bx = (1 + w/2)*nx, by = (1 + w/2)*ny, A = (w/2)*|n|
    bx_lo = fl_div((2 * w_den + w_num) * nx, 2 * w_den)
    bx_hi = ce_div((2 * w_den + w_num) * nx, 2 * w_den)
    by_lo = fl_div((2 * w_den + w_num) * ny, 2 * w_den)
    by_hi = ce_div((2 * w_den + w_num) * ny, 2 * w_den)
    A_hi = ce_div(w_num * nl_hi, 2 * w_den)
    for p, q in B_rats:
        if 2 * p <= q:
            return None
        bx_abs = max(abs(bx_lo), abs(bx_hi))
        by_abs = max(abs(by_lo), abs(by_hi))
        rad_hi = bx_abs * bx_abs + by_abs * by_abs + ce_div(q * A_hi * A_hi, 2 * p - q)
        A_hi = ce_div(p * sqrt_hi(rad_hi), q)
        bx_lo, bx_hi = fl_div(p * bx_lo, q), ce_div(p * bx_hi, q)
        by_lo, by_hi = fl_div(p * by_lo, q), ce_div(p * by_hi, q)
    # Max of bx*x + by*y over bx in [bx_lo, bx_hi], x in [x_lo, x_hi], etc.
    _, tx_hi = iv_mul(bx_lo, bx_hi, x_lo, x_hi)
    _, ty_hi = iv_mul(by_lo, by_hi, y_lo, y_hi)
    return tx_hi + ty_hi + mul_hi(A_hi, r_hi)


def _side_pair_exact(sp_list, cut, tl, th, z_mode=False, d_max=0, a_cap=0):
    """Return exact upper bounds (u_tl, u_th) on side(t) over [tl, th] (or z*side(f) over z in [tl, th])
    using ONE fixed affine line (either a single U line or the cut line by + g*(bx + t)).
    """
    if not z_mode:
        tm = (tl + th) // 2
        jn, jd, sp = min(sp_list, key=lambda x: ce_div((x[2] - tm) * x[1], x[0]))
        ul = ce_div((sp - tl) * jd, jn)
        uh = ce_div((sp - th) * jd, jn)
        if cut is not None:
            bx, by, g = cut
            cl = by + ce_div(g * (bx + tl), S)
            ch = by + ce_div(g * (bx + th), S)
            if cl + ch < ul + uh:
                return cl, ch
        return ul, uh
    else:
        zl, zh = tl, th
        zfl2 = d_max * zl - (d_max - a_cap) * S
        zfh2 = d_max * zh - (d_max - a_cap) * S
        zm = (zl + zh) // 2
        fm = d_max - fl_div((d_max - a_cap) * S, zm)
        jn, jd, sp = min(sp_list, key=lambda x: ce_div((x[2] - fm) * x[1], x[0]))
        ul2 = ce_div((sp * zl - zfl2) * jd, jn)
        uh2 = ce_div((sp * zh - zfh2) * jd, jn)
        if cut is not None:
            bx, by, g = cut
            # z*(by + g*(bx + f)) = by*z + g*(bx*z + z*f)  (scale S^2!)
            c_arg_l = bx * zl + zfl2
            c_arg_h = bx * zh + zfh2
            cl2 = by * zl + ce_div(g * c_arg_l, S)
            ch2 = by * zh + ce_div(g * c_arg_h, S)
            if cl2 + ch2 < ul2 + uh2:
                return cl2, ch2
        return ul2, uh2


def slope_pt_exact(A, a, B, b, d_max, e_max, a_cap_base, sp_list, cut=None, n_grid=16):
    """Zero-float exact 0thomas `orient` / `compare` for exact single-point marks (A, a), (B, b).
    Requires A > B >= 0, A % 3 == 0, B % 3 == 0.
    Returns exact integer g_lo (scale S) such that every h in [g_lo/S, (b-a)/(A-B)] certifies
    the sector y >= a + h*(A + t), or None if not certified.
    """
    if A <= B or B < 0 or A % 3 != 0 or B % 3 != 0:
        return None
    R_d = A - B
    diff = b - a
    t0 = A // 3
    if d_max <= t0:
        return -12 * S
    ac = max(a_cap_base, t0)
    cap_on = ac < d_max

    def L_lo_at(t, u_hi):
        # a + (diff/R_d)*(A + t) - u_hi, rounded DOWN
        return a + fl_div(diff * (A + t), R_d) - u_hi

    # 1. Strict clearance on [t0, d_max] using concave chord per subinterval
    n_clr = 20
    for idx in range(n_clr):
        tl = t0 + fl_div((d_max - t0) * idx, n_clr)
        th = t0 + ce_div((d_max - t0) * (idx + 1), n_clr)
        th = min(th, d_max)
        if tl >= th:
            continue
        ul, uh = _side_pair_exact(sp_list, cut, tl, th, z_mode=False)
        if L_lo_at(tl, ul) <= 0 or L_lo_at(th, uh) <= 0:
            return None

    # 2. Gain on [min(ac, B//3), t0] (scaled by 12 * S^4)
    G = 0
    t_g0 = min(t0, B // 3)
    if t0 > t_g0:
        for idx in range(n_grid):
            tl = t_g0 + fl_div((t0 - t_g0) * idx, n_grid)
            th = t_g0 + fl_div((t0 - t_g0) * (idx + 1), n_grid)
            if th <= tl:
                continue
            ul, uh = _side_pair_exact(sp_list, cut, tl, th, z_mode=False)
            p = L_lo_at(tl, ul)
            q = L_lo_at(th, uh)
            if p > 0 and q > 0:
                G += _int12_lo(tl, th, p, q)

    # 3. 5-coeff cubic Bernstein ratios on [t0, ac]
    D = 0
    best_n, best_d = 10000, 1  # lam^2 cap (safe downward bound if lam > 100)

    def upd_ratio(num, den):
        nonlocal best_n, best_d
        if den == 0:
            return num >= 0
        if num < 0:
            return False
        if num * best_d < best_n * den:
            best_n, best_d = num, den
        return True
    if ac > t0:
        for idx in range(n_grid):
            tl = t0 + fl_div((ac - t0) * idx, n_grid)
            th = t0 + fl_div((ac - t0) * (idx + 1), n_grid)
            if th <= tl:
                continue
            ul, uh = _side_pair_exact(sp_list, cut, tl, th, z_mode=False)
            p = L_lo_at(tl, ul)
            q = L_lo_at(th, uh)
            if p < 0 or q < 0:
                p, q = 0, 0
            Ln = th - tl
            g0 = G
            g1 = G + 3 * Ln * tl * p * p
            g2 = G + Ln * ((3 * tl + th) * p * p + 2 * tl * p * q)
            g3 = G + Ln * ((3 * tl + th) * p * p + 2 * (tl + th) * p * q + tl * q * q)
            g4 = G + Ln * ((3 * tl + th) * p * p + 2 * (tl + th) * p * q + (tl + 3 * th) * q * q)
            Pu, Qu = A + tl, A + th
            d0 = D
            d1 = D + 3 * Ln * tl * Pu * Pu
            d2 = D + Ln * ((3 * tl + th) * Pu * Pu + 2 * tl * Pu * Qu)
            d3 = D + Ln * ((3 * tl + th) * Pu * Pu + 2 * (tl + th) * Pu * Qu + tl * Qu * Qu)
            d4 = D + Ln * ((3 * tl + th) * Pu * Pu + 2 * (tl + th) * Pu * Qu + (tl + 3 * th) * Qu * Qu)
            for gv, dv in ((g0, d0), (g1, d1), (g2, d2), (g3, d3), (g4, d4)):
                if not upd_ratio(gv, dv):
                    return None
            G, D = g4, d4

    # 4. Quadratic Bernstein check on atom z in [1, zm]
    if cap_on:
        zm = cap_zmax_exact(d_max, e_max, ac)
        wb = (d_max - ac) * (d_max + 3 * ac)  # scale S^2
        n_z = 12
        for idx in range(n_z):
            zl = S + fl_div((zm - S) * idx, n_z)
            zh = S + ce_div((zm - S) * (idx + 1), n_z)
            zh = min(zh, zm)
            if zh <= zl:
                continue
            ul2, uh2 = _side_pair_exact(sp_list, cut, zl, zh, z_mode=True, d_max=d_max, a_cap=ac)
            zfl2 = d_max * zl - (d_max - ac) * S
            zfh2 = d_max * zh - (d_max - ac) * S
            # z*L(f) = a*z + diff*(A*z + zf2)/R_d - u2 (scale S^2!)
            l0 = a * zl + fl_div(diff * (A * zl + zfl2), R_d) - ul2
            l1 = a * zh + fl_div(diff * (A * zh + zfh2), R_d) - uh2
            if l0 < 0 or l1 < 0:
                l0, l1 = 0, 0
            u0 = A * zl + zfl2
            u1 = A * zh + zfh2
            for cn, cd in ((l0 * l0, u0 * u0), (l0 * l1, u0 * u1), (l1 * l1, u1 * u1)):
                num = G + fl_div(wb * cn, S2)
                den = D + ce_div(wb * cd, S2)
                if not upd_ratio(num, den):
                    return None

    # Convert best_n/best_d (dimensionless) to downward sqrt at scale S
    s_lo = sqrt_lo(fl_div(best_n * S2, best_d))
    g_lo = max(-12 * S, ce_div(diff * S, R_d) - s_lo + 1)
    # Require g_lo <= lam and g_lo <= 12*S
    if g_lo * R_d > diff * S or g_lo > 12 * S:
        return None
    return g_lo


def direct_pt_exact(A, a, B, b, d_max, e_max, a_cap_base, sp_u, sp_w, n_grid=16):
    """Exact single-point direct convex-layer comparison (wrapper over direct_test_exact)."""
    if A % 3 != 0 or B % 3 != 0 or A <= B or B < 0:
        return False
    return direct_test_exact(A, A, a, a, B, B, b, b, d_max, e_max, a_cap_base, sp_u, sp_w, n_grid=n_grid)


def self_test():
    # Verify NO float sneaks in, Machin pi, trig identities, reach_ball, cap_zmax
    assert isinstance(PI_LO, int) and isinstance(PI_HI, int)
    assert 0 < PI_HI - PI_LO <= 4, f"pi gap {PI_HI - PI_LO}"
    # Check 3.14159265358979323 * S
    pi_ref_lo = (314159265358979323 * S) // (10 ** 17)
    pi_ref_hi = (314159265358979324 * S) // (10 ** 17)
    assert pi_ref_lo <= PI_LO <= PI_HI <= pi_ref_hi, f"pi out of range"
    # Check sin^2 + cos^2 encloses S^2 on 200 points across [-pi, 2*pi]
    for k in range(-40, 161):
        u = (k * PI_LO) // 80
        cl, ch = cos_iv(u, u)
        sl, sh = sin_iv(u, u)
        # min(x^2 for x in [cl, ch])
        c2_lo = 0 if cl <= 0 <= ch else min(cl * cl, ch * ch)
        c2_hi = max(cl * cl, ch * ch)
        s2_lo = 0 if sl <= 0 <= sh else min(sl * sl, sh * sh)
        s2_hi = max(sl * sl, sh * sh)
        assert c2_lo + s2_lo <= S2 + 16 * S and c2_hi + s2_hi >= S2 - 16 * S, f"trig id failed at k={k}"
    # Check 0thomas table bounds with reach_ball / verify_path_bt_exact:
    # cos^5(pi/5) < 347/1000, cos^6(pi/6) < 422/1000, cos^7(pi/7) < 482/1000
    assert cos_reach_hi_exact(4, PI_LO) < (347 * S) // 1000
    assert cos_reach_hi_exact(5, PI_LO) < (422 * S) // 1000
    assert cos_reach_hi_exact(6, PI_LO) < (482 * S) // 1000
    assert cos_reach_hi_exact(7, PI_LO) < (531 * S) // 1000
    # Verify exact k=2, u=1 => b=1/3, g=2/3
    bl, bh, gh = reach_ball_exact(2, 1, 1)
    assert bl <= S // 3 <= bh and gh >= (2 * S) // 3
    print(f"SELF_TEST_OK: S=2^{SHIFT}, PI_gap={PI_HI - PI_LO} ULPs, trig_200=PASS, cos_table=PASS, ball=PASS")


if __name__ == "__main__":
    ap = argparse.ArgumentParser()
    ap.add_argument("--self-test", action="store_true")
    ap.add_argument("cert", nargs="?")
    args = ap.parse_args()
    if args.self_test:
        self_test()
    if args.cert:
        with open(args.cert, "rb") as f:
            raw = f.read()
        sha = hashlib.sha256(raw).hexdigest()
        data = json.loads(raw.decode("utf-8"))
        res = verify_tree_exact(data)
        res["sha256"] = sha
        print(json.dumps(res, indent=2))
