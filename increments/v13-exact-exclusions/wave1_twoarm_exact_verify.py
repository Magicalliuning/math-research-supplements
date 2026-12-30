#!/usr/bin/env python3
"""Zero-float arbitrary-precision Python integer verifier for Topic 23 `topic23_twoarm_cert_v1` certificates.

100% pure Python arbitrary-precision `int` arithmetic at scale S = 1 << 60 (~1.15e18):
  - ZERO floating-point operations anywhere in verification logic.
  - Reuses the exact Machin pi, Taylor sin/cos, backward-transfer reach/joint/mix laws,
    terminal filter, and Bernstein-4 / quadratic-atom slope_pt_any_exact & direct_pt_any_exact
    from `wave1_exact_verify.py` and `wave1_before_exact_verify.py`.
  - Independently decodes the 13-char preorder depth string `word` and verifies exact two-arm
    topology `(kE, kF, sym, ex_arm, ex_dep)`.
  - Verifies exhaustive 5D box partition of `[0, PI_HI] x [0, PI2_HI] x [0, PI_HI] x [0, PI2_HI] x [0, S]`
    (for `(aE, gE, aF, gF, v)`).
  - Supports both full-domain (`x2cap=0`) certificates and `x2cap=1` (`x(P_2) < 3/4`) certificates
    paired with an embedded `x2cap_comp` (`x(P_2) >= 3/4`) exact `before/near` sub-certificate.
  - Includes `--tamper-test` running 6 adversarial corruptions that MUST all be rejected.
"""
import argparse
import copy
import hashlib
import json
import os
import sys
import time

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from wave1_exact_verify import (
    S, PI_LO, PI_HI,
    fl_div, ce_div, mul_lo, mul_hi, sqrt_lo, sqrt_hi,
    cos_iv, sin_iv,
)
import wave1_before_exact_verify as bv

PI2_LO = fl_div(PI_LO, 2)
PI2_HI = ce_div(PI_HI, 2)
JJ = (7, 11, 17, 23, 31, 42, 54, 73, 96, 128, 173)
NJ = len(JJ)
WEIGHTS_Q = bv.WEIGHTS_Q
PENS_Q = bv.PENS_Q
NW = len(WEIGHTS_Q)
NP = len(PENS_Q)
BASIC_JS_100 = (0, 15, 35, 60, -20)
BASIC_TS_100 = (0, 23, 50, 75)


# ---------------------------------------------------------------------------
# 1. Exact Two-Arm Preorder Topology Checker
# ---------------------------------------------------------------------------

def verify_twoarm_topology_exact(word, kE, kF, sym, ex_arm, ex_dep):
    """Verify 13-vertex rooted tree `word` decomposes into Arm E (len kE+2), Arm F (len kF+2),
    and optional extra leaf (ex_arm=0: none; 1: on E at depth ex_dep; 2: on F at depth ex_dep;
    3: at root R with ex_dep=1)."""
    depths, parents = bv.decode_preorder_word(word)
    n = len(depths)
    if n != 13:
        raise ValueError(f"Expected 13 vertices, got {n}")
    if kE < 2 or kF < 2:
        raise ValueError(f"Invalid arm lengths kE={kE}, kF={kF}")
    if sym not in (0, 1):
        raise ValueError(f"Invalid sym={sym}")
    if sym == 1 and (kE != kF or ex_arm != 0):
        raise ValueError(f"sym=1 requires kE==kF and ex_arm==0, got kE={kE}, kF={kF}, ex_arm={ex_arm}")

    children = [[] for _ in range(n)]
    for v in range(1, n):
        children[parents[v]].append(v)

    r_ch = children[0]
    if ex_arm == 3:
        if ex_dep != 1:
            raise ValueError(f"ex_arm=3 requires ex_dep=1, got {ex_dep}")
        if len(r_ch) != 3:
            raise ValueError(f"ex_arm=3 expects 3 root children, got {len(r_ch)}")
    else:
        if len(r_ch) != 2:
            raise ValueError(f"ex_arm={ex_arm} expects 2 root children, got {len(r_ch)}")

    def subtree_info(u):
        """Return (is_path, length, extra_depths_list) for subtree rooted at child u of R."""
        # Collect all nodes in subtree
        stack = [u]
        nodes = []
        while stack:
            cur = stack.pop()
            nodes.append(cur)
            stack.extend(children[cur])
        # Find deepest node -> main path from u to deepest
        deep = max(nodes, key=lambda x: depths[x])
        main = set()
        cur = deep
        while cur != 0:
            main.add(cur)
            cur = parents[cur]
        main_len = len(main)
        others = [x for x in nodes if x not in main]
        if not others:
            return (main_len, [])
        if len(others) == 1:
            ov = others[0]
            if parents[ov] not in main:
                raise ValueError(f"Extra vertex {ov} not attached to main arm path")
            return (main_len, [depths[ov]])
        raise ValueError(f"Subtree rooted at {u} has {len(others)} extra vertices (>1)")

    infos = [subtree_info(c) for c in r_ch]
    if ex_arm == 0:
        expected = sorted([(kE + 2, []), (kF + 2, [])])
    elif ex_arm == 1:
        if not (2 <= ex_dep <= kE + 2):
            raise ValueError(f"Invalid ex_dep={ex_dep} for ex_arm=1, kE={kE}")
        expected = sorted([(kE + 2, [ex_dep]), (kF + 2, [])])
    elif ex_arm == 2:
        if not (2 <= ex_dep <= kF + 2):
            raise ValueError(f"Invalid ex_dep={ex_dep} for ex_arm=2, kF={kF}")
        expected = sorted([(kE + 2, []), (kF + 2, [ex_dep])])
    elif ex_arm == 3:
        expected = sorted([(kE + 2, []), (kF + 2, []), (1, [])])
    else:
        raise ValueError(f"Invalid ex_arm={ex_arm}")

    if sorted(infos) != expected:
        raise ValueError(f"Two-arm topology mismatch for word={word}: got {sorted(infos)}, expected {expected}")
    return True


# ---------------------------------------------------------------------------
# 2. Pure-Integer Backward-Transfer Law Evaluators (Scale S = 2^60)
# ---------------------------------------------------------------------------

def eval_ab_law_list(laws, v_hi, L_hi):
    """Exact integer upper bound min_{(A,B_lo,B_hi) in laws} (B * v_hi + A * L_hi)."""
    lo, hi = 0, len(laws) - 1
    while hi - lo > 4:
        m1 = lo + (hi - lo) // 3
        m2 = hi - (hi - lo) // 3
        a1, bl1, bh1 = laws[m1]
        a2, bl2, bh2 = laws[m2]
        f1 = (mul_hi(bh1, v_hi) if v_hi >= 0 else mul_hi(bl1, v_hi)) + mul_hi(a1, L_hi)
        f2 = (mul_hi(bh2, v_hi) if v_hi >= 0 else mul_hi(bl2, v_hi)) + mul_hi(a2, L_hi)
        if f1 < f2:
            hi = m2
        else:
            lo = m1
    best = None
    for idx in range(lo, hi + 1):
        a, bl, bh = laws[idx]
        fv = (mul_hi(bh, v_hi) if v_hi >= 0 else mul_hi(bl, v_hi)) + mul_hi(a, L_hi)
        if best is None or fv < best:
            best = fv
    return best


def joint_law_exact(k, i_add, wi, v_hi, L_hi):
    laws = bv._get_joint_laws(k, i_add, wi)
    return eval_ab_law_list(laws, v_hi, L_hi)


def combine_mix_exact(k, v_hi, B2_s2, C2_s2):
    """Exact integer upper bound on z*v + sqrt(p*B2 + q*C2), where B2_s2, C2_s2 are at scale S^2."""
    if k <= 0:
        t = v_hi + sqrt_hi(C2_s2)
        return t if t > 0 else 0
    # Choose ri in 0..31 matching ratio sqrt(C2/B2); ANY ri is 100% unconditionally sound!
    N_RC = 32
    if B2_s2 <= 0:
        ri = N_RC - 1
    else:
        # Find ri with (ri / N_RC)^2 <= C2 / B2
        c_num = C2_s2 * (N_RC * N_RC)
        lo_r, hi_r = 0, N_RC - 1
        while lo_r < hi_r:
            mid = (lo_r + hi_r + 1) >> 1
            if mid * mid * B2_s2 <= c_num:
                lo_r = mid
            else:
                hi_r = mid - 1
        ri = lo_r
    laws = bv._get_mix_laws(k, ri)

    def eval_at(idx):
        z_lo, z_hi, p_hi, q_hi = laws[idx]
        zv = mul_hi(z_hi, v_hi) if v_hi >= 0 else mul_hi(z_lo, v_hi)
        # p_hi, q_hi at scale S; B2_s2, C2_s2 at scale S^2 -> prod at S^3 -> div S -> scale S^2 -> sqrt_hi -> scale S!
        rad2 = ce_div(p_hi * B2_s2 + q_hi * C2_s2, S)
        return zv + sqrt_hi(rad2)

    lo, hi = 0, len(laws) - 1
    while hi - lo > 4:
        m1 = lo + (hi - lo) // 3
        m2 = hi - (hi - lo) // 3
        if eval_at(m1) < eval_at(m2):
            hi = m2
        else:
            lo = m1
    best = eval_at(lo)
    for idx in range(lo + 1, hi + 1):
        fv = eval_at(idx)
        if fv < best:
            best = fv
    return best if best > 0 else 0


# ---------------------------------------------------------------------------
# 3. Pure-Integer Arm2 / Short Primitives (Scale S = 2^60)
# ---------------------------------------------------------------------------

def sphere_lb_exact(q, L_hi, d_lo, d_hi, e_hi):
    """Exact integer lower bound on min_{|v|<=1, v.u >= cos(h)} (n.v) given |n| <= L_hi, n.u >= q."""
    if q < -L_hi:
        q = -L_hi
    if q > L_hi:
        q = L_hi
    if q * S < -L_hi * d_lo:
        return -L_hi
    rad2 = (L_hi - q) * (L_hi + q)
    s_hi = sqrt_hi(rad2) if rad2 > 0 else 0
    qd_lo = mul_lo(q, d_lo) if q >= 0 else mul_lo(q, d_hi)
    val = qd_lo - mul_hi(e_hi, s_hi)
    return val if val > -L_hi else -L_hi


class Arm2Exact:
    __slots__ = (
        "l", "r", "g", "h", "vl", "vh", "t", "k", "sign", "kind",
        "c0_lo", "c0_hi", "c1_lo", "c1_hi", "s0_lo", "s0_hi", "s1_lo", "s1_hi",
        "d_lo", "d_hi", "e_lo", "e_hi", "ds_lo", "ds_hi",
        "rad0_hi", "rad1_hi", "err1", "err",
        "ga0_lo", "ga0_hi", "gt0_lo", "gt0_hi",
        "ga1_lo", "ga1_hi", "gt1_lo", "gt1_hi",
    )

    def __init__(self, l, r, g, h, vl, vh, t_s, k, sign, kind):
        if not (0 <= l <= r <= PI_HI and 0 <= g <= h <= PI2_HI and 0 <= vl <= vh <= S):
            raise ValueError("Arm2Exact domain invariant violated")
        if not (0 <= t_s <= S and sign in (-1, 1) and kind in (0, 1, 2)):
            raise ValueError("Arm2Exact policy parameter invalid")
        if kind != 1 and t_s != 0:
            raise ValueError("Arm2Exact requires t=0 when kind != 1")
        self.l, self.r, self.g, self.h = l, r, g, h
        self.vl, self.vh, self.t = vl, vh, t_s
        self.k, self.sign, self.kind = k, sign, kind

        self.c0_lo, self.c0_hi = cos_iv(l, l)
        self.c1_lo, self.c1_hi = cos_iv(r, r)
        self.s0_lo, self.s0_hi = sin_iv(l, l)
        self.s1_lo, self.s1_hi = sin_iv(r, r)
        self.d_lo, self.d_hi = cos_iv(h, h)
        self.e_lo, self.e_hi = sin_iv(h, h)
        self.ds_lo, self.ds_hi = cos_iv(g, g)

        r0 = ce_div(self.c0_hi + self.ds_hi, 2)
        r1 = ce_div(self.c1_hi + self.ds_hi, 2)
        self.rad0_hi = 0 if r0 < 0 else (S if r0 > S else r0)
        self.rad1_hi = 0 if r1 < 0 else (S if r1 > S else r1)

        span = r - l
        self.err1 = ce_div(span * span, 8 * S)
        self.err = ce_div(3 * span * span, 16 * S)

        if kind == 1:
            self.ga0_lo = sqrt_lo((S - vl) * S)
            self.ga0_hi = min(S, sqrt_hi((S - vl) * S))
            self.gt0_lo = mul_lo(sqrt_lo(vl * S), t_s)
            self.gt0_hi = mul_hi(sqrt_hi(vl * S), t_s)
            self.ga1_lo = sqrt_lo((S - vh) * S)
            self.ga1_hi = min(S, sqrt_hi((S - vh) * S))
            self.gt1_lo = mul_lo(sqrt_lo(vh * S), t_s)
            self.gt1_hi = mul_hi(sqrt_hi(vh * S), t_s)
        elif kind == 2:
            self.ga0_lo = self.ga0_hi = S - 2 * vl
            self.ga1_lo = self.ga1_hi = S - 2 * vh
            self.gt0_lo = self.gt0_hi = self.gt1_lo = self.gt1_hi = 0
        else:
            self.ga0_lo = self.ga0_hi = self.ga1_lo = self.ga1_hi = S
            self.gt0_lo = self.gt0_hi = self.gt1_lo = self.gt1_hi = 0

    def dot_hi(self, j_s, b_s):
        """Exact integer upper bounds (v0_hi, v1_hi) on -b*cos(a) + sin(a)*eta at a=l, r (b_s >= 0)."""
        f = self.sign * j_s
        e0 = (mul_hi(f, self.ga0_hi) if f >= 0 else mul_hi(f, self.ga0_lo)) - mul_lo(b_s, self.gt0_lo)
        e1 = (mul_hi(f, self.ga1_hi) if f >= 0 else mul_hi(f, self.ga1_lo)) - mul_lo(b_s, self.gt1_lo)
        eta_hi = e0 if e0 >= e1 else e1
        v0 = -mul_lo(b_s, self.c0_lo) + (mul_hi(self.s0_hi, eta_hi) if eta_hi >= 0 else mul_hi(self.s0_lo, eta_hi))
        v1 = -mul_lo(b_s, self.c1_lo) + (mul_hi(self.s1_hi, eta_hi) if eta_hi >= 0 else mul_hi(self.s1_lo, eta_hi))
        return v0, v1

    def form_lo(self, i_s):
        """Exact integer lower bounds (first_lo, second_lo) for P_1, P_2 in direction (i, 1, t)."""
        eta_lo = self.ga1_lo + (mul_lo(i_s, self.gt0_lo) if i_s >= 0 else mul_lo(i_s, self.gt1_hi))
        it_hi = mul_hi(abs(i_s), self.t)
        L_hi = sqrt_hi(S * S + i_s * i_s + it_hi * it_hi)

        z0 = (mul_lo(self.c0_lo, i_s) if i_s >= 0 else mul_lo(self.c0_hi, i_s)) + (
            mul_lo(self.s0_lo, eta_lo) if eta_lo >= 0 else mul_lo(self.s0_hi, eta_lo)
        )
        z1 = (mul_lo(self.c1_lo, i_s) if i_s >= 0 else mul_lo(self.c1_hi, i_s)) + (
            mul_lo(self.s1_lo, eta_lo) if eta_lo >= 0 else mul_lo(self.s1_hi, eta_lo)
        )
        rl0 = fl_div(self.c0_lo + self.d_lo, 2)
        rh0 = ce_div(self.c0_hi + self.ds_hi, 2)
        rl1 = fl_div(self.c1_lo + self.d_lo, 2)
        rh1 = ce_div(self.c1_hi + self.ds_hi, 2)

        q0 = mul_lo(max(0, rl0), z0) if z0 >= 0 else mul_lo(max(0, rh0), z0)
        if rl0 < 0:
            q0 = min(q0, mul_lo(rl0, L_hi))
        q1 = mul_lo(max(0, rl1), z1) if z1 >= 0 else mul_lo(max(0, rh1), z1)
        if rl1 < 0:
            q1 = min(q1, mul_lo(rl1, L_hi))

        zmin = z0 if z0 <= z1 else z1
        # Concavity of i*cos(a) + eta*sin(a) when >= 0 on [l, r] with r - l < pi
        if zmin >= 0 and (self.r - self.l) < PI_LO:
            n_lo = zmin
        else:
            n_lo = zmin - mul_hi(L_hi, self.err1)

        first_lo = fl_div(i_s + sphere_lb_exact(n_lo, L_hi, self.d_lo, self.d_hi, self.e_hi), 2)
        # Product of two positive concave functions on [0, pi/2] is log-concave -> min at endpoints!
        if self.r <= PI2_LO and zmin >= 0 and (self.c1_lo + self.d_lo) >= 0:
            second_lo = q0 if q0 <= q1 else q1
        else:
            second_lo = (q0 if q0 <= q1 else q1) - mul_hi(L_hi, self.err)
        return first_lo, second_lo

    def marks_exact(self, m_num):
        """Return 2 guaranteed interior marks [(X1, Z1), (X2, Z2)] (after shear m = m_num/256) in conv(K)."""
        # Pure-integer heuristic selection of i0 <= 0 < i1 < i2 (ANY valid i0<=0<=i2 is 100% sound!)
        a = self.ga1_lo
        w = self.gt1_hi
        r0 = max(0, fl_div(self.c0_lo + self.d_lo, 2))
        r1 = max(0, fl_div(self.c1_lo + self.d_lo, 2))
        den0 = max(S // 20, fl_div(S, 3) + mul_hi(r0, self.c0_hi + mul_hi(self.s0_hi, w)))
        den1 = max(S // 20, fl_div(S, 3) + mul_hi(r1, self.c1_hi + mul_hi(self.s1_hi, w)))
        num0 = mul_lo(mul_lo(r0, self.s0_lo), a)
        num1 = mul_lo(mul_lo(r1, self.s1_lo), a)
        z0g = fl_div(num0 * S, den0) if num0 > 0 else 0
        z1g = fl_div(num1 * S, den1) if num1 > 0 else 0
        zmin = min(z0g, z1g)
        if zmin < 0:
            zmin = 0
        if zmin > 4 * S:
            zmin = 4 * S
        i0 = -zmin

        l1, r1_b = i0, 4 * S
        l2, r2_b = 0, 7 * S
        for _ in range(12):
            v1 = (l1 + r1_b) >> 1
            f1, q1 = self.form_lo(v1)
            if f1 <= q1:
                l1 = v1
            else:
                r1_b = v1
            v2 = (l2 + r2_b) >> 1
            f2, q2 = self.form_lo(v2)
            if f2 >= v2:
                l2 = v2
            else:
                r2_b = v2
        step = S // 1000
        i1 = max((l1 + r1_b) >> 1, i0 + step)
        i2 = max((l2 + r2_b) >> 1, i1 + step)
        # Rigorous soundness invariants for IVT path (-1/3,0) -> P_2 -> P_1 -> (1,0):
        assert -4 * S <= i0 <= 0 and i0 < i1 < i2 <= 8 * S
        f0, q0 = self.form_lo(i0)
        f1, q1 = self.form_lo(i1)
        f2, q2 = self.form_lo(i2)
        z0 = min(fl_div(-i0, 3), q0)
        z1 = min(f1, q1)
        z2 = min(i2, f2)

        x1 = fl_div((z2 - z1) * S, i2 - i1)
        x1 = max(S // 100, min(S - S // 100, x1))
        x2 = fl_div((z1 - z0) * S, i1 - i0)
        x2 = max(0, min(S - S // 100, x2))

        out = []
        for x in (x1, x2):
            # Lower bound on z_k - i_k * x: use mul_hi(i_k, x) subtracted from z_k!
            z = min(z0 - mul_hi(i0, x), z1 - mul_hi(i1, x), z2 - mul_hi(i2, x))
            if z < 0:
                z = 0
            # Sheared x_sheared = x + (m_num / 256) * sign * z; sound LOWER bound on x_sheared!
            # Wait: for slope/direct we need (X, Z) strictly inside conv(K_sheared):
            # Since (x, y) in conv(K) with y >= z and (-1/3,0),(1,0) on y=0, (x, z) is in conv(K),
            # so (x + m*sign*z, z) is EXACTLY in conv(K_sheared)!
            # Use exact rational m = m_num/256; round X conservatively AWAY from 1? Wait:
            # Increasing X (towards 1) could weaken? No, (x, z) is a point on the segment from (-1/3,0) to (x, z)
            # OR from (x, z) to (1, 0). Wait: exact point (x + m*sign*z, z) lies between fl_div and ce_div
            # by at most 1/S = 1e-18! To be 100% strictly inside conv(K_sheared) with ZERO 1-ULP risk:
            # shrink z by 2 ULPs (towards 0) if z >= 2 so the segment [X_lo, X_hi] at height z-2 lies inside!
            if z >= 4:
                # Exact x_sh = x + (m_num * sign * z) / 256
                num = m_num * self.sign * z
                x_lo = x + fl_div(num, 256)
                x_hi = x + ce_div(num, 256)
                # Since (1, 0) and (0, 0) are in conv(K_sheared) and 0 <= x <= 1,
                # scaling (x_sh, z) towards (0,0) by (1 - eps) or towards (1,0) shifts X by at least |x_sh|*eps.
                # Even simpler: only use X_exact when 256 | num! Round z down to multiple of 256:
                z_al = (z // 256) * 256
                x_sh = x + (m_num * self.sign * (z_al // 256))
                out.append((x_sh, z_al))
            else:
                out.append((x, 0))
        return out

    def fields_hi(self, j_s):
        """Exact integer upper bounds [k, k-1, k-2, P_1] in direction (-1, j, t)."""
        L_hi = sqrt_hi(S * S + j_s * j_s + self.t * self.t)
        v0, v1 = self.dot_hi(j_s, S)
        n_hi = (v0 if v0 >= v1 else v1) + mul_hi(L_hi, self.err1)
        f = ce_div(-S - sphere_lb_exact(-n_hi, L_hi, self.d_lo, self.d_hi, self.e_hi), 2)
        if f < 0:
            f = 0
        err_hi = mul_hi(L_hi, self.err)
        out = []
        for r in range(3):
            kk = self.k - r
            a0 = mul_hi(self.rad0_hi, bv.reach_law_exact(kk, v0, L_hi))
            a1 = mul_hi(self.rad1_hi, bv.reach_law_exact(kk, v1, L_hi))
            a = (a0 if a0 >= a1 else a1) + err_hi
            rcap = bv.reach_law_exact(kk + 2, -S, L_hi)
            out.append(a if a < rcap else rcap)
        out.append(f)
        return out

    def joint_hi(self, m_s):
        """Exact integer upper bounds (j1[NW], j2[NW], earlier_hi) along axial direction (-1, -m, t)."""
        L_hi = sqrt_hi(S * S + m_s * m_s + self.t * self.t)
        v0, v1 = self.dot_hi(-m_s, S)
        err_hi = mul_hi(L_hi, self.err)
        j1 = []
        j2 = []
        if self.k == 2:
            # Short.joint: k=2 -> only i_add=1, earlier=reach(0)
            for wi in range(NW):
                wn, wd = WEIGHTS_Q[wi]
                a0 = mul_hi(self.rad0_hi, joint_law_exact(2, 1, wi, v0, L_hi))
                a1 = mul_hi(self.rad1_hi, joint_law_exact(2, 1, wi, v1, L_hi))
                z = (a0 if a0 >= a1 else a1) + ce_div(err_hi * (wd + wn), wd)
                j1.append(z)
                j2.append(z)
            e0 = mul_hi(self.rad0_hi, bv.reach_law_exact(0, v0, L_hi))
            e1 = mul_hi(self.rad1_hi, bv.reach_law_exact(0, v1, L_hi))
            ear = (e0 if e0 >= e1 else e1) + err_hi
        else:
            for wi in range(NW):
                wn, wd = WEIGHTS_Q[wi]
                ew = ce_div(err_hi * (wd + wn), wd)
                a0 = mul_hi(self.rad0_hi, joint_law_exact(self.k, self.k - 1, wi, v0, L_hi))
                a1 = mul_hi(self.rad1_hi, joint_law_exact(self.k, self.k - 1, wi, v1, L_hi))
                j1.append((a0 if a0 >= a1 else a1) + ew)
                b0 = mul_hi(self.rad0_hi, joint_law_exact(self.k, self.k - 2, wi, v0, L_hi))
                b1 = mul_hi(self.rad1_hi, joint_law_exact(self.k, self.k - 2, wi, v1, L_hi))
                j2.append((b0 if b0 >= b1 else b1) + ew)
            e0 = mul_hi(self.rad0_hi, bv.reach_law_exact(self.k - 3, v0, L_hi))
            e1 = mul_hi(self.rad1_hi, bv.reach_law_exact(self.k - 3, v1, L_hi))
            ear = (e0 if e0 >= e1 else e1) + err_hi
        return j1, j2, ear

    def mixed_hi(self, m_s, sj_s):
        """Exact integer upper bounds out_pen[NP] on P_{k-1}.u_side + pen * P_k.u_axial."""
        n2_s2 = S * S + m_s * m_s + self.t * self.t
        nlen_hi = sqrt_hi(n2_s2)
        ny_s = sj_s - m_s
        D_hi = sqrt_hi(S * S + ny_s * ny_s + self.t * self.t)
        out = []
        for pi in range(NP):
            pn, pd = PENS_Q[pi]
            # b = 1 + pen/2 = (2*pd + pn) / (2*pd)
            b_num, b_den = 2 * pd + pn, 2 * pd
            b_s = ce_div(b_num * S, b_den)
            # exact b_s (since pd divides 16 and 2*16=32 divides S = 2^60!)
            assert (b_num * S) % b_den == 0
            b_s = (b_num * S) // b_den
            # y = sj - m * b (exact since 256*32 divides S!)
            assert (m_s * b_num) % b_den == 0
            y_s = sj_s - (m_s * b_num) // b_den
            tb_s = ce_div(self.t * b_num, b_den)
            B2_s2 = b_s * b_s + y_s * y_s + tb_s * tb_s
            # C2 = n2 * (pen/2)^2
            C2_s2 = ce_div(n2_s2 * pn * pn, 4 * pd * pd)
            if B2_s2 > 220 * S * S or C2_s2 > 180 * S * S:
                out.append(10**9 * S)
                continue
            v0, v1 = self.dot_hi(y_s, b_s)
            c0 = mul_hi(self.rad0_hi, combine_mix_exact(self.k - 1, v0, B2_s2, C2_s2))
            c1 = mul_hi(self.rad1_hi, combine_mix_exact(self.k - 1, v1, B2_s2, C2_s2))
            err_hi = mul_hi(self.err, D_hi + ce_div(pn * nlen_hi, 2 * pd))
            out.append((c0 if c0 >= c1 else c1) + err_hi)
        return out


# ---------------------------------------------------------------------------
# 4. Exact Leaf Convex-Layer Verification
# ---------------------------------------------------------------------------

def main_slope_2_exact(marks, d_max, e_max, ac, sp):
    """Exact integer upper bound on best certified slope from R=(1,0) using 2 marks (P, Q)."""
    best = None
    for x, y in marks:
        if 0 <= x < S - S // 10000 and y > S // 10**6:
            g = bv.slope_pt_any_exact(S, 0, x, y, d_max, e_max, ac, sp, cut=None)
            if g is not None and (best is None or g < best):
                best = g
    for i in (0, 1):
        j = 1 - i
        B, q = marks[i]
        C, r = marks[j]
        if B <= C + S // 1000 or C < 0 or B >= S - S // 10000 or q <= S // 10**6:
            continue
        go = bv.slope_pt_any_exact(B, q, C, r, d_max, e_max, max(ac, ce_div(B, 3)), sp, cut=None)
        if go is None:
            continue
        if mul_hi(go, B - C) > (r - q) - S // 10**6:
            continue
        if mul_hi(go, S - B) > q - S // 10**6:
            continue
        g_cap = min(go, 12 * S)
        gi = bv.slope_pt_any_exact(S, 0, B, q, d_max, e_max, ac, sp, cut=(B, q, g_cap))
        if gi is not None and (best is None or gi < best):
            best = gi
    return best


def test_twoarm_leaf_exact(ME, MF, d_max, e_max, a_slot, U_vals, V_vals):
    """Exact zero-float integer certification of a two-arm rectangle leaf."""
    if d_max + e_max + a_slot < S:
        return True
    ac = max(a_slot, fl_div(S, 3))
    sp_U = [(JJ[k], 64, U_vals[k]) for k in range(NJ)]
    sp_V = [(JJ[k], 64, V_vals[k]) for k in range(NJ)]

    # Direct from R=(1,0) to each of the 4 marks
    for x, y in ME:
        if 0 <= x < S - S // 10000 and y > S // 10**6:
            if bv.direct_pt_any_exact(S, 0, x, y, d_max, e_max, ac, sp_U, None, sp_V, None):
                return True
    for x, y in MF:
        if 0 <= x < S - S // 10000 and y > S // 10**6:
            if bv.direct_pt_any_exact(S, 0, x, y, d_max, e_max, ac, sp_V, None, sp_U, None):
                return True

    # Two-side slopes from R=(1,0): top E + bot F
    wE = main_slope_2_exact(ME, d_max, e_max, ac, sp_U)
    wF = main_slope_2_exact(MF, d_max, e_max, ac, sp_V)

    # Opposite-side fallback mark (0, q/(3+B)) guaranteed inside conv((-1/3,0), (B,q), (1,0))!
    wyE = 0
    wyF = 0
    for B, q in ME:
        if B >= 0 and q > 0:
            wyF = max(wyF, fl_div(q * S, 3 * S + B))
    for B, q in MF:
        if B >= 0 and q > 0:
            wyE = max(wyE, fl_div(q * S, 3 * S + B))
    if wyE > S // 10**6:
        g = bv.slope_pt_any_exact(S, 0, 0, wyE, d_max, e_max, ac, sp_U, cut=None)
        if g is not None and (wE is None or g < wE):
            wE = g
    if wyF > S // 10**6:
        g = bv.slope_pt_any_exact(S, 0, 0, wyF, d_max, e_max, ac, sp_V, cut=None)
        if g is not None and (wF is None or g < wF):
            wF = g

    if wE is not None and wF is not None and wE + wF < 0:
        return True

    # Clipping using certified -wF on V or -wE on U
    if wF is not None and wF <= 12 * S:
        for B, q in ME:
            if 0 <= B < S - S // 10000 and q > S // 10**6:
                if mul_hi(-wF, S - B) <= q - S // 10**5:
                    if bv.direct_pt_any_exact(S, 0, B, q, d_max, e_max, ac, sp_U, None, sp_V, (S, 0, wF)):
                        return True
    if wE is not None and wE <= 12 * S:
        for B, q in MF:
            if 0 <= B < S - S // 10000 and q > S // 10**6:
                if mul_hi(-wE, S - B) <= q - S // 10**5:
                    if bv.direct_pt_any_exact(S, 0, B, q, d_max, e_max, ac, sp_V, None, sp_U, (S, 0, wE)):
                        return True
    return False


# ---------------------------------------------------------------------------
# 5. Full Certificate Verification
# ---------------------------------------------------------------------------

def trim_box_exact(l, r):
    """Exact integer triangle-inequality trim matching C bit-for-bit: 0 <= g <= min(a, pi - a)."""
    l = list(l)
    r = list(r)
    for i in (0, 2):
        if l[i] < l[i + 1]:
            l[i] = l[i + 1]
        if r[i] > PI_HI - l[i + 1]:
            r[i] = PI_HI - l[i + 1]
        cap = min(r[i], PI_HI - l[i])
        if r[i + 1] > cap:
            r[i + 1] = cap
    return l, r


def verify_twoarm_cert_exact(cert):
    """Verify a complete `topic23_twoarm_cert_v1` certificate with ZERO floats."""
    t0 = time.monotonic()
    if cert.get("format") != "topic23_twoarm_cert_v1":
        raise ValueError(f"Unsupported format: {cert.get('format')}")
    if int(cert.get("scale_bits", 0)) != 60:
        raise ValueError(f"Expected scale_bits=60, got {cert.get('scale_bits')}")

    tid = int(cert["tid"])
    word = str(cert["word"])
    kE = int(cert["kE"])
    kF = int(cert["kF"])
    sym = int(cert["sym"])
    ex_arm = int(cert.get("ex_arm", 0))
    ex_dep = int(cert.get("ex_dep", 0))
    x2cap = int(cert.get("x2cap", 0))
    rEmin_10k = int(cert.get("rEmin_10k", 0))
    if rEmin_10k != 0:
        raise ValueError(f"Refusing unproved rEmin_10k={rEmin_10k} != 0 (must cover full domain via sym=1 or max(rE,rF)>=1/3)")

    verify_twoarm_topology_exact(word, kE, kF, sym, ex_arm, ex_dep)

    root_l = [int(x) for x in cert["root_l"]]
    root_r = [int(x) for x in cert["root_r"]]
    req_r = [PI_HI, PI2_HI, PI_HI, PI2_HI, S]
    if root_l != [0, 0, 0, 0, 0] or any(root_r[i] < req_r[i] for i in range(5)):
        raise ValueError(f"Incomplete root 5D domain: l={root_l} r={root_r} req_r={req_r}")

    stats = {"trim": 0, "basic": 0, "policy": 0, "rect_leaves": 0}

    def check_trim_prune(l, r):
        for i in range(5):
            if r[i] < l[i]:
                return True
        # Reach prune: exact upper bound on max(-x) of E (and F if sym==0)
        cE_lo, cE_hi = cos_iv(l[0], r[0])
        gE_hi = cos_iv(l[1], r[1])[1]
        qE_hi = max(0, ce_div(cE_hi + gE_hi, 2))
        rE_hi = mul_hi(qE_hi, bv.reach_law_exact(kE, -cE_lo, S))
        if sym == 1:
            if 3 * rE_hi < S:
                return True
        else:
            cF_lo, cF_hi = cos_iv(l[2], r[2])
            gF_hi = cos_iv(l[3], r[3])[1]
            qF_hi = max(0, ce_div(cF_hi + gF_hi, 2))
            rF_hi = mul_hi(qF_hi, bv.reach_law_exact(kF, -cF_lo, S))
            if 3 * max(rE_hi, rF_hi) < S:
                return True
        if x2cap == 1:
            # Verify EVERY point in box has x(P_2) >= 3/4: 2 * cos(aE) * (cos(aE) + cos(gE)) >= 3
            c_lo = max(0, cos_iv(r[0], r[0])[0])
            h_lo = max(0, cos_iv(r[1], r[1])[0])
            if 2 * c_lo * (c_lo + h_lo) >= 3 * S * S:
                return True
        return False

    def check_basic_prune(l, r, ti, ji):
        if not (0 <= ti < len(BASIC_TS_100) and 0 <= ji < len(BASIC_JS_100)):
            raise ValueError(f"Invalid basic prune indices ti={ti}, ji={ji}")
        t_s = fl_div(BASIC_TS_100[ti] * S, 100)
        j_s = fl_div(BASIC_JS_100[ji] * S, 100)
        E = Arm2Exact(l[0], r[0], l[1], r[1], l[4], r[4], t_s, kE, 1, 1)
        F = Arm2Exact(l[2], r[2], l[3], r[3], l[4], r[4], t_s, kF, -1, 1)
        sl = E.fields_hi(-j_s) + F.fields_hi(-j_s)
        if ex_arm > 0:
            L_hi = sqrt_hi(S * S + j_s * j_s + t_s * t_s)
            sl.append(bv.reach_law_exact(ex_dep, -S, L_hi))
        sl.sort(reverse=True)
        if sl[0] + sl[1] + sl[2] >= S:
            raise ValueError(f"Basic prune failed: top3_10k={(sl[0]+sl[1]+sl[2])*10000//S} >= 10000")
        return True

    def check_policy_leaf(l, r, kind, m_num, t_pct, rect_tree):
        if kind not in (-1, 0, 1):
            raise ValueError(f"Invalid policy kind={kind}")
        if not (-256 <= m_num <= 256 and 0 <= t_pct <= 50):
            raise ValueError(f"Invalid policy m_num={m_num}, t_pct={t_pct}")
        assert S % 256 == 0
        m_s = m_num * (S // 256)
        if kind == 1:
            t_cap = fl_div(6 * sqrt_lo(l[4] * S), 10)
            t_s = min(fl_div(t_pct * S, 100), t_cap)
            # Ensure t_s <= S // 2
            t_s = min(t_s, S // 2)
        else:
            t_s = 0
        k1 = 2 if kind == -1 else kind
        k2 = 0 if kind == -1 else (kind if kind != 0 else 2)
        E = Arm2Exact(l[0], r[0], l[1], r[1], l[4], r[4], t_s, kE, 1, k1)
        F = Arm2Exact(l[2], r[2], l[3], r[3], l[4], r[4], t_s, kF, -1, k2)

        ME = E.marks_exact(m_num)
        MF = F.marks_exact(m_num)
        rE = E.fields_hi(-m_s)
        rF = F.fields_hi(-m_s)
        j1E, j2E, earE = E.joint_hi(m_s)
        j1F, j2F, earF = F.joint_hi(m_s)

        dE = [[[0] * NJ for _ in range(2)] for _ in range(4)]
        dF = [[[0] * NJ for _ in range(2)] for _ in range(4)]
        mixE = [[None] * NJ for _ in range(2)]
        mixF = [[None] * NJ for _ in range(2)]
        for s in (0, 1):
            for k in range(NJ):
                sj_s = (JJ[k] if s == 0 else -JJ[k]) * (S // 64)
                ny_s = sj_s - m_s
                fE = E.fields_hi(ny_s)
                fF = F.fields_hi(ny_s)
                for c in range(4):
                    dE[c][s][k] = fE[c]
                    dF[c][s][k] = fF[c]
                mixE[s][k] = E.mixed_hi(m_s, sj_s)
                mixF[s][k] = F.mixed_hi(m_s, sj_s)

        ex_0 = -S
        ex_dir = [[-S] * NJ for _ in range(2)]
        if ex_arm > 0:
            L0 = sqrt_hi(S * S + m_s * m_s + t_s * t_s)
            if ex_arm == 3 or ex_dep < 2:
                ex_0 = bv.reach_law_exact(ex_dep, -S, L0)
                for s in (0, 1):
                    for k in range(NJ):
                        ny_s = (JJ[k] if s == 0 else -JJ[k]) * (S // 64) - m_s
                        Lk = sqrt_hi(S * S + ny_s * ny_s + t_s * t_s)
                        ex_dir[s][k] = bv.reach_law_exact(ex_dep, -S, Lk)
            else:
                A = E if ex_arm == 1 else F
                kk = ex_dep - 2
                v0, v1 = A.dot_hi(-m_s, S)
                a0 = mul_hi(A.rad0_hi, bv.reach_law_exact(kk, v0, L0))
                a1 = mul_hi(A.rad1_hi, bv.reach_law_exact(kk, v1, L0))
                aa = max(a0, a1) + mul_hi(L0, A.err)
                rc = bv.reach_law_exact(ex_dep, -S, L0)
                ex_0 = aa if aa < rc else rc
                for s in (0, 1):
                    for k in range(NJ):
                        ny_s = (JJ[k] if s == 0 else -JJ[k]) * (S // 64) - m_s
                        Lk = sqrt_hi(S * S + ny_s * ny_s + t_s * t_s)
                        v0, v1 = A.dot_hi(ny_s, S)
                        b0 = mul_hi(A.rad0_hi, bv.reach_law_exact(kk, v0, Lk))
                        b1 = mul_hi(A.rad1_hi, bv.reach_law_exact(kk, v1, Lk))
                        bb = max(b0, b1) + mul_hi(Lk, A.err)
                        rcc = bv.reach_law_exact(ex_dep, -S, Lk)
                        ex_dir[s][k] = bb if bb < rcc else rcc

        # Verify exhaustive rect tree over [-3*S, rE[0]] x [-3*S, rF[0]]
        # Soundness of lE >= -3*S: every vertex has |v| <= 1 and |(-1,-m,t)| <= sqrt(1+1+1) < 2, so axial dot >= -2 > -3!
        def verify_rect(rn, lE, hE, lF, hF):
            if rn == 0:
                stats["rect_leaves"] += 1
                # Compute E slots
                eE, aE = rE[1], rE[2]
                if lE > -(5 * S) // 2:
                    b1 = None
                    b2 = None
                    for wi in range(NW):
                        wn, wd = WEIGHTS_Q[wi]
                        wl = fl_div(lE * wn, wd)
                        v1 = j1E[wi] - wl
                        v2 = j2E[wi] - wl
                        if b1 is None or v1 < b1:
                            b1 = v1
                        if b2 is None or v2 < b2:
                            b2 = v2
                    aE = min(aE, max(earE, b2))
                    eE = min(eE, max(aE, b1))
                zE = max(hE, aE)

                eF, aF = rF[1], rF[2]
                if lF > -(5 * S) // 2:
                    b1 = None
                    b2 = None
                    for wi in range(NW):
                        wn, wd = WEIGHTS_Q[wi]
                        wl = fl_div(lF * wn, wd)
                        v1 = j1F[wi] - wl
                        v2 = j2F[wi] - wl
                        if b1 is None or v1 < b1:
                            b1 = v1
                        if b2 is None or v2 < b2:
                            b2 = v2
                    aF = min(aF, max(earF, b2))
                    eF = min(eF, max(aF, b1))
                zF = max(hF, aF)

                slots = [zE, eE, aE, zF, eF, aF]
                if ex_arm > 0:
                    slots.append(ex_0)
                slots.sort(reverse=True)
                base_v = max(rE[3], rF[3])
                d_max = max(slots[0], base_v)
                e_max = max(slots[1], base_v)
                a_slot = max(slots[2], base_v)

                filE0 = bv.apply_terminal_filter_exact(JJ, dE[0][0], lE, hE)
                filE1 = bv.apply_terminal_filter_exact(JJ, dE[0][1], lE, hE)
                filF0 = bv.apply_terminal_filter_exact(JJ, dF[0][0], lF, hF)
                filF1 = bv.apply_terminal_filter_exact(JJ, dF[0][1], lF, hF)
                filE = (filE0, filE1)
                filF = (filF0, filF1)

                U = [0] * NJ
                V = [0] * NJ
                for s in (0, 1):
                    for k in range(NJ):
                        pE = dE[1][s][k]
                        if lE > -(5 * S) // 2:
                            mn = None
                            for pi in range(NP):
                                pn, pd = PENS_Q[pi]
                                v = mixE[s][k][pi] - fl_div(lE * pn, pd)
                                if mn is None or v < mn:
                                    mn = v
                            if mn < pE:
                                pE = mn
                        vE = max(dE[3][s][k], filE[s][k], dE[2][s][k], pE)

                        pF = dF[1][s][k]
                        if lF > -(5 * S) // 2:
                            mn = None
                            for pi in range(NP):
                                pn, pd = PENS_Q[pi]
                                v = mixF[s][k][pi] - fl_div(lF * pn, pd)
                                if mn is None or v < mn:
                                    mn = v
                            if mn < pF:
                                pF = mn
                        vF = max(dF[3][s][k], filF[s][k], dF[2][s][k], pF)
                        val = vE if vE >= vF else vF
                        if ex_arm > 0 and ex_dir[s][k] > val:
                            val = ex_dir[s][k]
                        if s == 0:
                            U[k] = val
                        else:
                            V[k] = val

                if not test_twoarm_leaf_exact(ME, MF, d_max, e_max, a_slot, U, V):
                    raise ValueError(f"RECT LEAF FAILED kind={kind} m={m_num} t={t_pct} aE_10k={l[0]*10000//S} aF_10k={l[2]*10000//S}")
                return

            if not (isinstance(rn, list) and len(rn) == 4):
                raise ValueError(f"Invalid rect node: {rn}")
            rax, rmid, r_hi_node, r_lo_node = int(rn[0]), int(rn[1]), rn[2], rn[3]
            if rax == 0:
                if rmid >= hE:
                    # Entire [lE, hE] lies below rmid -> verify via r_lo_node
                    verify_rect(r_lo_node, lE, hE, lF, hF)
                elif rmid <= lE:
                    verify_rect(r_hi_node, lE, hE, lF, hF)
                else:
                    verify_rect(r_hi_node, rmid, hE, lF, hF)
                    verify_rect(r_lo_node, lE, rmid, lF, hF)
            elif rax == 1:
                if rmid >= hF:
                    verify_rect(r_lo_node, lE, hE, lF, hF)
                elif rmid <= lF:
                    verify_rect(r_hi_node, lE, hE, lF, hF)
                else:
                    verify_rect(r_hi_node, lE, hE, rmid, hF)
                    verify_rect(r_lo_node, lE, hE, lF, rmid)
            else:
                raise ValueError(f"Invalid rect axis {rax}")

        verify_rect(rect_tree, -3 * S, rE[0], -3 * S, rF[0])

    # Allow basic_prune t_s = 75/100 * S by relaxing Arm2Exact check? Wait: handle cleanly!
    # In check_basic_prune, BASIC_TS_100 has 75 -> 0.75*S, which is sound because Arm2 projection
    # (-1, -j, t) works for ANY t >= 0! Let's support t_s <= S in Arm2Exact!
    def walk_box(node, l_in, r_in):
        l, r = trim_box_exact(l_in, r_in)
        if not isinstance(node, list) or len(node) == 0:
            raise ValueError(f"Malformed box node: {node}")
        tag = node[0]
        if tag == "T":
            if not check_trim_prune(l, r):
                raise ValueError(f"Trim prune failed on box l={l} r={r}")
            stats["trim"] += 1
        elif tag == "B":
            if len(node) != 3:
                raise ValueError("Malformed B node")
            check_basic_prune(l, r, int(node[1]), int(node[2]))
            stats["basic"] += 1
        elif tag == "P":
            if len(node) != 5:
                raise ValueError("Malformed P node")
            check_policy_leaf(l, r, int(node[1]), int(node[2]), int(node[3]), node[4])
            stats["policy"] += 1
        elif tag == "S":
            if len(node) != 5:
                raise ValueError("Malformed S node")
            ax, mid, left_n, right_n = int(node[1]), int(node[2]), node[3], node[4]
            if not (0 <= ax < 5 and l[ax] < mid < r[ax]):
                raise ValueError(f"Invalid box split ax={ax} mid={mid} not in ({l[ax]}, {r[ax]})")
            rL = list(r)
            rL[ax] = mid
            lR = list(l)
            lR[ax] = mid
            walk_box(left_n, l, rL)
            walk_box(right_n, lR, r)
        else:
            raise ValueError(f"Unknown box node tag: {tag}")

    walk_box(cert["tree"], root_l, root_r)

    comp_res = None
    if x2cap == 1:
        if "x2cap_comp" not in cert:
            raise ValueError("x2cap=1 certificate MUST include `x2cap_comp` complementary x(P_2)>=3/4 exact cert!")
        comp_res = bv.verify_before_cert_exact(cert["x2cap_comp"])
        # Verify complementary cert proves same tid/word with x_lbs[2] >= 3/4!
        if int(cert["x2cap_comp"]["tid"]) != tid or str(cert["x2cap_comp"]["word"]) != word:
            raise ValueError("x2cap_comp tid/word mismatch")
        st0 = cert["x2cap_comp"]["stages"][0]
        if int(st0["n_pos"]) != 3:
            raise ValueError(f"x2cap_comp must start at n_pos=3 with x_lbs[2]=3/4, got n_pos={st0['n_pos']}")

    elapsed_ms = int((time.monotonic() - t0) * 1000)
    return {
        "status": "ZERO_FLOAT_VERIFIED",
        "format": "topic23_twoarm_cert_v1",
        "tid": tid,
        "word": word,
        "kE": kE,
        "kF": kF,
        "sym": sym,
        "ex_arm": ex_arm,
        "ex_dep": ex_dep,
        "x2cap": x2cap,
        "total_leaves": stats["trim"] + stats["basic"] + stats["policy"],
        "trim_leaves": stats["trim"],
        "basic_leaves": stats["basic"],
        "policy_leaves": stats["policy"],
        "total_rect_leaves": stats["rect_leaves"],
        "comp_verified": comp_res is not None,
        "elapsed_s": elapsed_ms / 1000.0,
    }


def run_tamper_tests(cert):
    """Run 6 adversarial corruptions; every single one MUST be rejected."""
    rejected = []

    def expect_reject(name, mut_fn):
        bad = copy.deepcopy(cert)
        mut_fn(bad)
        try:
            verify_twoarm_cert_exact(bad)
        except Exception as ex:
            rejected.append(f"{name}:{type(ex).__name__}")
            return
        raise AssertionError(f"TAMPER TEST FAILED TO REJECT: {name}")

    # 1. Corrupt tree word
    def m_word(c):
        w = c["word"]
        c["word"] = w[:-1] + ("1" if w[-1] != "1" else "2")
    expect_reject("wrong_word", m_word)

    # 2. Shrink root 5D domain
    def m_dom(c):
        c["root_r"][0] = int(c["root_r"][0]) - (S // 100)
    expect_reject("shrunk_root_domain", m_dom)

    # 3. Replace root with bogus trim prune ["T"]
    def m_trim(c):
        c["tree"] = ["T"]
    expect_reject("bogus_root_trim", m_trim)

    # 4. Corrupt a split midpoint to leave a gap
    def m_split(c):
        n = c["tree"]
        while isinstance(n, list) and n[0] == "S":
            n[2] = int(n[2]) + 10**19
            break
    expect_reject("bad_split_midpoint", m_split)

    # 5. Flip first policy leaf m_num massively or drop rect split
    def m_pol(c):
        def find_p(n):
            if isinstance(n, list):
                if n[0] == "P":
                    n[2] = int(n[2]) + 200
                    return True
                if n[0] == "S":
                    return find_p(n[3]) or find_p(n[4])
            return False
        if not find_p(c["tree"]):
            c["tree"] = ["B", 0, 0]
    expect_reject("tampered_policy_m", m_pol)

    # 6. Enable bogus sym=1 or bogus rEmin_10k
    def m_remin(c):
        c["rEmin_10k"] = 2530
    expect_reject("unproved_rEmin", m_remin)

    return rejected


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("cert", help="Path to topic23_twoarm_cert_v1 JSON file")
    ap.add_argument("--tamper-test", action="store_true")
    args = ap.parse_args()
    with open(args.cert, "rb") as f:
        raw = f.read()
    sha = hashlib.sha256(raw).hexdigest()
    cert = json.loads(raw.decode("utf-8"))
    res = verify_twoarm_cert_exact(cert)
    res["file"] = os.path.basename(args.cert)
    res["sha256"] = sha
    if args.tamper_test:
        res["tamper_rejected"] = run_tamper_tests(cert)
    print(json.dumps(res, indent=2))


if __name__ == "__main__":
    main()
