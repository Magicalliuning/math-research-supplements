#!/usr/bin/env python3
"""Zero-float arbitrary-precision Python integer verifier for Topic 23 `topic23_before_cert_v1` certificates.

100% pure Python arbitrary-precision `int` arithmetic at scale S = 1 << 60 (~1.15e18):
  - ZERO floating-point operations anywhere in verification logic (verified by AST/runtime discipline).
  - Reuses the exact Machin pi, Taylor sin/cos, Chebyshev ball, earlier-arc, and cap_zmax
    integer primitives from `wave1_exact_verify.py`.
  - Independently decodes the 13-char preorder depth string `word`, checks `shifted` (`rdeg == 1`)
    and verifies exact branch attachment topology (`al`, `ash`, `extra1`, `extra2`).
  - Independently verifies `t_req` at every induction stage via exact integer outside-vertex
    upper bounds (either universal 1/3 theorem or 3-mark coning sum theorem).
  - Verifies exhaustive band coverage `[-3, 3]` (y_down/x_T in [0, 3]) and exhaustive binary
    partition coverage of `[0, PI_HI] x [0, ceil(1.3*S)]`.
  - Recomputes `compute_pred_exact`, guaranteed marks inside `proj_{x,y}(K)`, exact backward-transfer
    joint penalties (`j_du1`, `j_du2`, `combine_mix`), and exact Bernstein-4 / quadratic-atom
    `slope_pt_any_exact` & `direct_pt_any_exact` (with optional cut on U and Capped(V)).
  - Includes `--tamper-test <cert.json>` running 5 adversarial corruptions that MUST all be rejected.
"""
import argparse
import functools
import hashlib
import json
import os
import sys
import time

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from wave1_exact_verify import (
    S, S2, PI_LO, PI_HI,
    fl_div, ce_div, mul_lo, mul_hi, sqrt_lo, sqrt_hi, iv_mul, iv_pow_nn,
    cos_iv, sin_iv, cos_reach_hi_exact, reach_ball_exact,
    box_Q_exact, earlier_arc_exact, sup_from_R_exact, sup_from_box_exact,
    arc_support_exact, cap_zmax_exact, _side_pair_exact,
    two_line_landmarks_exact, pack_guaranteed_marks_exact,
)

# Exact rational penalty weights matching propose_fast_v4:
# WEIGHTS = {1/8, 1/4, 1/2, 3/4, 1, 3/2, 2, 3, 4, 6, 8, 12, 16, 24}
WEIGHTS_Q = (
    (1, 8), (1, 4), (1, 2), (3, 4), (1, 1), (3, 2), (2, 1),
    (3, 1), (4, 1), (6, 1), (8, 1), (12, 1), (16, 1), (24, 1),
)
# PENS = {1/16, 1/4, 1, 4, 9, 16}
PENS_Q = ((1, 16), (1, 4), (1, 1), (4, 1), (9, 1), (16, 1))

# Exact rational backward-transfer multiplier schedules B = p/q > 1/2 (sound by Lean BackwardTransfer.transfer_step_sq!)
B_SCHED_CONST = ((55, 100), (65, 100), (75, 100), (90, 100), (110, 100), (140, 100), (190, 100), (270, 100))
PI2_HI = ce_div(PI_HI, 2)


def hypot_hi(a, b):
    """Exact integer upper bound on sqrt(a^2 + b^2)."""
    return sqrt_hi(a * a + b * b)


def _int12_exact(tl, th, u, v):
    """Exact integer 12 * int_{tl}^{th} t * L(t)^2 dt for linear L(tl)=u, L(th)=v (scale 12*S^4)."""
    L = th - tl
    return L * ((3 * tl + th) * u * u + 2 * (tl + th) * u * v + (tl + 3 * th) * v * v)


# ---------------------------------------------------------------------------
# 1. Tree Word Topology & Sound `t_req` Exact Integer Verification
# ---------------------------------------------------------------------------

def decode_preorder_word(word):
    assert isinstance(word, str) and len(word) == 13, f"bad word len: {word}"
    depths = [int(c, 16) for c in word]
    assert depths[0] == 0, "root depth must be 0"
    parents = [-1] * len(depths)
    st = {0: 0}
    for i in range(1, len(depths)):
        d = depths[i]
        assert d >= 1 and (d - 1) in st, f"invalid preorder word at {i}: {word}"
        parents[i] = st[d - 1]
        st[d] = i
    return depths, parents


def verify_tree_topology_exact(word, shifted, al, ash, extra1_pos, extra1_len, extra2_pos, short_extra=0, short_extra2=0):
    """Independently verify that the certificate's (al, ash, extra1, extra2, short_extra, short_extra2, shifted)
    is an EXACT sound encoding of the 13-vertex rooted blocking tree `word`.
    """
    depths, parents = decode_preorder_word(word)
    h = max(depths)
    assert shifted in (0, 1), f"bad shifted={shifted}"
    if shifted == 1:
        rchildren = [i for i in range(1, len(depths)) if parents[i] == 0]
        assert rchildren == [1], f"shifted=1 requires rdeg==1, got children {rchildren}"
        assert all(parents[i] == i - 1 for i in range(2, h + 1)), "main path not prefix 1..h"
        assert al == h - 1, f"shifted al mismatch: {al} != {h - 1}"
        root_idx = 1
    else:
        assert all(parents[i] == i - 1 for i in range(1, h + 1)), "main path not prefix 0..h"
        assert al == h, f"unshifted al mismatch: {al} != {h}"
        root_idx = 0

    children = {i: [] for i in range(len(depths))}
    for i in range(h + 1, len(depths)):
        children[parents[i]].append(i)

    branches = []
    for u in range(root_idx, h + 1):
        for c in children[u]:
            attach = u - root_idx
            stack = [c]
            nodes = []
            while stack:
                v = stack.pop()
                nodes.append(v)
                stack.extend(children[v])
            split_nodes = [v for v in nodes if len(children[v]) > 1]
            if not split_nodes:
                blen = len(nodes)
                assert attach + blen <= al, f"branch exceeds main arm height: {attach}+{blen} > {al}"
                branches.append((attach, blen, 0, 0))
            else:
                assert attach == 0, f"unsupported branching subtree at attach={attach} splits={split_nodes}"
                rel_depths = sorted(depths[v] - depths[root_idx] for v in nodes)
                main_len = max(rel_depths)
                assert main_len <= al, f"short subtree height {main_len} > al={al}"
                rem = list(rel_depths)
                for d_need in range(1, main_len + 1):
                    assert d_need in rem, f"missing depth {d_need} in short subtree {rel_depths}"
                    rem.remove(d_need)
                assert 1 <= len(rem) <= 2 and all(2 <= d <= main_len for d in rem), (
                    f"unsupported short subtree extras {rem} for main_len={main_len}"
                )
                se1 = rem[0]
                se2 = rem[1] if len(rem) == 2 else 0
                branches.append((0, main_len, se1, se2))

    # Verify exact multiset match between `branches` and (ash, short_extra, short_extra2, extra1, extra2)
    cert_branches = []
    if ash > 0:
        se_pair = sorted([x for x in (short_extra, short_extra2) if x >= 2])
        se1_c = se_pair[0] if len(se_pair) >= 1 else 0
        se2_c = se_pair[1] if len(se_pair) >= 2 else 0
        cert_branches.append((0, ash, se1_c, se2_c))
    else:
        assert short_extra == 0 and short_extra2 == 0, f"short_extra requires ash > 0"
    if extra1_pos >= 0 and extra1_len > 0:
        cert_branches.append((extra1_pos, extra1_len, 0, 0))
    if extra2_pos >= 0:
        cert_branches.append((extra2_pos, 1, 0, 0))
    assert sorted(branches) == sorted(cert_branches), (
        f"topology mismatch for word={word}: actual={sorted(branches)} cert={sorted(cert_branches)}"
    )
    return h


def max_neg_x_from_child_exact(pos, steps, x_lb):
    """Exact zero-float integer upper bound on -x(W) where W is `steps` steps from P_pos
    and P_pos has depth `pos` from R with x(P_pos) >= x_lb.
    """
    ub = cos_reach_hi_exact(pos + steps, PI_LO)
    if x_lb > -S and pos >= 3:
        # Subdivide theta in [0, (pos/(pos+1))*pi] into 256 exact integer intervals!
        th_max = ce_div(pos * PI_HI, pos + 1)
        n_div = 256
        best = 0
        for k in range(n_div):
            tl = fl_div(th_max * k, n_div)
            th = ce_div(th_max * (k + 1), n_div)
            # On [tl, th]: r_hi = cos(tl / pos)^pos (decreasing on [0, pi/2])
            _, c_in_hi = cos_iv(fl_div(tl, pos), fl_div(tl, pos))
            _, r_hi = iv_pow_nn(max(0, c_in_hi), max(0, c_in_hi), pos)
            # Max x on [tl, th]: cos(tl) (decreasing on [0, pi])
            _, c_th_hi = cos_iv(tl, tl)
            x_hi_seg = mul_hi(r_hi, c_th_hi) if c_th_hi >= 0 else 0
            if x_hi_seg < x_lb:
                continue
            # Max angle to (-1, 0) from theta in [tl, th] has min angle >= pi - th
            g_lo = max(0, PI_LO - th)
            v = mul_hi(r_hi, cos_reach_hi_exact(steps, g_lo))
            if v > best:
                best = v
        if best < ub:
            ub = best
    return ub


def verify_t_req_exact(n_pos, al, ash, extra1_pos, extra1_len, extra2_pos, x_lbs, t_req, short_extra=0, short_extra2=0):
    """Zero-float soundness proof that SOME vertex in the P_{n_pos} subtree must satisfy -x >= t_req.
    Since every vertex in the P_{n_pos} subtree has distance <= al - n_pos = b_long from P_{n_pos},
    sup_{S_{b_long}(box)} (-x) < t_req rigorously prunes the box!
    """
    # Collect exact integer upper bounds on -x(v) for ALL vertices strictly outside P_{n_pos} subtree
    # (note: R has -x = -1 < 0; predecessor T if shifted has x(T) >= 1 so -x(T) <= -1 < 0!)
    out_ubs = []
    for i in range(1, n_pos):
        out_ubs.append(max(0, -x_lbs[i]))
    for r in range(1, ash + 1):
        out_ubs.append(cos_reach_hi_exact(r, PI_LO))
    if short_extra >= 2:
        out_ubs.append(cos_reach_hi_exact(short_extra, PI_LO))
    if short_extra2 >= 2:
        out_ubs.append(cos_reach_hi_exact(short_extra2, PI_LO))
    for ep, el in ((extra1_pos, extra1_len), (extra2_pos, 1 if extra2_pos >= 0 else 0)):
        if ep < 0 or el <= 0:
            continue
        if ep == 0:
            for st in range(1, el + 1):
                out_ubs.append(cos_reach_hi_exact(st, PI_LO))
        elif ep < n_pos:
            for st in range(1, el + 1):
                out_ubs.append(max_neg_x_from_child_exact(ep, st, x_lbs[ep]))
        else:
            # Verify vertex lies inside P_{n_pos} subtree with distance <= al - n_pos!
            assert (ep - n_pos) + el <= al - n_pos

    out_ubs.sort(reverse=True)
    # 1. Universal 1/3 theorem (Lean `MasterV13Theorem.monoUnstable_exists_depth_ge_one_third`,
    #    and coning from R=(1,0,0) when shifted): if every outside vertex has -x < 1/3, then t_req <= 1/3 is sound!
    one_third_lo = fl_div(S, 3)
    if (not out_ubs or out_ubs[0] < one_third_lo) and t_req <= one_third_lo:
        return True
    # 2. General 3-mark coning sum theorem (sum of top 3 distinct vertices' (-x) >= 1):
    o1 = out_ubs[0] if len(out_ubs) >= 1 else 0
    o2 = out_ubs[1] if len(out_ubs) >= 2 else 0
    o3 = out_ubs[2] if len(out_ubs) >= 3 else 0
    if o1 + o2 + o3 >= S:
        return False
    # If every vertex in P_{n_pos} subtree had -x < t_req, the max sum of 3 distinct vertices' (-x) is:
    # max(o1 + o2 + o3, o1 + o2 + t_req, o1 + 2*t_req, 3*t_req). If all <= S (strictly < when < t_req), impossible!
    return (o1 + o2 + t_req <= S) and (o1 + 2 * t_req <= S) and (3 * t_req <= S)


# ---------------------------------------------------------------------------
# 2. Exact Zero-Float Backward-Transfer Reach / Joint / Mix Laws & BoxEnv
# ---------------------------------------------------------------------------

def _eval_ab_upper(A_hi, B_lo, B_hi, v_hi, L_hi):
    """Exact integer upper bound on B * v_hi + A * L_hi (scale S), given B in [B_lo, B_hi], B_lo >= 0."""
    return -((-(B_hi * v_hi if v_hi >= 0 else B_lo * v_hi)) >> 60) + (-((-(A_hi * L_hi)) >> 60))


@functools.lru_cache(maxsize=65536)
def _cos_pt_cached(t):
    return cos_iv(t, t)


@functools.lru_cache(maxsize=65536)
def _sin_pt_cached(t):
    return sin_iv(t, t)


def _bt_law_from_ms(k, i_add, wt_num, wt_den, ms):
    """Independently certify (A_hi, B_lo, B_hi) via exact integer BackwardTransfer.transfer_step_sq.
    Sound for ANY rational sequence ms of length k-1 with every 2*p > q > 0!
    """
    assert k >= 1 and len(ms) == k - 1
    b_lo = fl_div(wt_num * S, wt_den)
    b_hi = ce_div(wt_num * S, wt_den)
    # Step j = k (exact B = 1/2 ball): b <- b/2, c <- (b/2)^2
    b_lo = fl_div(b_lo, 2)
    b_hi = ce_div(b_hi, 2)
    c_hi = ce_div(b_hi * b_hi, S)
    for step_idx in range(k - 1):
        j = k - 1 - step_idx
        if i_add > 0 and j == i_add:
            b_lo += S
            b_hi += S
        pj, qj = ms[step_idx]
        assert qj > 0 and 2 * pj > qj, f"invalid BT multiplier {pj}/{qj} <= 1/2"
        q_term = ce_div(c_hi * qj, 2 * pj - qj)
        b2_hi = ce_div(b_hi * b_hi, S)
        c_hi = ce_div((b2_hi + q_term) * pj * pj, qj * qj)
        b_lo = fl_div(b_lo * pj, qj)
        b_hi = ce_div(b_hi * pj, qj)
    A_hi = sqrt_hi(c_hi * S)
    return (A_hi, b_lo, b_hi)


def _mix_law_from_ms(k, ms):
    """Independently certify (z_lo, z_hi, p_hi, q_hi) for k-step transverse mix via BackwardTransfer."""
    assert k >= 1 and len(ms) == k
    z_lo, z_hi = S, S
    p_hi, q_hi = 0, S
    for pj, qj in ms:
        assert qj > 0 and 2 * pj > qj, f"invalid mix BT multiplier {pj}/{qj} <= 1/2"
        z2_hi = ce_div(z_hi * z_hi, S)
        p_term = ce_div(p_hi * qj, 2 * pj - qj)
        q_term = ce_div(q_hi * qj, 2 * pj - qj)
        p_hi = ce_div((z2_hi + p_term) * pj * pj, qj * qj)
        q_hi = ce_div(q_term * pj * pj, qj * qj)
        z_lo = fl_div(z_lo * pj, qj)
        z_hi = ce_div(z_hi * pj, qj)
    return (z_lo, z_hi, p_hi, q_hi)


def _make_ratio_pq(num_s, den_s):
    """Convert positive scale-S integer ratio into compact (p, q) strictly satisfying 2*p > q > 0."""
    q = max(16, den_s >> 40)
    p = num_s >> 40
    min_p = (q // 2) + 1
    max_p = 12 * q
    if p < min_p:
        p = min_p
    elif p > max_p:
        p = max_p
    return (p, q)


_REACH_LAW_CACHE = {}
_JOINT_LAW_CACHE = {}
_MIX_LAW_CACHE = {}


def _sin_h(x):
    """Fast pure-integer heuristic sin(x/S)*S (~1e-6 err on [-pi,pi]).
    ONLY used to choose heuristic rational multipliers `ms`; NEVER used for soundness!
    Every emitted law is independently certified by exact `_bt_law_from_ms` / `_mix_law_from_ms`.
    """
    sgn = 1
    if x < 0:
        x = -x
        sgn = -1
    if x > PI2_HI:
        x = PI_HI - x
    if x <= 0:
        return 0
    x2 = (x * x) >> 60
    x3 = (x2 * x) >> 60
    x5 = (x3 * x2) >> 60
    x7 = (x5 * x2) >> 60
    x9 = (x7 * x2) >> 60
    val = x - x3 // 6 + x5 // 120 - x7 // 5040 + x9 // 362880
    return val if sgn > 0 else -val


def _cos_h(x):
    """Fast pure-integer heuristic cos(x/S)*S (ONLY for heuristic multiplier picking)."""
    return _sin_h(PI2_HI - abs(x))


def _get_reach_laws(k):
    """Lazy pure-integer certified (A_hi, B_lo, B_hi) table for k-step unconditional reach."""
    if k in _REACH_LAW_CACHE:
        return _REACH_LAW_CACHE[k]
    if k == 1:
        res = [(ce_div(S, 2), S // 2, ce_div(S, 2))]
        _REACH_LAW_CACHE[k] = res
        return res
    entries = []
    N_ANG = 128
    g_cap = fl_div(3128 * S, 1000)
    for gi in range(N_ANG):
        g = ((gi + 1) * g_cap) // N_ANG
        u = g // (k + 1)
        cu = max(0, _cos_h(u))
        ms = []
        for j in range(k - 1, 0, -1):
            x = (k - j + 2) * u
            sx = max(1, _sin_h(x))
            sxu = max(0, _sin_h(x - u))
            ms.append(_make_ratio_pq((cu * sxu) >> 60, sx))
        entries.append(_bt_law_from_ms(k, 0, 1, 1, ms))
    _REACH_LAW_CACHE[k] = entries
    return entries


def _get_joint_laws(k, i_add, wi):
    """Lazy pure-integer certified (A_hi, B_lo, B_hi) table for joint bound on P_{i_add} + w*P_k."""
    key = (k, i_add, wi)
    if key in _JOINT_LAW_CACHE:
        return _JOINT_LAW_CACHE[key]
    wn, wd = WEIGHTS_Q[wi]
    entries = []
    N_ANG = 96
    g_cap = fl_div(3025 * S, 1000)
    for gi in range(N_ANG):
        g = ((gi + 1) * g_cap) // N_ANG
        lo = g // (k + 1)
        hi = g // (i_add + 1)
        for _ in range(14):
            mid = (lo + hi) >> 1
            vv = (g - i_add * mid) // (k - i_add + 1)
            t1 = _sin_h(g - (i_add + 1) * mid)
            cv = max(0, _cos_h(vv))
            cp = S
            for _p in range(k - i_add):
                cp = (cp * cv) >> 60
            sv = _sin_h(vv - mid)
            lhs = t1 * wd + wn * ((cp * sv) >> 60)
            if lhs > 0:
                lo = mid
            else:
                hi = mid
        u = (lo + hi) >> 1
        v = (g - i_add * u) // (k - i_add + 1)
        ms = []
        for j in range(k - 1, 0, -1):
            a = u if j <= i_add else v
            x = (g - (j - 1) * u) if j <= i_add else ((k - j + 2) * v)
            ca = max(0, _cos_h(a))
            sxa = max(0, _sin_h(x - a))
            sx = max(1, _sin_h(x))
            ms.append(_make_ratio_pq((ca * sxa) >> 60, sx))
        entries.append(_bt_law_from_ms(k, i_add, wn, wd, ms))
    _JOINT_LAW_CACHE[key] = entries
    return entries


def _get_mix_laws(k, ri):
    """Lazy pure-integer certified (z_lo, z_hi, p_hi, q_hi) table for k-step transverse mix."""
    key = (k, ri)
    if key in _MIX_LAW_CACHE:
        return _MIX_LAW_CACHE[key]
    N_RC = 32
    cr_num, cr_den = 2 * ri + 1, 2 * N_RC
    entries = []
    N_ANG = 64
    g_cap = fl_div(3038 * S, 1000)
    for gi in range(N_ANG):
        g = ((gi + 1) * g_cap) // N_ANG
        lo, hi = 0, g // (k + 1)
        for _ in range(14):
            mid = (lo + hi) >> 1
            lhs = _sin_h(g - (k + 1) * mid) * cr_den
            rhs = cr_num * _sin_h(mid)
            if lhs > rhs:
                lo = mid
            else:
                hi = mid
        x = (lo + hi) >> 1
        cx = max(0, _cos_h(x))
        ms = []
        for j in range(k, 0, -1):
            s1 = max(0, _sin_h(g - j * x))
            s2 = max(1, _sin_h(g - (j - 1) * x))
            ms.append(_make_ratio_pq((cx * s1) >> 60, s2))
        entries.append(_mix_law_from_ms(k, ms))
    _MIX_LAW_CACHE[key] = entries
    return entries


def reach_law_exact(k, v_hi, L_hi):
    """Exact zero-float integer upper bound on max_{|e|=1, u.e <= v_hi} u . P_k (per unit |P_0|, scale S)."""
    if k <= 0:
        return v_hi if v_hi > 0 else 0
    if k == 1:
        t = -((-(v_hi + L_hi)) >> 1)
        return t if t > 0 else 0
    laws = _get_reach_laws(k)
    # Ternary/binary search on unimodal convex envelope (every entry is unconditionally valid!)
    lo = 0
    hi = len(laws) - 1
    if v_hi >= 0:
        a, _, b = laws[0]
        best = (-((-(b * v_hi)) >> 60)) + (-((-(a * L_hi)) >> 60))
        a, _, b = laws[hi]
        v_end = (-((-(b * v_hi)) >> 60)) + (-((-(a * L_hi)) >> 60))
        if v_end < best:
            best = v_end
        while hi - lo > 3:
            step = (hi - lo) // 3
            m1 = lo + step
            m2 = hi - step
            a1, _, b1 = laws[m1]
            f1 = (-((-(b1 * v_hi)) >> 60)) + (-((-(a1 * L_hi)) >> 60))
            a2, _, b2 = laws[m2]
            f2 = (-((-(b2 * v_hi)) >> 60)) + (-((-(a2 * L_hi)) >> 60))
            if f1 < best:
                best = f1
            if f2 < best:
                best = f2
            if f1 < f2:
                hi = m2
            else:
                lo = m1
        for idx in range(lo, hi + 1):
            a, _, b = laws[idx]
            fv = (-((-(b * v_hi)) >> 60)) + (-((-(a * L_hi)) >> 60))
            if fv < best:
                best = fv
    else:
        a, b, _ = laws[0]
        best = (-((-(b * v_hi)) >> 60)) + (-((-(a * L_hi)) >> 60))
        a, b, _ = laws[hi]
        v_end = (-((-(b * v_hi)) >> 60)) + (-((-(a * L_hi)) >> 60))
        if v_end < best:
            best = v_end
        while hi - lo > 3:
            step = (hi - lo) // 3
            m1 = lo + step
            m2 = hi - step
            a1, b1, _ = laws[m1]
            f1 = (-((-(b1 * v_hi)) >> 60)) + (-((-(a1 * L_hi)) >> 60))
            a2, b2, _ = laws[m2]
            f2 = (-((-(b2 * v_hi)) >> 60)) + (-((-(a2 * L_hi)) >> 60))
            if f1 < best:
                best = f1
            if f2 < best:
                best = f2
            if f1 < f2:
                hi = m2
            else:
                lo = m1
        for idx in range(lo, hi + 1):
            a, b, _ = laws[idx]
            fv = (-((-(b * v_hi)) >> 60)) + (-((-(a * L_hi)) >> 60))
            if fv < best:
                best = fv
    return best if best > 0 else 0


@functools.lru_cache(maxsize=16384)
def sup_from_R_law_exact(k, nx, ny):
    """Exact integer upper bound on (nx, ny) . W for k-step path from R=(1,0) via certified REACH_LAWS."""
    if k <= 0:
        return nx
    L_hi = hypot_hi(nx, ny)
    return reach_law_exact(k, nx, L_hi)


def make_box_env_exact(n_pos, pl, ph, gl, gh, M=8):
    """Exact M-subinterval partition of [pl, ph] using elementary 1/cos(h) chord identity (zero floats!)."""
    _, cg_hi = _cos_pt_cached(gl)
    cg_lo, _ = _cos_pt_cached(gh)
    cg_hi = cg_hi if cg_hi > 0 else 0
    cg_lo = cg_lo if cg_lo > 0 else 0
    pts = [pl + ((ph - pl) * s) // M for s in range(M)] + [ph]
    c_iv = [_cos_pt_cached(t) for t in pts]
    s_iv = [_sin_pt_cached(t) for t in pts]
    r_hi_pts = []
    r_lo_pts = []
    for t in pts:
        t_lo = fl_div(t, n_pos)
        t_hi = ce_div(t, n_pos)
        cl = _cos_pt_cached(t_hi)[0]
        ch = _cos_pt_cached(t_lo)[1]
        pl_n, ph_n = iv_pow_nn(cl if cl > 0 else 0, ch if ch > 0 else 0, n_pos)
        r_hi_pts.append(-((-(ph_n * cg_hi)) >> 60))
        r_lo_pts.append((pl_n * cg_lo) >> 60)
    subs = []
    for s in range(M):
        h_hi = -((-(pts[s + 1] - pts[s])) >> 1)
        ch_lo, _ = _cos_pt_cached(h_hi)
        assert ch_lo > 0, "subinterval half-width >= pi/2"
        sec_hi = ce_div(S * S, ch_lo)
        subs.append((
            r_lo_pts[s + 1], r_hi_pts[s],
            c_iv[s][0], c_iv[s][1], s_iv[s][0], s_iv[s][1],
            c_iv[s + 1][0], c_iv[s + 1][1], s_iv[s + 1][0], s_iv[s + 1][1],
            sec_hi,
        ))
    return {"n_pos": n_pos, "subs": subs}


def _sub_dot_hi(nx, ny, cal, cah, sal, sah, cbl, cbh, sbl, sbh, sec_hi):
    """Exact upper bound on max_{phi in [sa, sb]} (nx*cos(phi) + ny*sin(phi)) via exact 1/cos(h) chord bound."""
    va = -((-(nx * (cah if nx >= 0 else cal) + ny * (sah if ny >= 0 else sal))) >> 60)
    vb = -((-(nx * (cbh if nx >= 0 else cbl) + ny * (sbh if ny >= 0 else sbl))) >> 60)
    vm = va if va >= vb else vb
    return -((-(vm * sec_hi)) >> 60) if vm > 0 else vm


def sup_from_box_law_exact(benv, k, nx, ny):
    """Exact zero-float upper bound on max_{P in S_k(box)} (nx, ny) . P using M-subinterval BoxEnv + REACH_LAWS."""
    n_pos = benv["n_pos"]
    L_hi = hypot_hi(nx, ny)
    best = None
    for r_lo_s, r_hi_s, cal, cah, sal, sah, cbl, cbh, sbl, sbh, sec_hi in benv["subs"]:
        v_hi = _sub_dot_hi(nx, ny, cal, cah, sal, sah, cbl, cbh, sbl, sbh, sec_hi)
        if k <= 0:
            sv = ce_div(r_hi_s * v_hi, S) if v_hi >= 0 else ce_div(r_lo_s * v_hi, S)
        else:
            val_hi = reach_law_exact(k, v_hi, L_hi)
            sv = ce_div(r_hi_s * val_hi, S)
        if best is None or sv > best:
            best = sv
    rcap = sup_from_R_law_exact(n_pos + (k if k > 0 else 0), nx, ny)
    return best if best < rcap else rcap


def arc_support_ext_exact(enc, i_pos, extra_steps, nx, ny):
    """Exact integer upper bound on (nx, ny) . W where W is `extra_steps` steps from P_{i_pos}."""
    if extra_steps <= 0:
        return min(arc_support_exact(enc, nx, ny), sup_from_R_law_exact(i_pos, nx, ny))
    L_hi = hypot_hi(nx, ny)
    best = None
    for xl, xh, Mh, yl, ym in enc["segs"]:
        if Mh <= 0:
            continue
        dot_hi = ce_div(nx * (xh if nx >= 0 else xl) + ny * (ym if ny >= 0 else yl), S)
        # Note dot_hi <= Mh * (u . e_0), so u . e_0 <= dot_hi / Mh -> scale safely by Mh!
        # Even simpler: reach_law_exact is homogeneous of degree 1 in (v, L):
        # B * (u . P) + A * |u| * |P| <= B * dot_hi + A * L_hi * Mh!
        if extra_steps == 1:
            seg_v = max(0, ce_div(dot_hi + mul_hi(L_hi, Mh), 2))
        else:
            seg_v = reach_law_exact(extra_steps, dot_hi, mul_hi(L_hi, Mh))
        if best is None or seg_v > best:
            best = seg_v
    rcap = sup_from_R_law_exact(i_pos + extra_steps, nx, ny)
    return min(best, rcap) if best is not None else rcap


def _eval_law_list_on_box_exact(laws, benv, nx, ny, L_hi):
    """Exact upper bound on max_{X in box} min_{law in laws} |X|*(B*(n.e) + A*L) via BoxEnv."""
    best_sub = None
    for r_lo_s, r_hi_s, cal, cah, sal, sah, cbl, cbh, sbl, sbh, sec_hi in benv["subs"]:
        v_hi = _sub_dot_hi(nx, ny, cal, cah, sal, sah, cbl, cbh, sbl, sbh, sec_hi)
        # Unimodal min over certified laws
        lo, hi = 0, len(laws) - 1
        val = _eval_ab_upper(*laws[0], v_hi, L_hi)
        v_end = _eval_ab_upper(*laws[hi], v_hi, L_hi)
        if v_end < val:
            val = v_end
        while hi - lo > 3:
            m1 = lo + (hi - lo) // 3
            m2 = hi - (hi - lo) // 3
            f1 = _eval_ab_upper(*laws[m1], v_hi, L_hi)
            f2 = _eval_ab_upper(*laws[m2], v_hi, L_hi)
            if f1 < val:
                val = f1
            if f2 < val:
                val = f2
            if f1 < f2:
                hi = m2
            else:
                lo = m1
        for idx in range(lo, hi + 1):
            fv = _eval_ab_upper(*laws[idx], v_hi, L_hi)
            if fv < val:
                val = fv
        sv = ce_div(r_hi_s * max(0, val), S)
        if best_sub is None or sv > best_sub:
            best_sub = sv
    return best_sub


def precompute_joint_axial_ubs_exact(b_long, gap_from_end, nx, ny, benv):
    """Precompute box-level upper bounds ub[wi] for joint_axial_slot_exact (independent of tl!)."""
    if b_long <= gap_from_end:
        return None
    i_add = b_long - gap_from_end
    L_hi = hypot_hi(nx, ny)
    return [_eval_law_list_on_box_exact(_get_joint_laws(b_long, i_add, wi), benv, nx, ny, L_hi)
            for wi in range(len(WEIGHTS_Q))]


def eval_joint_axial_from_ubs(ubs, tl):
    if ubs is None or tl <= -2 * S:
        return None
    best = None
    for wi, (wn, wd) in enumerate(WEIGHTS_Q):
        val = ubs[wi] - fl_div(wn * tl, wd)
        if best is None or val < best:
            best = val
    return best


def precompute_penult_mix_ubs_exact(k_steps, sj, m_s, benv):
    """Precompute box-level (pn, pd, sub_max) list for penult_transverse_joint_exact (independent of tl!)."""
    if k_steps <= 0:
        return None
    n2_hi = S * S + m_s * m_s
    out = []
    N_RC = 32
    for pn, pd in PENS_Q:
        assert ((2 * pd + pn) * S) % (2 * pd) == 0 and ((2 * pd + pn) * m_s) % (2 * pd) == 0
        bx0 = -((2 * pd + pn) * S) // (2 * pd)
        by0 = sj - ((2 * pd + pn) * m_s) // (2 * pd)
        B2 = bx0 * bx0 + by0 * by0
        C2 = ce_div(pn * pn * n2_hi, 4 * pd * pd)
        if B2 > 250 * S2 or C2 > 200 * S2 or B2 <= 0:
            continue
        ri = int((N_RC * sqrt_hi(C2)) // max(1, sqrt_lo(B2)))
        if ri >= N_RC:
            ri = N_RC - 1
        laws = _get_mix_laws(k_steps, ri)
        sub_max = None
        for r_lo_s, r_hi_s, cal, cah, sal, sah, cbl, cbh, sbl, sbh, sec_hi in benv["subs"]:
            v_hi = _sub_dot_hi(bx0, by0, cal, cah, sal, sah, cbl, cbh, sbl, sbh, sec_hi)
            def eval_mix(z_lo, z_hi, p_hi, q_hi):
                lin = ce_div(z_hi * v_hi, S) if v_hi >= 0 else ce_div(z_lo * v_hi, S)
                rad = sqrt_hi(ce_div(p_hi * B2 + q_hi * C2, S))
                return lin + rad
            lo, hi = 0, len(laws) - 1
            val = eval_mix(*laws[0])
            v_end = eval_mix(*laws[hi])
            if v_end < val:
                val = v_end
            while hi - lo > 3:
                m1 = lo + (hi - lo) // 3
                m2 = hi - (hi - lo) // 3
                f1 = eval_mix(*laws[m1])
                f2 = eval_mix(*laws[m2])
                if f1 < val:
                    val = f1
                if f2 < val:
                    val = f2
                if f1 < f2:
                    hi = m2
                else:
                    lo = m1
            for idx in range(lo, hi + 1):
                fv = eval_mix(*laws[idx])
                if fv < val:
                    val = fv
            sv = ce_div(r_hi_s * max(0, val), S)
            if sub_max is None or sv > sub_max:
                sub_max = sv
        out.append((pn, pd, sub_max))
    return out


def eval_penult_mix_from_ubs(ubs, tl):
    if ubs is None or tl <= -2 * S:
        return None
    best = None
    for pn, pd, sub_max in ubs:
        v = sub_max - fl_div(pn * tl, pd)
        if best is None or v < best:
            best = v
    return best


# ---------------------------------------------------------------------------
# 2b. Exact Zero-Float `Near(omega, v)` & `extra_joint_bound` Primitives
# ---------------------------------------------------------------------------

def make_near_env_exact(wl, wr, vl, vh, M=8):
    """Exact M-subinterval partition of omega in [wl, wr] subset [0, pi/2], v in [vl, vh] subset [0, 1].
    From R.W_1 >= |W_1|^2, define omega in [0, pi/2] by x(W_1) = cos^2(omega), |W_1| <= cos(omega),
    and -y(W_1) = w * cos(omega) * sin(omega) with w = 1 - 2*v in [S - 2*vh, S - 2*vl].
    """
    pts = [wl + ((wr - wl) * s) // M for s in range(M)] + [wr]
    c_iv = [_cos_pt_cached(t) for t in pts]
    s_iv = [_sin_pt_cached(t) for t in pts]
    subs = []
    for s in range(M):
        h_hi = -((-(pts[s + 1] - pts[s])) >> 1)
        ch_lo, _ = _cos_pt_cached(h_hi)
        assert ch_lo > 0, "near subinterval half-width >= pi/2"
        sec_hi = ce_div(S * S, ch_lo)
        r_hi_s = max(0, c_iv[s][1])
        r_lo_s = max(0, c_iv[s + 1][0])
        subs.append((
            r_lo_s, r_hi_s,
            c_iv[s][0], c_iv[s][1], s_iv[s][0], s_iv[s][1],
            c_iv[s + 1][0], c_iv[s + 1][1], s_iv[s + 1][0], s_iv[s + 1][1],
            sec_hi,
        ))
    return {"wl": wl, "wr": wr, "vl": vl, "vh": vh, "w_lo": S - 2 * vh, "w_hi": S - 2 * vl, "subs": subs}


def near_field_exact(nenv, k_rem, ny):
    """Exact zero-float upper bound on (-S, ny) . S_{k_rem}(W_1) for k_rem >= 0."""
    L_hi = hypot_hi(-S, ny)
    eta_hi = max(ce_div(-ny * nenv["w_lo"], S), ce_div(-ny * nenv["w_hi"], S))
    best = None
    for r_lo_s, r_hi_s, cal, cah, sal, sah, cbl, cbh, sbl, sbh, sec_hi in nenv["subs"]:
        v_hi = _sub_dot_hi(-S, eta_hi, cal, cah, sal, sah, cbl, cbh, sbl, sbh, sec_hi)
        if k_rem <= 0:
            sv = ce_div(r_hi_s * v_hi, S) if v_hi >= 0 else ce_div(r_lo_s * v_hi, S)
        else:
            val_hi = reach_law_exact(k_rem, v_hi, L_hi)
            sv = ce_div(r_hi_s * val_hi, S)
        if best is None or sv > best:
            best = sv
    rcap = sup_from_R_law_exact(k_rem + 1, -S, ny)
    return best if best < rcap else rcap


def near_mark_exact(wl, wr, vl, vh, m_num):
    """Exact zero-float reflected sheared mark W_ext2 = (Xw, yw) in bot coords from conv(0, R, W_1)."""
    w0 = S - 2 * vh
    if w0 <= 0 or wl <= 0:
        return None
    swl_lo, _ = sin_iv(wl, wl)
    _, cwl_hi = cos_iv(wl, wl)
    cwr_lo, _ = cos_iv(wr, wr)
    _, swr_hi = sin_iv(wr, wr)
    if swl_lo <= 0 or cwl_hi <= 0 or cwr_lo <= 0 or swr_hi <= 0:
        return None
    u_lo = min(10 * S, fl_div(w0 * swl_lo, cwl_hi))
    r_lo = min(10 * S, fl_div(w0 * cwr_lo, swr_hi))
    if u_lo <= 0 or r_lo <= 0:
        return None
    xw = (fl_div(S * r_lo, r_lo + u_lo) // 768) * 768
    if xw <= 0 or xw >= S:
        return None
    yw = min(fl_div(u_lo * xw, S), fl_div(r_lo * (S - xw), S))
    yw = (yw // 768) * 768
    if yw <= 0:
        return None
    Xw = xw - (m_num * yw) // 256
    if Xw >= 0:
        return (Xw, yw)
    y0 = fl_div(yw * S, S - Xw)
    if y0 > 0:
        return (0, y0)
    return None


_EJ_BT_CACHE = {}


def _get_ej_bt_laws(gap):
    """Exact rational BackwardTransfer laws (A_hi, B_exact) for gap in {1, 2, 3}."""
    if gap in _EJ_BT_CACHE:
        return _EJ_BT_CACHE[gap]
    scheds = {
        1: [()],
        2: [((3, 4),), ((1, 1),), ((3, 2),), ((2, 1),)],
        3: [((3, 4), (1, 1)), ((1, 1), (1, 1)), ((1, 1), (5, 4)), ((3, 2), (5, 4))],
    }
    res = []
    for ms in scheds[gap]:
        A_hi, B_lo, B_hi = _bt_law_from_ms(gap, 0, 1, 1, ms)
        assert B_lo == B_hi, f"expected exact dyadic B for ej gap={gap}, got {B_lo} != {B_hi}"
        res.append((A_hi, B_hi))
    _EJ_BT_CACHE[gap] = res
    return res


def precompute_extra_joint_ubs_exact(benv, k_back, gap, ny, m_s):
    """Precompute box-level (pn, pd, sub_max) list for exact 1-step extra-leaf joint bound."""
    if gap < 1 or gap > 3 or k_back < 0:
        return None
    L_n_hi = hypot_hi(-S, ny)
    L_u_hi = hypot_hi(-S, -m_s)
    bt_laws = _get_ej_bt_laws(gap)
    N_RC = 32
    out = []
    for A_g_hi, B_g in bt_laws:
        for pn, pd in PENS_Q:
            assert (pn * B_g) % pd == 0 and ny % 2 == 0 and (pn * B_g * m_s) % (pd * S) == 0
            bx_v = -(S // 2) - (pn * B_g) // pd
            by_v = (ny // 2) - (pn * B_g * m_s) // (pd * S)
            B2 = bx_v * bx_v + by_v * by_v
            C_hi = ce_div(L_n_hi, 2) + ce_div(pn * mul_hi(A_g_hi, L_u_hi), pd)
            C2 = C_hi * C_hi
            sub_max = None
            if k_back == 0:
                for r_lo_s, r_hi_s, cal, cah, sal, sah, cbl, cbh, sbl, sbh, sec_hi in benv["subs"]:
                    v_hi = _sub_dot_hi(bx_v, by_v, cal, cah, sal, sah, cbl, cbh, sbl, sbh, sec_hi)
                    lin = ce_div(r_hi_s * v_hi, S) if v_hi >= 0 else ce_div(r_lo_s * v_hi, S)
                    sv = lin + ce_div(r_hi_s * C_hi, S)
                    if sub_max is None or sv > sub_max:
                        sub_max = sv
            else:
                if B2 > 250 * S2 or C2 > 200 * S2 or B2 <= 0:
                    continue
                ri = int((N_RC * C_hi) // max(1, sqrt_lo(B2)))
                if ri >= N_RC:
                    ri = N_RC - 1
                laws = _get_mix_laws(k_back, ri)
                for r_lo_s, r_hi_s, cal, cah, sal, sah, cbl, cbh, sbl, sbh, sec_hi in benv["subs"]:
                    v_hi = _sub_dot_hi(bx_v, by_v, cal, cah, sal, sah, cbl, cbh, sbl, sbh, sec_hi)
                    def eval_mix(z_lo, z_hi, p_hi, q_hi):
                        lin = ce_div(z_hi * v_hi, S) if v_hi >= 0 else ce_div(z_lo * v_hi, S)
                        rad = sqrt_hi(ce_div(p_hi * B2 + q_hi * C2, S))
                        return lin + rad
                    lo, hi = 0, len(laws) - 1
                    val = eval_mix(*laws[0])
                    v_end = eval_mix(*laws[hi])
                    if v_end < val:
                        val = v_end
                    while hi - lo > 3:
                        m1 = lo + (hi - lo) // 3
                        m2 = hi - (hi - lo) // 3
                        f1 = eval_mix(*laws[m1])
                        f2 = eval_mix(*laws[m2])
                        if f1 < val:
                            val = f1
                        if f2 < val:
                            val = f2
                        if f1 < f2:
                            hi = m2
                        else:
                            lo = m1
                    for idx in range(lo, hi + 1):
                        fv = eval_mix(*laws[idx])
                        if fv < val:
                            val = fv
                    sv = ce_div(r_hi_s * max(0, val), S)
                    if sub_max is None or sv > sub_max:
                        sub_max = sv
            if sub_max is not None:
                out.append((pn, pd, sub_max))
    return out


def eval_extra_joint_from_ubs(ubs, tl):
    if ubs is None or tl <= -2 * S:
        return None
    best = None
    for pn, pd, sub_max in ubs:
        v = sub_max - fl_div(pn * tl, pd)
        if best is None or v < best:
            best = v
    return best


def joint_axial_slot_exact(b_long, gap_from_end, nx, ny, tl, benv):
    """Exact integer upper bound on n . P_{al - gap_from_end} given n . P_{al} >= tl.
    gap_from_end in {1, 2} (exact pure-integer BackwardTransfer counterpart of LAW_J1 / LAW_J2).
    """
    if b_long <= gap_from_end or tl <= -2 * S:
        return None
    i_add = b_long - gap_from_end
    L_hi = hypot_hi(nx, ny)
    best = None
    for wi, (wn, wd) in enumerate(WEIGHTS_Q):
        laws = _get_joint_laws(b_long, i_add, wi)
        ub = _eval_law_list_on_box_exact(laws, benv, nx, ny, L_hi)
        val = ub - fl_div(wn * tl, wd)
        if best is None or val < best:
            best = val
    return best


def penult_transverse_joint_exact(k_steps, sj, m_s, tl, benv):
    """Exact integer version of propose_fast_v4 lines 1132-1145:
    Upper bound on (-1, sj - m) . P_{al-1} given (-1, -m) . P_al >= tl,
    where k_steps = b_long - 1 >= 1 steps from P_{n_pos} to P_{al-1}.
    Uses certified pure-integer MIX_LAWS via BackwardTransfer.transfer_step_sq!
    """
    if k_steps <= 0 or tl <= -2 * S:
        return None
    n2_hi = S * S + m_s * m_s  # |(-1, -m)|^2 at scale S^2
    best = None
    N_RC = 32
    for pn, pd in PENS_Q:
        # b0 = (-(1 + pen/2), sj - m*(1 + pen/2)) = (-(2*pd+pn)/(2*pd), sj - m*(2*pd+pn)/(2*pd))
        # Exact rational scaled by S: note 2*pd divides 32, and S = 2^60 is divisible by 32!
        # Since m_s = m_num * S // 256 and sj = jk * S // 64, BOTH are divisible by 2^50!
        # So (2*pd + pn) * S // (2*pd) and (2*pd + pn) * m_s // (2*pd) are 100% EXACT INTEGERS!
        assert ((2 * pd + pn) * S) % (2 * pd) == 0 and ((2 * pd + pn) * m_s) % (2 * pd) == 0
        bx0 = -((2 * pd + pn) * S) // (2 * pd)
        by0 = sj - ((2 * pd + pn) * m_s) // (2 * pd)
        B2 = bx0 * bx0 + by0 * by0  # exact at scale S^2
        C2 = ce_div(pn * pn * n2_hi, 4 * pd * pd)  # upper bound on (pen/2)^2 * (1+m^2) at scale S^2
        if B2 > 250 * S2 or C2 > 200 * S2 or B2 <= 0:
            continue
        # Select ratio bin ri in 0..N_RC-1 for sqrt(C2/B2) (pure heuristic index; ALL entries are sound!)
        ri = int((N_RC * sqrt_hi(C2)) // max(1, sqrt_lo(B2)))
        if ri >= N_RC:
            ri = N_RC - 1
        laws = _get_mix_laws(k_steps, ri)
        # Evaluate max over BoxEnv subintervals of min over laws
        sub_max = None
        for r_lo_s, r_hi_s, cal, cah, sal, sah, cbl, cbh, sbl, sbh, sec_hi in benv["subs"]:
            v_hi = _sub_dot_hi(bx0, by0, cal, cah, sal, sah, cbl, cbh, sbl, sbh, sec_hi)
            def eval_mix(z_lo, z_hi, p_hi, q_hi):
                lin = ce_div(z_hi * v_hi, S) if v_hi >= 0 else ce_div(z_lo * v_hi, S)
                rad = sqrt_hi(ce_div(p_hi * B2 + q_hi * C2, S))
                return lin + rad
            lo, hi = 0, len(laws) - 1
            val = eval_mix(*laws[0])
            v_end = eval_mix(*laws[hi])
            if v_end < val:
                val = v_end
            while hi - lo > 3:
                m1 = lo + (hi - lo) // 3
                m2 = hi - (hi - lo) // 3
                f1 = eval_mix(*laws[m1])
                f2 = eval_mix(*laws[m2])
                if f1 < val:
                    val = f1
                if f2 < val:
                    val = f2
                if f1 < f2:
                    hi = m2
                else:
                    lo = m1
            for idx in range(lo, hi + 1):
                fv = eval_mix(*laws[idx])
                if fv < val:
                    val = fv
            sv = ce_div(r_hi_s * max(0, val), S)
            if sub_max is None or sv > sub_max:
                sub_max = sv
        val_tot = sub_max - fl_div(pn * tl, pd)
        if best is None or val_tot < best:
            best = val_tot
    return best


def apply_terminal_filter_exact(j64, top, tl, th):
    """Exact zero-float integer terminal filter for P_al in [tl, th] across grid j64/64."""
    nj = len(j64)
    gl = [0] * nj
    gh = [0] * nj
    run_hi = None
    for k in range(nj):
        jk = j64[k]
        # x_hi = ceil((top[k] - tl) * 64 / jk)
        x_hi = ce_div((top[k] - tl) * 64, jk)
        if run_hi is None or x_hi < run_hi:
            run_hi = x_hi
        gl[k] = tl + ce_div(run_hi * jk, 64)
    run_hi = None
    for k in range(nj - 1, -1, -1):
        jk = j64[k]
        x_hi = ce_div((top[k] - th) * 64, jk)
        if run_hi is None or x_hi < run_hi:
            run_hi = x_hi
        gh[k] = th + ce_div(run_hi * jk, 64)
    return [min(top[k], gl[k], gh[k]) for k in range(nj)]


def apply_upper_filter_exact(j64, top, th):
    """Exact zero-float integer upper-edge filter for twin leaf W' with -X(W') <= th."""
    nj = len(j64)
    out = [0] * nj
    run_hi = None
    for k in range(nj - 1, -1, -1):
        jk = j64[k]
        x_hi = ce_div((top[k] - th) * 64, jk)
        if run_hi is None or x_hi < run_hi:
            run_hi = x_hi
        out[k] = min(top[k], th + ce_div(run_hi * jk, 64))
    return out


# ---------------------------------------------------------------------------
# 3. Exact Integer `compute_pred_exact` (0thomas Before predecessor bounds)
# ---------------------------------------------------------------------------

def eval_extras_dir_exact(n_pos, al, extra1_pos, extra1_len, extra2_pos,
                          benv, arcs, b_long, ny, has_th, th, twin_fil, k_idx,
                          tl=-3 * S, m_s=0, use_ej=0, ej_cache=None, raw_cache=None):
    slots = []
    for ep, el in ((extra1_pos, extra1_len), (extra2_pos, 1 if extra2_pos >= 0 else 0)):
        if ep < 0 or el <= 0:
            continue
        for step in range(1, el + 1):
            rkey = (ep, step, ny)
            if ep == 0:
                if raw_cache is not None and rkey in raw_cache:
                    v = raw_cache[rkey]
                else:
                    v = sup_from_R_law_exact(step, -S, ny)
                    if raw_cache is not None:
                        raw_cache[rkey] = v
            elif ep < n_pos:
                if raw_cache is not None and rkey in raw_cache:
                    v = raw_cache[rkey]
                else:
                    v = arc_support_ext_exact(arcs[ep], ep, step, -S, ny)
                    if raw_cache is not None:
                        raw_cache[rkey] = v
            else:
                kw = (ep - n_pos) + step
                if has_th and kw == b_long and el == 1 and twin_fil is not None:
                    v = twin_fil[k_idx]
                else:
                    if raw_cache is not None and rkey in raw_cache:
                        v = raw_cache[rkey]
                    else:
                        v = sup_from_box_law_exact(benv, kw, -S, ny)
                        if raw_cache is not None:
                            raw_cache[rkey] = v
                    if has_th and kw == b_long and el == 1 and th < v:
                        v = th
                if use_ej and has_th and step == 1 and tl > -2 * S:
                    gap = al - ep
                    if 1 <= gap <= 3:
                        if ej_cache is not None:
                            ekey = (ep - n_pos, gap, ny)
                            if ekey not in ej_cache:
                                ej_cache[ekey] = precompute_extra_joint_ubs_exact(benv, ep - n_pos, gap, ny, m_s)
                            jb = eval_extra_joint_from_ubs(ej_cache[ekey], tl)
                        else:
                            jb = eval_extra_joint_from_ubs(precompute_extra_joint_ubs_exact(benv, ep - n_pos, gap, ny, m_s), tl)
                        if jb is not None and jb < v:
                            v = jb
            slots.append(v)
    return slots


def compute_pred_exact(n_pos, al, ash, extra1_pos, extra1_len, extra2_pos,
                       benv, arcs, j64, nenv=None, short_extra=0, short_extra2=0):
    """Zero-float exact integer version of 0thomas `pred(d, e, d0)` / `compute_pred`."""
    b_long = al - n_pos
    nj = len(j64)
    jv = [0] + [(jk * S) // 64 for jk in j64] + [-(jk * S) // 64 for jk in j64]
    d_at = [0] * (1 + 2 * nj)
    e_at = [0] * (1 + 2 * nj)
    a_at = [0] * (1 + 2 * nj)
    for idx, j in enumerate(jv):
        sl = []
        for r in range(b_long + 1):
            sl.append(sup_from_box_law_exact(benv, b_long - r, -S, j))
        for r in range(1, ash + 1):
            sl.append(near_field_exact(nenv, r - 1, j) if nenv is not None else sup_from_R_law_exact(r, -S, j))
        if short_extra >= 2:
            sl.append(near_field_exact(nenv, short_extra - 1, j) if nenv is not None else sup_from_R_law_exact(short_extra, -S, j))
        if short_extra2 >= 2:
            sl.append(near_field_exact(nenv, short_extra2 - 1, j) if nenv is not None else sup_from_R_law_exact(short_extra2, -S, j))
        for i in range(1, n_pos):
            sl.append(min(arc_support_exact(arcs[i], -S, j), sup_from_R_law_exact(i, -S, j)))
        sl.extend(eval_extras_dir_exact(n_pos, al, extra1_pos, extra1_len, extra2_pos,
                                        benv, arcs, b_long, j, False, 0, None, 0))
        sl.append(-S)  # R = (1, 0)
        sl.sort(reverse=True)
        d_at[idx] = sl[0]
        e_at[idx] = sl[1] if len(sl) > 1 else sl[0]
        a_at[idx] = sl[2] if len(sl) > 2 else e_at[idx]

    fw = [d_at[1 + i] + e_at[1 + i] + a_at[1 + i] for i in range(nj)]
    v_hi = min(3 * S, max(S, d_at[0] + e_at[0] + a_at[0]))

    # Exact upper bound on yu, yd:
    # A = d^2/2 + d^3/3 - (1/18 + 1/81) = d^2/2 + d^3/3 - 11/162
    # B = d^3/3 + d^4/4 - (1/81 + 1/324) = d^3/3 + d^4/4 - 5/324
    # Since A >= 0 and d >= 1/3: A is increasing in d -> A_hi at d_hi!
    # Wait: what about C*A - 2*B? Derivative w.r.t. d is d*(1+d)*(C - 2*d) >= 0 because C >= 2*d ALWAYS!
    # THEREFORE (C*A - 2*B) IS MONOTONE INCREASING IN BOTH C AND d!!
    # So plugging d_hi = max(ce_div(S, 3), d_at[0]) gives a 100% SOUND UPPER BOUND on (C*A - 2*B)!
    d_hi = max(ce_div(S, 3), d_at[0])
    d2_hi = ce_div(d_hi * d_hi, S)
    d3_hi = ce_div(d2_hi * d_hi, S)
    d2_lo = fl_div(d_hi * d_hi, S)
    d3_lo = fl_div(d2_lo * d_hi, S)
    d4_lo = fl_div(d3_lo * d_hi, S)
    A_hi = ce_div(d2_hi, 2) + ce_div(d3_hi, 3) - fl_div(11 * S, 162)
    B_lo = fl_div(d3_lo, 3) + fl_div(d4_lo, 4) - ce_div(5 * S, 324)

    vp = 3 * S
    wp = 3 * S
    for i in range(nj):
        jk = j64[i]
        ta = max(0, min(3 * S, ce_div((2 * d_at[1 + i] + e_at[1 + i] - S) * 64, jk)))
        tb = max(0, min(3 * S, ce_div((2 * d_at[1 + nj + i] + e_at[1 + nj + i] - S) * 64, jk)))
        if tb < vp:
            vp = tb
        if ta < wp:
            wp = ta

    mult_d = min(3 * S, 3 * d_hi)
    for _ in range(3):
        lim = 3 * S
        for i in range(nj):
            jk = j64[i]
            h_v = d_at[1 + i]
            k_v = d_at[1 + nj + i]
            C_hi = max(2 * d_hi, h_v + k_v, h_v - S + ce_div(wp * jk, 64), k_v - S + ce_div(vp * jk, 64))
            num = ce_div(C_hi * A_hi, S) - 2 * B_lo
            if num <= 0:
                cand = 0
            else:
                # ratio = 81 * num / (8 * (jk / 64)) = 81 * 8 * num / jk = 648 * num / jk
                ratio_hi = ce_div(648 * num, jk)
                cand = mul_hi(ratio_hi, mult_d)
            if cand < lim:
                lim = cand
        if lim < vp:
            vp = lim
        if lim < wp:
            wp = lim

    return {"v_hi": v_hi, "fw": fw, "yu": vp, "yd": wp}


# ---------------------------------------------------------------------------
# 4. Exact Integer Single-Point `slope_pt_any_exact` & `direct_pt_any_exact`
#    (No A % 3 == 0 requirement; exact t0_lo = fl_div(A,3), t0_hi = ce_div(A,3))
# ---------------------------------------------------------------------------

def slope_pt_any_exact(A, a, B, b, d_max, e_max, a_cap_base, sp_list, cut=None, n_grid=16):
    """Zero-float exact slope certificate for ANY integers A > B >= 0, A*b > B*a."""
    if A <= B or B < 0 or A * b <= B * a:
        return None
    R_d = A - B
    diff = b - a
    t0_lo = fl_div(A, 3)
    t0_hi = ce_div(A, 3)
    if d_max <= t0_lo:
        return -12 * S
    ac = max(a_cap_base, t0_hi)
    cap_on = ac < d_max

    def L_lo_at(t, u_hi):
        return a + fl_div(diff * (A + t), R_d) - u_hi

    # 1. Strict clearance on [t0_lo, d_max]
    n_clr = 20
    for idx in range(n_clr):
        tl = t0_lo + fl_div((d_max - t0_lo) * idx, n_clr)
        th = min(d_max, t0_lo + ce_div((d_max - t0_lo) * (idx + 1), n_clr))
        if tl >= th:
            continue
        ul, uh = _side_pair_exact(sp_list, cut, tl, th, z_mode=False)
        if L_lo_at(tl, ul) <= 0 or L_lo_at(th, uh) <= 0:
            return None

    # 2. Gain on [min(t0_lo, ce_div(B, 3)), t0_lo] (sound lower bound!)
    G = 0
    t_g0 = min(t0_lo, ce_div(B, 3))
    if t0_lo > t_g0:
        for idx in range(n_grid):
            tl = t_g0 + fl_div((t0_lo - t_g0) * idx, n_grid)
            th = t_g0 + fl_div((t0_lo - t_g0) * (idx + 1), n_grid)
            if tl >= th:
                continue
            ul, uh = _side_pair_exact(sp_list, cut, tl, th, z_mode=False)
            p = L_lo_at(tl, ul)
            q = L_lo_at(th, uh)
            if p > 0 and q > 0:
                G += _int12_exact(tl, th, p, q)

    # 3. Bernstein-4 prefix ratio check on [t0_lo, ac]
    D = 0
    best_n, best_d = 10000, 1

    def upd_ratio(num, den):
        nonlocal best_n, best_d
        if den <= 0:
            return True
        if num <= 0:
            return False
        if num * best_d < best_n * den:
            best_n, best_d = num, den
        return True

    t_end = ac if cap_on else d_max
    if t_end > t0_lo:
        for idx in range(n_grid):
            tl = t0_lo + fl_div((t_end - t0_lo) * idx, n_grid)
            th = t0_lo + fl_div((t_end - t0_lo) * (idx + 1), n_grid)
            if tl >= th:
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
            Pu = A + tl
            Qu = A + th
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
        wb = (d_max - ac) * (d_max + 3 * ac)
        n_z = 16
        for idx in range(n_z):
            zl = S + fl_div((zm - S) * idx, n_z)
            zh = min(zm, S + ce_div((zm - S) * (idx + 1), n_z))
            if zh <= zl:
                continue
            ul2, uh2 = _side_pair_exact(sp_list, cut, zl, zh, z_mode=True, d_max=d_max, a_cap=ac)
            zfl2 = d_max * zl - (d_max - ac) * S
            zfh2 = d_max * zh - (d_max - ac) * S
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

    s_lo = sqrt_lo(fl_div(best_n * S2, best_d))
    g_lo = max(-12 * S, ce_div(diff * S, R_d) - s_lo + 1)
    if g_lo * R_d > diff * S or g_lo > 12 * S:
        return None
    return g_lo


def direct_pt_any_exact(A, p, B, q, d_max, e_max, a_cap_base, sp_u, cut_u, sp_v, cap_v, n_grid=16):
    """Zero-float exact whole-projection direct convex-layer comparison with optional cut_u and cap_v."""
    if A <= B or B < 0 or A * q <= B * p:
        return False
    R_d = A - B
    diff = q - p
    t0_lo = fl_div(A, 3)
    t0_hi = ce_div(A, 3)
    if d_max <= t0_lo:
        return True
    ac = max(a_cap_base, t0_hi)
    cap_on = ac < d_max
    t_end = ac if cap_on else d_max

    def L_lo(t, u_hi):
        return p + fl_div(diff * (A + t), R_d) - u_hi

    def W_hi(t, v_hi):
        return p + ce_div(diff * (A + t), R_d) + v_hi

    # 1. Strict clearance on [t0_lo, d_max]
    n_clr = 24
    for idx in range(n_clr):
        tl = t0_lo + fl_div((d_max - t0_lo) * idx, n_clr)
        th = min(d_max, t0_lo + ce_div((d_max - t0_lo) * (idx + 1), n_clr))
        if tl >= th:
            continue
        ul, uh = _side_pair_exact(sp_u, cut_u, tl, th, z_mode=False)
        if L_lo(tl, ul) <= 0 or L_lo(th, uh) <= 0:
            return False

    # 2. Gain on [min(t0_lo, ce_div(B, 3)), t0_lo]
    G = 0
    t_g0 = min(t0_lo, ce_div(B, 3))
    if t0_lo > t_g0:
        for idx in range(n_grid):
            tl = t_g0 + fl_div((t0_lo - t_g0) * idx, n_grid)
            th = t_g0 + fl_div((t0_lo - t_g0) * (idx + 1), n_grid)
            if tl >= th:
                continue
            ul, uh = _side_pair_exact(sp_u, cut_u, tl, th, z_mode=False)
            l0 = L_lo(tl, ul)
            l1 = L_lo(th, uh)
            if l0 > 0 and l1 > 0:
                G += _int12_exact(tl, th, l0, l1)

    # 3. Loss on [t0_lo, t_end]
    Loss = 0
    if t_end > t0_lo:
        for idx in range(n_grid):
            tl = t0_lo + fl_div((t_end - t0_lo) * idx, n_grid)
            th = t0_lo + fl_div((t_end - t0_lo) * (idx + 1), n_grid)
            if tl >= th:
                continue
            ul, uh = _side_pair_exact(sp_u, cut_u, tl, th, z_mode=False)
            vl, vh = _side_pair_exact(sp_v, cap_v, tl, th, z_mode=False)
            u0 = L_lo(tl, ul)
            u1 = L_lo(th, uh)
            if u0 < 0 or u1 < 0:
                u0, u1 = 0, 0
            w0 = max(u0, 0, W_hi(tl, vl))
            w1 = max(u1, 0, W_hi(th, vh))
            Loss += _int12_exact(tl, th, w0, w1) - _int12_exact(tl, th, u0, u1)

    if not cap_on:
        return G > Loss

    # 4. Atom check on z in [1, zm]
    zm = cap_zmax_exact(d_max, e_max, ac)
    wb = (d_max - ac) * (d_max + 3 * ac)
    n_z = 16
    for idx in range(n_z):
        zl = S + fl_div((zm - S) * idx, n_z)
        zh = min(zm, S + ce_div((zm - S) * (idx + 1), n_z))
        if zh <= zl:
            continue
        ul2, uh2 = _side_pair_exact(sp_u, cut_u, zl, zh, z_mode=True, d_max=d_max, a_cap=ac)
        vl2, vh2 = _side_pair_exact(sp_v, cap_v, zl, zh, z_mode=True, d_max=d_max, a_cap=ac)
        zfl2 = d_max * zl - (d_max - ac) * S
        zfh2 = d_max * zh - (d_max - ac) * S
        u0 = p * zl + fl_div(diff * (A * zl + zfl2), R_d) - ul2
        u1 = p * zh + fl_div(diff * (A * zh + zfh2), R_d) - uh2
        if u0 < 0 or u1 < 0:
            u0, u1 = 0, 0
        w0 = max(u0, 0, p * zl + ce_div(diff * (A * zl + zfl2), R_d) + vl2)
        w1 = max(u1, 0, p * zh + ce_div(diff * (A * zh + zfh2), R_d) + vh2)
        c_hi = max(w0 * w0 - u0 * u0, w0 * w1 - u0 * u1, w1 * w1 - u1 * u1)
        atom_hi = ce_div(wb * c_hi, S2)
        if G <= Loss + atom_hi:
            return False
    return True


def clipping_side_exact(A, p, rest, d_max, e_max, ac, sp_u, sp_v, g_clip):
    if g_clip < -12 * S or g_clip > 12 * S:
        return False
    cap_v = (A, -p, -g_clip)
    for i, (B, q) in enumerate(rest):
        if g_clip * (A - B) > (q - p) * S:
            continue
        if direct_pt_any_exact(A, p, B, q, d_max, e_max, ac, sp_u, None, sp_v, cap_v):
            return True
        for j, (C, r) in enumerate(rest):
            if j == i or B <= C:
                continue
            if g_clip * (A - C) > (r - p) * S:
                continue
            go = slope_pt_any_exact(B, q, C, r, d_max, e_max, max(ac, ce_div(B, 3)), sp_u)
            if go is None or go * (B - C) > (r - q) * S:
                continue
            if go * (A - B) > (q - p) * S:
                continue
            if direct_pt_any_exact(A, p, B, q, d_max, e_max, ac, sp_u, (B, q, min(go, 12 * S)), sp_v, cap_v):
                return True
    return False


def pack_guaranteed_marks_v2_exact(n_pos, pl, ph, gl, gh, x_lo_q, x_hi_q, y_lo_q, arcs):
    """Exact zero-float 0thomas `Gen.init` / `pack` matching propose_fast_v4:
    Includes two_line_landmarks_exact in rows, exact midpoint cos(h) combos for n=3,4,
    and fine 1/32 j-grid so EVERY guaranteed landmark of C's build_gen_marks is recovered!
    Every returned (x, y) is an exact multiple of GRID_STEP = 768 = 3*256 and strictly proved in proj_{x,y}(K).
    """
    GRID_STEP = 768

    def snap_down(v):
        return (v // GRID_STEP) * GRID_STEP

    orig = two_line_landmarks_exact(arcs, x_lo_q, x_hi_q, y_lo_q)
    if n_pos > 5:
        return orig

    rows = [
        lambda j: j,                                                                # R = (1, 0)
        lambda j: (-j) // 3,                                                        # -R/3
        lambda j: ((j * x_lo_q if j >= 0 else j * x_hi_q) >> 60) + y_lo_q,          # Q
    ]
    for i in sorted(arcs.keys()):
        segs = arcs[i]["segs"]
        def make_arc_row(segs=segs):
            def fn(j):
                if j >= 0:
                    return min(((j * xl) >> 60) + yl for xl, xh, _, yl, _ in segs)
                return min(((j * xh) >> 60) + yl for xl, xh, _, yl, _ in segs)
            return fn
        rows.append(make_arc_row())
    for ox, oy in orig:
        rows.append(lambda j, ox=ox, oy=oy: oy + ((j * ox) >> 60))

    # Exact midpoint-chord combos for n_pos in (3, 4):
    # For every phi in [pl, ph], |phi - pm| <= h_hi => x*cos(pm) + y*sin(pm) >= r_lo * cos(h_hi)!
    if n_pos in (3, 4):
        pm = (pl + ph) // 2
        h_hi = ce_div(ph - pl, 2) + 1
        cp_l, cp_h = cos_iv(pm, pm)
        sp_l, sp_h = sin_iv(pm, pm)
        ch_lo, _ = cos_iv(h_hi, h_hi)
        if sp_l > S // 1000 and ch_lo > 0:
            cl_ph, _ = cos_iv(fl_div(ph, n_pos), ce_div(ph, n_pos))
            cn_lo, _ = iv_pow_nn(max(0, cl_ph), max(0, cl_ph), n_pos)
            cg_lo, _ = cos_iv(gh, gh)
            r_lo = mul_lo(cn_lo, max(0, cg_lo))
            r_eff = mul_lo(r_lo, ch_lo)
            if r_eff > 0:
                def y_at(x_pt):
                    # Exact lower bound on (r_eff - x_pt * cos(pm)) / sin(pm)
                    num = r_eff * S - max(x_pt * cp_l, x_pt * cp_h)
                    return fl_div(num, sp_h if num >= 0 else sp_l)
                yl = y_at(-S // 8)
                yr = y_at(S)
                if yl >= -5 * S and yr >= -5 * S:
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

    # Fine exact /128 j-grid matching propose_fast_v4 lines 451-454!
    js_num = [-768]
    for k in range(-48, -4, 2):
        js_num.append(k * 8)
    for k in range(-32, 81):
        js_num.append(k * 4)
    for k in range(84, 193, 6):
        js_num.append(k * 4)
    js = sorted(set((jn * S) // 128 for jn in js_num))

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

    # Evaluate y_lo on /128 x-grid and greedily pack 4 max-area convex hull marks + orig landmarks!
    xs_grid = []
    ys_grid = []
    min_x = ce_div(-S, 3)
    for xi in range(-35, 128):
        xs = snap_down((xi * S) // 128)
        if xs < min_x or xs >= S:
            continue
        yl_b = min(S, 6 * (S - xs), 2 * S + 6 * xs)
        for j, s in knots:
            v = s - (-((-(j * xs)) >> 60))
            if v < yl_b:
                yl_b = v
        yl_sn = snap_down(yl_b)
        if yl_sn > 0:
            xs_grid.append(xs)
            ys_grid.append(yl_sn)

    # Start with exact R=(1,0) and all two_line_landmarks_exact, plus 0thomas greedy max-area 4-pack!
    keep = set(orig)
    keep.add((snap_down(S), 0))
    nx = len(xs_grid)
    if nx > 0:
        bot = [fl_div(-S, 3)] * nx
        top = [S] * nx
        bv = [0] * nx
        tv = [0] * nx
        for _ in range(5):
            best_sc = 0
            bi = -1
            for i in range(nx):
                sc = (top[i] - xs_grid[i]) * (ys_grid[i] - bv[i]) - (xs_grid[i] - bot[i]) * (tv[i] - ys_grid[i])
                if sc > best_sc:
                    best_sc = sc
                    bi = i
            if bi < 0:
                break
            qx, qy = xs_grid[bi], ys_grid[bi]
            keep.add((qx, qy))
            for i in range(nx):
                if qx < xs_grid[i] and qx > bot[i]:
                    bot[i] = qx; bv[i] = qy
                elif qx > xs_grid[i] and qx < top[i]:
                    top[i] = qx; tv[i] = qy
                elif qx == xs_grid[i]:
                    bot[i] = qx; bv[i] = qy; top[i] = qx; tv[i] = qy
    return sorted(keep)


def prune_upper_hull_exact(marks_xy, m_num):
    """Exact integer upper convex hull filter + boundary mark near sheared X=0 (subset of marks_xy, so 100% sound!)."""
    if len(marks_xy) <= 20:
        return marks_xy
    pts = sorted(set(marks_xy))
    hull = []
    for p in pts:
        while len(hull) >= 2:
            ax, ay = hull[-2]
            bx, by = hull[-1]
            cx, cy = p
            # Pop b if (b-a) x (c-a) >= 0 (b is collinear or below segment a--c)
            if (bx - ax) * (cy - ay) - (by - ay) * (cx - ax) >= 0:
                hull.pop()
            else:
                break
        hull.append(p)
    keep = set(hull)
    # Also keep the first mark with sheared X >= 0 and up to 4 evenly spaced interior marks with X >= 0
    pos_pts = [p for p in pts if p[0] + fl_div(m_num * p[1], 256) >= 0]
    if pos_pts:
        keep.add(pos_pts[0])
        if len(pos_pts) > 4:
            for k in (1, 2, 3):
                keep.add(pos_pts[(k * len(pos_pts)) // 4])
    return sorted(keep)


def try_tau_leaf_exact(marks_xy, m_num, d_max, e_max, a_slot, sp_p, sp_m, has_W, W_ext, wtag,
                       has_W2=False, W_ext2=(0, 0)):
    """Zero-float verification of a single tau leaf using ONLY guaranteed exact integer marks."""
    marks_sub = prune_upper_hull_exact(marks_xy, m_num)
    M = [(x + fl_div(m_num * y, 256), y) if (m_num * y) % 256 == 0 else None for x, y in marks_sub]
    assert all(pt is not None for pt in M), "mark not divisible by 256"

    if m_num < 0 and has_W:
        AW, pW = W_ext[0], -W_ext[1]
        if d_max + e_max + a_slot < AW:
            return True
        acW = max(a_slot, ce_div(AW, 3))
        if direct_pt_any_exact(AW, pW, S, 0, d_max, e_max, acW, sp_p, None, sp_m, None):
            return True
        for B, q in M:
            if B >= S or B < 0 or q <= 0:
                continue
            g = slope_pt_any_exact(S, 0, B, q, d_max, e_max, acW, sp_p)
            if g is None:
                continue
            if g * (AW - S) <= -pW * S:
                if direct_pt_any_exact(AW, pW, S, 0, d_max, e_max, acW, sp_p, (S, 0, min(g, 12 * S)), sp_m, None):
                    return True
        return False

    if d_max + e_max + a_slot < S:
        return True

    wy_best = 0
    for X, y in M:
        if X >= 0 and y > 0:
            v = fl_div(y * S, 3 * S + X)
            if v > wy_best:
                wy_best = v

    def try_primary(up):
        A, p = M[up]
        if d_max + e_max + a_slot < A:
            return True
        ac = max(a_slot, ce_div(A, 3))
        top_pt = []
        bot_pt = []
        for i, (X, y) in enumerate(M):
            if i == up:
                continue
            if 0 <= X < A:
                top_pt.append((X, y))
                bot_pt.append((X, -y))
        if has_W:
            if 0 <= W_ext[0] < A:
                bot_pt.append(W_ext)
        if has_W2 and 0 <= W_ext2[0] < A:
            bot_pt.append(W_ext2)
        if wy_best > 0:
            bot_pt.append((0, wy_best))

        def check_direct():
            acR = max(a_slot, ce_div(S, 3))
            for i, (B, q) in enumerate(M):
                if B >= S or B < 0 or q <= 0:
                    continue
                if direct_pt_any_exact(S, 0, B, q, d_max, e_max, acR, sp_p, None, sp_m, None):
                    return True
                for j, (C, r) in enumerate(M):
                    if j == i or B <= C or C < 0:
                        continue
                    go = slope_pt_any_exact(B, q, C, r, d_max, e_max, max(acR, ce_div(B, 3)), sp_p)
                    if go is None or go * (B - C) > (r - q) * S:
                        continue
                    if go * (S - B) > q * S:
                        continue
                    if direct_pt_any_exact(S, 0, B, q, d_max, e_max, acR, sp_p, (B, q, min(go, 12 * S)), sp_m, None):
                        return True
            if A > S:
                for B, q in top_pt:
                    if direct_pt_any_exact(A, p, B, q, d_max, e_max, ac, sp_p, None, sp_m, None):
                        return True
                for B, q in bot_pt:
                    if direct_pt_any_exact(A, -p, B, q, d_max, e_max, ac, sp_m, None, sp_p, None):
                        return True
            return False

        if wtag == "D":
            if check_direct():
                return True

        tlist = []
        blist = []
        g_min = None
        w_min = None

        for p_pass in (0, 1):
            for i, (B, q) in enumerate(top_pt):
                u_num, u_den = q - p, A - B
                if p_pass == 0:
                    g = slope_pt_any_exact(A, p, B, q, d_max, e_max, ac, sp_p)
                    if g is not None and g * u_den <= u_num * S:
                        tlist.append((g, fl_div(u_num * S, u_den)))
                        if g_min is None or g < g_min:
                            g_min = g
                else:
                    for j, (C, r) in enumerate(top_pt):
                        if j == i or B <= C:
                            continue
                        go = slope_pt_any_exact(B, q, C, r, d_max, e_max, max(ac, ce_div(B, 3)), sp_p)
                        if go is None or go * (B - C) > (r - q) * S:
                            continue
                        if p * S > q * S + go * (B - A):
                            continue
                        gi = slope_pt_any_exact(A, p, B, q, d_max, e_max, ac, sp_p, cut=(B, q, min(go, 12 * S)))
                        if gi is None:
                            continue
                        u_lim = min(fl_div(u_num * S, u_den), fl_div((r - p) * S, A - C))
                        if gi * u_den <= u_num * S and gi * (A - C) <= (r - p) * S:
                            tlist.append((gi, u_lim))
                            if g_min is None or gi < g_min:
                                g_min = gi

            for i, (B, q) in enumerate(bot_pt):
                z_num, z_den = q + p, A - B
                if p_pass == 0:
                    w = slope_pt_any_exact(A, -p, B, q, d_max, e_max, ac, sp_m)
                    if w is not None and w * z_den <= z_num * S:
                        blist.append((w, fl_div(z_num * S, z_den)))
                        if w_min is None or w < w_min:
                            w_min = w
                else:
                    for j, (C, r) in enumerate(bot_pt):
                        if j == i or B <= C:
                            continue
                        go = slope_pt_any_exact(B, q, C, r, d_max, e_max, max(ac, ce_div(B, 3)), sp_m)
                        if go is None or go * (B - C) > (r - q) * S:
                            continue
                        if (-p) * S > q * S + go * (B - A):
                            continue
                        wi = slope_pt_any_exact(A, -p, B, q, d_max, e_max, ac, sp_m, cut=(B, q, min(go, 12 * S)))
                        if wi is None:
                            continue
                        z_lim = min(fl_div(z_num * S, z_den), fl_div((r + p) * S, A - C))
                        if wi * z_den <= z_num * S and wi * (A - C) <= (r + p) * S:
                            blist.append((wi, z_lim))
                            if w_min is None or wi < w_min:
                                w_min = wi

            for g, u in tlist:
                for w, z in blist:
                    if u + z >= 0 and g + w < 0:
                        return True

        if w_min is not None and w_min <= 12 * S:
            if clipping_side_exact(A, p, top_pt, d_max, e_max, ac, sp_p, sp_m, -w_min):
                return True
        if g_min is not None and g_min <= 12 * S:
            if clipping_side_exact(A, -p, bot_pt, d_max, e_max, ac, sp_m, sp_p, -g_min):
                return True

        if wtag != "D":
            if check_direct():
                return True
        return False

    order = sorted(range(len(M)), key=lambda i: M[i][0], reverse=True)
    candidates = [i for i in order if M[i][0] >= S]
    if not candidates:
        candidates = [order[0]]
    for up_idx in candidates:
        if try_primary(up_idx):
            return True
    return False


# ---------------------------------------------------------------------------
# 5. Exact Zero-Float Verification of Full `topic23_before_cert_v1` JSON
# ---------------------------------------------------------------------------

def verify_before_cert_exact(cert):
    t0 = time.time()
    fmt = cert.get("format")
    assert fmt in ("topic23_before_cert_v1", "topic23_near_cert_v1"), f"unknown format {fmt}"
    word = cert["word"]
    tid = int(cert["tid"])
    shifted = int(cert["shifted"])
    al = int(cert["al"])
    ash = int(cert["ash"])
    use_before = int(cert["use_before"])
    use_near = int(cert.get("use_near", 0))
    use_ej = int(cert.get("use_ej", 0))
    extra1_pos = int(cert["extra1_pos"])
    extra1_len = int(cert["extra1_len"])
    extra2_pos = int(cert["extra2_pos"])
    short_extra = int(cert.get("short_extra", 0))
    short_extra2 = int(cert.get("short_extra2", 0))
    j64 = tuple(int(x) for x in cert["j64"])
    assert all(x > 0 for x in j64) and list(j64) == sorted(j64), "bad j64 grid"
    pi_hi_cert = int(cert["pi_hi"])
    g_hi_cert = int(cert["g_hi"])
    assert pi_hi_cert >= PI_HI, f"pi_hi {pi_hi_cert} < PI_HI {PI_HI}"
    g_req = ce_div(13 * S, 10)
    _, c13 = cos_iv(fl_div(13 * S, 10), ce_div(13 * S, 10))
    assert c13 < fl_div(S, 3), "cos(1.3) < 1/3 check failed"
    assert g_hi_cert >= g_req, f"g_hi {g_hi_cert} < 1.3*S"
    if use_before:
        assert shifted == 1, "use_before requires shifted == 1"
    if use_near:
        assert ash >= 1, "use_near requires ash >= 1"
        om_hi_cert = int(cert["om_hi"])
        v_hi_cert = int(cert["v_hi"])
        assert om_hi_cert >= PI2_HI, f"om_hi {om_hi_cert} < PI2_HI {PI2_HI}"
        assert v_hi_cert >= S, f"v_hi {v_hi_cert} < S"
    else:
        om_hi_cert = PI2_HI
        v_hi_cert = S

    h = verify_tree_topology_exact(word, shifted, al, ash, extra1_pos, extra1_len, extra2_pos,
                                   short_extra=short_extra, short_extra2=short_extra2)
    assert cert.get("stages") and int(cert["stages"][-1]["thr_num"]) > int(cert["stages"][-1]["thr_den"]), (
        "Final stage threshold must strictly exceed 1 for contradiction"
    )

    # Exact algebraic/trig bounds: P_1 has x >= 0 (cos^2(pi/2)=0), P_2 has x >= -cos^3(pi/3) = -1/8.
    # For extra machine-checked conservatism using PI_LO, use -cos_reach_hi_exact(2, PI_LO) <= -1/8:
    c2_hi = cos_reach_hi_exact(2, PI_LO)
    assert cos_reach_hi_exact(1, PI_LO) == 0
    assert c2_hi <= ce_div(S, 8) + 1024, f"unexpected c2_hi={c2_hi}"
    x_lbs = {1: 0, 2: -c2_hi}

    total_leaves = 0
    total_tau_leaves = 0
    stage_stats = []

    for st in cert["stages"]:
        n_pos = int(st["n_pos"])
        thr_num = int(st["thr_num"])
        thr_den = int(st["thr_den"])
        treq_num = int(st["t_req_num"])
        treq_den = int(st["t_req_den"])
        thr_lo = fl_div(thr_num * S, thr_den)
        thr_hi = ce_div(thr_num * S, thr_den)
        t_req = fl_div(treq_num * S, treq_den)
        b_long = al - n_pos
        assert b_long >= 1, f"bad n_pos={n_pos} >= al={al}"
        assert verify_t_req_exact(n_pos, al, ash, extra1_pos, extra1_len, extra2_pos, x_lbs, t_req,
                                  short_extra=short_extra, short_extra2=short_extra2), (
            f"t_req={treq_num}/{treq_den} NOT SOUND at n_pos={n_pos}"
        )

        # Verify exhaustive band coverage of y_down / x_T in [0, 3] (pred.yd <= 3 ALWAYS!)
        bands = st["bands"]
        if use_before:
            assert len(bands) >= 1
            assert int(bands[0]["cut"]) <= 0, "first band must cover cut <= 0"
            for idx in range(len(bands) - 1):
                assert int(bands[idx]["high"]) == int(bands[idx + 1]["cut"]), "gap between bands"
            assert int(bands[-1]["high"]) >= 768, "last band must cover up to 3.0 = 768/256"
        else:
            assert len(bands) == 1

        st_leaves = 0
        for bnd in bands:
            band_cut = int(bnd["cut"])
            band_high = int(bnd["high"])

            def verify_box_node(node, pl, ph, gl, gh, wl, wr, vl, vh):
                nonlocal st_leaves, total_leaves, total_tau_leaves
                tag = node[0]
                if tag == "S":
                    axis = int(node[1])
                    mid = int(node[2])
                    if axis == 0:
                        assert pl < mid < ph, f"bad phi split {pl} < {mid} < {ph}"
                        verify_box_node(node[3], pl, mid, gl, gh, wl, wr, vl, vh)
                        verify_box_node(node[4], mid, ph, gl, gh, wl, wr, vl, vh)
                    elif axis == 1:
                        assert gl < mid < gh, f"bad G split {gl} < {mid} < {gh}"
                        verify_box_node(node[3], pl, ph, gl, mid, wl, wr, vl, vh)
                        verify_box_node(node[4], pl, ph, mid, gh, wl, wr, vl, vh)
                    elif axis == 2:
                        assert use_near and wl < mid < wr, f"bad omega split {wl} < {mid} < {wr}"
                        verify_box_node(node[3], pl, ph, gl, gh, wl, mid, vl, vh)
                        verify_box_node(node[4], pl, ph, gl, gh, mid, wr, vl, vh)
                    elif axis == 3:
                        assert use_near and vl < mid < vh, f"bad v split {vl} < {mid} < {vh}"
                        verify_box_node(node[3], pl, ph, gl, gh, wl, wr, vl, mid)
                        verify_box_node(node[4], pl, ph, gl, gh, wl, wr, mid, vh)
                    else:
                        raise AssertionError(f"bad split axis {axis}")
                    return

                st_leaves += 1
                total_leaves += 1
                r_lo, r_hi, x_lo, x_hi, y_lo, y_hi = box_Q_exact(n_pos, pl, ph, gl, gh)
                if tag == "T":
                    assert x_lo >= thr_hi, f"T leaf failed: x_lo={x_lo} < thr_hi={thr_hi}"
                    return
                if tag == "R":
                    benv_r = make_box_env_exact(n_pos, pl, ph, gl, gh, M=4)
                    sup = sup_from_box_law_exact(benv_r, b_long, -S, 0)
                    if sup >= t_req:
                        benv_r = make_box_env_exact(n_pos, pl, ph, gl, gh, M=64)
                        sup = sup_from_box_law_exact(benv_r, b_long, -S, 0)
                    assert sup < t_req, f"R leaf failed: sup={sup} >= t_req={t_req}"
                    return

                arcs = {}
                for i in range(1, n_pos):
                    enc = earlier_arc_exact(n_pos, i, pl, ph, gl, gh, x_lbs[i])
                    if enc is None:
                        assert tag == "A", f"arc empty but tag={tag}"
                        return
                    arcs[i] = enc
                if tag == "A":
                    raise AssertionError("A leaf failed: all arcs nonempty")

                def verify_box_with_M(M_sub):
                    nonlocal total_tau_leaves
                    arcs_use = arcs
                    marks_use = marks_xy
                    if M_sub >= 64 and n_pos > 1:
                        arcs_use = {}
                        for i in range(1, n_pos):
                            enc_f = earlier_arc_exact(n_pos, i, pl, ph, gl, gh, x_lbs[i], M_seg=64)
                            if enc_f is None:
                                return True
                            arcs_use[i] = enc_f
                        if tag == "M":
                            marks_use = pack_guaranteed_marks_v2_exact(n_pos, pl, ph, gl, gh, x_lo, x_hi, y_lo, arcs_use)
                    benv = make_box_env_exact(n_pos, pl, ph, gl, gh, M=M_sub)
                    nenv = make_near_env_exact(wl, wr, vl, vh, M=M_sub) if use_near else None
                    pred = None
                    if use_before:
                        pred = compute_pred_exact(n_pos, al, ash, extra1_pos, extra1_len, extra2_pos,
                                                  benv, arcs_use, j64, nenv=nenv,
                                                  short_extra=short_extra, short_extra2=short_extra2)
                        if band_cut > 0:
                            c_s = (band_cut * S) // 256
                            if pred["yd"] < c_s:
                                return True
                            p_bnd = pred["v_hi"]
                            for i, jk in enumerate(j64):
                                den = S + fl_div(jk * c_s, 64)
                                cand = ce_div(pred["fw"][i] * S, den)
                                if cand < p_bnd:
                                    p_bnd = cand
                            if p_bnd < S:
                                return True
                    if tag == "P":
                        return False

                    d_suf_raw = sup_from_box_law_exact(benv, b_long, -S, -m_s)
                    x2_raw = sup_from_box_law_exact(benv, b_long - 1, -S, -m_s) if b_long >= 1 else d_suf_raw
                    x3_raw = sup_from_box_law_exact(benv, b_long - 2, -S, -m_s) if b_long >= 2 else x2_raw
                    earlier_3 = sup_from_box_law_exact(benv, b_long - 3, -S, -m_s) if b_long >= 3 else 0
                    sho_slots = [near_field_exact(nenv, ash - 1 - r, -m_s) if nenv is not None else sup_from_R_law_exact(ash - r, -S, -m_s) for r in range(ash)]
                    if short_extra >= 2:
                        sho_slots.append(near_field_exact(nenv, short_extra - 1, -m_s) if nenv is not None else sup_from_R_law_exact(short_extra, -S, -m_s))
                    if short_extra2 >= 2:
                        sho_slots.append(near_field_exact(nenv, short_extra2 - 1, -m_s) if nenv is not None else sup_from_R_law_exact(short_extra2, -S, -m_s))
                    d_pre = [min(arc_support_exact(arcs_use[i], -S, -m_s), sup_from_R_law_exact(i, -S, -m_s)) for i in range(1, n_pos)]

                    nm_pt = near_mark_exact(wl, wr, vl, vh, m_num) if use_near else None
                    has_W2 = nm_pt is not None
                    W_ext2 = nm_pt if has_W2 else (0, 0)

                    raw_p = [sup_from_box_law_exact(benv, b_long, -S, (jk * S) // 64 - m_s) for jk in j64]
                    raw_m = [sup_from_box_law_exact(benv, b_long, -S, -(jk * S) // 64 - m_s) for jk in j64]
                    has_twin = (extra1_pos == al - 1 and extra1_len == 1) or (extra2_pos == al - 1)

                    base_p = []
                    base_m = []
                    q1_p, q1_m, q2_p, q2_m = [], [], [], []
                    for k_idx, jk in enumerate(j64):
                        for side in (0, 1):
                            sj = (jk * S) // 64 if side == 0 else -(jk * S) // 64
                            ny = sj - m_s
                            q1 = sup_from_box_law_exact(benv, b_long - 1, -S, ny) if b_long >= 1 else -3 * S
                            q2 = sup_from_box_law_exact(benv, b_long - 2, -S, ny) if b_long >= 2 else -3 * S
                            bs = -3 * S
                            if ash > 0:
                                sh_v = near_field_exact(nenv, ash - 1, ny) if nenv is not None else sup_from_R_law_exact(ash, -S, ny)
                                bs = max(bs, sh_v)
                            if short_extra >= 2:
                                sh_ex = near_field_exact(nenv, short_extra - 1, ny) if nenv is not None else sup_from_R_law_exact(short_extra, -S, ny)
                                bs = max(bs, sh_ex)
                            if short_extra2 >= 2:
                                sh_ex2 = near_field_exact(nenv, short_extra2 - 1, ny) if nenv is not None else sup_from_R_law_exact(short_extra2, -S, ny)
                                bs = max(bs, sh_ex2)
                            for i in range(1, n_pos):
                                bs = max(bs, min(arc_support_exact(arcs_use[i], -S, ny), sup_from_R_law_exact(i, -S, ny)))
                            if side == 0:
                                q1_p.append(q1); q2_p.append(q2); base_p.append(bs)
                            else:
                                q1_m.append(q1); q2_m.append(q2); base_m.append(bs)

                    rest_slots = [sup_from_box_law_exact(benv, b_long - r, -S, -m_s) for r in range(3, b_long + 1)]
                    jb1_ubs = None
                    jb2_ubs = None
                    mix_ubs_cache = {}
                    ej_ubs_cache = {}
                    extra_raw_cache = {}
                    local_tau = [0]

                    def verify_tau_node(tn, tl, th):
                        nonlocal jb1_ubs, jb2_ubs
                        if tn[0] == "TS":
                            mid = int(tn[1])
                            assert tl < mid < th, f"bad tau split {tl} < {mid} < {th}"
                            return verify_tau_node(tn[2], tl, mid) and verify_tau_node(tn[3], mid, th)
                        assert tn[0] == "W", f"bad tau node {tn}"
                        local_tau[0] += 1
                        wtag = tn[1]
                        if tl > d_suf_raw:
                            return True
                        d_suf = min(d_suf_raw, th)
                        th_eff = d_suf
                        x2, x3 = x2_raw, x3_raw
                        if b_long >= 2 and tl > -2 * S:
                            if jb1_ubs is None:
                                jb1_ubs = precompute_joint_axial_ubs_exact(b_long, 1, -S, -m_s, benv)
                            jb1 = eval_joint_axial_from_ubs(jb1_ubs, tl)
                            if b_long >= 3:
                                if jb2_ubs is None:
                                    jb2_ubs = precompute_joint_axial_ubs_exact(b_long, 2, -S, -m_s, benv)
                                jb2 = eval_joint_axial_from_ubs(jb2_ubs, tl)
                                if jb2 is not None:
                                    x3 = min(x3, max(earlier_3, jb2))
                            if jb1 is not None:
                                x2 = min(x2, max(x3, jb1))

                        has_W = False
                        W_ext = (0, 0)
                        T0_0 = -S
                        pred_bound = 3 * S
                        if use_before and pred is not None:
                            yu, yd = pred["yu"], pred["yd"]
                            pred_bound = pred["v_hi"]
                            ny0 = -m_s
                            if band_cut <= 0:
                                t0_v = mul_hi(ny0, yu) - S if ny0 >= 0 else mul_hi(-ny0, yd) - S
                            else:
                                c_s = (band_cut * S) // 256
                                if yd < c_s:
                                    return True
                                for i, jk in enumerate(j64):
                                    den = S + fl_div(jk * c_s, 64)
                                    cand = ce_div(pred["fw"][i] * S, den)
                                    if cand < pred_bound:
                                        pred_bound = cand
                                if pred_bound < S:
                                    return True
                                t0_v = mul_hi(max(0, -ny0), yd) - S
                                W_ext = (S - fl_div(m_num * c_s, 256), c_s)
                                has_W = True
                            high_s = (band_high * S) // 256
                            y0_v = mul_hi(max(S, pred_bound), max(0, mul_hi(-ny0, high_s) - S))
                            T0_0 = t0_v if ny0 > 0 else min(y0_v, t0_v)

                        def run_leaf_tier(do_ej_tier):
                            slots = [d_suf]
                            if b_long >= 1:
                                slots.append(x2)
                            if b_long >= 2:
                                slots.append(x3)
                            slots.extend(rest_slots)
                            slots.extend(sho_slots)
                            slots.extend(d_pre)
                            if use_before:
                                slots.append(T0_0)
                            slots.extend(eval_extras_dir_exact(n_pos, al, extra1_pos, extra1_len, extra2_pos,
                                                               benv, arcs_use, b_long, -m_s, True, d_suf, None, 0,
                                                               tl=tl, m_s=m_s, use_ej=do_ej_tier, ej_cache=ej_ubs_cache, raw_cache=extra_raw_cache))
                            slots.sort(reverse=True)
                            d_max = slots[0]
                            e_max = slots[1] if len(slots) > 1 else -S
                            a_slot = slots[2] if len(slots) > 2 else -S

                            fil_p = apply_terminal_filter_exact(j64, raw_p, tl, th_eff)
                            fil_m = apply_terminal_filter_exact(j64, raw_m, tl, th_eff)
                            twin_p = apply_upper_filter_exact(j64, raw_p, th_eff) if has_twin else None
                            twin_m = apply_upper_filter_exact(j64, raw_m, th_eff) if has_twin else None

                            sp_p_list = []
                            sp_m_list = []
                            high_s = (band_high * S) // 256
                            for k_idx, jk in enumerate(j64):
                                for side in (0, 1):
                                    sj = (jk * S) // 64 if side == 0 else -(jk * S) // 64
                                    ny = sj - m_s
                                    s_val = fil_p[k_idx] if side == 0 else fil_m[k_idx]
                                    if b_long >= 1:
                                        q1 = q1_p[k_idx] if side == 0 else q1_m[k_idx]
                                        if b_long >= 2:
                                            q2 = q2_p[k_idx] if side == 0 else q2_m[k_idx]
                                            if tl > -2 * S:
                                                mkey = (k_idx, side)
                                                if mkey not in mix_ubs_cache:
                                                    mix_ubs_cache[mkey] = precompute_penult_mix_ubs_exact(b_long - 1, sj, m_s, benv)
                                                p_ub = eval_penult_mix_from_ubs(mix_ubs_cache[mkey], tl)
                                            else:
                                                p_ub = None
                                            prev = max(q2, min(q1, p_ub) if p_ub is not None else q1)
                                            if prev > s_val:
                                                s_val = prev
                                        elif q1 > s_val:
                                            s_val = q1
                                    bs = base_p[k_idx] if side == 0 else base_m[k_idx]
                                    if bs > s_val:
                                        s_val = bs
                                    es_l = eval_extras_dir_exact(n_pos, al, extra1_pos, extra1_len, extra2_pos,
                                                                 benv, arcs_use, b_long, ny, True, d_suf,
                                                                 (twin_p if side == 0 else twin_m) if has_twin else None, k_idx,
                                                                 tl=tl, m_s=m_s, use_ej=do_ej_tier, ej_cache=ej_ubs_cache, raw_cache=extra_raw_cache)
                                    for ev in es_l:
                                        if ev > s_val:
                                            s_val = ev
                                    if use_before and pred is not None:
                                        yu, yd = pred["yu"], pred["yd"]
                                        if band_cut <= 0:
                                            t0_v = mul_hi(ny, yu) - S if ny >= 0 else mul_hi(-ny, yd) - S
                                        else:
                                            t0_v = mul_hi(max(0, -ny), yd) - S
                                        y0_v = mul_hi(max(S, pred_bound), max(0, mul_hi(-ny, high_s) - S))
                                        tv = t0_v if ny > 0 else min(y0_v, t0_v)
                                        if tv > s_val:
                                            s_val = tv
                                    if side == 0:
                                        sp_p_list.append((jk, 64, s_val))
                                    else:
                                        sp_m_list.append((jk, 64, s_val))

                            return try_tau_leaf_exact(marks_use, m_num, d_max, e_max, a_slot, sp_p_list, sp_m_list,
                                                      has_W, W_ext, wtag, has_W2=has_W2, W_ext2=W_ext2)

                        if run_leaf_tier(0):
                            return True
                        if use_ej:
                            return run_leaf_tier(1)
                        return False

                    ok_box = verify_tau_node(tau_tree, -3 * S, max(d_suf_raw + S, 4 * S))
                    if ok_box:
                        total_tau_leaves += local_tau[0]
                    return ok_box

                marks_xy = None
                if tag == "P":
                    if not verify_box_with_M(4):
                        assert verify_box_with_M(64), f"P leaf failed at M=64 n={n_pos} band={bnd['bi']}"
                    return

                assert tag == "M", f"unknown leaf tag {tag}"
                m_num = int(node[1])
                m_s = (m_num * S) // 256
                tau_tree = node[2]
                marks_xy = pack_guaranteed_marks_v2_exact(n_pos, pl, ph, gl, gh, x_lo, x_hi, y_lo, arcs)
                if not verify_box_with_M(4):
                    assert verify_box_with_M(64), f"TAU LEAF FAILED (even at M=64) n={n_pos} band={bnd['bi']} m={m_num}"

            verify_box_node(bnd["tree"], 0, pi_hi_cert, 0, g_hi_cert, 0, om_hi_cert, 0, v_hi_cert)

        x_lbs[n_pos] = max(x_lbs.get(n_pos, -2 * S), thr_lo)
        stage_stats.append({
            "n_pos": n_pos, "thr": f"{thr_num}/{thr_den}",
            "t_req": f"{treq_num}/{treq_den}", "bands": len(bands), "leaves": st_leaves
        })
        if thr_num > thr_den:
            return {
                "ok": True,
                "zero_float": True,
                "tid": tid,
                "word": word,
                "h": h,
                "shifted": shifted,
                "al": al,
                "ash": ash,
                "total_leaves": total_leaves,
                "total_tau_leaves": total_tau_leaves,
                "stages": stage_stats,
                "elapsed_s": round(time.time() - t0, 3),
            }
    raise AssertionError("Final threshold did not exceed 1")


def run_tamper_tests(cert):
    """Run 5 adversarial corruptions that MUST all fail verification!"""
    import copy
    tests = []

    # 1. Corrupt word topology (change last char)
    c1 = copy.deepcopy(cert)
    c1["word"] = c1["word"][:-1] + ("1" if c1["word"][-1] != "1" else "2")
    tests.append(("tamper_word", c1))

    # 2. Drop a band (incomplete band coverage)
    c2 = copy.deepcopy(cert)
    c2["stages"][0]["bands"].pop()
    tests.append(("tamper_drop_band", c2))

    # 3. Inflate t_req above 1/3 (unsound t_req)
    c3 = copy.deepcopy(cert)
    c3["stages"][0]["t_req_num"] = 4000
    c3["stages"][0]["t_req_den"] = 10000
    tests.append(("tamper_treq", c3))

    # 4. Corrupt final threshold below 1 (no contradiction)
    c4 = copy.deepcopy(cert)
    c4["stages"][-1]["thr_num"] = 95
    tests.append(("tamper_final_thr", c4))

    # 5. Corrupt a split midpoint out of bounds
    c5 = copy.deepcopy(cert)
    tr = c5["stages"][0]["bands"][0]["tree"]
    if tr[0] == "S":
        tr[2] = "-1"
    tests.append(("tamper_midpoint", c5))

    # 6. If use_near==1, corrupt om_hi below pi/2 (incomplete short-arm angle coverage)
    if int(cert.get("use_near", 0)) == 1:
        c6 = copy.deepcopy(cert)
        c6["om_hi"] = str(int(c6["om_hi"]) // 2)
        tests.append(("tamper_om_hi", c6))

    for name, bad in tests:
        failed = False
        try:
            verify_before_cert_exact(bad)
        except AssertionError:
            failed = True
        assert failed, f"TAMPER TEST {name} UNEXPECTEDLY PASSED!"
    return [name for name, _ in tests]


if __name__ == "__main__":
    ap = argparse.ArgumentParser()
    ap.add_argument("--tamper-test", action="store_true")
    ap.add_argument("certs", nargs="+")
    args = ap.parse_args()
    for path in args.certs:
        with open(path, "rb") as f:
            raw = f.read()
        sha = hashlib.sha256(raw).hexdigest()
        data = json.loads(raw.decode("utf-8"))
        res = verify_before_cert_exact(data)
        res["file"] = os.path.basename(path)
        res["sha256"] = sha
        if args.tamper_test:
            res["tamper_rejected"] = run_tamper_tests(data)
        print(json.dumps(res), flush=True)
