"""Generate exact Gaussian-integer Lean 4.33.1 files WitnessK2.lean and WitnessK3.lean
from search_r2/out_b/exact_rational_d1_k2_k3.json.

All arithmetic for adjugates, matrix products, moments, and L1-Gershgorin negative-control
certificates uses exact arbitrary-precision integers (numpy is only used to pick the rounded
upper-triangular Cholesky factor Rnum with denominator DR = 4096; exact integer dominance
of Delta is asserted before emitting Lean code).
"""
from __future__ import annotations

import json
import sys
from fractions import Fraction
from pathlib import Path
import numpy as np


class QI:
    __slots__ = ("r", "i")
    def __init__(self, r, i=0):
        self.r = Fraction(r) if not isinstance(r, Fraction) else r
        self.i = Fraction(i) if not isinstance(i, Fraction) else i
    def __add__(self, o): return QI(self.r + o.r, self.i + o.i)
    def __sub__(self, o): return QI(self.r - o.r, self.i - o.i)
    def __neg__(self): return QI(-self.r, -self.i)
    def __mul__(self, o): return QI(self.r * o.r - self.i * o.i, self.r * o.i + self.i * o.r)
    def __truediv__(self, o):
        den = o.r * o.r + o.i * o.i
        return QI((self.r * o.r + self.i * o.i) / den, (self.i * o.r - self.r * o.i) / den)
    def conj(self): return QI(self.r, -self.i)
    def __eq__(self, o): return self.r == o.r and self.i == o.i

ZERO, ONE = QI(0), QI(1)


def gi_mul(a, b): return (a[0] * b[0] - a[1] * b[1], a[0] * b[1] + a[1] * b[0])
def gi_add(a, b): return (a[0] + b[0], a[1] + b[1])
def gi_sub(a, b): return (a[0] - b[0], a[1] - b[1])
def gi_conj(a): return (a[0], -a[1])
def gi_smul(n, a): return (n * a[0], n * a[1])
def gi_normsq(a): return a[0] * a[0] + a[1] * a[1]
def gi_l1(a): return abs(a[0]) + abs(a[1])
def gi_sum(xs):
    r, i = 0, 0
    for a in xs:
        r += a[0]
        i += a[1]
    return (r, i)


def qinv_det_int(Pgi):
    """Exact Gaussian-integer (det, adj, W = adj * Q) for a 4x4 GI matrix P."""
    n = 4
    M = [[QI(Pgi[i][j][0], Pgi[i][j][1]) for j in range(n)] +
         [ONE if i == j else ZERO for j in range(n)] for i in range(n)]
    det = ONE
    for col in range(n):
        piv = next(r for r in range(col, n) if M[r][col] != ZERO)
        if piv != col:
            M[col], M[piv] = M[piv], M[col]
            det = -det
        p = M[col][col]
        det = det * p
        M[col] = [x / p for x in M[col]]
        for r in range(n):
            if r != col and M[r][col] != ZERO:
                f = M[r][col]
                M[r] = [M[r][c] - f * M[col][c] for c in range(2 * n)]
    assert det.r.denominator == 1 and det.i.denominator == 1
    d = (int(det.r), int(det.i))
    R = []
    for i in range(n):
        row = []
        for j in range(n):
            z = M[i][n + j] * det
            assert z.r.denominator == 1 and z.i.denominator == 1
            row.append((int(z.r), int(z.i)))
        R.append(row)
    return d, R


def mat4_mul_gi(A, B):
    return [[gi_sum(gi_mul(A[i][k], B[k][j]) for k in range(4)) for j in range(4)] for i in range(4)]


def mat4_conjt_gi(A):
    return [[gi_conj(A[j][i]) for j in range(4)] for i in range(4)]


def mat4_vec_gi(A, v):
    return [gi_sum(gi_mul(A[i][j], v[j]) for j in range(4)) for i in range(4)]


def dot4_gi(u, v):
    return gi_sum(gi_mul(gi_conj(u[i]), v[i]) for i in range(4))


def fmt_gi(a):
    return f"⟨{a[0]}, {a[1]}⟩"


def emit_mat4(name, A):
    lines = [f"def {name} : Fin 4 → Fin 4 → GI"]
    for i in range(4):
        for j in range(4):
            lines.append(f"  | {i}, {j} => {fmt_gi(A[i][j])}")
    return "\n".join(lines)


def emit_vec4(name, v):
    lines = [f"def {name} : Fin 4 → GI"]
    for i in range(4):
        lines.append(f"  | {i} => {fmt_gi(v[i])}")
    return "\n".join(lines)


def emit_mat16_sparse(name, A):
    lines = [f"def {name} : Fin 16 → Fin 16 → GI"]
    for i in range(16):
        for j in range(16):
            if A[i][j] != (0, 0):
                lines.append(f"  | {i}, {j} => {fmt_gi(A[i][j])}")
    lines.append("  | _, _ => 0")
    return "\n".join(lines)


def build_witness(key: str, item: dict, out_path: Path):
    h = int(item["h"])
    k = int(item["k"])
    is_k3 = (k == 3)
    ns = f"Clone2.WitnessK3.{key.upper()}"
    Ks, Rs, Ws, ds, Ps, Qs = [], [], [], [], [], []
    for g in item["gates"]:
        K = [[(int(g["K_real"][i][j]), int(g["K_imag"][i][j])) for j in range(4)] for i in range(4)]
        P = [[gi_add((h, 0) if i == j else (0, 0), K[i][j]) for j in range(4)] for i in range(4)]
        Q = [[gi_sub((h, 0) if i == j else (0, 0), K[i][j]) for j in range(4)] for i in range(4)]
        for i in range(4):
            for j in range(4):
                assert K[i][j] == (-K[j][i][0], K[j][i][1])
        d, R = qinv_det_int(P)
        assert d != (0, 0)
        W = mat4_mul_gi(R, Q)
        # Verify P*R = d*I and P*W = d*Q
        PR = mat4_mul_gi(P, R)
        PW = mat4_mul_gi(P, W)
        for i in range(4):
            for j in range(4):
                assert PR[i][j] == (d if i == j else (0, 0))
                assert PW[i][j] == gi_mul(d, Q[i][j])
        Ks.append(K); Ps.append(P); Qs.append(Q); Rs.append(R); Ws.append(W); ds.append(d)

    Wn, Xn, Yn, Zn = Ws
    d0, d1, d2, d3 = ds
    n0, n1, n2, n3 = [gi_normsq(d) for d in ds]
    N01 = n0 * n1
    N23 = n2 * n3
    DG = N01 * N23

    # Exact 4x4 blocks (numerators)
    B00 = [[gi_sum(gi_mul(gi_conj(Wn[r][2 * (r // 2) + q // 2]),
                          gi_conj(Xn[p][2 * (r % 2) + q % 2])) for r in range(4))
            for p in range(4)] for q in range(4)]
    B01 = [[gi_sum(gi_mul(gi_conj(Wn[p][2 * (r // 2) + q // 2]),
                          gi_conj(Xn[r][2 * (r % 2) + q % 2])) for r in range(4))
            for p in range(4)] for q in range(4)]
    B10 = [[gi_sum(gi_mul(gi_conj(Yn[r][2 * (r % 2) + q // 2]),
                          gi_conj(Zn[p][2 * (r // 2) + q % 2])) for r in range(4))
            for p in range(4)] for q in range(4)]
    B11 = [[gi_sum(gi_mul(gi_conj(Yn[p][2 * (r % 2) + q // 2]),
                          gi_conj(Zn[r][2 * (r // 2) + q % 2])) for r in range(4))
            for p in range(4)] for q in range(4)]
    AY = mat4_mul_gi(mat4_conjt_gi(Wn), Yn)
    CZ = mat4_mul_gi(mat4_conjt_gi(Xn), Zn)
    M23 = [[gi_sum(gi_mul(AY[2 * (r // 2) + q // 2][2 * (r % 2) + p // 2],
                          CZ[2 * (r % 2) + q % 2][2 * (r // 2) + p % 2]) for r in range(4))
            for p in range(4)] for q in range(4)]

    # Endpoint vector v = (v0, v1)
    v0 = [(int(item["v_real"][i]), int(item["v_imag"][i])) for i in range(4)]
    v1 = [(int(item["v_real"][4 + i]), int(item["v_imag"][4 + i])) for i in range(4)]
    assert v0 == v1
    nv2 = sum(gi_normsq(a) for a in v0) + sum(gi_normsq(a) for a in v1)

    # Exact scaled vectors y2, y3, z3, z2, u3
    y2 = [gi_add(mat4_vec_gi(B00, v0)[i], mat4_vec_gi(B01, v1)[i]) for i in range(4)]
    y3 = [gi_add(mat4_vec_gi(B10, v0)[i], mat4_vec_gi(B11, v1)[i]) for i in range(4)]
    z3 = mat4_vec_gi(M23, y3)
    z2 = mat4_vec_gi(mat4_conjt_gi(M23), y2)
    u3 = mat4_vec_gi(M23, z2)

    # Exact integer moments (cleared by powers of N01, N23, DG)
    # y2 has scalar (conj(d0*d1))⁻¹, y3 has scalar (conj(d2*d3))⁻¹
    # z3 has scalar (conj(d0*d1) * N23)⁻¹, z2 has scalar (N01 * conj(d2*d3))⁻¹
    # u3 has scalar (conj(d0*d1) * N01 * N23)⁻¹ = (conj(d0*d1) * DG)⁻¹
    m0_num = N23 * dot4_gi(y2, y2)[0] + N01 * dot4_gi(y3, y3)[0]  # den = DG
    assert dot4_gi(y2, y2)[1] == 0 and dot4_gi(y3, y3)[1] == 0
    m1_num = 2 * dot4_gi(y2, z3)[0]                                # den = DG
    m2_num = N01 * dot4_gi(z3, z3)[0] + N23 * dot4_gi(z2, z2)[0]  # den = DG^2
    assert dot4_gi(z3, z3)[1] == 0 and dot4_gi(z2, z2)[1] == 0
    m3_num = 2 * dot4_gi(z3, u3)[0]                                # den = DG^2

    # Check exact strict inequality at s_lo = 519704/100000, s_hi = 519705/100000!
    s_lo = Fraction(519704, 100000)
    s_hi = Fraction(519705, 100000)
    if not is_k3:
        lhs = (s_hi - 1) * nv2 * (s_hi - 2) * (s_hi + 1) ** 2 * (DG ** 2)
        rhs = (s_lo ** 2 - 3) * m0_num * DG + s_lo * m1_num * DG + m2_num
        assert lhs < rhs, f"{key}: k2 strict check failed: {float(lhs)} vs {float(rhs)}"
        print(f"{key}: k2 exact ratio margin = +{(float(rhs - lhs) / float(nv2 * (s_hi - 2) * (s_hi + 1)**2 * (DG**2))):.6e}")
    else:
        lhs = (s_hi - 1) * nv2 * (s_hi - 2) * (s_hi + 1) ** 2 * (s_hi + 2) * (DG ** 2)
        rhs = ((s_lo ** 3 + 2 * s_lo ** 2 - 3 * s_lo - 8) * m0_num * DG +
               (s_lo ** 2 + 2 * s_lo - 3) * m1_num * DG +
               (s_lo + 2) * m2_num +
               m3_num)
        assert lhs < rhs, f"{key}: k3 strict check failed: {float(lhs)} vs {float(rhs)}"
        print(f"{key}: k3 exact ratio margin = +{(float(rhs - lhs) / float(nv2 * (s_hi - 2) * (s_hi + 1)**2 * (s_hi + 2) * DG**2)):.6e}")

    # Build exact 16x16 Gnum with denominator DG = N01 * N23
    scB0 = gi_smul(N23, gi_mul(d0, d1))
    scB1 = gi_smul(N01, gi_mul(d2, d3))
    scM = gi_mul(gi_mul(d0, d1), gi_mul(gi_conj(d2), gi_conj(d3)))
    Gnum = [[(0, 0)] * 16 for _ in range(16)]
    for i in range(4):
        Gnum[i][4 + i] = (DG, 0)
        Gnum[4 + i][i] = (DG, 0)
        for j in range(4):
            b00 = gi_mul(scB0, B00[i][j])
            b01 = gi_mul(scB0, B01[i][j])
            b10 = gi_mul(scB1, B10[i][j])
            b11 = gi_mul(scB1, B11[i][j])
            m = gi_mul(scM, M23[i][j])
            Gnum[8 + i][j] = b00
            Gnum[j][8 + i] = gi_conj(b00)
            Gnum[8 + i][4 + j] = b01
            Gnum[4 + j][8 + i] = gi_conj(b01)
            Gnum[12 + i][j] = b10
            Gnum[j][12 + i] = gi_conj(b10)
            Gnum[12 + i][4 + j] = b11
            Gnum[4 + j][12 + i] = gi_conj(b11)
            Gnum[8 + i][12 + j] = m
            Gnum[12 + j][8 + i] = gi_conj(m)
    for i in range(16):
        for j in range(16):
            assert Gnum[i][j] == gi_conj(Gnum[j][i])

    # Build rounded upper-triangular Cholesky factor Rnum (DR = 4096) for sNum/sDen = 5197/1000
    sNum, sDen, DR = 5197, 1000, 4096
    G_np = np.array([[Gnum[i][j][0] / DG + 1j * (Gnum[i][j][1] / DG) for j in range(16)] for i in range(16)], dtype=complex)
    A_np = (sNum / sDen) * np.eye(16) - G_np
    A_np = 0.5 * (A_np + A_np.conj().T)
    R_np = np.linalg.cholesky(A_np - 0.006 * np.eye(16)).conj().T
    Rnum = [[(int(round(R_np[i, j].real * DR)), int(round(R_np[i, j].imag * DR))) if i <= j else (0, 0)
             for j in range(16)] for i in range(16)]
    # Exact integer L1 diagonal-dominance verification of Delta!
    RhR = [[gi_sum(gi_mul(gi_conj(Rnum[t][i]), Rnum[t][j]) for t in range(16))
            for j in range(16)] for i in range(16)]
    min_margin = None
    for i in range(16):
        diag = 0
        off = 0
        for j in range(16):
            t1 = gi_sub((sNum * DG, 0) if i == j else (0, 0), gi_smul(sDen, Gnum[i][j]))
            del_ij = gi_sub(gi_smul(DR * DR, t1), gi_smul(sDen * DG, RhR[i][j]))
            if i == j:
                assert del_ij[1] == 0
                diag = del_ij[0]
            else:
                off += gi_l1(del_ij)
        margin = diag - off
        assert margin >= 0, f"{key}: L1 DD failed at row {i}: {margin}"
        min_margin = margin if min_margin is None else min(min_margin, margin)
    print(f"{key}: exact integer L1 DD PASSED (min_margin / scale = +{min_margin / (sDen * DG * DR * DR):.6e})")

    # Emit Lean file
    out = []
    out.append("import witness_k3.Cayley")
    out.append("")
    out.append(f"/-!\n# Exact Gaussian-Rational `d = (1, 1)` Obstruction Witness for Degree `k = {k}` (`h = {h}`)\n")
    out.append(f"Auto-generated from `search_r2/out_b/exact_rational_d1_k2_k3.json` by `witness_k3/gen_witness.py`.\n-/")
    out.append("")
    out.append(f"namespace {ns}")
    out.append("open Matrix Set Polynomial")
    out.append("open Clone2.Duality Clone2.Normal Clone2.Physical Clone2.WitnessK3")
    out.append("open scoped ComplexOrder MatrixOrder BigOperators InnerProductSpace")
    out.append("")
    out.append("set_option maxHeartbeats 2000000")
    out.append("set_option maxRecDepth 8000")
    out.append("")
    out.append(f"def hScale : ℤ := {h}")
    for nm, val in [("d0", d0), ("d1", d1), ("d2", d2), ("d3", d3)]:
        out.append(f"def {nm} : GI := {fmt_gi(val)}")
    out.append("")
    for nm, mat in [("K0", Ks[0]), ("K1", Ks[1]), ("K2", Ks[2]), ("K3", Ks[3]),
                    ("R0", Rs[0]), ("R1", Rs[1]), ("R2", Rs[2]), ("R3", Rs[3]),
                    ("Wn", Wn), ("Xn", Xn), ("Yn", Yn), ("Zn", Zn),
                    ("B00n", B00), ("B01n", B01), ("B10n", B10), ("B11n", B11),
                    ("AYn", AY), ("CZn", CZ), ("M23n", M23)]:
        out.append(emit_mat4(nm, mat))
        out.append("")
    out.append(emit_vec4("v0gi", v0))
    out.append("")
    out.append(emit_vec4("y2gi", y2))
    out.append("")
    out.append(emit_vec4("y3gi", y3))
    out.append("")
    out.append(emit_vec4("z3gi", z3))
    out.append("")
    out.append(emit_vec4("z2gi", z2))
    out.append("")
    if is_k3:
        out.append(emit_vec4("u3gi", u3))
        out.append("")
    out.append(emit_mat16_sparse("Rchol", Rnum))
    out.append("")
    out.append(f"def normV2Int : ℤ := {nv2}")
    out.append(f"def N01Int : ℤ := {N01}")
    out.append(f"def N23Int : ℤ := {N23}")
    out.append(f"def DGInt : ℤ := {DG}")
    out.append(f"def m0Int : ℤ := {m0_num}")
    out.append(f"def m1Int : ℤ := {m1_num}")
    out.append(f"def m2Int : ℤ := {m2_num}")
    if is_k3:
        out.append(f"def m3Int : ℤ := {m3_num}")
    out.append("")
    # Definitions of Pgi, Qgi helper
    out.append("private def Pgi (K : Fin 4 → Fin 4 → GI) : Fin 4 → Fin 4 → GI :=")
    out.append("  fun i j => (if i = j then GI.ofInt hScale else 0) + K i j")
    out.append("private def Qgi (K : Fin 4 → Fin 4 → GI) : Fin 4 → Fin 4 → GI :=")
    out.append("  fun i j => (if i = j then GI.ofInt hScale else 0) - K i j")
    out.append("")
    # Kernel-decided integer identities
    out.append("private theorem hskew_all : (∀ i j : Fin 4, K0 i j = -(GI.conj (K0 j i))) ∧")
    out.append("    (∀ i j : Fin 4, K1 i j = -(GI.conj (K1 j i))) ∧")
    out.append("    (∀ i j : Fin 4, K2 i j = -(GI.conj (K2 j i))) ∧")
    out.append("    (∀ i j : Fin 4, K3 i j = -(GI.conj (K3 j i))) := by decide +kernel")
    out.append("")
    out.append("private theorem hd_ne : d0 ≠ 0 ∧ d1 ≠ 0 ∧ d2 ≠ 0 ∧ d3 ≠ 0 := by decide +kernel")
    out.append("")
    out.append("private theorem hinv_0 : GI.mat4Mul (Pgi K0) R0 = GI.mat4Scale d0 GI.mat4Id := by")
    out.append("  funext i j; revert i j; decide +kernel")
    out.append("private theorem hinv_1 : GI.mat4Mul (Pgi K1) R1 = GI.mat4Scale d1 GI.mat4Id := by")
    out.append("  funext i j; revert i j; decide +kernel")
    out.append("private theorem hinv_2 : GI.mat4Mul (Pgi K2) R2 = GI.mat4Scale d2 GI.mat4Id := by")
    out.append("  funext i j; revert i j; decide +kernel")
    out.append("private theorem hinv_3 : GI.mat4Mul (Pgi K3) R3 = GI.mat4Scale d3 GI.mat4Id := by")
    out.append("  funext i j; revert i j; decide +kernel")
    out.append("")
    out.append("private theorem hW_0 : GI.mat4Mul (Pgi K0) Wn = GI.mat4Scale d0 (Qgi K0) := by")
    out.append("  funext i j; revert i j; decide +kernel")
    out.append("private theorem hW_1 : GI.mat4Mul (Pgi K1) Xn = GI.mat4Scale d1 (Qgi K1) := by")
    out.append("  funext i j; revert i j; decide +kernel")
    out.append("private theorem hW_2 : GI.mat4Mul (Pgi K2) Yn = GI.mat4Scale d2 (Qgi K2) := by")
    out.append("  funext i j; revert i j; decide +kernel")
    out.append("private theorem hW_3 : GI.mat4Mul (Pgi K3) Zn = GI.mat4Scale d3 (Qgi K3) := by")
    out.append("  funext i j; revert i j; decide +kernel")
    out.append("")
    out.append("private theorem hB00_gi : ∀ q p : Fin 4, B00n q p =")
    out.append("    GI.sum4 (fun r => GI.conj (Wn r ⟨2 * (r.val / 2) + q.val / 2, by omega⟩) *")
    out.append("      GI.conj (Xn p ⟨2 * (r.val % 2) + q.val % 2, by omega⟩)) := by decide +kernel")
    out.append("private theorem hB01_gi : ∀ q p : Fin 4, B01n q p =")
    out.append("    GI.sum4 (fun r => GI.conj (Wn p ⟨2 * (r.val / 2) + q.val / 2, by omega⟩) *")
    out.append("      GI.conj (Xn r ⟨2 * (r.val % 2) + q.val % 2, by omega⟩)) := by decide +kernel")
    out.append("private theorem hB10_gi : ∀ q p : Fin 4, B10n q p =")
    out.append("    GI.sum4 (fun r => GI.conj (Yn r ⟨2 * (r.val % 2) + q.val / 2, by omega⟩) *")
    out.append("      GI.conj (Zn p ⟨2 * (r.val / 2) + q.val % 2, by omega⟩)) := by decide +kernel")
    out.append("private theorem hB11_gi : ∀ q p : Fin 4, B11n q p =")
    out.append("    GI.sum4 (fun r => GI.conj (Yn p ⟨2 * (r.val % 2) + q.val / 2, by omega⟩) *")
    out.append("      GI.conj (Zn r ⟨2 * (r.val / 2) + q.val % 2, by omega⟩)) := by decide +kernel")
    out.append("private theorem hAY_gi : AYn = GI.mat4Mul (GI.mat4ConjT Wn) Yn := by")
    out.append("  funext i j; revert i j; decide +kernel")
    out.append("private theorem hCZ_gi : CZn = GI.mat4Mul (GI.mat4ConjT Xn) Zn := by")
    out.append("  funext i j; revert i j; decide +kernel")
    out.append("private theorem hM23_gi : ∀ q p : Fin 4, M23n q p =")
    out.append("    GI.sum4 (fun r => AYn ⟨2 * (r.val / 2) + q.val / 2, by omega⟩")
    out.append("        ⟨2 * (r.val % 2) + p.val / 2, by omega⟩ *")
    out.append("      CZn ⟨2 * (r.val % 2) + q.val % 2, by omega⟩")
    out.append("        ⟨2 * (r.val / 2) + p.val % 2, by omega⟩) := by decide +kernel")
    out.append("")
    out.append("private theorem hy2_gi : ∀ i : Fin 4, y2gi i = GI.mat4Vec B00n v0gi i + GI.mat4Vec B01n v0gi i := by")
    out.append("  decide +kernel")
    out.append("private theorem hy3_gi : ∀ i : Fin 4, y3gi i = GI.mat4Vec B10n v0gi i + GI.mat4Vec B11n v0gi i := by")
    out.append("  decide +kernel")
    out.append("private theorem hz3_gi : z3gi = GI.mat4Vec M23n y3gi := by funext i; revert i; decide +kernel")
    out.append("private theorem hz2_gi : z2gi = GI.mat4Vec (GI.mat4ConjT M23n) y2gi := by funext i; revert i; decide +kernel")
    if is_k3:
        out.append("private theorem hu3_gi : u3gi = GI.mat4Vec M23n z2gi := by funext i; revert i; decide +kernel")
    out.append("")
    out.append("private theorem hnorm_gi : 2 * (GI.dot4 v0gi v0gi).re = normV2Int := by decide +kernel")
    out.append("private theorem hN_gi : d0.normSq * d1.normSq = N01Int ∧ d2.normSq * d3.normSq = N23Int ∧")
    out.append("    N01Int * N23Int = DGInt := by decide +kernel")
    out.append("private theorem hm0_gi : N23Int * (GI.dot4 y2gi y2gi).re + N01Int * (GI.dot4 y3gi y3gi).re = m0Int := by")
    out.append("  decide +kernel")
    out.append("private theorem hm1_gi : 2 * (GI.dot4 y2gi z3gi).re = m1Int := by decide +kernel")
    out.append("private theorem hm2_gi : N01Int * (GI.dot4 z3gi z3gi).re + N23Int * (GI.dot4 z2gi z2gi).re = m2Int := by")
    out.append("  decide +kernel")
    if is_k3:
        out.append("private theorem hm3_gi : 2 * (GI.dot4 z3gi u3gi).re = m3Int := by decide +kernel")
    out.append("")
    # Gnum definition in Lean
    out.append("def Gnum : Fin 16 → Fin 16 → GI := fun i j =>")
    out.append("  let scB0 := GI.smulInt N23Int (d0 * d1)")
    out.append("  let scB1 := GI.smulInt N01Int (d2 * d3)")
    out.append("  let scM  := (d0 * d1) * (GI.conj d2 * GI.conj d3)")
    out.append("  if hi1 : i.val < 4 then")
    out.append("    if hj1 : 4 ≤ j.val ∧ j.val < 8 then if i.val = j.val - 4 then GI.ofInt DGInt else 0")
    out.append("    else if hj2 : 8 ≤ j.val ∧ j.val < 12 then GI.conj (scB0 * B00n ⟨j.val - 8, by omega⟩ ⟨i.val, hi1⟩)")
    out.append("    else if hj3 : 12 ≤ j.val then GI.conj (scB1 * B10n ⟨j.val - 12, by omega⟩ ⟨i.val, hi1⟩)")
    out.append("    else 0")
    out.append("  else if hi2 : i.val < 8 then")
    out.append("    if hj0 : j.val < 4 then if i.val - 4 = j.val then GI.ofInt DGInt else 0")
    out.append("    else if hj2 : 8 ≤ j.val ∧ j.val < 12 then GI.conj (scB0 * B01n ⟨j.val - 8, by omega⟩ ⟨i.val - 4, by omega⟩)")
    out.append("    else if hj3 : 12 ≤ j.val then GI.conj (scB1 * B11n ⟨j.val - 12, by omega⟩ ⟨i.val - 4, by omega⟩)")
    out.append("    else 0")
    out.append("  else if hi3 : i.val < 12 then")
    out.append("    if hj0 : j.val < 4 then scB0 * B00n ⟨i.val - 8, by omega⟩ ⟨j.val, hj0⟩")
    out.append("    else if hj1 : j.val < 8 then scB0 * B01n ⟨i.val - 8, by omega⟩ ⟨j.val - 4, by omega⟩")
    out.append("    else if hj3 : 12 ≤ j.val then scM * M23n ⟨i.val - 8, by omega⟩ ⟨j.val - 12, by omega⟩")
    out.append("    else 0")
    out.append("  else")
    out.append("    if hj0 : j.val < 4 then scB1 * B10n ⟨i.val - 12, by omega⟩ ⟨j.val, hj0⟩")
    out.append("    else if hj1 : j.val < 8 then scB1 * B11n ⟨i.val - 12, by omega⟩ ⟨j.val - 4, by omega⟩")
    out.append("    else if hj2 : 8 ≤ j.val ∧ j.val < 12 then GI.conj (scM * M23n ⟨j.val - 8, by omega⟩ ⟨i.val - 12, by omega⟩)")
    out.append("    else 0")
    out.append("")
    out.append("private theorem hGnum_herm : ∀ i j : Fin 16, Gnum i j = GI.conj (Gnum j i) := by decide +kernel")
    out.append("")
    out.append("private theorem hGnum_dd : ∀ i : Fin 16,")
    out.append("    let Delta : Fin 16 → Fin 16 → GI := fun a b =>")
    out.append("      GI.smulInt (4096 * 4096) ((if a = b then GI.ofInt (5197 * DGInt) else 0) -")
    out.append("        GI.smulInt 1000 (Gnum a b)) -")
    out.append("      GI.smulInt (1000 * DGInt) (GI.mat16Mul (GI.mat16ConjT Rchol) Rchol a b)")
    out.append("    GI.sum16Int (fun j => if j = i then 0 else GI.l1 (Delta i j)) ≤ (Delta i i).re := by")
    out.append("  decide +kernel")
    out.append("")
    # Definitions of W, X, Y, Z, stratU, stratV, vVec
    out.append("noncomputable def Wmat : Matrix (Fin 4) (Fin 4) ℂ := (GI.toC d0)⁻¹ • GI.mat4ToC Wn")
    out.append("noncomputable def Xmat : Matrix (Fin 4) (Fin 4) ℂ := (GI.toC d1)⁻¹ • GI.mat4ToC Xn")
    out.append("noncomputable def Ymat : Matrix (Fin 4) (Fin 4) ℂ := (GI.toC d2)⁻¹ • GI.mat4ToC Yn")
    out.append("noncomputable def Zmat : Matrix (Fin 4) (Fin 4) ℂ := (GI.toC d3)⁻¹ • GI.mat4ToC Zn")
    out.append("")
    out.append("theorem Wmat_unitary : Wmat ∈ Matrix.unitaryGroup (Fin 4) ℂ :=")
    out.append("  cayley_unitary_of_int hScale K0 R0 Wn d0 hskew_all.1 hd_ne.1 hinv_0 hW_0")
    out.append("theorem Xmat_unitary : Xmat ∈ Matrix.unitaryGroup (Fin 4) ℂ :=")
    out.append("  cayley_unitary_of_int hScale K1 R1 Xn d1 hskew_all.2.1 hd_ne.2.1 hinv_1 hW_1")
    out.append("theorem Ymat_unitary : Ymat ∈ Matrix.unitaryGroup (Fin 4) ℂ :=")
    out.append("  cayley_unitary_of_int hScale K2 R2 Yn d2 hskew_all.2.2.1 hd_ne.2.2.1 hinv_2 hW_2")
    out.append("theorem Zmat_unitary : Zmat ∈ Matrix.unitaryGroup (Fin 4) ℂ :=")
    out.append("  cayley_unitary_of_int hScale K3 R3 Zn d3 hskew_all.2.2.2 hd_ne.2.2.2 hinv_3 hW_3")
    out.append("")
    out.append("noncomputable def Ustrat : Challenge → Matrix (Reg 1) (Reg 1) ℂ := stratU Wmat Xmat Ymat Zmat")
    out.append("noncomputable def Vstrat : Challenge → Matrix (Reg 1) (Reg 1) ℂ := stratV Wmat Xmat Ymat Zmat")
    out.append("")
    out.append("theorem Ustrat_unitary : ∀ x, Ustrat x ∈ Matrix.unitaryGroup (Reg 1) ℂ :=")
    out.append("  stratU_unitary Wmat_unitary Ymat_unitary")
    out.append("theorem Vstrat_unitary : ∀ x, Vstrat x ∈ Matrix.unitaryGroup (Reg 1) ℂ :=")
    out.append("  stratV_unitary Xmat_unitary Zmat_unitary")
    out.append("")
    out.append("noncomputable def vVec : EndSpace 1 1 := WithLp.toLp 2 fun t => match t with")
    out.append("  | .inl f => GI.toC (v0gi (fin4EquivFree1.symm f))")
    out.append("  | .inr f => GI.toC (v0gi (fin4EquivFree1.symm f))")
    out.append("")
    # Bridge theorems for B00..B11, M23, norm_v2, e0, moments, Gmat
    out.append("""private theorem hB00_eq (q p : Fin 4) :
    ((Cmat Ustrat Vstrat (0, 1))ᴴ * Cmat Ustrat Vstrat (0, 0))
      (fin4EquivFree1 q) (fin4EquivFree1 p) =
    (star (GI.toC d0 * GI.toC d1))⁻¹ * GI.toC (B00n q p) := by
  rw [show Ustrat = stratU Wmat Xmat Ymat Zmat from rfl,
      show Vstrat = stratV Wmat Xmat Ymat Zmat from rfl,
      block_B00_eq, hB00_gi q p, GI.toC_sum4, Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  simp only [Wmat, Xmat, Matrix.smul_apply, smul_eq_mul, GI.mat4ToC, star_mul', star_inv₀,
    GI.toC_mul, GI.toC_conj, _root_.mul_inv_rev, pair4]
  ring

private theorem hB01_eq (q p : Fin 4) :
    ((Cmat Ustrat Vstrat (0, 1))ᴴ * Cmat Ustrat Vstrat (1, 1))
      (fin4EquivFree1 q) (fin4EquivFree1 p) =
    (star (GI.toC d0 * GI.toC d1))⁻¹ * GI.toC (B01n q p) := by
  rw [show Ustrat = stratU Wmat Xmat Ymat Zmat from rfl,
      show Vstrat = stratV Wmat Xmat Ymat Zmat from rfl,
      block_B01_eq, hB01_gi q p, GI.toC_sum4, Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  simp only [Wmat, Xmat, Matrix.smul_apply, smul_eq_mul, GI.mat4ToC, star_mul', star_inv₀,
    GI.toC_mul, GI.toC_conj, _root_.mul_inv_rev, pair4]
  ring

private theorem hB10_eq (q p : Fin 4) :
    ((Cmat Ustrat Vstrat (1, 0))ᴴ * Cmat Ustrat Vstrat (0, 0))
      (fin4EquivFree1 q) (fin4EquivFree1 p) =
    (star (GI.toC d2 * GI.toC d3))⁻¹ * GI.toC (B10n q p) := by
  rw [show Ustrat = stratU Wmat Xmat Ymat Zmat from rfl,
      show Vstrat = stratV Wmat Xmat Ymat Zmat from rfl,
      block_B10_eq, hB10_gi q p, GI.toC_sum4, Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  simp only [Ymat, Zmat, Matrix.smul_apply, smul_eq_mul, GI.mat4ToC, star_mul', star_inv₀,
    GI.toC_mul, GI.toC_conj, _root_.mul_inv_rev, pair4]
  ring

private theorem hB11_eq (q p : Fin 4) :
    ((Cmat Ustrat Vstrat (1, 0))ᴴ * Cmat Ustrat Vstrat (1, 1))
      (fin4EquivFree1 q) (fin4EquivFree1 p) =
    (star (GI.toC d2 * GI.toC d3))⁻¹ * GI.toC (B11n q p) := by
  rw [show Ustrat = stratU Wmat Xmat Ymat Zmat from rfl,
      show Vstrat = stratV Wmat Xmat Ymat Zmat from rfl,
      block_B11_eq, hB11_gi q p, GI.toC_sum4, Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  simp only [Ymat, Zmat, Matrix.smul_apply, smul_eq_mul, GI.mat4ToC, star_mul', star_inv₀,
    GI.toC_mul, GI.toC_conj, _root_.mul_inv_rev, pair4]
  ring

private theorem hM23_eq (q p : Fin 4) :
    ((Cmat Ustrat Vstrat (0, 1))ᴴ * Cmat Ustrat Vstrat (1, 0))
      (fin4EquivFree1 q) (fin4EquivFree1 p) =
    (star (GI.toC d0 * GI.toC d1) * (GI.toC d2 * GI.toC d3))⁻¹ * GI.toC (M23n q p) := by
  have hWY : Wmatᴴ * Ymat = (star (GI.toC d0) * GI.toC d2)⁻¹ • GI.mat4ToC AYn := by
    rw [hAY_gi, GI.mat4ToC_mul, GI.mat4ToC_conjT]
    simp only [Wmat, Ymat, conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      star_inv₀, _root_.mul_inv_rev]
  have hXZ : Xmatᴴ * Zmat = (star (GI.toC d1) * GI.toC d3)⁻¹ • GI.mat4ToC CZn := by
    rw [hCZ_gi, GI.mat4ToC_mul, GI.mat4ToC_conjT]
    simp only [Xmat, Zmat, conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      star_inv₀, _root_.mul_inv_rev]
  rw [show Ustrat = stratU Wmat Xmat Ymat Zmat from rfl,
      show Vstrat = stratV Wmat Xmat Ymat Zmat from rfl,
      block_M23_eq, hWY, hXZ, hM23_gi q p, GI.toC_sum4, Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  simp only [Matrix.smul_apply, smul_eq_mul, GI.mat4ToC, GI.toC_mul, star_mul', _root_.mul_inv_rev, pair4]
  ring

private theorem hE01_eq (q p : Fin 4) :
    ((Cmat Ustrat Vstrat (0, 0))ᴴ * Cmat Ustrat Vstrat (1, 1))
      (fin4EquivFree1 q) (fin4EquivFree1 p) =
    if q = p then 1 else 0 :=
  block_E01_eq Wmat Xmat Ymat Zmat q p

private theorem hE10_eq (q p : Fin 4) :
    ((Cmat Ustrat Vstrat (1, 1))ᴴ * Cmat Ustrat Vstrat (0, 0))
      (fin4EquivFree1 q) (fin4EquivFree1 p) =
    if q = p then 1 else 0 := by
  have h := congrArg star (hE01_eq p q)
  have hl : star (((Cmat Ustrat Vstrat (0, 0))ᴴ * Cmat Ustrat Vstrat (1, 1))
      (fin4EquivFree1 p) (fin4EquivFree1 q)) =
      ((Cmat Ustrat Vstrat (1, 1))ᴴ * Cmat Ustrat Vstrat (0, 0))
        (fin4EquivFree1 q) (fin4EquivFree1 p) := by
    rw [← conjTranspose_apply, conjTranspose_mul, conjTranspose_conjTranspose]
  rw [hl] at h
  by_cases hqp : q = p
  · subst hqp; simpa using h
  · have hpq : p ≠ q := Ne.symm hqp
    simpa [hqp, hpq] using h

private theorem hM32_eq (q p : Fin 4) :
    ((Cmat Ustrat Vstrat (1, 0))ᴴ * Cmat Ustrat Vstrat (0, 1))
      (fin4EquivFree1 q) (fin4EquivFree1 p) =
    (GI.toC d0 * GI.toC d1 * star (GI.toC d2 * GI.toC d3))⁻¹ * GI.toC (GI.mat4ConjT M23n q p) := by
  have h := congrArg star (hM23_eq p q)
  have hl : star (((Cmat Ustrat Vstrat (0, 1))ᴴ * Cmat Ustrat Vstrat (1, 0))
      (fin4EquivFree1 p) (fin4EquivFree1 q)) =
      ((Cmat Ustrat Vstrat (1, 0))ᴴ * Cmat Ustrat Vstrat (0, 1))
        (fin4EquivFree1 q) (fin4EquivFree1 p) := by
    rw [← conjTranspose_apply, conjTranspose_mul, conjTranspose_conjTranspose]
  rw [hl] at h
  simpa [GI.mat4ConjT, GI.toC_conj, star_mul', star_inv₀, star_star, mul_comm, mul_left_comm,
    mul_assoc] using h

private theorem hN01_eq_C :
    (GI.toC d0 * GI.toC d1) * star (GI.toC d0 * GI.toC d1) = (N01Int : ℂ) := by
  have h := congrArg (fun z : ℤ => (z : ℂ)) hN_gi.1
  simp only [Int.cast_mul] at h
  rw [← h, ← GI.toC_mul_conj d0, ← GI.toC_mul_conj d1]
  simp only [star_mul', star_intCast]; ring

private theorem hN23_eq_C :
    (GI.toC d2 * GI.toC d3) * star (GI.toC d2 * GI.toC d3) = (N23Int : ℂ) := by
  have h := congrArg (fun z : ℤ => (z : ℂ)) hN_gi.2.1
  simp only [Int.cast_mul] at h
  rw [← h, ← GI.toC_mul_conj d2, ← GI.toC_mul_conj d3]
  simp only [star_mul', star_intCast]; ring

private theorem hDG_eq_C : (N01Int : ℂ) * (N23Int : ℂ) = (DGInt : ℂ) := by
  have := congrArg (fun z : ℤ => (z : ℂ)) hN_gi.2.2
  simpa [Int.cast_mul] using this

private theorem hnorm_vVec : ‖vVec‖ ^ 2 = (normV2Int : ℝ) := by
  have h1 : ⟪vVec, vVec⟫_ℂ = ((2 * (GI.dot4 v0gi v0gi).re : ℤ) : ℂ) := by
    simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fintype.sum_sum_type, Pi.star_apply, vVec]
    have hs : ∀ f : FreeIdx 1 1,
        star (GI.toC (v0gi (fin4EquivFree1.symm f))) * GI.toC (v0gi (fin4EquivFree1.symm f)) =
        star (GI.toC (v0gi (fin4EquivFree1.symm f))) * GI.toC (v0gi (fin4EquivFree1.symm f)) := fun _ => rfl
    have hsum : (∑ f : FreeIdx 1 1,
        GI.toC (v0gi (fin4EquivFree1.symm f)) * star (GI.toC (v0gi (fin4EquivFree1.symm f)))) =
        GI.toC (GI.dot4 v0gi v0gi) := by
      rw [GI.dot4_toC]
      refine (Equiv.sum_comp fin4EquivFree1.symm
        (fun i => GI.toC (v0gi i) * star (GI.toC (v0gi i)))).trans ?_
      exact Finset.sum_congr rfl fun i _ => mul_comm _ _
    have hre : (GI.dot4 v0gi v0gi).im = 0 := by decide +kernel
    rw [hsum, show GI.toC (GI.dot4 v0gi v0gi) = ((GI.dot4 v0gi v0gi).re : ℂ) from
      Complex.ext rfl (by simp [GI.toC_im, hre])]
    push_cast; ring
  have h2 := congrArg Complex.re h1
  rw [re_inner_self_eq_norm_sq, hnorm_gi] at h2
  simpa using h2

private theorem hvVec_ne : ‖vVec‖ ≠ 0 := by
  intro h
  have h1 := hnorm_vVec
  rw [h] at h1
  have hpos : (0 : ℤ) < normV2Int := by decide +kernel
  have : (0 : ℝ) < (normV2Int : ℝ) := by exact_mod_cast hpos
  linarith

private theorem he0_vVec : (⟪vVec, (Emat Ustrat Vstrat).toEuclideanLin vVec⟫_ℂ).re = ‖vVec‖ ^ 2 := by
  have hEv : (Emat Ustrat Vstrat).toEuclideanLin vVec = vVec := by
    ext t
    rw [Matrix.toEuclideanLin_apply]
    rcases t with f | f
    · let q := fin4EquivFree1.symm f
      have hf : f = fin4EquivFree1 q := (fin4EquivFree1.apply_symm_apply f).symm
      rw [hf]
      simp only [Emat, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Matrix.fromBlocks_apply₁₁,
        Matrix.fromBlocks_apply₁₂, Matrix.zero_apply, zero_mul, Finset.sum_const_zero, zero_add, vVec]
      rw [show (∑ g : FreeIdx 1 1,
          ((Cmat Ustrat Vstrat (0, 0))ᴴ * Cmat Ustrat Vstrat (1, 1)) (fin4EquivFree1 q) g *
            GI.toC (v0gi (fin4EquivFree1.symm g))) =
          ∑ p : Fin 4,
          ((Cmat Ustrat Vstrat (0, 0))ᴴ * Cmat Ustrat Vstrat (1, 1))
            (fin4EquivFree1 q) (fin4EquivFree1 p) * GI.toC (v0gi p) by
        exact (Equiv.sum_comp fin4EquivFree1 _).symm.trans (by
          refine Finset.sum_congr rfl fun p _ => by simp)]
      simp_rw [hE01_eq]
      simp [Finset.sum_ite_eq]
    · let q := fin4EquivFree1.symm f
      have hf : f = fin4EquivFree1 q := (fin4EquivFree1.apply_symm_apply f).symm
      rw [hf]
      simp only [Emat, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Matrix.fromBlocks_apply₂₁,
        Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, zero_mul, Finset.sum_const_zero, add_zero, vVec]
      rw [show (∑ g : FreeIdx 1 1,
          ((Cmat Ustrat Vstrat (1, 1))ᴴ * Cmat Ustrat Vstrat (0, 0)) (fin4EquivFree1 q) g *
            GI.toC (v0gi (fin4EquivFree1.symm g))) =
          ∑ p : Fin 4,
          ((Cmat Ustrat Vstrat (1, 1))ᴴ * Cmat Ustrat Vstrat (0, 0))
            (fin4EquivFree1 q) (fin4EquivFree1 p) * GI.toC (v0gi p) by
        exact (Equiv.sum_comp fin4EquivFree1 _).symm.trans (by
          refine Finset.sum_congr rfl fun p _ => by simp)]
      simp_rw [hE10_eq]
      simp [Finset.sum_ite_eq]
  rw [hEv, re_inner_self_eq_norm_sq]

private noncomputable def hVec : MixSpace 1 1 := WithLp.toLp 2 fun t => match t with
  | .inl f => (star (GI.toC d0 * GI.toC d1))⁻¹ * GI.toC (y2gi (fin4EquivFree1.symm f))
  | .inr f => (star (GI.toC d2 * GI.toC d3))⁻¹ * GI.toC (y3gi (fin4EquivFree1.symm f))

private noncomputable def w1Vec : MixSpace 1 1 := WithLp.toLp 2 fun t => match t with
  | .inl f => (star (GI.toC d0 * GI.toC d1) * (N23Int : ℂ))⁻¹ * GI.toC (z3gi (fin4EquivFree1.symm f))
  | .inr f => ((N01Int : ℂ) * star (GI.toC d2 * GI.toC d3))⁻¹ * GI.toC (z2gi (fin4EquivFree1.symm f))

private theorem hBmat_vVec : (Bmat Ustrat Vstrat).toEuclideanLin vVec = hVec := by
  ext t
  rw [Matrix.toEuclideanLin_apply]
  rcases t with f | f
  · let q := fin4EquivFree1.symm f
    rw [show f = fin4EquivFree1 q from (fin4EquivFree1.apply_symm_apply f).symm]
    simp only [Bmat, hVec, Matrix.mulVec, dotProduct, Fintype.sum_sum_type,
      Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, vVec, Equiv.symm_apply_apply]
    rw [show (∑ g : FreeIdx 1 1,
        ((Cmat Ustrat Vstrat (0, 1))ᴴ * Cmat Ustrat Vstrat (0, 0)) (fin4EquivFree1 q) g *
          GI.toC (v0gi (fin4EquivFree1.symm g))) =
        ∑ p : Fin 4, ((Cmat Ustrat Vstrat (0, 1))ᴴ * Cmat Ustrat Vstrat (0, 0))
          (fin4EquivFree1 q) (fin4EquivFree1 p) * GI.toC (v0gi p) from
        (Equiv.sum_comp fin4EquivFree1 _).symm.trans (by
          refine Finset.sum_congr rfl fun p _ => by simp)]
    rw [show (∑ g : FreeIdx 1 1,
        ((Cmat Ustrat Vstrat (0, 1))ᴴ * Cmat Ustrat Vstrat (1, 1)) (fin4EquivFree1 q) g *
          GI.toC (v0gi (fin4EquivFree1.symm g))) =
        ∑ p : Fin 4, ((Cmat Ustrat Vstrat (0, 1))ᴴ * Cmat Ustrat Vstrat (1, 1))
          (fin4EquivFree1 q) (fin4EquivFree1 p) * GI.toC (v0gi p) from
        (Equiv.sum_comp fin4EquivFree1 _).symm.trans (by
          refine Finset.sum_congr rfl fun p _ => by simp)]
    simp_rw [hB00_eq, hB01_eq, mul_assoc, ← Finset.mul_sum, ← mul_add, ← GI.toC_mul,
      ← GI.toC_sum4, ← GI.toC_add]
    rw [hy2_gi q]; rfl
  · let q := fin4EquivFree1.symm f
    rw [show f = fin4EquivFree1 q from (fin4EquivFree1.apply_symm_apply f).symm]
    simp only [Bmat, hVec, Matrix.mulVec, dotProduct, Fintype.sum_sum_type,
      Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, vVec, Equiv.symm_apply_apply]
    rw [show (∑ g : FreeIdx 1 1,
        ((Cmat Ustrat Vstrat (1, 0))ᴴ * Cmat Ustrat Vstrat (0, 0)) (fin4EquivFree1 q) g *
          GI.toC (v0gi (fin4EquivFree1.symm g))) =
        ∑ p : Fin 4, ((Cmat Ustrat Vstrat (1, 0))ᴴ * Cmat Ustrat Vstrat (0, 0))
          (fin4EquivFree1 q) (fin4EquivFree1 p) * GI.toC (v0gi p) from
        (Equiv.sum_comp fin4EquivFree1 _).symm.trans (by
          refine Finset.sum_congr rfl fun p _ => by simp)]
    rw [show (∑ g : FreeIdx 1 1,
        ((Cmat Ustrat Vstrat (1, 0))ᴴ * Cmat Ustrat Vstrat (1, 1)) (fin4EquivFree1 q) g *
          GI.toC (v0gi (fin4EquivFree1.symm g))) =
        ∑ p : Fin 4, ((Cmat Ustrat Vstrat (1, 0))ᴴ * Cmat Ustrat Vstrat (1, 1))
          (fin4EquivFree1 q) (fin4EquivFree1 p) * GI.toC (v0gi p) from
        (Equiv.sum_comp fin4EquivFree1 _).symm.trans (by
          refine Finset.sum_congr rfl fun p _ => by simp)]
    simp_rw [hB10_eq, hB11_eq, mul_assoc, ← Finset.mul_sum, ← mul_add, ← GI.toC_mul,
      ← GI.toC_sum4, ← GI.toC_add]
    rw [hy3_gi q]; rfl

private theorem hMmat_hVec : (Mmat Ustrat Vstrat).toEuclideanLin hVec = w1Vec := by
  ext t
  rw [Matrix.toEuclideanLin_apply]
  rcases t with f | f
  · let q := fin4EquivFree1.symm f
    rw [show f = fin4EquivFree1 q from (fin4EquivFree1.apply_symm_apply f).symm]
    simp only [Mmat, hVec, w1Vec, Matrix.mulVec, dotProduct, Fintype.sum_sum_type,
      Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.zero_apply, zero_mul,
      Finset.sum_const_zero, zero_add, Equiv.symm_apply_apply]
    rw [show (∑ g : FreeIdx 1 1,
        ((Cmat Ustrat Vstrat (0, 1))ᴴ * Cmat Ustrat Vstrat (1, 0)) (fin4EquivFree1 q) g *
          ((star (GI.toC d2 * GI.toC d3))⁻¹ * GI.toC (y3gi (fin4EquivFree1.symm g)))) =
        ∑ p : Fin 4, ((Cmat Ustrat Vstrat (0, 1))ᴴ * Cmat Ustrat Vstrat (1, 0))
          (fin4EquivFree1 q) (fin4EquivFree1 p) *
          ((star (GI.toC d2 * GI.toC d3))⁻¹ * GI.toC (y3gi p)) from
        (Equiv.sum_comp fin4EquivFree1 _).symm.trans (by
          refine Finset.sum_congr rfl fun p _ => by simp)]
    simp_rw [hM23_eq]
    have hfac : ∀ p : Fin 4,
        (star (GI.toC d0 * GI.toC d1) * (GI.toC d2 * GI.toC d3))⁻¹ * GI.toC (M23n q p) *
          ((star (GI.toC d2 * GI.toC d3))⁻¹ * GI.toC (y3gi p)) =
        (star (GI.toC d0 * GI.toC d1) * (N23Int : ℂ))⁻¹ *
          GI.toC (M23n q p * y3gi p) := fun p => by
      rw [GI.toC_mul, ← hN23_eq_C]
      simp only [_root_.mul_inv_rev]; ring
    simp_rw [hfac, ← Finset.mul_sum, ← GI.toC_sum4]
    rw [hz3_gi]; rfl
  · let q := fin4EquivFree1.symm f
    rw [show f = fin4EquivFree1 q from (fin4EquivFree1.apply_symm_apply f).symm]
    simp only [Mmat, hVec, w1Vec, Matrix.mulVec, dotProduct, Fintype.sum_sum_type,
      Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, zero_mul,
      Finset.sum_const_zero, add_zero, Equiv.symm_apply_apply]
    rw [show (∑ g : FreeIdx 1 1,
        ((Cmat Ustrat Vstrat (1, 0))ᴴ * Cmat Ustrat Vstrat (0, 1)) (fin4EquivFree1 q) g *
          ((star (GI.toC d0 * GI.toC d1))⁻¹ * GI.toC (y2gi (fin4EquivFree1.symm g)))) =
        ∑ p : Fin 4, ((Cmat Ustrat Vstrat (1, 0))ᴴ * Cmat Ustrat Vstrat (0, 1))
          (fin4EquivFree1 q) (fin4EquivFree1 p) *
          ((star (GI.toC d0 * GI.toC d1))⁻¹ * GI.toC (y2gi p)) from
        (Equiv.sum_comp fin4EquivFree1 _).symm.trans (by
          refine Finset.sum_congr rfl fun p _ => by simp)]
    simp_rw [hM32_eq]
    have hfac : ∀ p : Fin 4,
        (GI.toC d0 * GI.toC d1 * star (GI.toC d2 * GI.toC d3))⁻¹ * GI.toC (GI.mat4ConjT M23n q p) *
          ((star (GI.toC d0 * GI.toC d1))⁻¹ * GI.toC (y2gi p)) =
        ((N01Int : ℂ) * star (GI.toC d2 * GI.toC d3))⁻¹ *
          GI.toC (GI.mat4ConjT M23n q p * y2gi p) := fun p => by
      rw [GI.toC_mul, ← hN01_eq_C]
      simp only [_root_.mul_inv_rev]; ring
    simp_rw [hfac, ← Finset.mul_sum, ← GI.toC_sum4]
    rw [hz2_gi]; rfl

private theorem hN_pos : (0 : ℤ) < N01Int ∧ (0 : ℤ) < N23Int ∧ (0 : ℤ) < DGInt := by decide +kernel

private theorem hm0_eq : ‖hVec‖ ^ 2 = (m0Int : ℝ) / (DGInt : ℝ) := by
  have h1 : ⟪hVec, hVec⟫_ℂ = Complex.ofReal ((m0Int : ℝ) / (DGInt : ℝ)) := by
    simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fintype.sum_sum_type, Pi.star_apply, hVec]
    have hs1 : (∑ f : FreeIdx 1 1,
        ((star (GI.toC d0 * GI.toC d1))⁻¹ * GI.toC (y2gi (fin4EquivFree1.symm f))) *
        star ((star (GI.toC d0 * GI.toC d1))⁻¹ * GI.toC (y2gi (fin4EquivFree1.symm f)))) =
        (N01Int : ℂ)⁻¹ * GI.toC (GI.dot4 y2gi y2gi) := by
      rw [show (∑ f : FreeIdx 1 1, _) = ∑ i : Fin 4,
          ((star (GI.toC d0 * GI.toC d1))⁻¹ * GI.toC (y2gi i)) *
          star ((star (GI.toC d0 * GI.toC d1))⁻¹ * GI.toC (y2gi i)) from
        Equiv.sum_comp fin4EquivFree1.symm _]
      rw [GI.dot4_toC, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← hN01_eq_C]; simp only [star_mul', star_inv₀, star_star, _root_.mul_inv_rev]; ring
    have hs2 : (∑ f : FreeIdx 1 1,
        ((star (GI.toC d2 * GI.toC d3))⁻¹ * GI.toC (y3gi (fin4EquivFree1.symm f))) *
        star ((star (GI.toC d2 * GI.toC d3))⁻¹ * GI.toC (y3gi (fin4EquivFree1.symm f)))) =
        (N23Int : ℂ)⁻¹ * GI.toC (GI.dot4 y3gi y3gi) := by
      rw [show (∑ f : FreeIdx 1 1, _) = ∑ i : Fin 4,
          ((star (GI.toC d2 * GI.toC d3))⁻¹ * GI.toC (y3gi i)) *
          star ((star (GI.toC d2 * GI.toC d3))⁻¹ * GI.toC (y3gi i)) from
        Equiv.sum_comp fin4EquivFree1.symm _]
      rw [GI.dot4_toC, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← hN23_eq_C]; simp only [star_mul', star_inv₀, star_star, _root_.mul_inv_rev]; ring
    rw [hs1, hs2]
    have him1 : (GI.dot4 y2gi y2gi).im = 0 := by decide +kernel
    have him2 : (GI.dot4 y3gi y3gi).im = 0 := by decide +kernel
    rw [show GI.toC (GI.dot4 y2gi y2gi) = (((GI.dot4 y2gi y2gi).re : ℤ) : ℂ) from
          Complex.ext rfl (by simp [GI.toC_im, him1]),
        show GI.toC (GI.dot4 y3gi y3gi) = (((GI.dot4 y3gi y3gi).re : ℤ) : ℂ) from
          Complex.ext rfl (by simp [GI.toC_im, him2])]
    have h0ne : (N01Int : ℂ) ≠ 0 := by exact_mod_cast hN_pos.1.ne'
    have h2ne : (N23Int : ℂ) ≠ 0 := by exact_mod_cast hN_pos.2.1.ne'
    have hm : (m0Int : ℂ) = (N23Int : ℂ) * ((GI.dot4 y2gi y2gi).re : ℂ) +
        (N01Int : ℂ) * ((GI.dot4 y3gi y3gi).re : ℂ) := by
      have := congrArg (fun z : ℤ => (z : ℂ)) hm0_gi; simpa [Int.cast_add, Int.cast_mul] using this.symm
    simp only [Complex.ofReal_div, Complex.ofReal_intCast]
    rw [hm, ← hDG_eq_C]
    field_simp [h0ne, h2ne]
    try ring
  have h2 := congrArg Complex.re h1
  rw [re_inner_self_eq_norm_sq, Complex.ofReal_re] at h2
  exact h2

private theorem hm1_eq : (⟪hVec, w1Vec⟫_ℂ).re = (m1Int : ℝ) / (DGInt : ℝ) := by
  have hsym : ⟪hVec, w1Vec⟫_ℂ =
      (DGInt : ℂ)⁻¹ * (GI.toC (GI.dot4 y2gi z3gi) + GI.toC (GI.dot4 y3gi z2gi)) := by
    simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fintype.sum_sum_type, Pi.star_apply, hVec, w1Vec]
    have hs1 : (∑ f : FreeIdx 1 1,
        ((star (GI.toC d0 * GI.toC d1) * (N23Int : ℂ))⁻¹ * GI.toC (z3gi (fin4EquivFree1.symm f))) *
        star ((star (GI.toC d0 * GI.toC d1))⁻¹ * GI.toC (y2gi (fin4EquivFree1.symm f)))) =
        (DGInt : ℂ)⁻¹ * GI.toC (GI.dot4 y2gi z3gi) := by
      rw [show (∑ f : FreeIdx 1 1, _) = ∑ i : Fin 4,
          ((star (GI.toC d0 * GI.toC d1) * (N23Int : ℂ))⁻¹ * GI.toC (z3gi i)) *
          star ((star (GI.toC d0 * GI.toC d1))⁻¹ * GI.toC (y2gi i)) from
        Equiv.sum_comp fin4EquivFree1.symm _]
      rw [GI.dot4_toC, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← hDG_eq_C, ← hN01_eq_C]; simp only [star_mul', star_inv₀, star_star, _root_.mul_inv_rev]; ring
    have hs2 : (∑ f : FreeIdx 1 1,
        (((N01Int : ℂ) * star (GI.toC d2 * GI.toC d3))⁻¹ * GI.toC (z2gi (fin4EquivFree1.symm f))) *
        star ((star (GI.toC d2 * GI.toC d3))⁻¹ * GI.toC (y3gi (fin4EquivFree1.symm f)))) =
        (DGInt : ℂ)⁻¹ * GI.toC (GI.dot4 y3gi z2gi) := by
      rw [show (∑ f : FreeIdx 1 1, _) = ∑ i : Fin 4,
          (((N01Int : ℂ) * star (GI.toC d2 * GI.toC d3))⁻¹ * GI.toC (z2gi i)) *
          star ((star (GI.toC d2 * GI.toC d3))⁻¹ * GI.toC (y3gi i)) from
        Equiv.sum_comp fin4EquivFree1.symm _]
      rw [GI.dot4_toC, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← hDG_eq_C, ← hN23_eq_C]; simp only [star_mul', star_inv₀, star_star, _root_.mul_inv_rev]; ring
    rw [hs1, hs2, mul_add]
  have hconj : (GI.dot4 y3gi z2gi).re = (GI.dot4 y2gi z3gi).re := by decide +kernel
  rw [hsym, show (DGInt : ℂ)⁻¹ = (((DGInt : ℝ)⁻¹ : ℝ) : ℂ) by push_cast; rfl,
      Complex.mul_re]
  simp only [Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, Complex.add_re,
    GI.toC_re, hconj]
  rw [← hm1_gi]
  push_cast; ring

private theorem hm2_eq : ‖w1Vec‖ ^ 2 = (m2Int : ℝ) / ((DGInt : ℝ) ^ 2) := by
  have h1 : ⟪w1Vec, w1Vec⟫_ℂ = Complex.ofReal ((m2Int : ℝ) / ((DGInt : ℝ) ^ 2)) := by
    simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fintype.sum_sum_type, Pi.star_apply, w1Vec]
    have hs1 : (∑ f : FreeIdx 1 1,
        ((star (GI.toC d0 * GI.toC d1) * (N23Int : ℂ))⁻¹ * GI.toC (z3gi (fin4EquivFree1.symm f))) *
        star ((star (GI.toC d0 * GI.toC d1) * (N23Int : ℂ))⁻¹ * GI.toC (z3gi (fin4EquivFree1.symm f)))) =
        ((N01Int : ℂ) * (N23Int : ℂ) ^ 2)⁻¹ * GI.toC (GI.dot4 z3gi z3gi) := by
      rw [show (∑ f : FreeIdx 1 1, _) = ∑ i : Fin 4,
          ((star (GI.toC d0 * GI.toC d1) * (N23Int : ℂ))⁻¹ * GI.toC (z3gi i)) *
          star ((star (GI.toC d0 * GI.toC d1) * (N23Int : ℂ))⁻¹ * GI.toC (z3gi i)) from
        Equiv.sum_comp fin4EquivFree1.symm _]
      rw [GI.dot4_toC, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← hN01_eq_C]
      simp only [star_mul', star_inv₀, star_star, star_intCast, _root_.mul_inv_rev, sq]; ring
    have hs2 : (∑ f : FreeIdx 1 1,
        (((N01Int : ℂ) * star (GI.toC d2 * GI.toC d3))⁻¹ * GI.toC (z2gi (fin4EquivFree1.symm f))) *
        star (((N01Int : ℂ) * star (GI.toC d2 * GI.toC d3))⁻¹ * GI.toC (z2gi (fin4EquivFree1.symm f)))) =
        ((N01Int : ℂ) ^ 2 * (N23Int : ℂ))⁻¹ * GI.toC (GI.dot4 z2gi z2gi) := by
      rw [show (∑ f : FreeIdx 1 1, _) = ∑ i : Fin 4,
          (((N01Int : ℂ) * star (GI.toC d2 * GI.toC d3))⁻¹ * GI.toC (z2gi i)) *
          star (((N01Int : ℂ) * star (GI.toC d2 * GI.toC d3))⁻¹ * GI.toC (z2gi i)) from
        Equiv.sum_comp fin4EquivFree1.symm _]
      rw [GI.dot4_toC, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← hN23_eq_C]
      simp only [star_mul', star_inv₀, star_star, star_intCast, _root_.mul_inv_rev, sq]; ring
    rw [hs1, hs2]
    have him1 : (GI.dot4 z3gi z3gi).im = 0 := by decide +kernel
    have him2 : (GI.dot4 z2gi z2gi).im = 0 := by decide +kernel
    rw [show GI.toC (GI.dot4 z3gi z3gi) = (((GI.dot4 z3gi z3gi).re : ℤ) : ℂ) from
          Complex.ext rfl (by simp [GI.toC_im, him1]),
        show GI.toC (GI.dot4 z2gi z2gi) = (((GI.dot4 z2gi z2gi).re : ℤ) : ℂ) from
          Complex.ext rfl (by simp [GI.toC_im, him2])]
    have h0ne : (N01Int : ℂ) ≠ 0 := by exact_mod_cast hN_pos.1.ne'
    have h2ne : (N23Int : ℂ) ≠ 0 := by exact_mod_cast hN_pos.2.1.ne'
    have hm : (m2Int : ℂ) = (N01Int : ℂ) * ((GI.dot4 z3gi z3gi).re : ℂ) +
        (N23Int : ℂ) * ((GI.dot4 z2gi z2gi).re : ℂ) := by
      have := congrArg (fun z : ℤ => (z : ℂ)) hm2_gi; simpa [Int.cast_add, Int.cast_mul] using this.symm
    simp only [Complex.ofReal_div, Complex.ofReal_pow, Complex.ofReal_intCast]
    rw [hm, ← hDG_eq_C]
    field_simp [h0ne, h2ne]
    try ring
  have h2 := congrArg Complex.re h1
  rw [re_inner_self_eq_norm_sq, Complex.ofReal_re] at h2
  exact h2""")

    if is_k3:
        out.append("""
private noncomputable def w2L (f : FreeIdx 1 1) : ℂ :=
  (star (GI.toC d0 * GI.toC d1) * (DGInt : ℂ))⁻¹ * GI.toC (u3gi (fin4EquivFree1.symm f))

private theorem hMmat_w1Vec_inl (f : FreeIdx 1 1) :
    (Mmat Ustrat Vstrat).toEuclideanLin w1Vec (.inl f) = w2L f := by
  let q := fin4EquivFree1.symm f
  rw [show f = fin4EquivFree1 q from (fin4EquivFree1.apply_symm_apply f).symm,
      Matrix.toEuclideanLin_apply]
  simp only [Mmat, w1Vec, w2L, Matrix.mulVec, dotProduct, Fintype.sum_sum_type,
    Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.zero_apply, zero_mul,
    Finset.sum_const_zero, zero_add, Equiv.symm_apply_apply]
  rw [show (∑ g : FreeIdx 1 1,
      ((Cmat Ustrat Vstrat (0, 1))ᴴ * Cmat Ustrat Vstrat (1, 0)) (fin4EquivFree1 q) g *
        (((N01Int : ℂ) * star (GI.toC d2 * GI.toC d3))⁻¹ * GI.toC (z2gi (fin4EquivFree1.symm g)))) =
      ∑ p : Fin 4, ((Cmat Ustrat Vstrat (0, 1))ᴴ * Cmat Ustrat Vstrat (1, 0))
        (fin4EquivFree1 q) (fin4EquivFree1 p) *
        (((N01Int : ℂ) * star (GI.toC d2 * GI.toC d3))⁻¹ * GI.toC (z2gi p)) from
      (Equiv.sum_comp fin4EquivFree1 _).symm.trans (by
        refine Finset.sum_congr rfl fun p _ => by simp)]
  simp_rw [hM23_eq]
  have hfac : ∀ p : Fin 4,
      (star (GI.toC d0 * GI.toC d1) * (GI.toC d2 * GI.toC d3))⁻¹ * GI.toC (M23n q p) *
        (((N01Int : ℂ) * star (GI.toC d2 * GI.toC d3))⁻¹ * GI.toC (z2gi p)) =
      (star (GI.toC d0 * GI.toC d1) * (DGInt : ℂ))⁻¹ * GI.toC (M23n q p * z2gi p) := fun p => by
    rw [GI.toC_mul, ← hDG_eq_C, ← hN23_eq_C]; simp only [_root_.mul_inv_rev]; ring
  simp_rw [hfac, ← Finset.mul_sum, ← GI.toC_sum4]
  rw [hu3_gi]; rfl

private theorem hm3_eq :
    (⟪w1Vec, (Mmat Ustrat Vstrat).toEuclideanLin w1Vec⟫_ℂ).re = (m3Int : ℝ) / ((DGInt : ℝ) ^ 2) := by
  let w2 := (Mmat Ustrat Vstrat).toEuclideanLin w1Vec
  let w2_L : MixSpace 1 1 := WithLp.toLp 2 fun t => match t with | .inl f => w1Vec (.inl f) | .inr _ => 0
  let w2_R : MixSpace 1 1 := WithLp.toLp 2 fun t => match t with | .inl _ => 0 | .inr f => w1Vec (.inr f)
  have hsplit : ⟪w1Vec, w2⟫_ℂ = ⟪w2_L, w2⟫_ℂ + ⟪w2_R, w2⟫_ℂ := by
    have : w1Vec = w2_L + w2_R := by ext (f | f) <;> simp [w2_L, w2_R]
    conv_lhs => rw [this]
    rw [inner_add_left]
  have hR_eq : (⟪w2_R, w2⟫_ℂ).re = (⟪w2_L, w2⟫_ℂ).re := by
    have hM := Mmat_isHermitian Ustrat Vstrat
    have he1 : ⟪w2_R, (Mmat Ustrat Vstrat).toEuclideanLin w1Vec⟫_ℂ =
        ⟪(Mmat Ustrat Vstrat).toEuclideanLin w2_R, w1Vec⟫_ℂ := by
      rw [← LinearMap.adjoint_inner_left, ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint, hM.eq]
    have he2 : ⟪(Mmat Ustrat Vstrat).toEuclideanLin w2_R, w1Vec⟫_ℂ =
        ⟪(Mmat Ustrat Vstrat).toEuclideanLin w2_R, w2_L⟫_ℂ := by
      simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fintype.sum_sum_type, Pi.star_apply]
      have hzero : ∀ f : FreeIdx 1 1, (Mmat Ustrat Vstrat *ᵥ w2_R.ofLp) (.inr f) = 0 := by
        intro f
        simp [Mmat, w2_R, Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
      simp [w2_L, Matrix.toEuclideanLin_apply, hzero]
    have he3 : (Mmat Ustrat Vstrat).toEuclideanLin w2_R =
        WithLp.toLp 2 fun t => match t with | .inl f => w2 (.inl f) | .inr _ => 0 := by
      ext (f | f) <;> simp only [w2, Matrix.toEuclideanLin_apply, Mmat, w2_R, Matrix.mulVec,
        dotProduct, Fintype.sum_sum_type, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
        Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, zero_mul,
        mul_zero, Finset.sum_const_zero, zero_add, add_zero]
    have hL_ip : ⟪w2_L, w2⟫_ℂ = ⟪w2_L, (Mmat Ustrat Vstrat).toEuclideanLin w2_R⟫_ℂ := by
      rw [he3]
      simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fintype.sum_sum_type, w2_L]
    have : ⟪w2_R, w2⟫_ℂ = star ⟪w2_L, w2⟫_ℂ := by
      rw [show w2 = (Mmat Ustrat Vstrat).toEuclideanLin w1Vec from rfl, he1, he2, hL_ip,
          Complex.star_def, inner_conj_symm]
    rw [this, Complex.star_def, Complex.conj_re]
  have hL_val : ⟪w2_L, w2⟫_ℂ = ((DGInt : ℂ) ^ 2)⁻¹ * GI.toC (GI.dot4 z3gi u3gi) := by
    simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fintype.sum_sum_type, Pi.star_apply, w2_L,
      zero_mul, star_zero, mul_zero, Finset.sum_const_zero, add_zero]
    simp_rw [show ∀ f, w2 (.inl f) = w2L f from hMmat_w1Vec_inl, w1Vec, w2L]
    rw [show (∑ f : FreeIdx 1 1, _) = ∑ i : Fin 4,
        ((star (GI.toC d0 * GI.toC d1) * (DGInt : ℂ))⁻¹ * GI.toC (u3gi i)) *
        star ((star (GI.toC d0 * GI.toC d1) * (N23Int : ℂ))⁻¹ * GI.toC (z3gi i)) from
      Equiv.sum_comp fin4EquivFree1.symm _]
    rw [GI.dot4_toC, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← hDG_eq_C, ← hN01_eq_C]
    simp only [star_mul', star_inv₀, star_star, star_intCast, _root_.mul_inv_rev, sq]; ring
  rw [hsplit, Complex.add_re, hR_eq, hL_val,
      show ((DGInt : ℂ) ^ 2)⁻¹ = ((((DGInt : ℝ) ^ 2)⁻¹ : ℝ) : ℂ) by push_cast; rfl,
      Complex.mul_re]
  simp only [Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, GI.toC_re]
  rw [← hm3_gi]; push_cast; ring""")

    out.append("""
private theorem hGnum_eq (i j : Fin 16) :
    (Gmat Ustrat Vstrat - (4 : ℂ) • 1) (totIdxEquivFin16.symm i) (totIdxEquivFin16.symm j) =
    (DGInt : ℂ)⁻¹ * GI.toC (Gnum i j) := by
  have hd0c : GI.toC d0 ≠ 0 := GI.toC_ne_zero_of_ne hd_ne.1
  have hd1c : GI.toC d1 ≠ 0 := GI.toC_ne_zero_of_ne hd_ne.2.1
  have hd2c : GI.toC d2 ≠ 0 := GI.toC_ne_zero_of_ne hd_ne.2.2.1
  have hd3c : GI.toC d3 ≠ 0 := GI.toC_ne_zero_of_ne hd_ne.2.2.2
  have h01ne : GI.toC d0 * GI.toC d1 ≠ 0 := mul_ne_zero hd0c hd1c
  have h23ne : GI.toC d2 * GI.toC d3 ≠ 0 := mul_ne_zero hd2c hd3c
  have h01sne : star (GI.toC d0 * GI.toC d1) ≠ 0 := star_ne_zero.mpr h01ne
  have h23sne : star (GI.toC d2 * GI.toC d3) ≠ 0 := star_ne_zero.mpr h23ne
  have hN01ne : (N01Int : ℂ) ≠ 0 := by exact_mod_cast hN_pos.1.ne'
  have hN23ne : (N23Int : ℂ) ≠ 0 := by exact_mod_cast hN_pos.2.1.ne'
  have hDGne : (DGInt : ℂ) ≠ 0 := by exact_mod_cast hN_pos.2.2.ne'
  have hGsub := Gmat_sub_four Ustrat_unitary Vstrat_unitary
  rw [hGsub]
  have hrev_b : ∀ (x y : Challenge) (q p : Fin 4),
      ((Cmat Ustrat Vstrat y)ᴴ * Cmat Ustrat Vstrat x) (fin4EquivFree1 q) (fin4EquivFree1 p) =
      star (((Cmat Ustrat Vstrat x)ᴴ * Cmat Ustrat Vstrat y) (fin4EquivFree1 p) (fin4EquivFree1 q)) := by
    intro x y q p
    rw [← conjTranspose_apply, conjTranspose_mul, conjTranspose_conjTranspose]
  have htot_eq : ∀ k : Fin 16,
      totIdxEquivFin16.symm k =
        if h1 : k.val < 4 then .inl (.inl (fin4EquivFree1 ⟨k.val, h1⟩))
        else if h2 : k.val < 8 then .inl (.inr (fin4EquivFree1 ⟨k.val - 4, by omega⟩))
        else if h3 : k.val < 12 then .inr (.inl (fin4EquivFree1 ⟨k.val - 8, by omega⟩))
        else .inr (.inr (fin4EquivFree1 ⟨k.val - 12, by omega⟩)) := fun _ => rfl
  rw [htot_eq i, htot_eq j]
  dsimp only [Gnum]
  by_cases hi1 : i.val < 4 <;> by_cases hj1 : j.val < 4
  · simp [hi1, hj1, show ¬(4 ≤ j.val ∧ j.val < 8) by omega,
      show ¬(8 ≤ j.val ∧ j.val < 12) by omega, show ¬(12 ≤ j.val) by omega, Emat]
  · by_cases hj2 : j.val < 8
    · simp only [hi1, hj1, hj2, show 4 ≤ j.val ∧ j.val < 8 by omega, ↓reduceDIte, ↓reduceIte,
        Matrix.fromBlocks_apply₁₁, Emat, Matrix.fromBlocks_apply₁₂, hE01_eq]
      by_cases heq : i.val = j.val - 4
      · have hfeq : (⟨i.val, hi1⟩ : Fin 4) = ⟨j.val - 4, by omega⟩ := Fin.ext heq
        simp [heq, hfeq, hDGne]
      · have hfne : (⟨i.val, hi1⟩ : Fin 4) ≠ ⟨j.val - 4, by omega⟩ := fun h => heq (congrArg Fin.val h)
        simp [heq, hfne]
    · by_cases hj3 : j.val < 12
      · simp only [hi1, hj1, hj2, hj3, show ¬(4 ≤ j.val ∧ j.val < 8) by omega,
          show 8 ≤ j.val by omega, and_false, and_true, ↓reduceDIte, ↓reduceIte,
          Matrix.fromBlocks_apply₁₂, Bmat, Matrix.conjTranspose_apply, Matrix.fromBlocks_apply₁₁,
          hB00_eq, GI.toC_conj, GI.toC_mul, GI.toC_smulInt, star_mul', star_inv₀, star_star]
        rw [← hDG_eq_C, ← hN01_eq_C]; simp only [star_mul', star_intCast]
        field_simp [hd0c, hd1c, star_ne_zero.mpr hd0c, star_ne_zero.mpr hd1c, h01ne, h01sne, hN01ne, hN23ne, hDGne]; try ring
      · simp only [hi1, hj1, hj2, hj3, show ¬(4 ≤ j.val ∧ j.val < 8) by omega,
          show ¬(8 ≤ j.val ∧ j.val < 12) by omega, show 12 ≤ j.val by omega, and_false, and_true, ↓reduceDIte, ↓reduceIte,
          Matrix.fromBlocks_apply₁₂, Bmat, Matrix.conjTranspose_apply, Matrix.fromBlocks_apply₂₁,
          hB10_eq, GI.toC_conj, GI.toC_mul, GI.toC_smulInt, star_mul', star_inv₀, star_star]
        rw [← hDG_eq_C, ← hN23_eq_C]; simp only [star_mul', star_intCast]
        field_simp [hd2c, hd3c, star_ne_zero.mpr hd2c, star_ne_zero.mpr hd3c, h23ne, h23sne, hN01ne, hN23ne, hDGne]; try ring
  · by_cases hi2 : i.val < 8
    · simp only [hi1, hi2, hj1, ↓reduceDIte, ↓reduceIte, Matrix.fromBlocks_apply₁₁,
        Emat, Matrix.fromBlocks_apply₂₁, hE10_eq]
      by_cases heq : i.val - 4 = j.val
      · have hfeq : (⟨i.val - 4, by omega⟩ : Fin 4) = ⟨j.val, hj1⟩ := Fin.ext heq
        simp [heq, hfeq, hDGne]
      · have hfne : (⟨i.val - 4, by omega⟩ : Fin 4) ≠ ⟨j.val, hj1⟩ := fun h => heq (congrArg Fin.val h)
        simp [heq, hfne]
    · by_cases hi3 : i.val < 12
      · simp only [hi1, hi2, hi3, hj1, ↓reduceDIte, ↓reduceIte,
          Matrix.fromBlocks_apply₂₁, Bmat, Matrix.fromBlocks_apply₁₁, hB00_eq,
          GI.toC_mul, GI.toC_smulInt]
        rw [← hDG_eq_C, ← hN01_eq_C]; field_simp [h01ne, h01sne, hN01ne, hN23ne, hDGne]; try ring
      · simp only [hi1, hi2, hi3, hj1, ↓reduceDIte, ↓reduceIte,
          Matrix.fromBlocks_apply₂₁, Bmat, Matrix.fromBlocks_apply₂₁, hB10_eq,
          GI.toC_mul, GI.toC_smulInt]
        rw [← hDG_eq_C, ← hN23_eq_C]; field_simp [h23ne, h23sne, hN01ne, hN23ne, hDGne]; try ring
  · by_cases hi2 : i.val < 8 <;> by_cases hj2 : j.val < 8
    · simp [hi1, hi2, hj1, hj2, show ¬(8 ≤ j.val ∧ j.val < 12) by omega,
        show ¬(12 ≤ j.val) by omega, Emat]
    · by_cases hj3 : j.val < 12
      · simp only [hi1, hi2, hj1, hj2, hj3, show 8 ≤ j.val by omega, and_false, and_true, ↓reduceDIte, ↓reduceIte,
          Matrix.fromBlocks_apply₁₂, Bmat, Matrix.conjTranspose_apply, Matrix.fromBlocks_apply₁₂,
          hB01_eq, GI.toC_conj, GI.toC_mul, GI.toC_smulInt, star_mul', star_inv₀, star_star]
        rw [← hDG_eq_C, ← hN01_eq_C]; simp only [star_mul', star_intCast]
        field_simp [hd0c, hd1c, star_ne_zero.mpr hd0c, star_ne_zero.mpr hd1c, h01ne, h01sne, hN01ne, hN23ne, hDGne]; try ring
      · simp only [hi1, hi2, hj1, hj2, hj3, show ¬(8 ≤ j.val ∧ j.val < 12) by omega,
          show 12 ≤ j.val by omega, and_false, and_true, ↓reduceDIte, ↓reduceIte,
          Matrix.fromBlocks_apply₁₂, Bmat, Matrix.conjTranspose_apply, Matrix.fromBlocks_apply₂₂,
          hB11_eq, GI.toC_conj, GI.toC_mul, GI.toC_smulInt, star_mul', star_inv₀, star_star]
        rw [← hDG_eq_C, ← hN23_eq_C]; simp only [star_mul', star_intCast]
        field_simp [hd2c, hd3c, star_ne_zero.mpr hd2c, star_ne_zero.mpr hd3c, h23ne, h23sne, hN01ne, hN23ne, hDGne]; try ring
    · by_cases hi3 : i.val < 12
      · simp only [hi1, hi2, hi3, hj1, hj2, ↓reduceDIte, ↓reduceIte,
          Matrix.fromBlocks_apply₂₁, Bmat, Matrix.fromBlocks_apply₁₂, hB01_eq,
          GI.toC_mul, GI.toC_smulInt]
        rw [← hDG_eq_C, ← hN01_eq_C]; field_simp [h01ne, h01sne, hN01ne, hN23ne, hDGne]; try ring
      · simp only [hi1, hi2, hi3, hj1, hj2, ↓reduceDIte, ↓reduceIte,
          Matrix.fromBlocks_apply₂₁, Bmat, Matrix.fromBlocks_apply₂₂, hB11_eq,
          GI.toC_mul, GI.toC_smulInt]
        rw [← hDG_eq_C, ← hN23_eq_C]; field_simp [h23ne, h23sne, hN01ne, hN23ne, hDGne]; try ring
    · by_cases hi3 : i.val < 12 <;> by_cases hj3 : j.val < 12
      · simp [hi1, hi2, hi3, hj1, hj2, hj3, show ¬(12 ≤ j.val) by omega, Mmat]
      · simp only [hi1, hi2, hi3, hj1, hj2, hj3, show 12 ≤ j.val by omega, ↓reduceDIte, ↓reduceIte,
          Matrix.fromBlocks_apply₂₂, Mmat, Matrix.fromBlocks_apply₁₂, hM23_eq,
          GI.toC_mul, GI.toC_conj, star_mul']
        rw [← hDG_eq_C, ← hN01_eq_C, ← hN23_eq_C]; simp only [star_mul', star_intCast]
        field_simp [hd0c, hd1c, hd2c, hd3c, star_ne_zero.mpr hd0c, star_ne_zero.mpr hd1c,
          star_ne_zero.mpr hd2c, star_ne_zero.mpr hd3c, h01ne, h01sne, h23ne, h23sne, hN01ne, hN23ne, hDGne]; try ring
      · simp only [hi1, hi2, hi3, hj1, hj2, hj3, show 8 ≤ j.val by omega, and_true, ↓reduceDIte, ↓reduceIte,
          Matrix.fromBlocks_apply₂₂, Mmat, Matrix.fromBlocks_apply₂₁, hM32_eq,
          GI.mat4ConjT, GI.toC_conj, GI.toC_mul, star_mul', star_star]
        rw [← hDG_eq_C, ← hN01_eq_C, ← hN23_eq_C]; simp only [star_mul', star_intCast]
        field_simp [hd0c, hd1c, hd2c, hd3c, star_ne_zero.mpr hd0c, star_ne_zero.mpr hd1c,
          star_ne_zero.mpr hd2c, star_ne_zero.mpr hd3c, h01ne, h01sne, h23ne, h23sne, hN01ne, hN23ne, hDGne]; try ring
      · simp [hi1, hi2, hi3, hj1, hj2, hj3, show ¬(8 ≤ j.val ∧ j.val < 12) by omega, Mmat]

theorem k%d_negative_control :
    ∀ w : EuclideanSpace ℂ (TotIdx 1 1),
      (⟪w, (Gmat Ustrat Vstrat - (4 : ℂ) • 1).toEuclideanLin w⟫_ℂ).re ≤
        (5197 / 1000 : ℝ) * ‖w‖ ^ 2 := by
  have := gram_le_of_gi_cert Ustrat Vstrat Ustrat_unitary Vstrat_unitary
    DGInt hN_pos.2.2 Gnum hGnum_eq Rchol 4096 (by norm_num) 5197 1000 (by norm_num)
    hGnum_herm hGnum_dd
  simpa using this

theorem k%d_true_excess_neg {s : ℝ} (hs : 5 < s) (hc : s ^ 3 - 2 * s ^ 2 - 17 * s + 2 = 0) :
    ∀ v : EndSpace 1 1, ‖v‖ = 1 →
      lin (Clone2.Duality.Phase.inverse s)
        (spectralLawPt Ustrat_unitary Vstrat_unitary ((Bmat Ustrat Vstrat).toEuclideanLin v)) <
      s - (⟪v, (Emat Ustrat Vstrat).toEuclideanLin v⟫_ℂ).re :=
  true_excess_neg_of_gram_le Ustrat_unitary Vstrat_unitary
    (by linarith [(cubic_root_bounds hs hc).1]) k%d_negative_control
""" % (k, k, k))

    if not is_k3:
        out.append("""
theorem no_degree2_interval_majorant {s : ℝ} (hs : 5 < s) (hc : s ^ 3 - 2 * s ^ 2 - 17 * s + 2 = 0) :
    let vhat : EndSpace 1 1 := ((‖vVec‖ : ℝ)⁻¹ : ℂ) • vVec
    let z : Datum Pt :=
      (spectralLawPt Ustrat_unitary Vstrat_unitary ((Bmat Ustrat Vstrat).toEuclideanLin vhat),
       s - (⟪vhat, (Emat Ustrat Vstrat).toEuclideanLin vhat⟫_ℂ).re)
    z ∈ PhysPairs s ∧
    z.2 < lin (fun x : Pt => full s (s - x.val) 1) z.1 ∧
    (¬ ∃ p : ℝ[X], p.natDegree ≤ 2 ∧
      (∀ x ∈ Icc (-2 : ℝ) 2, 1 / (s - x) ≤ p.eval x) ∧
      pass s (p.comp (C s - X)) ∧
      lin (fun x : Pt => p.eval x.val) z.1 ≤ z.2) ∧
    (¬ ∃ p : ℝ[X], p.natDegree ≤ 2 ∧
      (∀ x ∈ Icc (-2 : ℝ) 2, 1 / (s - x) ≤ p.eval x) ∧
      ∀ y ∈ PhysPairs s, lin (fun x : Pt => p.eval x.val) y.1 ≤ y.2) := by
  refine no_deg2_of_witness hs hc Ustrat_unitary Vstrat_unitary vVec hvVec_ne he0_vVec ?_
  dsimp only
  rw [hBmat_vVec, hMmat_hVec, hm0_eq, hm1_eq, hm2_eq, hnorm_vVec]
  obtain ⟨hlo, hhi⟩ := cubic_root_bounds hs hc
  have hden_pos : 0 < q2Den s := by unfold q2Den; nlinarith
  have hDG_pos : (0 : ℝ) < (DGInt : ℝ) := by exact_mod_cast hN_pos.2.2
  have hv_pos : (0 : ℝ) < (normV2Int : ℝ) := by
    have : (0 : ℤ) < normV2Int := by decide +kernel
    exact_mod_cast this
  rw [lt_div_iff₀ hv_pos, lt_div_iff₀ hden_pos]
  have hclear : (s - 1) * (normV2Int : ℝ) * q2Den s <
      q2c0 s * ((m0Int : ℝ) / (DGInt : ℝ)) +
      q2c1 s * ((m1Int : ℝ) / (DGInt : ℝ)) +
      q2c2 s * ((m2Int : ℝ) / (DGInt : ℝ) ^ 2) := by
    have hD2 : (0 : ℝ) < (DGInt : ℝ) ^ 2 := by positivity
    rw [show q2c0 s * ((m0Int : ℝ) / (DGInt : ℝ)) +
          q2c1 s * ((m1Int : ℝ) / (DGInt : ℝ)) +
          q2c2 s * ((m2Int : ℝ) / (DGInt : ℝ) ^ 2) =
        (q2c0 s * (m0Int : ℝ) * (DGInt : ℝ) + q2c1 s * (m1Int : ℝ) * (DGInt : ℝ) +
          q2c2 s * (m2Int : ℝ)) / (DGInt : ℝ) ^ 2 by field_simp [hDG_pos.ne']]
    rw [lt_div_iff₀ hD2]
    have hm_pos : (0 : ℝ) < (m0Int : ℝ) ∧ (0 : ℝ) < (m1Int : ℝ) := by
      constructor <;> exact_mod_cast (by decide +kernel : (0 : ℤ) < _)
    have hq_lo : (519704 / 100000 : ℝ) ^ 2 - 3 < q2c0 s ∧
        (519704 / 100000 : ℝ) < q2c1 s ∧ q2c2 s = 1 := by
      unfold q2c0 q2c1 q2c2; exact ⟨by nlinarith, by linarith, rfl⟩
    have hlhs_hi : (s - 1) * q2Den s <
        (519705 / 100000 - 1 : ℝ) * ((519705 / 100000 - 2) * (519705 / 100000 + 1) ^ 2) := by
      unfold q2Den; nlinarith
    have hnum_gap : (519705 / 100000 - 1 : ℝ) * ((519705 / 100000 - 2) * (519705 / 100000 + 1) ^ 2) *
          (normV2Int : ℝ) * (DGInt : ℝ) ^ 2 <
        ((519704 / 100000 : ℝ) ^ 2 - 3) * (m0Int : ℝ) * (DGInt : ℝ) +
        (519704 / 100000 : ℝ) * (m1Int : ℝ) * (DGInt : ℝ) + (m2Int : ℝ) := by
      norm_num [normV2Int, DGInt, m0Int, m1Int, m2Int]
    nlinarith [mul_pos hv_pos hD2, mul_pos hm_pos.1 hDG_pos, mul_pos hm_pos.2 hDG_pos]
  exact hclear
""")
    else:
        out.append("""
theorem no_degree3_interval_majorant {s : ℝ} (hs : 5 < s) (hc : s ^ 3 - 2 * s ^ 2 - 17 * s + 2 = 0) :
    let vhat : EndSpace 1 1 := ((‖vVec‖ : ℝ)⁻¹ : ℂ) • vVec
    let z : Datum Pt :=
      (spectralLawPt Ustrat_unitary Vstrat_unitary ((Bmat Ustrat Vstrat).toEuclideanLin vhat),
       s - (⟪vhat, (Emat Ustrat Vstrat).toEuclideanLin vhat⟫_ℂ).re)
    z ∈ PhysPairs s ∧
    z.2 < lin (fun x : Pt => full s (s - x.val) (1 - (s - x.val) / (s + 2))) z.1 ∧
    (¬ ∃ p : ℝ[X], p.natDegree ≤ 3 ∧
      (∀ x ∈ Icc (-2 : ℝ) 2, 1 / (s - x) ≤ p.eval x) ∧
      pass s (p.comp (C s - X)) ∧
      lin (fun x : Pt => p.eval x.val) z.1 ≤ z.2) ∧
    (¬ ∃ p : ℝ[X], p.natDegree ≤ 3 ∧
      (∀ x ∈ Icc (-2 : ℝ) 2, 1 / (s - x) ≤ p.eval x) ∧
      ∀ y ∈ PhysPairs s, lin (fun x : Pt => p.eval x.val) y.1 ≤ y.2) := by
  refine no_deg3_of_witness hs hc Ustrat_unitary Vstrat_unitary vVec hvVec_ne he0_vVec ?_
  dsimp only
  rw [hBmat_vVec, hMmat_hVec, hm0_eq, hm1_eq, hm2_eq, hm3_eq, hnorm_vVec]
  obtain ⟨hlo, hhi⟩ := cubic_root_bounds hs hc
  have hden_pos : 0 < q3Den s := by unfold q3Den; nlinarith
  have hDG_pos : (0 : ℝ) < (DGInt : ℝ) := by exact_mod_cast hN_pos.2.2
  have hv_pos : (0 : ℝ) < (normV2Int : ℝ) := by
    have : (0 : ℤ) < normV2Int := by decide +kernel
    exact_mod_cast this
  rw [lt_div_iff₀ hv_pos, lt_div_iff₀ hden_pos]
  have hD2 : (0 : ℝ) < (DGInt : ℝ) ^ 2 := by positivity
  rw [show q3c0 s * ((m0Int : ℝ) / (DGInt : ℝ)) +
        q3c1 s * ((m1Int : ℝ) / (DGInt : ℝ)) +
        q3c2 s * ((m2Int : ℝ) / (DGInt : ℝ) ^ 2) +
        q3c3 s * ((m3Int : ℝ) / (DGInt : ℝ) ^ 2) =
      (q3c0 s * (m0Int : ℝ) * (DGInt : ℝ) + q3c1 s * (m1Int : ℝ) * (DGInt : ℝ) +
        q3c2 s * (m2Int : ℝ) + q3c3 s * (m3Int : ℝ)) / (DGInt : ℝ) ^ 2 by
      field_simp [hDG_pos.ne']]
  rw [lt_div_iff₀ hD2]
  have hm_pos : (0 : ℝ) < (m0Int : ℝ) ∧ (0 : ℝ) < (m1Int : ℝ) ∧ (0 : ℝ) < (m2Int : ℝ) := by
    refine ⟨?_, ?_, ?_⟩ <;> exact_mod_cast (by decide +kernel : (0 : ℤ) < _)
  have hq_lo : (519704 / 100000 : ℝ) ^ 3 + 2 * (519704 / 100000) ^ 2 - 3 * (519704 / 100000) - 8 < q3c0 s ∧
      (519704 / 100000 : ℝ) ^ 2 + 2 * (519704 / 100000) - 3 < q3c1 s ∧
      (519704 / 100000 : ℝ) + 2 < q3c2 s ∧ q3c3 s = 1 := by
    unfold q3c0 q3c1 q3c2 q3c3
    exact ⟨by nlinarith, by nlinarith, by linarith, rfl⟩
  have hlhs_hi : (s - 1) * q3Den s <
      (519705 / 100000 - 1 : ℝ) * ((519705 / 100000 - 2) * (519705 / 100000 + 1) ^ 2 * (519705 / 100000 + 2)) := by
    unfold q3Den; nlinarith
  have hnum_gap :
      (519705 / 100000 - 1 : ℝ) * ((519705 / 100000 - 2) * (519705 / 100000 + 1) ^ 2 * (519705 / 100000 + 2)) *
        (normV2Int : ℝ) * (DGInt : ℝ) ^ 2 <
      ((519704 / 100000 : ℝ) ^ 3 + 2 * (519704 / 100000) ^ 2 - 3 * (519704 / 100000) - 8) *
        (m0Int : ℝ) * (DGInt : ℝ) +
      ((519704 / 100000 : ℝ) ^ 2 + 2 * (519704 / 100000) - 3) * (m1Int : ℝ) * (DGInt : ℝ) +
      ((519704 / 100000 : ℝ) + 2) * (m2Int : ℝ) + (m3Int : ℝ) := by
    norm_num [normV2Int, DGInt, m0Int, m1Int, m2Int, m3Int]
  nlinarith [mul_pos hv_pos hD2, mul_pos hm_pos.1 hDG_pos, mul_pos hm_pos.2.1 hDG_pos, hm_pos.2.2]
""")
    out.append(f"end {ns}")
    out_path.write_text("\n".join(out) + "\n")
    print(f"Wrote {out_path} ({len(out)} lines)")


def main():
    json_path = Path(sys.argv[1])
    out_dir = Path(sys.argv[2])
    out_dir.mkdir(parents=True, exist_ok=True)
    data = json.loads(json_path.read_text())
    build_witness("k2", data["k2"], out_dir / "WitnessK2.lean")
    build_witness("k3", data["k3"], out_dir / "WitnessK3.lean")


if __name__ == "__main__":
    main()
