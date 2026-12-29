import TwoPhaseBlock

/-! Lower bounds on the sum of the three largest eigenvalues `J = w 6 + w 7 + w 8`
of a trace-1 block-positive Hermitian operator on `ℂ³ ⊗ ℂ³` (ordered eigenvalues
`w 0 ≤ ... ≤ w 8`, `n = -w 0`):
1. `three_largest_second_neg`: `w 6 + w 7 + w 8 ≥ -3 * w 1` (nontrivial when `w 1 < 0`).
2. `three_largest_380`: `n ≥ 38/100 → w 6 + w 7 + w 8 ≥ 3 * n - (27/10) * (1 - 2 * n)^2`.
3. `three_largest_395`: `n ≥ 395/1000 → w 6 + w 7 + w 8 ≥ 3 * n - (22/10) * (1 - 2 * n)^2`.

Reference: a22886/low-dim-ASEP-APPT, `lem:three` (`main.tex:475-595`) and
`checks/constants.py:42-57`. Zero certificates; pure analytic proof + exact
rational comparisons discharged by `norm_num`. -/
noncomputable section
open Matrix
open scoped ComplexConjugate
namespace Qutrit.Three

/-! ### 1. Unitary invariance of `Block` and local frame conjugation -/

private theorem unitary_conj_herm {W K : Op} (hW : W.IsHermitian) :
    (K * W * Kᴴ).IsHermitian := by
  rw [IsHermitian, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose,
    hW.eq, Matrix.mul_assoc]

private theorem orbit_herm (V : Frame) (w : Spec) : (orbit V w).IsHermitian := by
  rw [IsHermitian, orbit, conjTranspose_mul, conjTranspose_mul,
    conjTranspose_conjTranspose, Matrix.mul_assoc]
  congr 2; ext i j; by_cases hij : i = j <;> simp [hij, eq_comm]

private theorem orbit_eigvec {V : Frame} (hv : Unitary V) (w : Spec) (k : Fin 9) :
    orbit V w *ᵥ V.col k = (w k : ℂ) • V.col k := by
  have hcol : Vᴴ *ᵥ V.col k = Pi.single k 1 := by
    funext j
    have := congrArg (fun M : Matrix (Fin 9) (Fin 9) ℂ => M j k) hv.1
    simpa [Matrix.mul_apply, mulVec, dotProduct, one_apply, Pi.single_apply] using this
  change (V * diagonal (fun i => (w i : ℂ)) * Vᴴ) *ᵥ V.col k = _
  rw [Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec, hcol]
  funext p
  simp [mulVec, dotProduct, diagonal_apply, Pi.single_apply, mul_comm]

private theorem kron_block {V : Frame} {w : Spec} (hbl : Block V w)
    {U₁ U₂ : Matrix Tri Tri ℂ} :
    PositiveOnProducts (pairing (kronOp U₁ U₂ * orbit V w * (kronOp U₁ U₂)ᴴ)) := by
  intro a b
  let K := kronOp U₁ U₂
  have h1 : pairing (K * orbit V w * Kᴴ) (outer (productVec a b)) =
      pairing (orbit V w) (outer (Kᴴ *ᵥ productVec a b)) := by
    change (Matrix.trace (K * orbit V w * Kᴴ * outer (productVec a b))).re = _
    rw [Matrix.mul_assoc (K * orbit V w), trace_mul_cycle, trace_mul_comm]
    have hout : Kᴴ * outer (productVec a b) * K = outer (Kᴴ *ᵥ productVec a b) := by
      ext i j
      simp only [outer, vecMulVec_apply, Matrix.mul_apply, conjTranspose_apply,
        mulVec, dotProduct, Pi.star_apply, star_sum, star_mul, star_star,
        Finset.sum_mul, Finset.mul_sum]
      apply Finset.sum_congr rfl; intro k _
      apply Finset.sum_congr rfl; intro l _; ring
    rw [hout]; rfl
  rw [h1]
  have hK' : Kᴴ = kronOp U₁ᴴ U₂ᴴ := by unfold K kronOp; rw [conjTranspose_kronecker]
  rw [hK', kron_product]
  exact (block_iff V w).mp hbl (U₁ᴴ *ᵥ a) (U₂ᴴ *ᵥ b)

private theorem qenergy_kron_conj (K W : Op) (hK : Kᴴ * K = 1 ∧ K * Kᴴ = 1) (v : Ket) :
    qenergy (K * W * Kᴴ) (K *ᵥ v) = qenergy W v := by
  have h1 : (K * W * Kᴴ) *ᵥ (K *ᵥ v) = K *ᵥ (W *ᵥ v) := by
    rw [mulVec_mulVec, Matrix.mul_assoc, hK.1, Matrix.mul_one, ← mulVec_mulVec]
  change (star (K *ᵥ v) ⬝ᵥ ((K * W * Kᴴ) *ᵥ (K *ᵥ v))).re = (star v ⬝ᵥ (W *ᵥ v)).re
  rw [h1, star_mulVec, dotProduct_mulVec, vecMul_vecMul, hK.1, vecMul_one]

private theorem basis_orthonormal (p q : ℝ) (hp : 0 ≤ p) (hq : 0 ≤ q) (hsum : p + q = 1) :
    let f : Fin 3 → Ket :=
      ![fun ij => if ij = (0, 1) then 1 else 0,
        fun ij => if ij = (1, 0) then 1 else 0,
        fun ij => if ij = (0, 0) then (√q : ℂ) else if ij = (1, 1) then -(√p : ℂ) else 0]
    ∀ i j : Fin 3, star (f i) ⬝ᵥ f j = if i = j then 1 else 0 := by
  intro f i j
  have hpp : (√p : ℂ) * (√p : ℂ) = (p : ℂ) := by exact_mod_cast Real.mul_self_sqrt hp
  have hqq : (√q : ℂ) * (√q : ℂ) = (q : ℂ) := by exact_mod_cast Real.mul_self_sqrt hq
  fin_cases i <;> fin_cases j <;>
    simp [f, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_three,
      Complex.conj_ofReal, hpp, hqq]
  exact_mod_cast (by linarith : q + p = 1)

private theorem three_frame_sum_eq (W : Op) {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (hsum : p + q = 1) :
    let f : Fin 3 → Ket :=
      ![fun ij => if ij = (0, 1) then 1 else 0,
        fun ij => if ij = (1, 0) then 1 else 0,
        fun ij => if ij = (0, 0) then (√q : ℂ) else if ij = (1, 1) then -(√p : ℂ) else 0]
    let c := (W (0, 0) (0, 0)).re + (W (0, 1) (0, 1)).re +
             (W (1, 0) (1, 0)).re + (W (1, 1) (1, 1)).re
    ∑ j : Fin 3, qenergy W (f j) = c - qenergy W (chiVec p q) := by
  intro f c
  have hpp : (√p : ℂ) * (√p : ℂ) = (p : ℂ) := by exact_mod_cast Real.mul_self_sqrt hp
  have hqq : (√q : ℂ) * (√q : ℂ) = (q : ℂ) := by exact_mod_cast Real.mul_self_sqrt hq
  have h01 : qenergy W (f 0) = (W (0, 1) (0, 1)).re := by
    simp [qenergy, qform, f, dotProduct, mulVec]
  have h10 : qenergy W (f 1) = (W (1, 0) (1, 0)).re := by
    simp [qenergy, qform, f, dotProduct, mulVec]
  have hdiag : qenergy W (f 2) + qenergy W (chiVec p q) =
      (W (0, 0) (0, 0)).re + (W (1, 1) (1, 1)).re := by
    have hsum_c : qform W (f 2) (f 2) + qform W (chiVec p q) (chiVec p q) =
        W (0, 0) (0, 0) + W (1, 1) (1, 1) := by
      simp only [qform, f, chiVec, dotProduct, mulVec, Pi.star_apply,
        Fintype.sum_prod_type, Fin.sum_univ_three, Matrix.cons_val_two, Matrix.tail_cons,
        Matrix.head_cons]
      simp [Complex.conj_ofReal]
      have hpq_sq : (√p : ℂ)^2 + (√q : ℂ)^2 = 1 := by
        rw [sq, sq, hpp, hqq]; exact_mod_cast hsum
      linear_combination (W (0, 0) (0, 0) + W (1, 1) (1, 1)) * hpq_sq
    have hre := congrArg Complex.re hsum_c
    simpa [qenergy, Complex.add_re] using hre
  rw [Fin.sum_univ_three, h01, h10]
  dsimp only [c]; linarith

private theorem unitary_conj_frame {K : Op} {V : Frame} (hK : Kᴴ * K = 1 ∧ K * Kᴴ = 1) (hv : Unitary V) :
    Unitary (K * V) :=
  ⟨by rw [conjTranspose_mul, Matrix.mul_assoc Vᴴ, ← Matrix.mul_assoc Kᴴ, hK.1,
          Matrix.one_mul, hv.1],
   by rw [conjTranspose_mul, Matrix.mul_assoc K, ← Matrix.mul_assoc V, hv.2,
          Matrix.one_mul, hK.2]⟩

private theorem orbit_kron_eq (K : Op) (V : Frame) (w : Spec) :
    K * orbit V w * Kᴴ = orbit (K * V) w := by
  simp only [orbit, conjTranspose_mul, Matrix.mul_assoc]

private theorem trace_re_eq_one {V : Frame} (hv : Unitary V) {w : Spec} (hw : total w = 1) :
    ∑ ij : Ix, (orbit V w ij ij).re = 1 := by
  have ht : tr (orbit V w) = 1 := by rw [trace_orbit hv]; exact hw
  simpa [tr, Matrix.trace, diag_apply, Complex.re_sum] using ht

/-! ### 2. First bound: `w 6 + w 7 + w 8 ≥ -3 * w 1` -/

/-- If `W = orbit V w` is trace-1, ordered (`Monotone w`), and block-positive, then
`w 6 + w 7 + w 8 ≥ -3 * w 1` (nontrivial whenever `w 1 < 0`). -/
theorem three_largest_second_neg {V : Frame} (hv : Unitary V) {w : Spec}
    (hw : Monotone w) (hbl : Block V w) :
    -3 * w 1 ≤ w 6 + w 7 + w 8 := by
  have hli : ∀ α β : ℂ, α • V.col 0 + β • V.col 1 = 0 → α = 0 ∧ β = 0 := by
    intro α β h
    have h0 : star (V.col 0) ⬝ᵥ V.col 0 = 1 := by
      change overlap (V.col 0) (V.col 0) = 1; rw [overlap_matrix, hv.1, one_apply_eq]
    have h1 : star (V.col 1) ⬝ᵥ V.col 1 = 1 := by
      change overlap (V.col 1) (V.col 1) = 1; rw [overlap_matrix, hv.1, one_apply_eq]
    have h01 : star (V.col 0) ⬝ᵥ V.col 1 = 0 := by
      change overlap (V.col 0) (V.col 1) = 0; rw [overlap_matrix, hv.1, one_apply_ne (by decide)]
    have h10 : star (V.col 1) ⬝ᵥ V.col 0 = 0 := by
      change overlap (V.col 1) (V.col 0) = 0; rw [overlap_matrix, hv.1, one_apply_ne (by decide)]
    constructor
    · have := congrArg (fun z : Ket => star (V.col 0) ⬝ᵥ z) h
      simpa [dotProduct_add, dotProduct_smul, h0, h01] using this
    · have := congrArg (fun z : Ket => star (V.col 1) ⬝ᵥ z) h
      simpa [dotProduct_add, dotProduct_smul, h1, h10] using this
  obtain ⟨v, hv1, hdet, α, β, hveq⟩ := rank_le_two_in_span hli
  have hev_le : qenergy (orbit V w) v ≤ w 1 := by
    have hv_norm : ‖α‖^2 + ‖β‖^2 = 1 := by
      have h0 : star (V.col 0) ⬝ᵥ V.col 0 = 1 := by
        change overlap (V.col 0) (V.col 0) = 1; rw [overlap_matrix, hv.1, one_apply_eq]
      have h1 : star (V.col 1) ⬝ᵥ V.col 1 = 1 := by
        change overlap (V.col 1) (V.col 1) = 1; rw [overlap_matrix, hv.1, one_apply_eq]
      have h01 : star (V.col 0) ⬝ᵥ V.col 1 = 0 := by
        change overlap (V.col 0) (V.col 1) = 0; rw [overlap_matrix, hv.1, one_apply_ne (by decide)]
      have h10 : star (V.col 1) ⬝ᵥ V.col 0 = 0 := by
        change overlap (V.col 1) (V.col 0) = 0; rw [overlap_matrix, hv.1, one_apply_ne (by decide)]
      rw [hveq, star_add, star_smul, star_smul, add_dotProduct, dotProduct_add, dotProduct_add,
        smul_dotProduct, smul_dotProduct, smul_dotProduct, smul_dotProduct,
        dotProduct_smul, dotProduct_smul, dotProduct_smul, dotProduct_smul,
        h0, h1, h01, h10] at hv1
      have hre := congrArg Complex.re hv1
      simp only [smul_eq_mul, mul_one, mul_zero, add_zero, zero_add, Complex.add_re,
        Complex.one_re, Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow,
        Complex.ofReal_re] at hre
      exact hre
    have hWv : orbit V w *ᵥ v = (α * (w 0 : ℂ)) • V.col 0 + (β * (w 1 : ℂ)) • V.col 1 := by
      rw [hveq, mulVec_add, mulVec_smul, mulVec_smul, orbit_eigvec hv w 0, orbit_eigvec hv w 1,
        smul_smul, smul_smul]
    have h0 : star (V.col 0) ⬝ᵥ V.col 0 = 1 := by
      change overlap (V.col 0) (V.col 0) = 1; rw [overlap_matrix, hv.1, one_apply_eq]
    have h1 : star (V.col 1) ⬝ᵥ V.col 1 = 1 := by
      change overlap (V.col 1) (V.col 1) = 1; rw [overlap_matrix, hv.1, one_apply_eq]
    have h01 : star (V.col 0) ⬝ᵥ V.col 1 = 0 := by
      change overlap (V.col 0) (V.col 1) = 0; rw [overlap_matrix, hv.1, one_apply_ne (by decide)]
    have h10 : star (V.col 1) ⬝ᵥ V.col 0 = 0 := by
      change overlap (V.col 1) (V.col 0) = 0; rw [overlap_matrix, hv.1, one_apply_ne (by decide)]
    have heq_e : qenergy (orbit V w) v = ‖α‖^2 * w 0 + ‖β‖^2 * w 1 := by
      change (star v ⬝ᵥ (orbit V w *ᵥ v)).re = _
      rw [hWv, hveq, star_add, star_smul, star_smul, add_dotProduct, dotProduct_add,
        dotProduct_add, smul_dotProduct, smul_dotProduct, smul_dotProduct, smul_dotProduct,
        dotProduct_smul, dotProduct_smul, dotProduct_smul, dotProduct_smul,
        h0, h1, h01, h10]
      simp only [smul_eq_mul, mul_one, mul_zero, add_zero, zero_add, Complex.add_re]
      have hs (z : ℂ) (r : ℝ) : (star z * (z * (r : ℂ))).re = ‖z‖^2 * r := by
        rw [← mul_assoc, Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow,
          ← Complex.ofReal_mul, Complex.ofReal_re]
      rw [hs α (w 0), hs β (w 1)]
    rw [heq_e]
    have h01_le : w 0 ≤ w 1 := hw (by decide : (0 : Fin 9) ≤ 1)
    have hmul : ‖α‖^2 * w 0 ≤ ‖α‖^2 * w 1 := mul_le_mul_of_nonneg_left h01_le (sq_nonneg ‖α‖)
    calc ‖α‖^2 * w 0 + ‖β‖^2 * w 1
        ≤ ‖α‖^2 * w 1 + ‖β‖^2 * w 1 := by linarith only [hmul]
      _ = (‖α‖^2 + ‖β‖^2) * w 1 := by ring
      _ = w 1 := by rw [hv_norm, one_mul]
  obtain ⟨U₁, U₂, p, q, hU₁, hU₂, hq0, hqp, hpq, hKv⟩ := schmidt_rank_two_frame hv1 hdet
  let K := kronOp U₁ U₂
  have hK : Kᴴ * K = 1 ∧ K * Kᴴ = 1 := kron_unitary hU₁ hU₂
  let W' := K * orbit V w * Kᴴ
  have hpos' : PositiveOnProducts (pairing W') := kron_block hbl
  have hχ_eq : qenergy W' (chiVec p q) ≤ w 1 := by
    have hchi : K *ᵥ v = chiVec p q := hKv
    rw [← hchi, qenergy_kron_conj K (orbit V w) hK v]
    exact hev_le
  have hfl := two_qubit_floor hpos' (hq0.trans hqp) hq0 hpq
  set c := (W' (0, 0) (0, 0)).re + (W' (0, 1) (0, 1)).re +
           (W' (1, 0) (1, 0)).re + (W' (1, 1) (1, 1)).re
  have hc_ge : -2 * w 1 ≤ c := by linarith
  let f : Fin 3 → Ket :=
    ![fun ij => if ij = (0, 1) then 1 else 0,
      fun ij => if ij = (1, 0) then 1 else 0,
      fun ij => if ij = (0, 0) then (√q : ℂ) else if ij = (1, 1) then -(√p : ℂ) else 0]
  have hky := ky_fan_three (unitary_conj_frame hK hv) hw f
    (basis_orthonormal p q (hq0.trans hqp) hq0 hpq)
  have hsum := three_frame_sum_eq W' (hq0.trans hqp) hq0 hpq
  rw [← orbit_kron_eq K V w] at hky
  linarith

/-! ### 3. Pure scalar concavity lemma (parameterized by exact rationals) -/

private structure ThreeParams where
  n₀ : ℝ
  h : ℝ
  l : ℝ
  A : ℝ
  B : ℝ
  m : ℝ
  ℓ : ℝ
  hn₀ : 38/100 ≤ n₀
  hn₀_hi : n₀ < 1/2
  hh_pos : 0 < h
  h3h : 3 * h ≤ ℓ
  hl_pos : 0 < l
  hl_lt1 : l < 1
  hroot : (1/l - 1)^2 ≤ 1 - (1 - 2*n₀)/n₀ - ((1 - 2*n₀)/n₀)^2 / 4
  hf_lt1 : (1 - 2*n₀)/n₀ + ((1 - 2*n₀)/n₀)^2 / 4 < 1
  hA_ge : 1/2 + (415/1000) * l ≤ A
  hB_ge : (354/1000) * l ≤ B
  hB_nn : 0 ≤ B
  hm_sq : m^2 < 3 * n₀ * h
  hm_nn : 0 ≤ m
  hhe_le : h * (1 - 2*n₀)^2 ≤ 15/100
  hquad0_c : 0 < 8/10 - A
  hquad0_g : 0 < A / ((1 - 2*n₀)/n₀) - B
  hquad0_d : (8/10 - A - B)^2 < 4 * (8/10 - A) * (A / ((1 - 2*n₀)/n₀) - B)
  hquadm_c : 0 < m - A - h * (1 - 2*n₀)
  hquadm_g : 0 < A / ((1 - 2*n₀)/n₀) - (h * (1 - 2*n₀))/2 - B
  hquadm_d : (m - A - h * (1 - 2*n₀) - B)^2 <
    4 * (m - A - h * (1 - 2*n₀)) * (A / ((1 - 2*n₀)/n₀) - (h * (1 - 2*n₀))/2 - B)

private theorem quad_upper {A B c₀ b upper y : ℝ}
    (hc₀ : 0 < c₀) (hB : 0 ≤ B) (hy : 0 ≤ y)
    (_hc : 0 < upper - A - b) (hg : 0 < A / c₀ - b / 2 - B)
    (hd : (upper - A - b - B)^2 < 4 * (upper - A - b) * (A / c₀ - b / 2 - B)) :
    (A + B * y) * (1 - y^2 / (c₀ * (1 + y))) + b * (1 + y^2 / (2 * (1 + y))) ≤ upper := by
  have h1y : 0 < 1 + y := by linarith
  have hdiff : (A + B * y) * (1 - y^2 / (c₀ * (1 + y))) + b * (1 + y^2 / (2 * (1 + y))) ≤
      A + b + B * y - (A / c₀ - b / 2) * (y^2 / (1 + y)) := by
    have he : (A + B * y) * (1 - y^2 / (c₀ * (1 + y))) + b * (1 + y^2 / (2 * (1 + y))) =
        A + b + B * y - (A / c₀ - b / 2) * (y^2 / (1 + y)) - (B / c₀) * (y^3 / (1 + y)) := by
      field_simp [hc₀.ne', h1y.ne']; ring
    have hnn : 0 ≤ (B / c₀) * (y^3 / (1 + y)) := by positivity
    linarith
  have hquad_pos : 0 ≤ upper - (A + b + B * y - (A / c₀ - b / 2) * (y^2 / (1 + y))) := by
    set c₁ := upper - A - b
    set g := A / c₀ - b / 2 - B
    have he : (upper - (A + b + B * y - (A / c₀ - b / 2) * (y^2 / (1 + y)))) * (1 + y) =
        c₁ + (c₁ - B) * y + g * y^2 := by
      dsimp only [c₁, g]; field_simp [h1y.ne']; ring
    have hpos : 0 < 4 * g * (c₁ + (c₁ - B) * y + g * y^2) := by
      have hid : 4 * g * (c₁ + (c₁ - B) * y + g * y^2) =
          (2 * g * y + (c₁ - B))^2 + (4 * c₁ * g - (c₁ - B)^2) := by ring
      rw [hid]; nlinarith [sq_nonneg (2 * g * y + (c₁ - B))]
    have hnn : 0 ≤ c₁ + (c₁ - B) * y + g * y^2 := by nlinarith
    nlinarith
  linarith

private theorem scalar_L_bound (P : ThreeParams) {n e y a L : ℝ}
    (hn_lo : P.n₀ ≤ n) (hn_pos : 0 < n) (he_eq : e = 1 - 2 * n)
    (hy_nn : 0 ≤ y) (h1y_pos : 0 < 1 + y) (ha_nn : 0 ≤ a)
    (ha_eq : a = e - n * y^2 / (1 + y))
    (hL_le_a : L ≤ a) (hL_quad : 2 * L ≤ a + (1 + y) / n * L^2) :
    L ≤ P.l * a := by
  set c₀ := (1 - 2 * P.n₀) / P.n₀
  have hn₀_pos : 0 < P.n₀ := by linarith only [P.hn₀]
  have he_n_le : e / n ≤ c₀ := by
    rw [he_eq]; dsimp only [c₀]
    rw [div_le_div_iff₀ hn_pos hn₀_pos]; nlinarith only [hn_lo]
  set f := (1 + y) * a / n
  have hf_le : f ≤ c₀ + c₀^2 / 4 := by
    have hf1 : f = (e / n) * (1 + y) - y^2 := by
      dsimp only [f]; rw [ha_eq]; field_simp [hn_pos.ne', h1y_pos.ne']
    have hf2 : (e / n) * (1 + y) - y^2 ≤ c₀ * (1 + y) - y^2 := by
      linarith only [mul_le_mul_of_nonneg_right he_n_le h1y_pos.le]
    have hf3 : c₀ * (1 + y) - y^2 = c₀ + c₀^2 / 4 - (y - c₀ / 2)^2 := by ring
    linarith only [hf1, hf2, hf3, sq_nonneg (y - c₀ / 2)]
  have hf_lt1 : f < 1 := hf_le.trans_lt P.hf_lt1
  rcases ha_nn.eq_or_lt with ha0 | ha_pos
  · rw [← ha0] at hL_le_a ⊢; linarith only [hL_le_a]
  · set r := L / a
    have hr_le1 : r ≤ 1 := (div_le_one ha_pos).mpr hL_le_a
    have hquad_r : 0 ≤ f * r^2 - 2 * r + 1 := by
      have h1 := div_le_div_of_nonneg_right hL_quad ha_pos.le
      have he : (a + (1 + y) / n * L^2) / a = 1 + f * r^2 := by
        dsimp only [f, r]; field_simp [ha_pos.ne', hn_pos.ne']
      have h2 : 2 * r = 2 * L / a := by dsimp only [r]; ring
      linarith only [h1, he, h2]
    by_contra! hgt
    have hr_gt_l : P.l < r := (lt_div_iff₀ ha_pos).mpr hgt
    have hgl_le : f * P.l^2 - 2 * P.l + 1 ≤ 0 := by
      have hfl : f ≤ 1 - (1 / P.l - 1)^2 := by
        have hrt := P.hroot; dsimp only [c₀] at hf_le; linarith only [hrt, hf_le]
      have h1 := mul_le_mul_of_nonneg_right hfl (sq_nonneg P.l)
      have h2 : (1 - (1 / P.l - 1)^2) * P.l^2 - 2 * P.l + 1 = 0 := by
        field_simp [P.hl_pos.ne']; ring
      linarith only [h1, h2]
    have hdiff : (f * P.l^2 - 2 * P.l + 1) - (f * r^2 - 2 * r + 1) =
        (r - P.l) * (2 - f * (r + P.l)) := by ring
    have hpos : 0 < (r - P.l) * (2 - f * (r + P.l)) := by
      have hf_nn : 0 ≤ f := div_nonneg (mul_nonneg h1y_pos.le ha_pos.le) hn_pos.le
      have hr_sum : r + P.l ≤ 2 := by linarith only [hr_le1, P.hl_lt1]
      have hfl_lt2 : f * (r + P.l) < 2 := by nlinarith only [hf_lt1, hf_nn, hr_sum, P.hl_pos, hr_gt_l]
      exact mul_pos (by linarith only [hr_gt_l]) (by linarith only [hfl_lt2])
    linarith only [hgl_le, hquad_r, hdiff, hpos]

private theorem scalar_concavity {n₀ e z k s₁ s₂ s : ℝ}
    (hn₀_pos : 0 < n₀) (hs₁_pos : 0 < s₁) (hs₂_nn : 0 ≤ s₂) (hs_nn : 0 ≤ s)
    (hs_lt : s < s₂) (hs_gt : s₁ < s)
    (hphi : √(3 * n₀ * s) ≤ e * z + s / (2 * k))
    (hfail1 : e * z + s₁ / (2 * k) < √(3 * n₀ * s₁))
    (hfail2 : e * z + s₂ / (2 * k) < √(3 * n₀ * s₂)) : False := by
  have hne_s : s₁ < s₂ := hs_gt.trans hs_lt
  have hd_pos : 0 < s₂ - s₁ := sub_pos.mpr hne_s
  let lam := (s - s₁) / (s₂ - s₁)
  have hlam0 : 0 ≤ lam := div_nonneg (sub_nonneg.mpr hs_gt.le) hd_pos.le
  have hlam1 : lam ≤ 1 := (div_le_one hd_pos).mpr (by linarith only [hs_lt])
  have hs_mix : s = (1 - lam) * s₁ + lam * s₂ := by
    have h1 : lam * (s₂ - s₁) = s - s₁ := div_mul_cancel₀ (s - s₁) hd_pos.ne'
    linarith only [h1]
  have hconc : (1 - lam) * √(3 * n₀ * s₁) + lam * √(3 * n₀ * s₂) ≤ √(3 * n₀ * s) := by
    have hnn1 : 0 ≤ 3 * n₀ * s₁ := mul_nonneg (mul_nonneg (by norm_num) hn₀_pos.le) hs₁_pos.le
    have hnn2 : 0 ≤ 3 * n₀ * s₂ := mul_nonneg (mul_nonneg (by norm_num) hn₀_pos.le) hs₂_nn
    have hnns : 0 ≤ 3 * n₀ * s := mul_nonneg (mul_nonneg (by norm_num) hn₀_pos.le) hs_nn
    apply le_of_sq_le_sq _ (Real.sqrt_nonneg _)
    rw [Real.sq_sqrt hnns]
    have hs1 : (√(3 * n₀ * s₁))^2 = 3 * n₀ * s₁ := Real.sq_sqrt hnn1
    have hs2 : (√(3 * n₀ * s₂))^2 = 3 * n₀ * s₂ := Real.sq_sqrt hnn2
    have hdiff : 3 * n₀ * s - ((1 - lam) * √(3 * n₀ * s₁) + lam * √(3 * n₀ * s₂))^2 =
        lam * (1 - lam) * (√(3 * n₀ * s₁) - √(3 * n₀ * s₂))^2 := by
      rw [hs_mix]; linear_combination -(1 - lam) * hs1 - lam * hs2
    have hnn : 0 ≤ lam * (1 - lam) * (√(3 * n₀ * s₁) - √(3 * n₀ * s₂))^2 :=
      mul_nonneg (mul_nonneg hlam0 (sub_nonneg.mpr hlam1)) (sq_nonneg _)
    linarith only [hdiff, hnn]
  have hmix_lt : e * z + s / (2 * k) <
      (1 - lam) * √(3 * n₀ * s₁) + lam * √(3 * n₀ * s₂) := by
    have hlin : e * z + s / (2 * k) =
        (1 - lam) * (e * z + s₁ / (2 * k)) + lam * (e * z + s₂ / (2 * k)) := by
      rw [hs_mix]; ring
    rw [hlin]
    by_cases hl0 : lam = 0
    · rw [hl0]; simp only [sub_zero, one_mul, zero_mul, add_zero]; exact hfail1
    · have hlp : 0 < lam := hlam0.lt_of_ne (Ne.symm hl0)
      have hterm1 : (1 - lam) * (e * z + s₁ / (2 * k)) ≤ (1 - lam) * √(3 * n₀ * s₁) :=
        mul_le_mul_of_nonneg_left hfail1.le (sub_nonneg.mpr hlam1)
      have hterm2 : lam * (e * z + s₂ / (2 * k)) < lam * √(3 * n₀ * s₂) :=
        mul_lt_mul_of_pos_left hfail2 hlp
      linarith only [hterm1, hterm2]
  linarith only [hphi, hconc, hmix_lt]

private theorem scalar_s_bound (P : ThreeParams) {n p q s d L : ℝ}
    (hn_lo : P.n₀ ≤ n) (hn_hi : n ≤ 1/2)
    (hq_pos : 0 < q) (hqp : q ≤ p) (hpq : p + q = 1)
    (hd_nn : 0 ≤ d) (hL_nn : 0 ≤ L) (hs_nn : 0 ≤ s) (hs_lt : s < 15/100)
    (hk_ge_n : n ≤ √(p * q))
    (hL_le_a : L ≤ 1 - n / √(p * q))
    (hL_quad : 2 * L ≤ (1 - n / √(p * q)) + (p / √(p * q)) / n * L^2)
    (hD_nn : 0 ≤ 1 - d - 2 * L - (n - s) / √(p * q))
    (hwt : √(3 * n * s) ≤ √(d * (1 - d - 2 * L - (n - s) / √(p * q))) + √(1 + p / √(p * q)) * L)
    (hs_zero : n = 1/2 → s = 0) :
    s ≤ P.h * (1 - 2 * n)^2 := by
  set e := 1 - 2 * n
  rcases (show 0 ≤ e by linarith).eq_or_lt with he0 | he_pos
  · have hn_half : n = 1/2 := by linarith
    rw [hs_zero hn_half, ← he0]; norm_num
  have hp_pos : 0 < p := hq_pos.trans_le hqp
  set k := √(p * q)
  have hk_pos : 0 < k := Real.sqrt_pos.mpr (mul_pos hp_pos hq_pos)
  set y := √(p / q) - 1
  have hy_nn : 0 ≤ y := by
    dsimp only [y]; have : 1 ≤ √(p / q) := by
      rw [Real.le_sqrt zero_le_one (by positivity), one_pow]
      exact (one_le_div hq_pos).mpr hqp
    linarith
  have h1y_pos : 0 < 1 + y := by linarith
  have hpk : p / k = 1 + y := by
    dsimp only [y, k]; rw [add_sub_cancel]
    rw [Real.sqrt_div hp_pos.le, Real.sqrt_mul hp_pos.le]
    have hsp : √p * √p = p := Real.mul_self_sqrt hp_pos.le
    have hsq : 0 < √q := Real.sqrt_pos.mpr hq_pos
    have hspp : 0 < √p := Real.sqrt_pos.mpr hp_pos
    field_simp [hsp, hsq.ne', hspp.ne']; exact (Real.sq_sqrt hp_pos.le).symm
  have hk_inv : 1 / k = 2 + y^2 / (1 + y) := by
    have hqp_inv : q / k = 1 / (1 + y) := by
      have : (p / k) * (q / k) = 1 := by
        rw [div_mul_div_comm, ← sq, Real.sq_sqrt (mul_nonneg hp_pos.le hq_pos.le),
          div_self (mul_pos hp_pos hq_pos).ne']
      rw [hpk] at this
      exact eq_one_div_of_mul_eq_one_right this
    have hsum_pq : 1 / k = p / k + q / k := by rw [← add_div, hpq]
    rw [hsum_pq, hpk, hqp_inv]
    field_simp [h1y_pos.ne']; ring
  set a := 1 - n / k
  have ha_eq : a = e - n * y^2 / (1 + y) := by
    dsimp only [a, e]
    rw [show n / k = n * (1 / k) by ring, hk_inv]; ring
  have ha_nn : 0 ≤ a := hL_nn.trans hL_le_a
  set c₀ := (1 - 2 * P.n₀) / P.n₀
  have hn₀_pos : 0 < P.n₀ := by linarith [P.hn₀]
  have hn_pos : 0 < n := hn₀_pos.trans_le hn_lo
  have hc₀_pos : 0 < c₀ := div_pos (by linarith [P.hn₀_hi]) hn₀_pos
  have he_n_le : e / n ≤ c₀ := by
    dsimp only [e, c₀]
    rw [div_le_div_iff₀ hn_pos hn₀_pos]; nlinarith
  have hL_le_la : L ≤ P.l * a :=
    scalar_L_bound P hn_lo hn_pos rfl hy_nn h1y_pos ha_nn ha_eq hL_le_a (by rwa [← hpk])
  -- Linear upper bound √(1 + p/k) = √(2 + y) ≤ 1.415 + 0.354 * y
  have hsqrt_2y : √(1 + p / k) ≤ 1 + (415/1000) + (354/1000) * y := by
    rw [hpk, show 1 + (1 + y) = 2 + y by ring]
    apply le_of_sq_le_sq _ (by linarith only [hy_nn])
    rw [Real.sq_sqrt (by linarith only [hy_nn])]
    nlinarith only [hy_nn, sq_nonneg y]
  -- Derive √(3 n₀ s) ≤ e * z + s / (2 k)
  set z := (P.A + P.B * y) * (1 - y^2 / (c₀ * (1 + y)))
  have hphi : √(3 * P.n₀ * s) ≤ e * z + s / (2 * k) := by
    have h3n_le : √(3 * P.n₀ * s) ≤ √(3 * n * s) :=
      Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right (by linarith only [hn_lo]) hs_nn)
    have ham : √(d * (1 - d - 2 * L - (n - s) / k)) ≤ a / 2 - L + s / (2 * k) := by
      have : 2 * √(d * (1 - d - 2 * L - (n - s) / k)) ≤ d + (1 - d - 2 * L - (n - s) / k) := by
        apply le_of_sq_le_sq _ (add_nonneg hd_nn hD_nn)
        rw [mul_pow, Real.sq_sqrt (mul_nonneg hd_nn hD_nn)]
        have hsq := sq_nonneg (d - (1 - d - 2 * L - (n - s) / k))
        linarith only [hsq]
      have hdiv : d + (1 - d - 2 * L - (n - s) / k) = a - 2 * L + s / k := by
        dsimp only [a]; rw [sub_div]; ring
      rw [hdiv] at this
      have hhalf : (a - 2 * L + s / k) / 2 = a / 2 - L + s / (2 * k) := by ring
      linarith only [this, hhalf]
    have hAB_L : (√(1 + p / k) - 1) * L ≤ ((415/1000) * P.l + (354/1000) * P.l * y) * a := by
      have hc_nn : 0 ≤ 415/1000 + (354/1000) * y := by linarith only [hy_nn]
      calc (√(1 + p / k) - 1) * L
          ≤ (415/1000 + (354/1000) * y) * L :=
            mul_le_mul_of_nonneg_right (by linarith only [hsqrt_2y]) hL_nn
        _ ≤ (415/1000 + (354/1000) * y) * (P.l * a) :=
            mul_le_mul_of_nonneg_left hL_le_la hc_nn
        _ = ((415/1000) * P.l + (354/1000) * P.l * y) * a := by ring
    have ha_ez : (P.A + P.B * y) * a ≤ e * z := by
      have hAB_nn : 0 ≤ P.A + P.B * y := by
        linarith only [P.hA_ge, P.hl_pos, mul_nonneg P.hB_nn hy_nn]
      have ha_ub : a ≤ e * (1 - y^2 / (c₀ * (1 + y))) := by
        rw [ha_eq]
        have hne : e / c₀ ≤ n := by
          rw [div_le_iff₀ hc₀_pos]
          have := mul_le_mul_of_nonneg_right he_n_le hn_pos.le
          rw [div_mul_cancel₀ _ hn_pos.ne'] at this; linarith only [this]
        have hmul := mul_le_mul_of_nonneg_right hne (div_nonneg (sq_nonneg y) h1y_pos.le)
        have hmul' : (e / c₀) * (y^2 / (1 + y)) ≤ n * y^2 / (1 + y) := by
          rw [show n * y^2 / (1 + y) = n * (y^2 / (1 + y)) by ring]; exact hmul
        have he : e * (1 - y^2 / (c₀ * (1 + y))) = e - (e / c₀) * (y^2 / (1 + y)) := by
          field_simp [hc₀_pos.ne', h1y_pos.ne']
        rw [he]; linarith only [hmul']
      calc (P.A + P.B * y) * a
          ≤ (P.A + P.B * y) * (e * (1 - y^2 / (c₀ * (1 + y)))) :=
            mul_le_mul_of_nonneg_left ha_ub hAB_nn
        _ = e * z := by dsimp only [z]; ring
    have hcoeff : a / 2 + ((415/1000) * P.l + (354/1000) * P.l * y) * a ≤ (P.A + P.B * y) * a := by
      have h1 := mul_le_mul_of_nonneg_right P.hA_ge ha_nn
      have h2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right P.hB_ge hy_nn) ha_nn
      linarith only [h1, h2]
    have hwt' : √(3 * n * s) ≤ √(d * (1 - d - 2 * L - (n - s) / k)) + L + (√(1 + p / k) - 1) * L := by
      linarith only [hwt]
    linarith only [h3n_le, hwt', ham, hAB_L, hcoeff, ha_ez]
  -- Endpoint failures at s₁ = h e² and s₂ = 15/100
  have he_ub : e ≤ 1 - 2 * P.n₀ := by linarith
  set s₁ := P.h * e^2
  set s₂ := (15/100 : ℝ)
  have hs₁_pos : 0 < s₁ := mul_pos P.hh_pos (sq_pos_of_pos he_pos)
  have hs₁_lt_s₂ : s₁ ≤ s₂ := by
    have : e^2 ≤ (1 - 2 * P.n₀)^2 := pow_le_pow_left₀ he_pos.le he_ub 2
    exact (mul_le_mul_of_nonneg_left this P.hh_pos.le).trans P.hhe_le
  have hk_half : 1 / (2 * k) = 1 + y^2 / (2 * (1 + y)) := by
    rw [show 1 / (2 * k) = (1 / k) / 2 by ring, hk_inv]; ring
  have hfail1 : e * z + s₁ / (2 * k) < √(3 * P.n₀ * s₁) := by
    have hzm : z + P.h * (1 - 2 * P.n₀) / (2 * k) ≤ P.m := by
      have he1 : z + P.h * (1 - 2 * P.n₀) / (2 * k) =
          (P.A + P.B * y) * (1 - y^2 / (c₀ * (1 + y))) +
          P.h * (1 - 2 * P.n₀) * (1 + y^2 / (2 * (1 + y))) := by
        rw [← hk_half]; dsimp only [z]; ring
      rw [he1]
      exact quad_upper hc₀_pos P.hB_nn hy_nn P.hquadm_c P.hquadm_g P.hquadm_d
    have hle1 : e * z + s₁ / (2 * k) ≤ e * P.m := by
      have hs1_le : e * P.h * e / (2 * k) ≤ e * (P.h * (1 - 2 * P.n₀) / (2 * k)) := by
        rw [← mul_div_assoc]
        apply div_le_div_of_nonneg_right _ (mul_nonneg (by norm_num) hk_pos.le)
        have h := mul_le_mul_of_nonneg_left he_ub (mul_nonneg he_pos.le P.hh_pos.le)
        linarith only [h]
      have h1 := mul_le_mul_of_nonneg_left hzm he_pos.le
      have hsq1 : s₁ / (2 * k) = e * P.h * e / (2 * k) := by dsimp only [s₁]; ring
      rw [hsq1]; linarith only [h1, hs1_le]
    have hlt2 : e * P.m < √(3 * P.n₀ * s₁) := by
      have hnn : 0 ≤ 3 * P.n₀ * s₁ := mul_nonneg (mul_nonneg (by norm_num) hn₀_pos.le) hs₁_pos.le
      have hsq : (e * P.m)^2 < (√(3 * P.n₀ * s₁))^2 := by
        rw [Real.sq_sqrt hnn, mul_pow]
        dsimp only [s₁]
        nlinarith only [P.hm_sq, sq_pos_of_pos he_pos]
      exact lt_of_pow_lt_pow_left₀ 2 (Real.sqrt_nonneg _) hsq
    linarith only [hle1, hlt2]
  have hfail2 : e * z + s₂ / (2 * k) < √(3 * P.n₀ * s₂) := by
    have hz0 : z ≤ 8/10 := by
      have h := quad_upper (A := P.A) (B := P.B) (upper := 8/10) (b := 0)
        hc₀_pos P.hB_nn hy_nn
        (by linarith only [P.hquad0_c])
        (by dsimp only [c₀]; rw [zero_div, sub_zero]; exact P.hquad0_g)
        (by simpa only [sub_zero, zero_div] using P.hquad0_d)
      dsimp only [z]; linarith only [h]
    have he_24 : e ≤ 24/100 := by linarith only [P.hn₀, hn_lo]
    have h2k_76 : (76/100 : ℝ) ≤ 2 * k := by linarith only [P.hn₀, hn_lo, hk_ge_n]
    have h1 : e * z ≤ (24/100) * (8/10) := by
      by_cases hzs : 0 ≤ z
      · calc e * z ≤ (24/100) * z := mul_le_mul_of_nonneg_right he_24 hzs
          _ ≤ (24/100) * (8/10) := mul_le_mul_of_nonneg_left hz0 (by norm_num)
      · have hzn : e * z ≤ 0 := mul_nonpos_of_nonneg_of_nonpos he_pos.le (by linarith only [hzs])
        linarith only [hzn]
    have h2 : s₂ / (2 * k) ≤ (15/100) / (76/100) := by
      dsimp only [s₂]; exact div_le_div_of_nonneg_left (by norm_num) (by norm_num) h2k_76
    have h3 : (24/100) * (8/10) + (15/100) / (76/100) < √(3 * (38/100) * (15/100)) := by
      have hsq : ((24/100 : ℝ) * (8/10) + (15/100) / (76/100))^2 <
          (√(3 * (38/100 : ℝ) * (15/100)))^2 := by
        rw [Real.sq_sqrt (by norm_num)]; norm_num
      exact lt_of_pow_lt_pow_left₀ 2 (Real.sqrt_nonneg _) hsq
    have h4 : √(3 * (38/100) * (15/100)) ≤ √(3 * P.n₀ * s₂) :=
      Real.sqrt_le_sqrt (by dsimp only [s₂]; nlinarith only [P.hn₀])
    linarith only [h1, h2, h3, h4]
  -- Exclude s ∈ [s₁, s₂] by concavity of √s
  by_contra! hs_gt
  exact scalar_concavity hn₀_pos hs₁_pos (by dsimp only [s₂]; norm_num) hs_nn hs_lt hs_gt
    hphi hfail1 hfail2

/-! ### 4. Main `lem:three` theorem and both parameter tuples -/

private theorem three_largest_of_params (P : ThreeParams) {V : Frame} (hv : Unitary V)
    {w : Spec} (hw : Monotone w) (htr : total w = 1) (hbl : Block V w)
    (hn_lo : P.n₀ ≤ -w 0) :
    3 * (-w 0) - P.ℓ * (1 - 2 * (-w 0))^2 ≤ w 6 + w 7 + w 8 := by
  set n := -w 0
  have hn₀_pos : 0 < P.n₀ := by linarith [P.hn₀]
  have hn_pos : 0 < n := hn₀_pos.trans_le hn_lo
  -- Decompose eigenvector V.col 0 = χ + η e₂₂ in local Schmidt coordinates
  have hcol0_unit : star (V.col 0) ⬝ᵥ V.col 0 = 1 := by
    change overlap (V.col 0) (V.col 0) = 1; rw [overlap_matrix, hv.1, one_apply_eq]
  obtain ⟨a, b, sv, ha, hb, hanti, hsv_nn, hsv_sum, hveq⟩ := Schmidt.decomposition (V.col 0) hcol0_unit
  obtain ⟨U₁, hU₁, hU₁a⟩ := basis_unitary a ha
  obtain ⟨U₂, hU₂, hU₂b⟩ := basis_unitary b hb
  let K := kronOp U₁ U₂
  have hK : Kᴴ * K = 1 ∧ K * Kᴴ = 1 := kron_unitary hU₁ hU₂
  let W' := K * orbit V w * Kᴴ
  have hW'_h : W'.IsHermitian := unitary_conj_herm (orbit_herm V w)
  have hpos' : PositiveOnProducts (pairing W') := kron_block hbl
  have hdiag_nn (i j : Tri) : 0 ≤ (W' (i, j) (i, j)).re := by
    have h := qenergy_prod_nonneg hpos' (Pi.single i 1) (Pi.single j 1)
    have heq : qenergy W' (productVec (Pi.single i 1) (Pi.single j 1)) = (W' (i, j) (i, j)).re := by
      fin_cases i <;> fin_cases j <;>
        simp [qenergy, qform, productVec, dotProduct, mulVec, Pi.single_apply,
          Fintype.sum_prod_type, Fin.sum_univ_three]
    rwa [heq] at h
  have htr1 : ∑ ij : Ix, (W' ij ij).re = 1 := by
    rw [show W' = orbit (K * V) w from orbit_kron_eq K V w]
    exact trace_re_eq_one (unitary_conj_frame hK hv) htr
  -- Rescale eigenvector so χ = √p e₀₀ + √q e₁₁ has unit norm
  have hKv : K *ᵥ V.col 0 = phaseChiVec ((sv 0)^2) ((sv 1)^2) (sv 2) := by
    rw [hveq, mulVec_sum]; funext ⟨i, j⟩
    rw [Finset.sum_apply]
    dsimp only [K]
    simp only [mulVec_smul, kron_product, hU₁a, hU₂b, Pi.smul_apply, productVec, Pi.single_apply,
      phaseChiVec, Fin.sum_univ_three, Complex.real_smul,
      Real.sqrt_sq (hsv_nn 0), Real.sqrt_sq (hsv_nn 1)]
    fin_cases i <;> fin_cases j <;> simp
  have hsum_sv : (sv 0)^2 + (sv 1)^2 + (sv 2)^2 = 1 := by
    simpa [Fin.sum_univ_three] using hsv_sum
  have hN_pos : 0 < (sv 0)^2 + (sv 1)^2 := by
    have h02 : sv 2 ≤ sv 0 := hanti (by decide : (0 : Tri) ≤ 2)
    have h12 : sv 2 ≤ sv 1 := hanti (by decide : (1 : Tri) ≤ 2)
    nlinarith [hsv_nn 0, hsv_nn 1, hsv_nn 2]
  set N := (sv 0)^2 + (sv 1)^2
  set p := (sv 0)^2 / N
  set q := (sv 1)^2 / N
  set η := sv 2 / √N
  have hη_nn : 0 ≤ η := div_nonneg (hsv_nn 2) (Real.sqrt_nonneg N)
  have hpq : p + q = 1 := by dsimp only [p, q]; rw [← add_div, div_self hN_pos.ne']
  have hq_nn : 0 ≤ q := div_nonneg (sq_nonneg _) hN_pos.le
  have hqp : q ≤ p := by
    dsimp only [p, q]
    exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (hsv_nn 1) (hanti (by decide : (0 : Tri) ≤ 1)) 2) hN_pos.le
  have hη2_le_q : η^2 ≤ q := by
    dsimp only [η, q]; rw [div_pow, Real.sq_sqrt hN_pos.le]
    exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (hsv_nn 2) (hanti (by decide : (1 : Tri) ≤ 2)) 2) hN_pos.le
  -- Eigenvector equation: W' *ᵥ (phaseChiVec p q η) = (-n) • phaseChiVec p q η
  let vχ := phaseChiVec p q η
  have hvχ_eq : vχ = ((√N)⁻¹ : ℂ) • (K *ᵥ V.col 0) := by
    rw [hKv]; funext ⟨i, j⟩
    have h0 : √p = sv 0 / √N := by
      dsimp only [p]; rw [Real.sqrt_div (sq_nonneg _), Real.sqrt_sq (hsv_nn 0)]
    have h1 : √q = sv 1 / √N := by
      dsimp only [q]; rw [Real.sqrt_div (sq_nonneg _), Real.sqrt_sq (hsv_nn 1)]
    fin_cases i <;> fin_cases j <;>
      simp [vχ, phaseChiVec, h0, h1, η, div_eq_inv_mul, Complex.ofReal_mul, Complex.ofReal_inv,
        Real.sqrt_sq (hsv_nn 0), Real.sqrt_sq (hsv_nn 1)]
  have heig : W' *ᵥ vχ = (-(n : ℝ) : ℂ) • vχ := by
    rw [hvχ_eq, mulVec_smul]
    have h1 : W' *ᵥ (K *ᵥ V.col 0) = K *ᵥ (orbit V w *ᵥ V.col 0) := by
      dsimp only [W']; rw [mulVec_mulVec, Matrix.mul_assoc, hK.1, Matrix.mul_one, ← mulVec_mulVec]
    rw [h1, orbit_eigvec hv w 0, mulVec_smul, smul_comm]
    dsimp only [n]; push_cast; simp
  -- Block quantities d, L, c, k, s
  set d := (W' (2, 2) (2, 2)).re
  set c := (W' (0, 0) (0, 0)).re + (W' (0, 1) (0, 1)).re +
           (W' (1, 0) (1, 0)).re + (W' (1, 1) (1, 1)).re
  set L := ((W' (2, 0) (2, 0)).re + (W' (2, 1) (2, 1)).re +
            (W' (0, 2) (0, 2)).re + (W' (1, 2) (1, 2)).re) / 2
  set k := √(p * q)
  set s := (n + d) * η^2
  have hd_nn : 0 ≤ d := hdiag_nn 2 2
  have hL_nn : 0 ≤ L := by
    dsimp only [L]; linarith [hdiag_nn 2 0, hdiag_nn 2 1, hdiag_nn 0 2, hdiag_nn 1 2]
  have hs_nn : 0 ≤ s := mul_nonneg (by linarith) (sq_nonneg η)
  have hc_eq : c = 1 - d - 2 * L := by
    have : c + d + 2 * L = 1 := by
      rw [← htr1]; simp [c, d, L, Fintype.sum_prod_type, Fin.sum_univ_three]; ring
    linarith
  -- Eigenvector equations for χ† T and χ† C χ
  let T : Ket := fun ij => if ij.1 ≠ 2 ∧ ij.2 ≠ 2 then W' ij (2, 2) else 0
  have hchi_T : star (chiVec p q) ⬝ᵥ T = -(((n + d) * η : ℝ) : ℂ) := by
    have h22 := congrFun heig (2, 2)
    have hrow : (W' *ᵥ vχ) (2, 2) = star T ⬝ᵥ chiVec p q + (d : ℂ) * (η : ℂ) := by
      have hd_real : W' (2, 2) (2, 2) = (d : ℂ) := by
        have hh := congrArg (fun M : Op => M (2, 2) (2, 2)) hW'_h.eq
        simp only [conjTranspose_apply, Complex.star_def] at hh
        apply Complex.ext
        · rfl
        · have := congrArg Complex.im hh; simp only [Complex.conj_im] at this
          simp only [Complex.ofReal_im]; linarith only [this]
      simp only [mulVec, dotProduct, vχ, phaseChiVec, chiVec, T, Pi.star_apply,
        Fintype.sum_prod_type, Fin.sum_univ_three, hd_real]
      have hconj (ij : Ix) : star (W' ij (2, 2)) = W' (2, 2) ij := by
        have := congrArg (fun M : Op => M (2, 2) ij) hW'_h.eq
        simpa [conjTranspose_apply] using this
      simp [hconj]
    have hval : (-(n : ℝ) : ℂ) * (η : ℂ) = star T ⬝ᵥ chiVec p q + (d : ℂ) * (η : ℂ) := by
      rw [← hrow, h22]; simp [vχ, phaseChiVec]
    have hstar : star (chiVec p q) ⬝ᵥ T = star (star T ⬝ᵥ chiVec p q) := by
      simp [dotProduct, star_sum, star_mul, mul_comm]
    rw [hstar, show star T ⬝ᵥ chiVec p q = -(((n + d) * η : ℝ) : ℂ) by
      push_cast; linear_combination -hval]
    simp [Complex.conj_ofReal]
  have hchi_C : qenergy W' (chiVec p q) = -n + s := by
    have hdot : qform W' (chiVec p q) vχ = -(n : ℂ) := by
      rw [qform, heig, dotProduct_smul, smul_eq_mul]
      have h1 : star (chiVec p q) ⬝ᵥ vχ = 1 := by
        have hpp : (√p : ℂ) * (√p : ℂ) = (p : ℂ) := by exact_mod_cast Real.mul_self_sqrt (hq_nn.trans hqp)
        have hqq : (√q : ℂ) * (√q : ℂ) = (q : ℂ) := by exact_mod_cast Real.mul_self_sqrt hq_nn
        simp [dotProduct, chiVec, vχ, phaseChiVec, Fintype.sum_prod_type, Fin.sum_univ_three,
          Complex.conj_ofReal, hpp, hqq]
        exact_mod_cast hpq
      rw [h1, mul_one]
    have hsplit : vχ = chiVec p q + (η : ℂ) • (fun ij => if ij = (2, 2) then 1 else 0) := by
      funext ⟨i, j⟩; fin_cases i <;> fin_cases j <;> simp [vχ, phaseChiVec, chiVec]
    have hT_part : qform W' (chiVec p q) (fun ij => if ij = (2, 2) then 1 else 0) =
        star (chiVec p q) ⬝ᵥ T := by
      simp [qform, dotProduct, mulVec, chiVec, T, Fintype.sum_prod_type, Fin.sum_univ_three]
    rw [hsplit, qform_add_right, qform_smul_right, hT_part, hchi_T] at hdot
    have hre := congrArg Complex.re hdot
    simp only [Complex.add_re, Complex.neg_re, Complex.ofReal_re, mul_neg,
      show (η : ℂ) * (((n + d) * η : ℝ) : ℂ) = (s : ℂ) by dsimp only [s]; push_cast; ring] at hre
    change (qform W' (chiVec p q) (chiVec p q)).re = -n + s
    linarith
  have hvχ_energy : qenergy W' vχ = -n * (1 + η^2) := by
    change (star vχ ⬝ᵥ (W' *ᵥ vχ)).re = _
    rw [heig, dotProduct_smul, smul_eq_mul]
    have h1 : star vχ ⬝ᵥ vχ = ((1 + η^2 : ℝ) : ℂ) := by
      have hpp : (√p : ℂ) * (√p : ℂ) = (p : ℂ) := by exact_mod_cast Real.mul_self_sqrt (hq_nn.trans hqp)
      have hqq : (√q : ℂ) * (√q : ℂ) = (q : ℂ) := by exact_mod_cast Real.mul_self_sqrt hq_nn
      simp [dotProduct, vχ, phaseChiVec, Fintype.sum_prod_type, Fin.sum_univ_three,
        Complex.conj_ofReal, hpp, hqq, sq]
      exact_mod_cast hpq
    rw [h1, ← Complex.ofReal_neg, ← Complex.ofReal_mul, Complex.ofReal_re]
  -- Phase average inequality: n (1 + η²) ≤ k c + 2 √p η L ≤ k (1 - d)
  have hphase := phase_avg_three_real hpos' (hq_nn.trans hqp) hq_nn hη_nn
  rw [show phaseChiVec p q η = vχ from rfl, hvχ_energy] at hphase
  have hphase_1 : n * (1 + η^2) ≤ k * c + 2 * √p * η * L := by
    have h01 : (W' (0, 1) (0, 1)).re + (W' (1, 0) (1, 0)).re ≤ c := by
      dsimp only [c]; linarith [hdiag_nn 0 0, hdiag_nn 1 1]
    have hq_le_p : √q ≤ √p := Real.sqrt_le_sqrt hqp
    have h1 := mul_le_mul_of_nonneg_left h01 (Real.sqrt_nonneg (p * q))
    have h2 : √q * η * ((W' (1, 2) (1, 2)).re + (W' (2, 1) (2, 1)).re) ≤
        √p * η * ((W' (1, 2) (1, 2)).re + (W' (2, 1) (2, 1)).re) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hq_le_p hη_nn)
        (add_nonneg (hdiag_nn 1 2) (hdiag_nn 2 1))
    dsimp only [k, L] at *; linarith
  have hsqrtp_η_le_k : √p * η ≤ k := by
    dsimp only [k]; rw [Real.sqrt_mul (hq_nn.trans hqp)]
    exact mul_le_mul_of_nonneg_left (by
      apply le_of_sq_le_sq _ (Real.sqrt_nonneg q)
      rw [Real.sq_sqrt hq_nn]; exact hη2_le_q) (Real.sqrt_nonneg p)
  have hphase_2 : n * (1 + η^2) ≤ k * (1 - d) := by
    have hmul := mul_le_mul_of_nonneg_right hsqrtp_η_le_k (show 0 ≤ 2 * L by linarith only [hL_nn])
    rw [hc_eq] at hphase_1
    linarith only [hphase_1, hmul]
  have hphase_quad : n ≤ k * c + p * L^2 / n := by
    have hsq : 0 ≤ (n * η - √p * L)^2 / n := div_nonneg (sq_nonneg _) hn_pos.le
    have hid : k * c + p * L^2 / n - n =
        (k * c + 2 * √p * η * L - n * (1 + η^2)) + (n * η - √p * L)^2 / n := by
      have hpp : (√p)^2 = p := Real.sq_sqrt (hq_nn.trans hqp)
      field_simp [hn_pos.ne']
      linear_combination -(L^2) * hpp
    linarith only [hphase_1, hsq, hid]
  -- Deduce q > 0, k ≤ 1/2, n ≤ 1/2, k ≥ n, s < 0.15
  have hq_pos : 0 < q := by
    by_contra! hqz
    have hq0 : q = 0 := le_antisymm hqz hq_nn
    have hk0 : k = 0 := by simp [k, hq0]
    rw [hk0, zero_mul] at hphase_2
    have hpos : 0 < n * (1 + η^2) := mul_pos hn_pos (by linarith only [sq_nonneg η])
    linarith only [hphase_2, hpos]
  have hk_pos : 0 < k := Real.sqrt_pos.mpr (mul_pos (hq_pos.trans_le hqp) hq_pos)
  have hk_half : k ≤ 1/2 := by
    apply le_of_sq_le_sq _ (by norm_num)
    rw [Real.sq_sqrt (mul_nonneg (hq_pos.le.trans hqp) hq_pos.le)]
    nlinarith only [hpq, sq_nonneg (p - q)]
  have hn_hi : n ≤ 1/2 := by
    have h1 : n ≤ n * (1 + η^2) := by nlinarith only [hn_pos, sq_nonneg η]
    have h2 : k * (1 - d) ≤ k := by nlinarith only [hk_pos, hd_nn]
    linarith only [h1, hphase_2, h2, hk_half]
  have hk_ge_n : n ≤ k := by
    have h1 : n ≤ n * (1 + η^2) := by nlinarith only [hn_pos, sq_nonneg η]
    have h2 : k * (1 - d) ≤ k := by nlinarith only [hk_pos, hd_nn]
    linarith only [h1, hphase_2, h2]
  have hs_lt : s < 15/100 := by
    have hd_ub : n + d ≤ 1 - n - 2 * n * η^2 := by
      have h1 : k * (1 - d) ≤ (1/2) * (1 - d) := by
        have h1d : 0 ≤ 1 - d := by nlinarith only [hphase_2, hk_pos, hn_pos, sq_nonneg η]
        exact mul_le_mul_of_nonneg_right hk_half h1d
      linarith only [hphase_2, h1]
    have hs1 : s ≤ (1 - n) * η^2 - 2 * n * η^4 := by
      dsimp only [s]
      have := mul_le_mul_of_nonneg_right hd_ub (sq_nonneg η)
      linarith only [this]
    have hs2 : (1 - n) * η^2 - 2 * n * η^4 ≤ (1 - n)^2 / (8 * n) := by
      have hdiff : (1 - n)^2 / (8 * n) - ((1 - n) * η^2 - 2 * n * η^4) =
          (4 * n * η^2 - (1 - n))^2 / (8 * n) := by
        field_simp [hn_pos.ne']; ring
      have hnn : 0 ≤ (4 * n * η^2 - (1 - n))^2 / (8 * n) :=
        div_nonneg (sq_nonneg _) (by linarith only [hn_pos])
      linarith only [hdiff, hnn]
    have hs3 : (1 - n)^2 / (8 * n) < 15/100 := by
      rw [div_lt_iff₀ (by linarith only [hn_pos])]
      nlinarith only [P.hn₀, hn_lo, hn_hi]
    linarith only [hs1, hs2, hs3]
  have hs_zero : n = 1/2 → s = 0 := by
    intro hnh
    rw [hnh] at hphase_2
    have h1 : k * (1 - d) ≤ 1/2 := by
      have h1d : 0 ≤ 1 - d := by nlinarith only [hphase_2, hk_pos, sq_nonneg η]
      nlinarith only [hk_half, hd_nn, h1d]
    have hη2 : η^2 = 0 := by linarith only [hphase_2, h1, sq_nonneg η]
    simp [s, hη2]
  -- Deduce k < n (1 + q), z < 1, L ≤ 1 - n/k
  have hk_lt_nq : k < n * (1 + q) := by
    have h1 : k^2 ≤ (1 + q)^2 / 8 := by
      rw [Real.sq_sqrt (mul_nonneg (hq_pos.le.trans hqp) hq_pos.le)]
      have hp_eq : p = 1 - q := by linarith only [hpq]
      rw [hp_eq]; nlinarith only [sq_nonneg (1 - 3 * q)]
    have h2 : (1 + q)^2 / 8 < (n * (1 + q))^2 := by
      have hsq : 1/8 < n^2 := by nlinarith only [P.hn₀, hn_lo]
      have hq1 : 0 < (1 + q)^2 := sq_pos_of_pos (by linarith only [hq_pos])
      have := mul_lt_mul_of_pos_right hsq hq1
      linarith only [this]
    exact lt_of_pow_lt_pow_left₀ 2 (mul_nonneg hn_pos.le (by linarith only [hq_pos])) (h1.trans_lt h2)
  set z := η / √q
  have hsqq : 0 < √q := Real.sqrt_pos.mpr hq_pos
  have hz_nn : 0 ≤ z := div_nonneg hη_nn hsqq.le
  have hη_eq : η = z * √q := (div_mul_cancel₀ η hsqq.ne').symm
  have hz_main : n * q * z^2 + 2 * k * (1 - z) * L ≤ k - n := by
    have h1 : √p * η = k * z := by
      dsimp only [k]; rw [Real.sqrt_mul (hq_pos.le.trans hqp), hη_eq]; ring
    have h2 : η^2 = q * z^2 := by
      rw [hη_eq, mul_pow, Real.sq_sqrt hq_pos.le]; ring
    rw [show 2 * √p * η * L = 2 * (√p * η) * L by ring, h1, h2] at hphase_1
    have h3 : k * c ≤ k * (1 - 2 * L) :=
      mul_le_mul_of_nonneg_left (by linarith only [hc_eq, hd_nn]) hk_pos.le
    linarith only [hphase_1, h3]
  have hz_lt1 : z < 1 := by
    have hz_le1 : z ≤ 1 := by
      rw [div_le_one hsqq]
      apply le_of_sq_le_sq _ hsqq.le
      rw [Real.sq_sqrt hq_pos.le]; exact hη2_le_q
    refine hz_le1.lt_of_ne ?_
    intro hzeq; rw [hzeq] at hz_main
    nlinarith only [hz_main, hk_lt_nq]
  have h2kL_le : 2 * k * L ≤ (k - n) * (1 + z) := by
    have hdiff : (1 - z) * ((k - n) * (1 + z) - 2 * k * L) =
        (k - n - n * q * z^2 - 2 * k * (1 - z) * L) + z^2 * (n * (1 + q) - k) := by ring
    have hnn : 0 ≤ (1 - z) * ((k - n) * (1 + z) - 2 * k * L) := by
      rw [hdiff]
      exact add_nonneg (by linarith only [hz_main])
        (mul_nonneg (sq_nonneg z) (by linarith only [hk_lt_nq]))
    have h1z : 0 < 1 - z := by linarith only [hz_lt1]
    nlinarith only [hnn, h1z]
  have hL_le_a : L ≤ 1 - n / k := by
    have h1 : 2 * k * L ≤ 2 * (k - n) := by nlinarith only [h2kL_le, hz_lt1, hk_ge_n]
    have h2 : L ≤ (k - n) / k := (le_div_iff₀ hk_pos).mpr (by linarith only [h1])
    rwa [sub_div, div_self hk_pos.ne'] at h2
  have hL_quad : 2 * L ≤ (1 - n / k) + (p / k) / n * L^2 := by
    have h1 : n ≤ k * (1 - 2 * L) + p * L^2 / n := by
      have : k * c ≤ k * (1 - 2 * L) :=
        mul_le_mul_of_nonneg_left (by linarith only [hc_eq, hd_nn]) hk_pos.le
      linarith only [hphase_quad, this]
    have h2 := div_le_div_of_nonneg_right h1 hk_pos.le
    have he : (k * (1 - 2 * L) + p * L^2 / n) / k = 1 - 2 * L + (p / k) / n * L^2 := by
      field_simp [hk_pos.ne', hn_pos.ne']
    linarith only [h2, he]
  -- Apply the weighted two-phase test and bound ‖T‖² + |χ† T|² / k ≥ 3 n s
  obtain ⟨_, hD0_nn, _, hwt⟩ := two_phase_weighted_test hW'_h hpos' hq_pos hqp hpq
  have hD0_eq : c + qenergy W' (chiVec p q) / k = 1 - d - 2 * L - (n - s) / k := by
    rw [hc_eq, hchi_C]; ring
  have hT_ge : √(3 * n * s) ≤ √((∑ ij : Ix, ‖T ij‖^2) + ‖star (chiVec p q) ⬝ᵥ T‖^2 / k) := by
    apply Real.sqrt_le_sqrt
    have hchiT_sq : ‖star (chiVec p q) ⬝ᵥ T‖^2 = (n + d)^2 * η^2 := by
      rw [hchi_T, norm_neg, Complex.norm_real, Real.norm_eq_abs, sq_abs]; ring
    have hcs_T : ‖star (chiVec p q) ⬝ᵥ T‖^2 ≤ ∑ ij : Ix, ‖T ij‖^2 := by
      have h1 : ‖star (chiVec p q) ⬝ᵥ T‖ ≤ ∑ ij : Ix, ‖chiVec p q ij‖ * ‖T ij‖ := by
        calc ‖∑ ij : Ix, star (chiVec p q ij) * T ij‖
            ≤ ∑ ij : Ix, ‖star (chiVec p q ij) * T ij‖ := norm_sum_le _ _
          _ = ∑ ij : Ix, ‖chiVec p q ij‖ * ‖T ij‖ := by simp
      have h2 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun ij => ‖chiVec p q ij‖) (fun ij => ‖T ij‖)
      have hchi1 : ∑ ij : Ix, ‖chiVec p q ij‖^2 = 1 := by
        simp [chiVec, Fintype.sum_prod_type, Fin.sum_univ_three, Complex.norm_real,
          Real.norm_eq_abs, sq_abs, Real.sq_sqrt (hq_pos.le.trans hqp), Real.sq_sqrt hq_pos.le, hpq]
      rw [hchi1, one_mul] at h2
      exact (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans h2
    have h3 : 3 * n ≤ (1 + 1 / k) * (n + d) := by
      have h1k : 2 ≤ 1 / k := (le_div_iff₀ hk_pos).mpr (by linarith only [hk_half])
      nlinarith only [h1k, hd_nn, hn_pos]
    have h4 : 3 * n * s ≤ (1 + 1 / k) * ‖star (chiVec p q) ⬝ᵥ T‖^2 := by
      rw [hchiT_sq]
      calc 3 * n * s ≤ (1 + 1 / k) * (n + d) * s := mul_le_mul_of_nonneg_right h3 hs_nn
        _ = (1 + 1 / k) * ((n + d)^2 * η^2) := by dsimp only [s]; ring
    linarith only [hcs_T, h4, show (1 + 1 / k) * ‖star (chiVec p q) ⬝ᵥ T‖^2 =
        ‖star (chiVec p q) ⬝ᵥ T‖^2 + ‖star (chiVec p q) ⬝ᵥ T‖^2 / k by ring]
  have hwt_scalar : √(3 * n * s) ≤
      √(d * (1 - d - 2 * L - (n - s) / k)) + √(1 + p / k) * L := by
    rw [hD0_eq] at hwt; exact hT_ge.trans hwt
  have hs_le : s ≤ P.h * (1 - 2 * n)^2 :=
    scalar_s_bound P hn_lo hn_hi hq_pos hqp hpq hd_nn hL_nn hs_nn hs_lt
      hk_ge_n hL_le_a hL_quad (by rw [← hD0_eq]; exact hD0_nn) hwt_scalar hs_zero
  -- Conclude J ≥ c + n - s ≥ 3 (n - s) ≥ 3 n - ℓ (1 - 2 n)²
  let f : Fin 3 → Ket :=
    ![fun ij => if ij = (0, 1) then 1 else 0,
      fun ij => if ij = (1, 0) then 1 else 0,
      fun ij => if ij = (0, 0) then (√q : ℂ) else if ij = (1, 1) then -(√p : ℂ) else 0]
  have hky := ky_fan_three (unitary_conj_frame hK hv) hw f
    (basis_orthonormal p q (hq_pos.le.trans hqp) hq_pos.le hpq)
  have hsum := three_frame_sum_eq W' (hq_pos.le.trans hqp) hq_pos.le hpq
  rw [← orbit_kron_eq K V w] at hky
  have hc_ge : 2 * (n - s) ≤ c := by
    have hns_nn : 0 ≤ n - s := by linarith only [P.hn₀, hn_lo, hs_lt]
    have h1 : (n - s) / k ≤ c := by
      have hnn' : 0 ≤ c + qenergy W' (chiVec p q) / k := hD0_nn
      rw [hchi_C, show (-n + s) / k = -((n - s) / k) by ring] at hnn'
      linarith only [hnn']
    have h2 : 2 * (n - s) ≤ (n - s) / k := (le_div_iff₀ hk_pos).mpr (by nlinarith only [hk_half, hns_nn])
    linarith only [h1, h2]
  have h3h : 3 * s ≤ P.ℓ * (1 - 2 * n)^2 := by
    have := mul_le_mul_of_nonneg_right P.h3h (sq_nonneg (1 - 2 * n))
    linarith only [hs_le, this]
  linarith only [hky, hsum, hchi_C, hc_ge, h3h]

private def params380 : ThreeParams where
  n₀ := 380/1000
  h := 900/1000
  l := 660/1000
  A := 774/1000
  B := 234/1000
  m := 1006/1000
  ℓ := 27/10
  hn₀ := by norm_num
  hn₀_hi := by norm_num
  hh_pos := by norm_num
  h3h := by norm_num
  hl_pos := by norm_num
  hl_lt1 := by norm_num
  hroot := by norm_num
  hf_lt1 := by norm_num
  hA_ge := by norm_num
  hB_ge := by norm_num
  hB_nn := by norm_num
  hm_sq := by norm_num
  hm_nn := by norm_num
  hhe_le := by norm_num
  hquad0_c := by norm_num
  hquad0_g := by norm_num
  hquad0_d := by norm_num
  hquadm_c := by norm_num
  hquadm_g := by norm_num
  hquadm_d := by norm_num

private def params395 : ThreeParams where
  n₀ := 395/1000
  h := 730/1000
  l := 614/1000
  A := 755/1000
  B := 218/1000
  m := 924/1000
  ℓ := 22/10
  hn₀ := by norm_num
  hn₀_hi := by norm_num
  hh_pos := by norm_num
  h3h := by norm_num
  hl_pos := by norm_num
  hl_lt1 := by norm_num
  hroot := by norm_num
  hf_lt1 := by norm_num
  hA_ge := by norm_num
  hB_ge := by norm_num
  hB_nn := by norm_num
  hm_sq := by norm_num
  hm_nn := by norm_num
  hhe_le := by norm_num
  hquad0_c := by norm_num
  hquad0_g := by norm_num
  hquad0_d := by norm_num
  hquadm_c := by norm_num
  hquadm_g := by norm_num
  hquadm_d := by norm_num

/-- `lem:three`, first bound of `eq:three`:
for `n = -w 0 ≥ 0.38`, `w 6 + w 7 + w 8 ≥ 3 n - 2.7 (1 - 2 n)^2`. -/
theorem three_largest_380 {V : Frame} (hv : Unitary V) {w : Spec}
    (hw : Monotone w) (htr : total w = 1) (hbl : Block V w)
    (hn : 38/100 ≤ -w 0) :
    3 * (-w 0) - (27/10) * (1 - 2 * (-w 0))^2 ≤ w 6 + w 7 + w 8 :=
  three_largest_of_params params380 hv hw htr hbl (by dsimp [params380]; linarith only [hn])

/-- `lem:three`, second bound of `eq:three`:
for `n = -w 0 ≥ 0.395`, `w 6 + w 7 + w 8 ≥ 3 n - 2.2 (1 - 2 n)^2`. -/
theorem three_largest_395 {V : Frame} (hv : Unitary V) {w : Spec}
    (hw : Monotone w) (htr : total w = 1) (hbl : Block V w)
    (hn : 395/1000 ≤ -w 0) :
    3 * (-w 0) - (22/10) * (1 - 2 * (-w 0))^2 ≤ w 6 + w 7 + w 8 :=
  three_largest_of_params params395 hv hw htr hbl (by simpa [params395] using hn)

#print axioms three_largest_second_neg
#print axioms three_largest_380
#print axioms three_largest_395
end Qutrit.Three
