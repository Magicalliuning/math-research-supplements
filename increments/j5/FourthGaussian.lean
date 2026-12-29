import FourthWick
import Mathlib.Analysis.Matrix.Spectrum

/-! Full proof of `a22886` Lemma `lem:gaussian` (`eq:gaussian`) for any
trace-one block-positive operator `W : Big` on `ℂ³ ⊗ ℂ³`.
Also proves the prerequisite parts of `lem:basic` (`eq:basic`):
`D_j` is block-positive of trace `δ = 1 - t`, `E_j = A_j - K_j ≥ 0` of trace `δ`,
and `tr(M²) ≤ (tr M)²` for every block-positive `M : Big`. -/
noncomputable section
open Matrix
open scoped ComplexConjugate Kronecker BigOperators ComplexOrder
namespace Qutrit.Fourth
open Qutrit.Wick

/-- Squared Frobenius / Hilbert–Schmidt norm, avoiding norm-instance diamonds. -/
def frobSq {ι : Type} [Fintype ι] (A : Matrix ι ι ℂ) : ℝ := (A * Aᴴ).trace.re

theorem frobSq_eq_sum {ι : Type} [Fintype ι] (A : Matrix ι ι ℂ) :
    frobSq A = ∑ i, ∑ j, Complex.normSq (A i j) := by
  simp only [frobSq, Matrix.trace, diag_apply, Matrix.mul_apply, conjTranspose_apply,
    Complex.star_def, Complex.mul_conj, Complex.re_sum, Complex.ofReal_re]

theorem frobSq_nonneg {ι : Type} [Fintype ι] (A : Matrix ι ι ℂ) : 0 ≤ frobSq A := by
  rw [frobSq_eq_sum]
  exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _

theorem frobSq_eq_tr2 {ι : Type} [Fintype ι] {A : Matrix ι ι ℂ} (h : A.IsHermitian) :
    frobSq A = (tr2 A).re := by
  rw [frobSq, tr2, h.eq]

theorem frobSq_transpose {ι : Type} [Fintype ι] (A : Matrix ι ι ℂ) :
    frobSq Aᵀ = frobSq A := by
  rw [frobSq_eq_sum, frobSq_eq_sum, Finset.sum_comm]
  rfl

theorem frobSq_conjTranspose {ι : Type} [Fintype ι] (A : Matrix ι ι ℂ) :
    frobSq Aᴴ = frobSq A := by
  rw [frobSq_eq_sum, frobSq_eq_sum, Finset.sum_comm]
  refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
  simp [conjTranspose_apply]

theorem tr2_im_zero {ι : Type} [Fintype ι] {A : Matrix ι ι ℂ} (h : A.IsHermitian) :
    (tr2 A).im = 0 := by
  have he : tr2 A = (A * Aᴴ).trace := by rw [tr2, h.eq]
  rw [he]
  simp only [Matrix.trace, diag_apply, Matrix.mul_apply, conjTranspose_apply,
    Complex.star_def, Complex.mul_conj, Complex.im_sum, Complex.ofReal_im, Finset.sum_const_zero]

theorem trace_im_zero {ι : Type} [Fintype ι] {A : Matrix ι ι ℂ} (h : A.IsHermitian) :
    A.trace.im = 0 := by
  simp only [Matrix.trace, diag_apply, Complex.im_sum]
  refine Finset.sum_eq_zero fun i _ => ?_
  have hi := congrArg Complex.im (h.apply i i)
  simp only [Complex.star_def, Complex.conj_im] at hi
  linarith

theorem qform_im_zero {A : Small} (h : A.IsHermitian) (x : C) :
    (qform A x).im = 0 := by
  have he : star (qform A x) = qform A x := by
    change star (star x ⬝ᵥ (A *ᵥ x)) = star x ⬝ᵥ (A *ᵥ x)
    conv_lhs => rw [Matrix.star_dotProduct, star_star, star_mulVec, h.eq, ← dotProduct_mulVec]
  have hi := congrArg Complex.im he
  simp only [Complex.star_def, Complex.conj_im] at hi
  linarith

theorem herm_eval_im_zero {W : Big} (h : W.IsHermitian) (v : T × T → ℂ) :
    (star v ⬝ᵥ (W *ᵥ v)).im = 0 := by
  have he : star (star v ⬝ᵥ (W *ᵥ v)) = star v ⬝ᵥ (W *ᵥ v) := by
    conv_lhs => rw [Matrix.star_dotProduct, star_star, star_mulVec, h.eq, ← dotProduct_mulVec]
  have hi := congrArg Complex.im he
  simp only [Complex.star_def, Complex.conj_im] at hi
  linarith

theorem frobSq_sub_herm {ι : Type} [Fintype ι] {A B : Matrix ι ι ℂ}
    (ha : A.IsHermitian) (hb : B.IsHermitian) :
    frobSq (A - B) = frobSq A + frobSq B - 2 * (A * B).trace.re := by
  have h1 := congrArg Complex.re (show tr2 (A - B) = tr2 A + tr2 B - 2 * (A * B).trace by
    simp only [tr2, Matrix.sub_mul, Matrix.mul_sub, trace_sub, trace_mul_comm B A]; ring)
  rw [← frobSq_eq_tr2 (ha.sub hb), Complex.sub_re, Complex.add_re,
    ← frobSq_eq_tr2 ha, ← frobSq_eq_tr2 hb] at h1
  simpa [Complex.mul_re] using h1

theorem frobSq_add_herm {ι : Type} [Fintype ι] {A B : Matrix ι ι ℂ}
    (ha : A.IsHermitian) (hb : B.IsHermitian) :
    frobSq (A + B) = frobSq A + frobSq B + 2 * (A * B).trace.re := by
  have h := frobSq_sub_herm ha hb.neg
  have hfn : frobSq (-B) = frobSq B := by
    simp only [frobSq_eq_sum, Matrix.neg_apply, Complex.normSq_neg]
  rw [sub_neg_eq_add, hfn, Matrix.mul_neg, trace_neg, Complex.neg_re] at h
  linarith

/-! ### Orthonormal basis completion in `ℂ³` and 3×3 SVD -/

def ccross (u v : C) : C :=
  ![conj (u 1 * v 2 - u 2 * v 1),
    conj (u 2 * v 0 - u 0 * v 2),
    conj (u 0 * v 1 - u 1 * v 0)]

theorem ccross_orth_left (u v : C) : star u ⬝ᵥ ccross u v = 0 := by
  simp only [dotProduct, Fin.sum_univ_three, Pi.star_apply, Complex.star_def, ccross,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons, ← map_mul, ← map_add]
  have h : u 0 * (u 1 * v 2 - u 2 * v 1) + u 1 * (u 2 * v 0 - u 0 * v 2) +
      u 2 * (u 0 * v 1 - u 1 * v 0) = 0 := by ring
  rw [h, map_zero]

theorem ccross_orth_right (u v : C) : star v ⬝ᵥ ccross u v = 0 := by
  simp only [dotProduct, Fin.sum_univ_three, Pi.star_apply, Complex.star_def, ccross,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons, ← map_mul, ← map_add]
  have h : v 0 * (u 1 * v 2 - u 2 * v 1) + v 1 * (u 2 * v 0 - u 0 * v 2) +
      v 2 * (u 0 * v 1 - u 1 * v 0) = 0 := by ring
  rw [h, map_zero]

theorem ccross_norm (u v : C) :
    star (ccross u v) ⬝ᵥ ccross u v =
      (star u ⬝ᵥ u) * (star v ⬝ᵥ v) - (star u ⬝ᵥ v) * (star v ⬝ᵥ u) := by
  simp only [dotProduct, Fin.sum_univ_three, Pi.star_apply, Complex.star_def, ccross,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons, RingHomCompTriple.comp_apply, RingHom.id_apply,
    map_sub, map_mul]
  ring

theorem complete_two {u v : C}
    (hu : star u ⬝ᵥ u = 1) (hv : star v ⬝ᵥ v = 1) (huv : star u ⬝ᵥ v = 0) :
    let w := ccross u v
    star w ⬝ᵥ w = 1 ∧ star u ⬝ᵥ w = 0 ∧ star v ⬝ᵥ w = 0 := by
  dsimp only
  refine ⟨?_, ccross_orth_left u v, ccross_orth_right u v⟩
  rw [ccross_norm, hu, hv, huv]
  ring

theorem complete_one {u : C} (hu : star u ⬝ᵥ u = 1) :
    ∃ v w : C,
      star v ⬝ᵥ v = 1 ∧ star w ⬝ᵥ w = 1 ∧
      star u ⬝ᵥ v = 0 ∧ star u ⬝ᵥ w = 0 ∧ star v ⬝ᵥ w = 0 := by
  let r : ℝ := Complex.normSq (u 0) + Complex.normSq (u 1)
  have hr_nn : 0 ≤ r := add_nonneg (Complex.normSq_nonneg _) (Complex.normSq_nonneg _)
  have hsum : Complex.normSq (u 0) + Complex.normSq (u 1) + Complex.normSq (u 2) = 1 := by
    have h := congrArg Complex.re hu
    simp only [dotProduct, Fin.sum_univ_three, Pi.star_apply, Complex.star_def,
      mul_comm (conj _), Complex.mul_conj, Complex.add_re, Complex.ofReal_re,
      Complex.one_re] at h
    exact h
  by_cases hr : r = 0
  · have h0 : u 0 = 0 := Complex.normSq_eq_zero.mp (by
      linarith [Complex.normSq_nonneg (u 0), Complex.normSq_nonneg (u 1)])
    have h1 : u 1 = 0 := Complex.normSq_eq_zero.mp (by
      linarith [Complex.normSq_nonneg (u 0), Complex.normSq_nonneg (u 1)])
    let v : C := ![1, 0, 0]
    have hv : star v ⬝ᵥ v = 1 := by simp [v, dotProduct, Fin.sum_univ_three]
    have huv : star u ⬝ᵥ v = 0 := by simp [v, dotProduct, Fin.sum_univ_three, h0]
    obtain ⟨hw, huw, hvw⟩ := complete_two hu hv huv
    exact ⟨v, ccross u v, hv, hw, huv, huw, hvw⟩
  · have hr_pos : 0 < r := hr_nn.lt_of_ne' hr
    let s : ℝ := Real.sqrt r
    have hs_pos : 0 < s := Real.sqrt_pos.mpr hr_pos
    have hs_sq : s * s = r := Real.mul_self_sqrt hr_nn
    let v : C := ![-conj (u 1) / (s : ℂ), conj (u 0) / (s : ℂ), 0]
    have hv : star v ⬝ᵥ v = 1 := by
      simp only [v, dotProduct, Fin.sum_univ_three, Pi.star_apply, Complex.star_def,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
        Matrix.tail_cons, map_zero, mul_zero, add_zero, map_div₀, map_neg,
        RingHomCompTriple.comp_apply, RingHom.id_apply, Complex.conj_ofReal]
      have hc : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs_pos.ne'
      have hns0 : u 0 * conj (u 0) = (Complex.normSq (u 0) : ℂ) := Complex.mul_conj (u 0)
      have hns1 : u 1 * conj (u 1) = (Complex.normSq (u 1) : ℂ) := Complex.mul_conj (u 1)
      have hnum : (-u 1) * (-conj (u 1)) + u 0 * conj (u 0) = (r : ℂ) := by
        simp only [neg_mul_neg, hns0, hns1, r, Complex.ofReal_add]; ring
      calc
        (-u 1 / (s : ℂ)) * (-conj (u 1) / (s : ℂ)) + (u 0 / (s : ℂ)) * (conj (u 0) / (s : ℂ))
          = ((-u 1) * (-conj (u 1)) + u 0 * conj (u 0)) / ((s : ℂ) * (s : ℂ)) := by ring
        _ = (r : ℂ) / (r : ℂ) := by rw [hnum, ← Complex.ofReal_mul, hs_sq]
        _ = 1 := div_self (Complex.ofReal_ne_zero.mpr hr)
    have huv : star u ⬝ᵥ v = 0 := by
      simp only [v, dotProduct, Fin.sum_univ_three, Pi.star_apply, Complex.star_def,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
        Matrix.tail_cons, mul_zero, add_zero]
      ring
    obtain ⟨hw, huw, hvw⟩ := complete_two hu hv huv
    exact ⟨v, ccross u v, hv, hw, huv, huw, hvw⟩

theorem dot_conj_symm (u v : C) : star v ⬝ᵥ u = conj (star u ⬝ᵥ v) := by
  simp only [dotProduct, Pi.star_apply, Complex.star_def, map_sum, map_mul,
    RingHomCompTriple.comp_apply, RingHom.id_apply]
  refine Finset.sum_congr rfl fun i _ => mul_comm _ _

/-- Singular value decomposition for `3 × 3` complex matrices, returning
nonnegative singular values `s` and a unitary matrix `V` with `Re tr(Vᴴ B) = ∑ s`. -/
theorem svd_fin3 (B : Small) :
    ∃ (s : T → ℝ) (V : Small),
      (∀ i, 0 ≤ s i) ∧
      (B * Bᴴ).trace.re = ∑ i, s i ^ 2 ∧
      ((B * Bᴴ) * (B * Bᴴ)).trace.re = ∑ i, s i ^ 4 ∧
      Vᴴ * V = 1 ∧ V * Vᴴ = 1 ∧
      (Vᴴ * B).trace.re = ∑ i, s i := by
  let P := Bᴴ * B
  have hp : P.PosSemidef := posSemidef_conjTranspose_mul_self B
  let L := hp.1
  let Q0 : Small := L.eigenvectorUnitary
  have hq0l : Q0ᴴ * Q0 = 1 := L.eigenvectorUnitary.property.1
  have hq0r : Q0 * Q0ᴴ = 1 := L.eigenvectorUnitary.property.2
  have he0 : Q0ᴴ * P * Q0 = diagonal (fun i => (L.eigenvalues i : ℂ)) := by
    have hraw := L.conjStarAlgAut_star_eigenvectorUnitary
    rw [Unitary.conjStarAlgAut_star_apply, star_eq_conjTranspose] at hraw
    exact hraw
  let σ := Tuple.sort (fun i => -L.eigenvalues i)
  let Q : Small := Q0.submatrix id σ
  have hql : Qᴴ * Q = 1 := by
    change Q0ᴴ.submatrix σ id * Q0.submatrix id σ = 1
    rw [← Matrix.submatrix_mul _ _ _ _ _ Function.bijective_id, hq0l, submatrix_one_equiv]
  have hqr : Q * Qᴴ = 1 := by
    change Q0.submatrix id σ * Q0ᴴ.submatrix σ id = 1
    rw [submatrix_mul_equiv, hq0r, submatrix_id_id]
  let ev : T → ℝ := L.eigenvalues ∘ σ
  have hsorted : Antitone ev := fun _ _ hij =>
    neg_le_neg_iff.mp (Tuple.monotone_sort (fun k => -L.eigenvalues k) hij)
  have hev_nn : ∀ i, 0 ≤ ev i := fun i => hp.eigenvalues_nonneg (σ i)
  have hdiag : Qᴴ * P * Q = diagonal (fun i => (ev i : ℂ)) := by
    change Q0ᴴ.submatrix σ id * P * Q0.submatrix id σ = _
    have h1 : Q0ᴴ.submatrix σ id * P = (Q0ᴴ * P).submatrix σ id :=
      (Matrix.submatrix_mul Q0ᴴ P σ id id Function.bijective_id).symm
    rw [h1, ← Matrix.submatrix_mul _ _ _ _ _ Function.bijective_id, he0]
    ext i j
    simp [diagonal_apply, ev]
  let s : T → ℝ := fun i => Real.sqrt (ev i)
  have hs_nn : ∀ i, 0 ≤ s i := fun i => Real.sqrt_nonneg _
  have hs_sq : ∀ i, s i ^ 2 = ev i := fun i => Real.sq_sqrt (hev_nn i)
  let w : T → C := fun i => B *ᵥ Q.col i
  have hw_dot (i j : T) : star (w i) ⬝ᵥ w j = if i = j then (ev i : ℂ) else 0 := by
    have he : star (w i) ⬝ᵥ w j = (Qᴴ * P * Q) i j := by
      have hL : star (w i) ⬝ᵥ w j =
          ∑ a, ∑ b, ∑ c, conj (B a b) * conj (Q b i) * (B a c * Q c j) := by
        simp only [w, mulVec, dotProduct, Pi.star_apply, col_apply, star_sum, star_mul,
          Complex.star_def]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun c _ => by ring
      have hR : (Qᴴ * P * Q) i j =
          ∑ c, ∑ b, ∑ a, conj (Q b i) * (conj (B a b) * B a c) * Q c j := by
        simp only [P, Matrix.mul_apply, conjTranspose_apply, Complex.star_def]
        refine Finset.sum_congr rfl fun c _ => ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [Finset.mul_sum, Finset.sum_mul]
      rw [hL, hR]
      calc
        ∑ a, ∑ b, ∑ c, conj (B a b) * conj (Q b i) * (B a c * Q c j)
          = ∑ a, ∑ c, ∑ b, conj (B a b) * conj (Q b i) * (B a c * Q c j) :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = ∑ c, ∑ a, ∑ b, conj (B a b) * conj (Q b i) * (B a c * Q c j) := Finset.sum_comm
        _ = ∑ c, ∑ b, ∑ a, conj (B a b) * conj (Q b i) * (B a c * Q c j) :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = _ := Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
            Finset.sum_congr rfl fun _ _ => by ring
    rw [he, hdiag, diagonal_apply]
  -- Build orthonormal columns p : T → C with w i = (s i : ℂ) • p i
  have hw_zero (i : T) (hi : s i = 0) : w i = 0 := by
    have h0 : star (w i) ⬝ᵥ w i = 0 := by
      rw [hw_dot, if_pos rfl, ← hs_sq i, hi]; simp
    have hr := congrArg Complex.re h0
    simp only [dotProduct, Pi.star_apply, Complex.star_def, mul_comm (conj _),
      Complex.mul_conj, Complex.re_sum, Complex.ofReal_re, Complex.zero_re] at hr
    funext k
    have hk : Complex.normSq (w i k) ≤ 0 := by
      have hle := Finset.single_le_sum (f := fun j => Complex.normSq (w i j))
        (fun _ _ => Complex.normSq_nonneg _) (Finset.mem_univ k)
      linarith
    exact Complex.normSq_eq_zero.mp (hk.antisymm (Complex.normSq_nonneg _))
  have hunit_dot (i : T) (hi : 0 < s i) :
      star (((s i : ℂ)⁻¹) • w i) ⬝ᵥ (((s i : ℂ)⁻¹) • w i) = 1 := by
    rw [star_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul,
      hw_dot, if_pos rfl, ← hs_sq i]
    have hsc : (s i : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hi.ne'
    simp only [Complex.star_def, map_inv₀, Complex.conj_ofReal, Complex.ofReal_pow]
    field_simp [hsc]
  have horth_dot (i j : T) (hij : i ≠ j) (hi : 0 < s i) (hj : 0 < s j) :
      star (((s i : ℂ)⁻¹) • w i) ⬝ᵥ (((s j : ℂ)⁻¹) • w j) = 0 := by
    rw [star_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul,
      hw_dot, if_neg hij]; simp
  have hscale_back (i : T) (hi : 0 < s i) :
      w i = (s i : ℂ) • (((s i : ℂ)⁻¹) • w i) := by
    rw [smul_smul, mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hi.ne'), one_smul]
  have hp_exists : ∃ p : T → C,
      (∀ i j, star (p i) ⬝ᵥ p j = if i = j then 1 else 0) ∧
      (∀ i, w i = (s i : ℂ) • p i) := by
    have hs_anti : Antitone s := fun i j hij => Real.sqrt_le_sqrt (hsorted hij)
    by_cases h0 : 0 < s 0
    · by_cases h1 : 0 < s 1
      · by_cases h2 : 0 < s 2
        · refine ⟨fun i => (s i : ℂ)⁻¹ • w i, fun i j => ?_, fun i => ?_⟩
          · by_cases hij : i = j
            · subst j; rw [if_pos rfl]
              fin_cases i <;> exact hunit_dot _ (by assumption)
            · rw [if_neg hij]
              exact horth_dot i j hij
                (by fin_cases i <;> assumption) (by fin_cases j <;> assumption)
          · fin_cases i <;> exact hscale_back _ (by assumption)
        · have hs2 : s 2 = 0 := (hs_nn 2).eq_or_lt.resolve_right h2 |>.symm
          let p0 := (s 0 : ℂ)⁻¹ • w 0
          let p1 := (s 1 : ℂ)⁻¹ • w 1
          let p2 := ccross p0 p1
          obtain ⟨h22, h02, h12⟩ := complete_two (hunit_dot 0 h0) (hunit_dot 1 h1)
            (horth_dot 0 1 (by decide) h0 h1)
          have h00 : star p0 ⬝ᵥ p0 = 1 := hunit_dot 0 h0
          have h11 : star p1 ⬝ᵥ p1 = 1 := hunit_dot 1 h1
          have h01 : star p0 ⬝ᵥ p1 = 0 := horth_dot 0 1 (by decide) h0 h1
          have h02' : star p0 ⬝ᵥ p2 = 0 := h02
          have h12' : star p1 ⬝ᵥ p2 = 0 := h12
          have h22' : star p2 ⬝ᵥ p2 = 1 := h22
          have h10 : star p1 ⬝ᵥ p0 = 0 := by rw [dot_conj_symm, h01, map_zero]
          have h20 : star p2 ⬝ᵥ p0 = 0 := by rw [dot_conj_symm, h02', map_zero]
          have h21 : star p2 ⬝ᵥ p1 = 0 := by rw [dot_conj_symm, h12', map_zero]
          refine ⟨![p0, p1, p2], fun i j => ?_, fun i => ?_⟩
          · fin_cases i <;> fin_cases j <;>
              simp [h00, h11, h22', h01, h10, h02', h20, h12', h21]
          · fin_cases i
            · exact hscale_back 0 h0
            · exact hscale_back 1 h1
            · simp [hs2, hw_zero 2 hs2]
      · have hs1 : s 1 = 0 := (hs_nn 1).eq_or_lt.resolve_right h1 |>.symm
        have hs2 : s 2 = 0 := by
          have := hs_anti (show (1 : T) ≤ 2 by decide)
          linarith [hs_nn 2]
        let p0 := (s 0 : ℂ)⁻¹ • w 0
        have h00 : star p0 ⬝ᵥ p0 = 1 := hunit_dot 0 h0
        obtain ⟨p1, p2, h11, h22, h01, h02, h12⟩ := complete_one h00
        have h10 : star p1 ⬝ᵥ p0 = 0 := by rw [dot_conj_symm, h01, map_zero]
        have h20 : star p2 ⬝ᵥ p0 = 0 := by rw [dot_conj_symm, h02, map_zero]
        have h21 : star p2 ⬝ᵥ p1 = 0 := by rw [dot_conj_symm, h12, map_zero]
        refine ⟨![p0, p1, p2], fun i j => ?_, fun i => ?_⟩
        · fin_cases i <;> fin_cases j <;>
            simp [h00, h11, h22, h01, h10, h02, h20, h12, h21]
        · fin_cases i
          · exact hscale_back 0 h0
          · simp [hs1, hw_zero 1 hs1]
          · simp [hs2, hw_zero 2 hs2]
    · have hs0 : s 0 = 0 := (hs_nn 0).eq_or_lt.resolve_right h0 |>.symm
      have hs1 : s 1 = 0 := by
        have := hs_anti (show (0 : T) ≤ 1 by decide)
        linarith [hs_nn 1]
      have hs2 : s 2 = 0 := by
        have := hs_anti (show (0 : T) ≤ 2 by decide)
        linarith [hs_nn 2]
      refine ⟨fun i => Pi.single i 1, fun i j => ?_, fun i => ?_⟩
      · fin_cases i <;> fin_cases j <;> simp [dotProduct, Fin.sum_univ_three, Pi.single_apply]
      · fin_cases i <;> simp [hs0, hs1, hs2, hw_zero 0 hs0, hw_zero 1 hs1, hw_zero 2 hs2]
  obtain ⟨p, hp_on, hw_eq⟩ := hp_exists
  let U : Small := Matrix.of fun k i => p i k
  have hul : Uᴴ * U = 1 := by
    ext i j
    simpa [U, Matrix.mul_apply, conjTranspose_apply, dotProduct, Pi.star_apply,
      Matrix.one_apply] using hp_on i j
  have hur : U * Uᴴ = 1 := mul_eq_one_comm.mp hul
  have hBQ : B * Q = U * diagonal (fun i => (s i : ℂ)) := by
    ext k i
    have hi := congrFun (hw_eq i) k
    simpa [w, U, Matrix.mul_apply, mulVec, dotProduct, col_apply, diagonal_apply,
      mul_comm] using hi
  have hB_eq : B = U * diagonal (fun i => (s i : ℂ)) * Qᴴ := by
    have := congrArg (fun M => M * Qᴴ) hBQ
    simpa only [Matrix.mul_assoc, hqr, Matrix.mul_one] using this
  let V : Small := U * Qᴴ
  have hvl : Vᴴ * V = 1 := by
    simp only [V, conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Uᴴ, hul, Matrix.one_mul, hqr]
  have hvr : V * Vᴴ = 1 := mul_eq_one_comm.mp hvl
  have hVB : Vᴴ * B = Q * diagonal (fun i => (s i : ℂ)) * Qᴴ := by
    rw [hB_eq]
    simp only [V, conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Uᴴ, hul, Matrix.one_mul]
  have hBB : B * Bᴴ = U * diagonal (fun i => ((s i ^ 2 : ℝ) : ℂ)) * Uᴴ := by
    rw [hB_eq]
    have hd : (diagonal (fun i => (s i : ℂ)))ᴴ = diagonal (fun i => (s i : ℂ)) := by
      ext i j; by_cases hij : i = j <;> simp [diagonal_apply, conjTranspose_apply, hij, eq_comm]
    simp only [conjTranspose_mul, conjTranspose_conjTranspose, hd, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Qᴴ, hql, Matrix.one_mul,
      ← Matrix.mul_assoc (diagonal _), diagonal_mul_diagonal]
    have hdsq : diagonal (fun i => (s i : ℂ) * (s i : ℂ)) =
        diagonal (fun i => ((s i ^ 2 : ℝ) : ℂ)) := by
      congr 1; funext i; push_cast; ring
    simp only [hdsq]
  refine ⟨s, V, hs_nn, ?_, ?_, hvl, hvr, ?_⟩
  · rw [hBB, show (U * diagonal (fun i => ((s i ^ 2 : ℝ) : ℂ)) * Uᴴ).trace =
        (Uᴴ * (U * diagonal (fun i => ((s i ^ 2 : ℝ) : ℂ)))).trace from trace_mul_comm _ _,
      ← Matrix.mul_assoc, hul, Matrix.one_mul, trace_diagonal, Complex.re_sum]
    exact Finset.sum_congr rfl fun i _ => Complex.ofReal_re _
  · have hBB2 : (B * Bᴴ) * (B * Bᴴ) =
        U * diagonal (fun i => ((s i ^ 4 : ℝ) : ℂ)) * Uᴴ := by
      rw [hBB]
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc Uᴴ, hul, Matrix.one_mul,
        ← Matrix.mul_assoc (diagonal _), diagonal_mul_diagonal]
      have hd4 : diagonal (fun i => ((s i ^ 2 : ℝ) : ℂ) * ((s i ^ 2 : ℝ) : ℂ)) =
          diagonal (fun i => ((s i ^ 4 : ℝ) : ℂ)) := by
        congr 1; funext i; push_cast; ring
      simp only [hd4]
    rw [hBB2, show (U * diagonal (fun i => ((s i ^ 4 : ℝ) : ℂ)) * Uᴴ).trace =
        (Uᴴ * (U * diagonal (fun i => ((s i ^ 4 : ℝ) : ℂ)))).trace from trace_mul_comm _ _,
      ← Matrix.mul_assoc, hul, Matrix.one_mul, trace_diagonal, Complex.re_sum]
    exact Finset.sum_congr rfl fun i _ => Complex.ofReal_re _
  · rw [hVB, show (Q * diagonal (fun i => (s i : ℂ)) * Qᴴ).trace =
        (Qᴴ * (Q * diagonal (fun i => (s i : ℂ)))).trace from trace_mul_comm _ _,
      ← Matrix.mul_assoc, hql, Matrix.one_mul, trace_diagonal, Complex.re_sum]
    simp

/-! ### Diagonalization of a `3 × 3` unitary matrix via two commuting Hermitians -/

def embed2 (a b c : T) (M : Matrix (Fin 2) (Fin 2) ℂ) : Small :=
  Matrix.of fun i j =>
    if i = c ∧ j = c then 1
    else if i = a ∧ j = a then M 0 0
    else if i = a ∧ j = b then M 0 1
    else if i = b ∧ j = a then M 1 0
    else if i = b ∧ j = b then M 1 1
    else 0

theorem diag_pair_block (K : Small) (hk : K.IsHermitian) (h : T → ℝ) (a b c : T)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (huniv : ∀ i : T, i = a ∨ i = b ∨ i = c)
    (hzero : ∀ i j : T, h i ≠ h j → K i j = 0)
    (heq : h a = h b) (hne : h a ≠ h c) :
    ∃ (R : Small) (k : T → ℝ),
      Rᴴ * R = 1 ∧ R * Rᴴ = 1 ∧
      Rᴴ * diagonal (fun i => (h i : ℂ)) * R = diagonal (fun i => (h i : ℂ)) ∧
      Rᴴ * K * R = diagonal (fun i => (k i : ℂ)) := by
  let K2 : Matrix (Fin 2) (Fin 2) ℂ := !![K a a, K a b; K b a, K b b]
  have hk2 : K2.IsHermitian := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [K2, conjTranspose_apply, hk.apply]
  let S2 : Matrix (Fin 2) (Fin 2) ℂ := hk2.eigenvectorUnitary
  have hs2l : S2ᴴ * S2 = 1 := hk2.eigenvectorUnitary.property.1
  have hs2r : S2 * S2ᴴ = 1 := hk2.eigenvectorUnitary.property.2
  have hd2 : S2ᴴ * K2 * S2 = diagonal (fun i => (hk2.eigenvalues i : ℂ)) := by
    have hraw := hk2.conjStarAlgAut_star_eigenvectorUnitary
    rw [Unitary.conjStarAlgAut_star_apply, star_eq_conjTranspose] at hraw
    exact hraw
  let R := embed2 a b c S2
  let k : T → ℝ := fun i =>
    if i = a then hk2.eigenvalues 0 else if i = b then hk2.eigenvalues 1 else (K c c).re
  have hKc_real : K c c = ((K c c).re : ℂ) := by
    refine Complex.ext rfl ?_
    have hi := congrArg Complex.im (hk.apply c c)
    simp only [Complex.star_def, Complex.conj_im] at hi
    simp; linarith
  have hac_z : K a c = 0 := hzero a c hne
  have hbc_z : K b c = 0 := hzero b c (heq.symm.trans_ne hne)
  have hca_z : K c a = 0 := hzero c a hne.symm
  have hcb_z : K c b = 0 := hzero c b (heq.symm.trans_ne hne).symm
  have hsum3 : ∀ f : T → ℂ, ∑ x, f x = f a + f b + f c := fun f => by
    have hperm : ({a, b, c} : Finset T) = Finset.univ := by
      ext x; simp [huniv x]
    rw [← hperm, Finset.sum_insert (by simp [hab, hac]),
      Finset.sum_insert (by simp [hbc]), Finset.sum_singleton, add_assoc]
  have hrl : Rᴴ * R = 1 := by
    have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M 0 0) hs2l
    have h01 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M 0 1) hs2l
    have h10 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M 1 0) hs2l
    have h11 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M 1 1) hs2l
    simp only [Matrix.mul_apply, Fin.sum_univ_two, conjTranspose_apply,
      Matrix.one_apply, ↓reduceIte, zero_ne_one, one_ne_zero, Complex.star_def] at h00 h01 h10 h11
    ext i j
    rcases huniv i with hi | hi | hi <;> rcases huniv j with hj | hj | hj <;>
      rw [hi, hj] <;>
      simp only [Matrix.mul_apply, hsum3, conjTranspose_apply, R, embed2, of_apply,
        Matrix.one_apply, hab, hac, hbc, hab.symm, hac.symm, hbc.symm,
        and_self, and_false, false_and, ↓reduceIte, mul_zero, mul_one, zero_mul, one_mul,
        map_zero, map_one, add_zero, zero_add, Complex.star_def]
    · exact h00
    · exact h01
    · exact h10
    · exact h11
  have hrr : R * Rᴴ = 1 := mul_eq_one_comm.mp hrl
  have hcomm : Rᴴ * diagonal (fun i => (h i : ℂ)) * R = diagonal (fun i => (h i : ℂ)) := by
    have hc : diagonal (fun i => (h i : ℂ)) * R = R * diagonal (fun i => (h i : ℂ)) := by
      ext i j
      simp only [diagonal_mul, mul_diagonal, R, embed2, of_apply]
      rcases huniv i with hi | hi | hi <;> rcases huniv j with hj | hj | hj <;>
        rw [hi, hj] <;>
        simp [hab, hac, hbc, hab.symm, hac.symm, hbc.symm, heq, mul_comm]
    rw [Matrix.mul_assoc, hc, ← Matrix.mul_assoc, hrl, Matrix.one_mul]
  have hdiagK : Rᴴ * K * R = diagonal (fun i => (k i : ℂ)) := by
    have hKR (x j : T) : (K * R) x j =
        if x = a then (if j = a then K a a * S2 0 0 + K a b * S2 1 0
          else if j = b then K a a * S2 0 1 + K a b * S2 1 1 else 0)
        else if x = b then (if j = a then K b a * S2 0 0 + K b b * S2 1 0
          else if j = b then K b a * S2 0 1 + K b b * S2 1 1 else 0)
        else if j = c then K c c else 0 := by
      rw [Matrix.mul_apply, hsum3]
      rcases huniv x with hx | hx | hx <;> rcases huniv j with hj | hj | hj <;>
        rw [hx, hj] <;>
        simp [R, embed2, of_apply, hab, hac, hbc, hab.symm, hac.symm, hbc.symm,
          hac_z, hbc_z, hca_z, hcb_z]
    have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M 0 0) hd2
    have h01 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M 0 1) hd2
    have h10 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M 1 0) hd2
    have h11 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M 1 1) hd2
    simp only [Matrix.mul_apply, Fin.sum_univ_two, conjTranspose_apply, K2,
      diagonal_apply, Fin.isValue, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.head_cons, Matrix.empty_val', Matrix.cons_val_fin_one,
      ↓reduceIte, Fin.zero_eta, Fin.mk_one, zero_ne_one, one_ne_zero,
      Complex.star_def] at h00 h01 h10 h11
    ext i j
    rw [Matrix.mul_assoc, Matrix.mul_apply, hsum3]
    simp_rw [hKR]
    rcases huniv i with hi | hi | hi <;> rcases huniv j with hj | hj | hj <;>
      rw [hi, hj] <;>
      simp only [conjTranspose_apply, R, embed2, of_apply, diagonal_apply, k,
        hab, hac, hbc, hab.symm, hac.symm, hbc.symm, and_self, and_false, false_and,
        ↓reduceIte, mul_zero, mul_one, zero_mul, one_mul, map_zero, map_one,
        add_zero, zero_add, Complex.star_def]
    · linear_combination h00
    · linear_combination h01
    · linear_combination h10
    · linear_combination h11
    · exact hKc_real
  exact ⟨R, k, hrl, hrr, hcomm, hdiagK⟩

theorem unitary_diag_fin3 {V : Small} (h1 : Vᴴ * V = 1) (h2 : V * Vᴴ = 1) :
    ∃ (S : Small) (μ : T → ℂ),
      Sᴴ * S = 1 ∧ S * Sᴴ = 1 ∧
      (∀ i, conj (μ i) * μ i = 1) ∧
      Sᴴ * V * S = diagonal μ := by
  let H : Small := V + Vᴴ
  let K : Small := (-Complex.I) • (V - Vᴴ)
  have hh : H.IsHermitian := by
    rw [IsHermitian]; simp [H, conjTranspose_add, conjTranspose_conjTranspose, add_comm]
  have hk : K.IsHermitian := by
    rw [IsHermitian]
    simp only [K, conjTranspose_smul, conjTranspose_sub, conjTranspose_conjTranspose,
      Complex.star_def, map_neg, Complex.conj_I, neg_neg]
    rw [show (Complex.I • (Vᴴ - V)) = (-Complex.I) • (V - Vᴴ) by
      ext i j; simp only [Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]; ring]
  have hV : V = (1 / 2 : ℂ) • (H + Complex.I • K) := by
    simp only [H, K, smul_smul, mul_neg, Complex.I_mul_I, neg_neg, one_smul]
    ext i j; simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply, smul_eq_mul]; ring
  have hHK : H * K = K * H := by
    simp only [H, K, Matrix.mul_smul, Matrix.smul_mul, Matrix.add_mul, Matrix.mul_add,
      Matrix.mul_sub, Matrix.sub_mul, h1, h2]
    rw [← smul_add]; congr 1; abel
  let S0 : Small := hh.eigenvectorUnitary
  have hs0l : S0ᴴ * S0 = 1 := hh.eigenvectorUnitary.property.1
  have hs0r : S0 * S0ᴴ = 1 := hh.eigenvectorUnitary.property.2
  let h : T → ℝ := hh.eigenvalues
  have hHdiag : S0ᴴ * H * S0 = diagonal (fun i => (h i : ℂ)) := by
    have hraw := hh.conjStarAlgAut_star_eigenvectorUnitary
    rw [Unitary.conjStarAlgAut_star_apply, star_eq_conjTranspose] at hraw
    exact hraw
  let K' : Small := S0ᴴ * K * S0
  have hk' : K'.IsHermitian := by
    rw [IsHermitian]; simp [K', conjTranspose_mul, conjTranspose_conjTranspose, hk.eq,
      Matrix.mul_assoc]
  have hcomm' : diagonal (fun i => (h i : ℂ)) * K' = K' * diagonal (fun i => (h i : ℂ)) := by
    rw [← hHdiag]
    simp only [K', Matrix.mul_assoc]
    rw [← Matrix.mul_assoc S0, hs0r, Matrix.one_mul, ← Matrix.mul_assoc S0, hs0r, Matrix.one_mul,
      ← Matrix.mul_assoc H, hHK, Matrix.mul_assoc]
  have hzero (i j : T) (hne : h i ≠ h j) : K' i j = 0 := by
    have he := congrArg (fun M : Small => M i j) hcomm'
    simp only [diagonal_mul, mul_diagonal] at he
    have hsub : ((h i : ℂ) - (h j : ℂ)) * K' i j = 0 := by linear_combination he
    have hneC : (h i : ℂ) - (h j : ℂ) ≠ 0 := sub_ne_zero.mpr (Complex.ofReal_injective.ne hne)
    exact (mul_eq_zero.mp hsub).resolve_left hneC
  have hR_exists : ∃ (R : Small) (k : T → ℝ),
      Rᴴ * R = 1 ∧ R * Rᴴ = 1 ∧
      Rᴴ * diagonal (fun i => (h i : ℂ)) * R = diagonal (fun i => (h i : ℂ)) ∧
      Rᴴ * K' * R = diagonal (fun i => (k i : ℂ)) := by
    by_cases h01 : h 0 = h 1
    · by_cases h12 : h 1 = h 2
      · let R : Small := hk'.eigenvectorUnitary
        have hrl : Rᴴ * R = 1 := hk'.eigenvectorUnitary.property.1
        have hrr : R * Rᴴ = 1 := hk'.eigenvectorUnitary.property.2
        have hdK : Rᴴ * K' * R = diagonal (fun i => (hk'.eigenvalues i : ℂ)) := by
          have hraw := hk'.conjStarAlgAut_star_eigenvectorUnitary
          rw [Unitary.conjStarAlgAut_star_apply, star_eq_conjTranspose] at hraw
          exact hraw
        have hdH : Rᴴ * diagonal (fun i => (h i : ℂ)) * R = diagonal (fun i => (h i : ℂ)) := by
          have hs : diagonal (fun i => (h i : ℂ)) = (h 0 : ℂ) • (1 : Small) := by
            ext i j; fin_cases i <;> fin_cases j <;> simp [h01, h12]
          rw [hs, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hrl]
        exact ⟨R, hk'.eigenvalues, hrl, hrr, hdH, hdK⟩
      · exact diag_pair_block K' hk' h 0 1 2 (by decide) (by decide) (by decide)
          (fun i => by fin_cases i <;> simp) hzero h01 (by rwa [h01])
    · by_cases h02 : h 0 = h 2
      · exact diag_pair_block K' hk' h 0 2 1 (by decide) (by decide) (by decide)
          (fun i => by fin_cases i <;> simp) hzero h02 h01
      · by_cases h12 : h 1 = h 2
        · exact diag_pair_block K' hk' h 1 2 0 (by decide) (by decide) (by decide)
            (fun i => by fin_cases i <;> simp) hzero h12 (Ne.symm h01)
        · refine ⟨1, fun i => (K' i i).re, by simp, by simp, by simp, ?_⟩
          have hreal (i : T) : K' i i = ((K' i i).re : ℂ) := by
            refine Complex.ext rfl ?_
            have hi := congrArg Complex.im (hk'.apply i i)
            simp only [Complex.star_def, Complex.conj_im] at hi
            simp; linarith
          ext i j
          simp only [conjTranspose_one, Matrix.one_mul, Matrix.mul_one, diagonal_apply]
          fin_cases i <;> fin_cases j
          · simp only [↓reduceIte]; exact hreal 0
          · simpa using hzero 0 1 h01
          · simpa using hzero 0 2 h02
          · simpa using hzero 1 0 (Ne.symm h01)
          · simp only [↓reduceIte]; exact hreal 1
          · simpa using hzero 1 2 h12
          · simpa using hzero 2 0 (Ne.symm h02)
          · simpa using hzero 2 1 (Ne.symm h12)
          · simp only [↓reduceIte]; exact hreal 2
  obtain ⟨R, k, hrl, hrr, hRH, hRK⟩ := hR_exists
  let S : Small := S0 * R
  have hsl : Sᴴ * S = 1 := by
    calc
      Sᴴ * S = Rᴴ * (S0ᴴ * S0) * R := by simp [S, conjTranspose_mul, Matrix.mul_assoc]
      _ = 1 := by simp [hs0l, hrl]
  have hsr : S * Sᴴ = 1 := mul_eq_one_comm.mp hsl
  let μ : T → ℂ := fun i => (1 / 2 : ℂ) * ((h i : ℂ) + Complex.I * (k i : ℂ))
  have hSV : Sᴴ * V * S = diagonal μ := by
    have hH : Sᴴ * H * S = diagonal (fun i => (h i : ℂ)) := by
      calc
        Sᴴ * H * S = Rᴴ * (S0ᴴ * H * S0) * R := by simp [S, conjTranspose_mul, Matrix.mul_assoc]
        _ = diagonal (fun i => (h i : ℂ)) := by rw [hHdiag, hRH]
    have hK : Sᴴ * K * S = diagonal (fun i => (k i : ℂ)) := by
      calc
        Sᴴ * K * S = Rᴴ * K' * R := by simp [S, K', conjTranspose_mul, Matrix.mul_assoc]
        _ = diagonal (fun i => (k i : ℂ)) := hRK
    rw [hV]
    simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add, Matrix.add_mul, hH, hK]
    ext i j
    simp only [Matrix.smul_apply, Matrix.add_apply, diagonal_apply, μ, smul_eq_mul]
    split_ifs <;> ring
  have hunit (i : T) : conj (μ i) * μ i = 1 := by
    have hd : (diagonal μ)ᴴ * diagonal μ = 1 := by
      rw [← hSV]
      simp only [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
      rw [← Matrix.mul_assoc S, hsr, Matrix.one_mul,
        ← Matrix.mul_assoc Vᴴ, h1, Matrix.one_mul, hsl]
    have hi := congrArg (fun M : Small => M i i) hd
    simpa [Matrix.mul_apply, diagonal_apply, conjTranspose_apply, Complex.star_def,
      Matrix.one_apply] using hi
  exact ⟨S, μ, hsl, hsr, hunit, hSV⟩

/-! ### Block-positive trace-norm bound and `lem:gaussian` -/

theorem block_comp_pair (W : Big) (x y v : C) :
    star (ket x v) ⬝ᵥ (W *ᵥ ket y v) = star v ⬝ᵥ (compBlock W x y *ᵥ v) := by
  have hL : star (ket x v) ⬝ᵥ (W *ᵥ ket y v) =
      ∑ a, ∑ k, ∑ b, ∑ l, conj (x a) * conj (v k) * (W (a, k) (b, l) * (y b * v l)) := by
    simp only [dotProduct, mulVec, ket, Pi.star_apply, star_mul, Fintype.sum_prod_type,
      Complex.star_def, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
      Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  have hR : star v ⬝ᵥ (compBlock W x y *ᵥ v) =
      ∑ k, ∑ l, ∑ a, ∑ b, conj (x a) * conj (v k) * (W (a, k) (b, l) * (y b * v l)) := by
    simp only [dotProduct, mulVec, compBlock, of_apply, Pi.star_apply, Complex.star_def,
      Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
      Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  rw [hL, hR, Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  calc
    (∑ a, ∑ b, ∑ l, conj (x a) * conj (v k) * (W (a, k) (b, l) * (y b * v l)))
      = ∑ a, ∑ l, ∑ b, conj (x a) * conj (v k) * (W (a, k) (b, l) * (y b * v l)) :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ l, ∑ a, ∑ b, conj (x a) * conj (v k) * (W (a, k) (b, l) * (y b * v l)) :=
        Finset.sum_comm

theorem trace_on_unitary (S : Small) (hs : S * Sᴴ = 1) (M : Small) :
    ∑ k, star (S.col k) ⬝ᵥ (M *ᵥ S.col k) = M.trace := by
  have he : ∑ k, star (S.col k) ⬝ᵥ (M *ᵥ S.col k) = (Sᴴ * M * S).trace := by
    simp only [Matrix.trace, diag_apply, Matrix.mul_apply, conjTranspose_apply,
      dotProduct, mulVec, Pi.star_apply, col_apply, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  rw [he, trace_mul_cycle, hs, Matrix.one_mul]

theorem trace_weighted_unitary (S : Small) (μ : T → ℂ) (M : Small) :
    ∑ k, conj (μ k) * (star (S.col k) ⬝ᵥ (M *ᵥ S.col k)) =
      ((S * diagonal μ * Sᴴ)ᴴ * M).trace := by
  have hd : (S * diagonal μ * Sᴴ)ᴴ = S * diagonal (fun k => conj (μ k)) * Sᴴ := by
    simp only [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
    congr 2; ext i j
    by_cases hij : i = j <;> simp [diagonal_apply, conjTranspose_apply, hij, eq_comm]
  rw [hd, show S * diagonal (fun k => conj (μ k)) * Sᴴ * M =
    S * (diagonal (fun k => conj (μ k)) * Sᴴ * M) by simp [Matrix.mul_assoc],
    trace_mul_comm]
  rw [show diagonal (fun k => conj (μ k)) * Sᴴ * M * S =
    diagonal (fun k => conj (μ k)) * (Sᴴ * M * S) by simp [Matrix.mul_assoc]]
  rw [Matrix.trace]
  refine Finset.sum_congr rfl fun k _ => ?_
  change conj (μ k) * (star (S.col k) ⬝ᵥ (M *ᵥ S.col k)) =
    (diagonal (fun k => conj (μ k)) * (Sᴴ * M * S)) k k
  rw [diagonal_mul]
  congr 1
  simp only [Matrix.mul_apply, conjTranspose_apply, dotProduct, mulVec, Pi.star_apply,
    col_apply, Complex.star_def, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

theorem compBlock_self_trace (W : Big) (x : C) :
    (compBlock W x x).trace = qform (marginalA W) x := by
  simp only [Matrix.trace, diag_apply, compBlock, of_apply, qform, marginalA, Wick.sub,
    mulVec, dotProduct, Pi.star_apply, Complex.star_def, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun k _ => by ring

theorem block_trace_norm_le {W : Big} (hw : BlockPositive W) (x y : C) :
    ∃ s : T → ℝ, (∀ i, 0 ≤ s i) ∧
      (compBlock W x y * (compBlock W x y)ᴴ).trace.re = (∑ i, s i ^ 2) ∧
      ((compBlock W x y * (compBlock W x y)ᴴ) *
        (compBlock W x y * (compBlock W x y)ᴴ)).trace.re = (∑ i, s i ^ 4) ∧
      (∑ i, s i) ^ 2 ≤ (qform (marginalA W) x).re * (qform (marginalA W) y).re := by
  let B := compBlock W x y
  obtain ⟨s, V, hs_nn, hs2, hs4, hvl, hvr, htrV⟩ := svd_fin3 B
  obtain ⟨S, μ, hsl, hsr, hμ, hSV⟩ := unitary_diag_fin3 hvl hvr
  have hVeq : V = S * diagonal μ * Sᴴ := by
    calc
      V = (S * Sᴴ) * V * (S * Sᴴ) := by simp [hsr]
      _ = S * (Sᴴ * V * S) * Sᴴ := by simp only [Matrix.mul_assoc]
      _ = S * diagonal μ * Sᴴ := by rw [hSV]
  have hquad (r : ℝ) :
      0 ≤ r ^ 2 * (qform (marginalA W) x).re + (qform (marginalA W) y).re -
        2 * r * (∑ i, s i) := by
    have hsum : 0 ≤ ∑ k, (star (ket ((r : ℂ) • x - conj (μ k) • y) (S.col k)) ⬝ᵥ
        (W *ᵥ ket ((r : ℂ) • x - conj (μ k) • y) (S.col k))).re :=
      Finset.sum_nonneg fun k _ => hw.2 _ _
    have hterm (k : T) :
        star (ket ((r : ℂ) • x - conj (μ k) • y) (S.col k)) ⬝ᵥ
          (W *ᵥ ket ((r : ℂ) • x - conj (μ k) • y) (S.col k)) =
        ((r ^ 2 : ℝ) : ℂ) * (star (ket x (S.col k)) ⬝ᵥ (W *ᵥ ket x (S.col k))) +
        (star (ket y (S.col k)) ⬝ᵥ (W *ᵥ ket y (S.col k))) -
        (r : ℂ) * conj (μ k) * (star (S.col k) ⬝ᵥ (B *ᵥ S.col k)) -
        (r : ℂ) * μ k * (star (S.col k) ⬝ᵥ (Bᴴ *ᵥ S.col k)) := by
      have hket : ket ((r : ℂ) • x - conj (μ k) • y) (S.col k) =
          (r : ℂ) • ket x (S.col k) - conj (μ k) • ket y (S.col k) := by
        funext ⟨a, b⟩; simp [ket]; ring
      rw [hket, mulVec_sub, mulVec_smul, mulVec_smul, star_sub, star_smul, star_smul,
        sub_dotProduct, dotProduct_sub, dotProduct_sub,
        smul_dotProduct, smul_dotProduct, dotProduct_smul, dotProduct_smul,
        smul_dotProduct, dotProduct_smul, smul_dotProduct, dotProduct_smul,
        smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul,
        smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul,
        block_comp_pair W x y (S.col k), block_comp_pair W y x (S.col k),
        ← compBlock_conjTranspose hw.1 x y]
      simp only [Complex.star_def, Complex.conj_ofReal, RingHomCompTriple.comp_apply,
        RingHom.id_apply, Complex.ofReal_pow]
      have hmul : μ k * conj (μ k) = 1 := by rw [mul_comm, hμ k]
      linear_combination (star (ket y (S.col k)) ⬝ᵥ (W *ᵥ ket y (S.col k))) * hmul
    rw [← Complex.re_sum] at hsum
    simp_rw [hterm] at hsum
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
      mul_assoc] at hsum
    have ht_xx : ∑ k, star (ket x (S.col k)) ⬝ᵥ (W *ᵥ ket x (S.col k)) =
        qform (marginalA W) x := by
      simp_rw [block_comp_pair W x x]
      rw [trace_on_unitary S hsr (compBlock W x x), compBlock_self_trace]
    have ht_yy : ∑ k, star (ket y (S.col k)) ⬝ᵥ (W *ᵥ ket y (S.col k)) =
        qform (marginalA W) y := by
      simp_rw [block_comp_pair W y y]
      rw [trace_on_unitary S hsr (compBlock W y y), compBlock_self_trace]
    rw [ht_xx, ht_yy, trace_weighted_unitary S μ B, ← hVeq] at hsum
    have hconj : ∑ k, μ k * (star (S.col k) ⬝ᵥ (Bᴴ *ᵥ S.col k)) = conj ((Vᴴ * B).trace) := by
      have ht := trace_weighted_unitary S μ B
      rw [← hVeq] at ht
      have he : conj (∑ k, conj (μ k) * (star (S.col k) ⬝ᵥ (B *ᵥ S.col k))) =
          ∑ k, μ k * (star (S.col k) ⬝ᵥ (Bᴴ *ᵥ S.col k)) := by
        rw [map_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply]
        congr 1
        change star (star (S.col k) ⬝ᵥ (B *ᵥ S.col k)) = _
        rw [Matrix.star_dotProduct, star_mulVec, ← dotProduct_mulVec, star_star]
      rw [← he, ht]
    rw [hconj] at hsum
    simp only [Complex.sub_re, Complex.add_re, Complex.re_ofReal_mul, Complex.conj_re,
      htrV] at hsum
    linarith
  have hmarg_nn (u : C) : 0 ≤ (qform (marginalA W) u).re := by
    have he : qform (marginalA W) u = ∑ k, star (ket u (Pi.single k 1)) ⬝ᵥ
        (W *ᵥ ket u (Pi.single k 1)) := by
      rw [← compBlock_self_trace, Matrix.trace]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [block_comp_pair W u u (Pi.single k 1)]
      simp [diag_apply, mulVec, dotProduct, Pi.single_apply, apply_ite (starRingEnd ℂ)]
    rw [he, Complex.re_sum]
    exact Finset.sum_nonneg fun k _ => hw.2 _ _
  have ha : 0 ≤ (qform (marginalA W) x).re := hmarg_nn x
  have hb : 0 ≤ (qform (marginalA W) y).re := hmarg_nn y
  have hc : 0 ≤ ∑ i, s i := Finset.sum_nonneg fun i _ => hs_nn i
  refine ⟨s, hs_nn, hs2, hs4, ?_⟩
  by_cases haz : (qform (marginalA W) x).re = 0
  · rw [haz, zero_mul]
    by_contra hpos
    push Not at hpos
    have hcpos : 0 < ∑ i, s i := by
      by_contra hle; push Not at hle
      have := hle.antisymm hc; rw [this] at hpos; norm_num at hpos
    have hh := hquad (((qform (marginalA W) y).re + 1) / (2 * ∑ i, s i))
    rw [haz, mul_zero, zero_add] at hh
    have heq : 2 * (((qform (marginalA W) y).re + 1) / (2 * ∑ i, s i)) * ∑ i, s i =
        (qform (marginalA W) y).re + 1 := by field_simp [hcpos.ne']
    linarith
  · have hapos : 0 < (qform (marginalA W) x).re := ha.lt_of_ne' haz
    have hh := hquad ((∑ i, s i) / (qform (marginalA W) x).re)
    have hmul := mul_le_mul_of_nonneg_left hh hapos.le
    field_simp [hapos.ne'] at hmul
    nlinarith

/-- Key pointwise inequality from `lem:gaussian`: `d ≥ 0` and
`d² ≥ 2 [ (tr(BB†))² - tr((BB†)²) ]`. -/
theorem defMat_pointwise {W : Big} (hw : BlockPositive W) (x y : C) :
    let d := (star (ket (star x) y) ⬝ᵥ (defMat W *ᵥ ket (star x) y)).re
    let BB := compBlock W x y * (compBlock W x y)ᴴ
    0 ≤ d ∧ 2 * ((BB.trace.re) ^ 2 - (BB * BB).trace.re) ≤ d ^ 2 := by
  dsimp only
  obtain ⟨s, hs_nn, hs2, hs4, hcs⟩ := block_trace_norm_le hw x y
  have hd_eq : (star (ket (star x) y) ⬝ᵥ (defMat W *ᵥ ket (star x) y)).re =
      (qform (marginalA W) x).re * (qform (marginalA W) y).re - ∑ i, s i ^ 2 := by
    rw [defMat_eval hw.1, Complex.sub_re, Complex.mul_re,
      qform_im_zero (marginalA_herm hw.1) x, qform_im_zero (marginalA_herm hw.1) y,
      zero_mul, sub_zero, hs2]
  have hdiff : 2 * (s 0 * s 1 + s 0 * s 2 + s 1 * s 2) ≤
      (star (ket (star x) y) ⬝ᵥ (defMat W *ᵥ ket (star x) y)).re := by
    rw [hd_eq]
    simp only [Fin.sum_univ_three] at hcs ⊢
    nlinarith
  have hnn : 0 ≤ s 0 * s 1 + s 0 * s 2 + s 1 * s 2 := by
    have := hs_nn 0; have := hs_nn 1; have := hs_nn 2; positivity
  refine ⟨by linarith, ?_⟩
  rw [hs2, hs4]
  simp only [Fin.sum_univ_three] at hdiff ⊢
  have hsq : 4 * (s 0 * s 1 + s 0 * s 2 + s 1 * s 2) ^ 2 ≤
      (star (ket (star x) y) ⬝ᵥ (defMat W *ᵥ ket (star x) y)).re ^ 2 := by
    nlinarith
  have hpair : 2 * ((s 0 ^ 2 + s 1 ^ 2 + s 2 ^ 2) ^ 2 - (s 0 ^ 4 + s 1 ^ 4 + s 2 ^ 4)) ≤
      4 * (s 0 * s 1 + s 0 * s 2 + s 1 * s 2) ^ 2 := by
    have h0 := hs_nn 0; have h1 := hs_nn 1; have h2 := hs_nn 2
    nlinarith [mul_nonneg (mul_nonneg h0 h0) (mul_nonneg h1 h2),
      mul_nonneg (mul_nonneg h1 h1) (mul_nonneg h0 h2),
      mul_nonneg (mul_nonneg h2 h2) (mul_nonneg h0 h1)]
  linarith

theorem defMat_blockPositive {W : Big} (hw : BlockPositive W) :
    BlockPositive (defMat W) := by
  refine ⟨defMat_herm hw.1, fun u v => ?_⟩
  have h := (defMat_pointwise hw (star u) v).1
  simpa only [star_star] using h

private theorem marginalB_pos_of_bp {M : Big} (hm : BlockPositive M) :
    (marginalB M).PosSemidef := by
  have he : marginalB M = ∑ i : T, slice (switch M) (Pi.single i 1) := by
    ext j k
    simp [marginalB, Matrix.sum_apply, Wick.sub, slice, switch, qform, mulVec, dotProduct,
      Pi.single_apply]
  rw [he]
  exact posSemidef_sum _ fun i _ => slice_pos (switch_block hm) _

theorem marginalE_pos_A {W : Big} (hw : BlockPositive W) (ht : W.trace = 1) :
    (marginalA W - marginalA (W * W)).PosSemidef := by
  rw [← marginalB_defMat hw.1 ht]
  exact marginalB_pos_of_bp (defMat_blockPositive hw)

theorem marginalE_pos_B {W : Big} (hw : BlockPositive W) (ht : W.trace = 1) :
    (marginalB W - marginalB (W * W)).PosSemidef := by
  have h := marginalE_pos_A (switch_block hw) ((switch_tr W).trans ht)
  rwa [switch_a, switch_mul, switch_a] at h

theorem marginalE_trace_A_herm {W : Big} (hh : W.IsHermitian) (ht : W.trace = 1) :
    (marginalA W - marginalA (W * W)).trace = ((1 - (tr2 W).re : ℝ) : ℂ) := by
  rw [trace_sub, marginalA_trace, ht, marginalA_trace, ← tr2]
  exact Complex.ext (by simp) (by simp [tr2_im_zero hh])

theorem marginalE_trace_B_herm {W : Big} (hh : W.IsHermitian) (ht : W.trace = 1) :
    (marginalB W - marginalB (W * W)).trace = ((1 - (tr2 W).re : ℝ) : ℂ) := by
  rw [trace_sub, marginalB_trace, ht, marginalB_trace, ← tr2]
  exact Complex.ext (by simp) (by simp [tr2_im_zero hh])

theorem blockPositive_purity_le {M : Big} (hm : BlockPositive M) :
    frobSq M ≤ (M.trace.re) ^ 2 := by
  have hsum : 0 ≤ ∑ i : T, ∑ j : T,
      (star (ket (star (Pi.single i 1)) (Pi.single j 1)) ⬝ᵥ
        (defMat M *ᵥ ket (star (Pi.single i 1)) (Pi.single j 1))).re :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
      (defMat_pointwise hm (Pi.single i 1) (Pi.single j 1)).1
  have hterm (i j : T) :
      (star (ket (star (Pi.single i 1)) (Pi.single j 1)) ⬝ᵥ
        (defMat M *ᵥ ket (star (Pi.single i 1)) (Pi.single j 1))).re =
      (marginalA M i i).re * (marginalA M j j).re - frobSq (sub M i j) := by
    rw [defMat_eval hm.1, Complex.sub_re, Complex.mul_re]
    have h1 : qform (marginalA M) (Pi.single i 1) = marginalA M i i := by
      simp [qform, mulVec, dotProduct, Pi.single_apply, apply_ite (starRingEnd ℂ)]
    have h2 : qform (marginalA M) (Pi.single j 1) = marginalA M j j := by
      simp [qform, mulVec, dotProduct, Pi.single_apply, apply_ite (starRingEnd ℂ)]
    have h3 : compBlock M (Pi.single i 1) (Pi.single j 1) = Wick.sub M i j := by
      ext k l
      simp [compBlock, Wick.sub, Pi.single_apply, apply_ite (starRingEnd ℂ)]
    rw [h1, h2, h3]
    have hi1 : (marginalA M i i).im = 0 := by
      have hi := congrArg Complex.im ((marginalA_herm hm.1).apply i i)
      simp only [Complex.star_def, Complex.conj_im] at hi; linarith
    have hi2 : (marginalA M j j).im = 0 := by
      have hi := congrArg Complex.im ((marginalA_herm hm.1).apply j j)
      simp only [Complex.star_def, Complex.conj_im] at hi; linarith
    rw [hi1, hi2, zero_mul, sub_zero, frobSq]
  simp_rw [hterm, Finset.sum_sub_distrib] at hsum
  have hl : ∑ i : T, ∑ j : T, (marginalA M i i).re * (marginalA M j j).re =
      (M.trace.re) ^ 2 := by
    rw [← marginalA_trace M, Matrix.trace, Complex.re_sum, sq, Finset.sum_mul]
    simp only [Finset.mul_sum, diag_apply]
  have hr : ∑ i : T, ∑ j : T, frobSq (Wick.sub M i j) = frobSq M := by
    simp only [frobSq_eq_sum, Wick.sub, of_apply, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_comm
  rw [hl, hr] at hsum
  linarith

theorem purity_bounds {W : Big} (hw : BlockPositive W) (ht : W.trace = 1) :
    1 / 9 ≤ (tr2 W).re ∧ (tr2 W).re ≤ 1 := by
  constructor
  · have htr : ∑ p : T × T, (W p p).re = 1 := by
      have := congrArg Complex.re ht
      simpa [Matrix.trace, diag_apply, Complex.re_sum] using this
    have hdiag : ∑ p : T × T, (W p p).re ^ 2 ≤ frobSq W := by
      rw [frobSq_eq_sum]
      refine Finset.sum_le_sum fun p _ => ?_
      have hle_ns : (W p p).re ^ 2 ≤ Complex.normSq (W p p) := by
        rw [Complex.normSq_apply]; nlinarith [sq_nonneg (W p p).im]
      exact hle_ns.trans
        (Finset.single_le_sum (s := Finset.univ)
          (f := fun q : T × T => Complex.normSq (W p q))
          (fun _ _ => Complex.normSq_nonneg _) (Finset.mem_univ p))
    have hcs : (∑ p : T × T, (W p p).re) ^ 2 ≤ 9 * ∑ p : T × T, (W p p).re ^ 2 := by
      have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (T × T))
        (fun _ => (1 : ℝ)) (fun p => (W p p).re)
      simpa using h
    rw [htr, one_pow] at hcs
    rw [← frobSq_eq_tr2 hw.1]
    linarith
  · have h := blockPositive_purity_le hw
    rw [ht, Complex.one_re, one_pow, frobSq_eq_tr2 hw.1] at h
    exact h

theorem defMat_frobSq_le {W : Big} (hw : BlockPositive W) (ht : W.trace = 1) :
    frobSq (defMat W) ≤ (1 - (tr2 W).re) ^ 2 := by
  have h := blockPositive_purity_le (defMat_blockPositive hw)
  rw [trace_defMat hw.1 ht, Complex.sub_re, Complex.one_re] at h
  exact h

/-- One-party form of `lem:gaussian`, before averaging over the two parties. -/
theorem gaussian_one_party {W : Big} (hw : BlockPositive W) (ht : W.trace = 1) :
    let t := (tr2 W).re
    let δ := 1 - t
    let Q := (tr4 W).re
    let Q' := (tr4 (revA W)).re
    let KA := marginalA (W * W)
    let KB := marginalB (W * W)
    let EA := marginalA W - KA
    let DA := defMat W
    let R := frobSq (gramMat W)
    δ ^ 2 + 2 * frobSq EA + frobSq DA ≥
      2 * (t ^ 2 + 2 * frobSq KA + R - (2 * frobSq KB + Q + Q')) := by
  dsimp only
  have hmono := biMoment2_re_mono
    (f := fun x y => 2 * ((((compBlock W x y * (compBlock W x y)ᴴ).trace) ^ 2) -
      (((compBlock W x y * (compBlock W x y)ᴴ) *
        (compBlock W x y * (compBlock W x y)ᴴ)).trace)))
    (g := fun x y => (star (ket (star x) y) ⬝ᵥ (defMat W *ᵥ ket (star x) y)) ^ 2)
    fun x y => by
      have hp := (defMat_pointwise hw x y).2
      have hBB_herm : (compBlock W x y * (compBlock W x y)ᴴ).IsHermitian := by
        rw [IsHermitian, conjTranspose_mul, conjTranspose_conjTranspose]
      have hBB_im : (compBlock W x y * (compBlock W x y)ᴴ).trace.im = 0 :=
        trace_im_zero hBB_herm
      have hd_im : (star (ket (star x) y) ⬝ᵥ (defMat W *ᵥ ket (star x) y)).im = 0 :=
        herm_eval_im_zero (defMat_herm hw.1) _
      norm_num [sq, Complex.mul_re, Complex.sub_re, hBB_im, hd_im] at hp ⊢
      exact hp
  have hLHS : (biMoment2 (fun x y => 2 * ((((compBlock W x y * (compBlock W x y)ᴴ).trace) ^ 2) -
      (((compBlock W x y * (compBlock W x y)ᴴ) *
        (compBlock W x y * (compBlock W x y)ᴴ)).trace)))).re =
      2 * ((tr2 W).re ^ 2 + 2 * frobSq (marginalA (W * W)) + frobSq (gramMat W) -
        (2 * frobSq (marginalB (W * W)) + (tr4 W).re + (tr4 (revA W)).re)) := by
    have hsplit : biMoment2 (fun x y => 2 * ((((compBlock W x y * (compBlock W x y)ᴴ).trace) ^ 2) -
        (((compBlock W x y * (compBlock W x y)ᴴ) *
          (compBlock W x y * (compBlock W x y)ᴴ)).trace))) =
        (2 : ℂ) * (biMoment2 (fun x y => (star (ket (star x) y) ⬝ᵥ
            (gramMat W *ᵥ ket (star x) y)) ^ 2) -
          biMoment2 (fun x y => ((compBlock W x y * (compBlock W x y)ᴴ) *
            (compBlock W x y * (compBlock W x y)ᴴ)).trace)) := by
      simp_rw [gramMat_eval hw.1]
      unfold biMoment2
      have h1 (x : C) :
          moment2 (fun y => (2 : ℂ) *
            ((compBlock W x y * (compBlock W x y)ᴴ).trace ^ 2 -
             ((compBlock W x y * (compBlock W x y)ᴴ) *
              (compBlock W x y * (compBlock W x y)ᴴ)).trace)) =
          (2 : ℂ) * (moment2 (fun y => (compBlock W x y * (compBlock W x y)ᴴ).trace ^ 2) -
            moment2 (fun y => ((compBlock W x y * (compBlock W x y)ᴴ) *
              (compBlock W x y * (compBlock W x y)ᴴ)).trace)) := by
        rw [← map_sub, ← smul_eq_mul, ← map_smul]; rfl
      simp_rw [h1]
      rw [← map_sub, ← smul_eq_mul, ← map_smul]; rfl
    rw [hsplit, bi_qform_sq_conj (gramMat W), bi_comp_fourth hw.1,
      trace_gramMat hw.1, marginalA_gramMat hw.1, marginalB_gramMat hw.1,
      tr2_transpose]
    have hKA_herm : (marginalA (W * W)).IsHermitian :=
      marginalA_herm (by rw [IsHermitian, conjTranspose_mul, hw.1.eq])
    have hKB_herm : (marginalB (W * W)).IsHermitian :=
      marginalB_herm (by rw [IsHermitian, conjTranspose_mul, hw.1.eq])
    norm_num [Complex.mul_re, Complex.sub_re, Complex.add_re, sq,
      tr2_im_zero hw.1, frobSq_eq_tr2 hKA_herm, frobSq_eq_tr2 hKB_herm,
      frobSq_eq_tr2 (gramMat_herm W)]
    ring
  have hRHS : (biMoment2 (fun x y => (star (ket (star x) y) ⬝ᵥ
      (defMat W *ᵥ ket (star x) y)) ^ 2)).re =
      (1 - (tr2 W).re) ^ 2 + 2 * frobSq (marginalA W - marginalA (W * W)) +
        frobSq (defMat W) := by
    rw [bi_qform_sq_conj (defMat W), trace_defMat hw.1 ht,
      marginalA_defMat hw.1 ht, marginalB_defMat hw.1 ht, tr2_transpose]
    have hEA_herm : (marginalA W - marginalA (W * W)).IsHermitian :=
      (marginalA_herm hw.1).sub (marginalA_herm (by rw [IsHermitian, conjTranspose_mul, hw.1.eq]))
    norm_num [Complex.mul_re, Complex.sub_re, Complex.add_re, sq,
      tr2_im_zero hw.1, frobSq_eq_tr2 hEA_herm, frobSq_eq_tr2 (defMat_herm hw.1)]
    ring
  linarith [hmono, hLHS, hRHS]

/-- `a22886` Lemma `lem:gaussian` (`eq:gaussian`): for every trace-one block-positive
`W` on `ℂ³ ⊗ ℂ³`, `D_A, D_B` are block-positive of trace `δ = 1 - t`, and
`Q + Q' ≥ t² + ½ ∑_{j=A,B} (R - δ²/2 - ‖E_j‖₂² - ‖D_j‖₂²/2)`. -/
theorem lem_gaussian {W : Big} (hw : BlockPositive W) (ht : W.trace = 1) :
    let t := (tr2 W).re
    let δ := 1 - t
    let Q := (tr4 W).re
    let Q' := (tr4 (revA W)).re
    let EA := marginalA W - marginalA (W * W)
    let EB := marginalB W - marginalB (W * W)
    let DA := defMat W
    let DB := defMat (switch W)
    let R := frobSq (gramMat W)
    BlockPositive DA ∧ BlockPositive DB ∧
    DA.trace = (δ : ℂ) ∧ DB.trace = (δ : ℂ) ∧
    t ^ 2 + (1 / 2 : ℝ) *
      ((R - δ ^ 2 / 2 - frobSq EA - frobSq DA / 2) +
       (R - δ ^ 2 / 2 - frobSq EB - frobSq DB / 2)) ≤ Q + Q' := by
  dsimp only
  have h1 := gaussian_one_party hw ht
  have h2 := gaussian_one_party (switch_block hw) ((switch_tr W).trans ht)
  have htr2_sw : tr2 (switch W) = tr2 W := by rw [tr2, switch_mul, switch_tr]; rfl
  have hR_sw : frobSq (gramMat (switch W)) = frobSq (gramMat W) := by
    rw [frobSq_eq_tr2 (gramMat_herm _), frobSq_eq_tr2 (gramMat_herm _), tr2_gramMat_switch]
  rw [htr2_sw, tr4_switch, tr4_revA_switch, switch_mul, switch_a, switch_b,
    switch_a, hR_sw] at h2
  refine ⟨defMat_blockPositive hw, defMat_blockPositive (switch_block hw), ?_, ?_, ?_⟩
  · rw [trace_defMat hw.1 ht]
    exact Complex.ext (by simp) (by simp [tr2_im_zero hw.1])
  · rw [trace_defMat (switch_block hw).1 ((switch_tr W).trans ht), htr2_sw]
    exact Complex.ext (by simp) (by simp [tr2_im_zero hw.1])
  · linarith

#print axioms svd_fin3
#print axioms unitary_diag_fin3
#print axioms defMat_blockPositive
#print axioms blockPositive_purity_le
#print axioms lem_gaussian
end Qutrit.Fourth
