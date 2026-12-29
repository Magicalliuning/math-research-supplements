import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.Analysis.Complex.Polynomial.Basic
import PhasePairs
import Schmidt

/-! General two-phase product test, 2-dimensional subspace rank-≤2 lemma,
phase-averaging corollaries, and Ky Fan 3-sum bound for block-positive
two-qutrit operators. No `energy = 0` hypothesis is assumed.
Reference: a22886/low-dim-ASEP-APPT, `lem:product-test`, `lem:phase`,
and the first steps of `lem:three`. -/
noncomputable section
open Matrix
open scoped ComplexConjugate Kronecker
namespace Qutrit.Three

/-! ### 1. Sesquilinear form and quadratic energy -/

def qform (W : Op) (x y : Ket) : ℂ := star x ⬝ᵥ (W *ᵥ y)

def qenergy (W : Op) (x : Ket) : ℝ := (qform W x x).re

theorem qenergy_eq_pairing (W : Op) (x : Ket) :
    qenergy W x = pairing W (outer x) := by
  change (star x ⬝ᵥ (W *ᵥ x)).re = (Matrix.trace (W * outer x)).re
  congr 1
  simp only [dotProduct, mulVec, Matrix.trace, diag_apply, Matrix.mul_apply,
    outer, vecMulVec_apply, Pi.star_apply, Finset.mul_sum]
  apply Finset.sum_congr rfl; intro i _
  apply Finset.sum_congr rfl; intro j _; ring

theorem qform_herm {W : Op} (hW : W.IsHermitian) (x y : Ket) :
    qform W y x = star (qform W x y) := by
  change star y ⬝ᵥ (W *ᵥ x) = star (star x ⬝ᵥ (W *ᵥ y))
  conv_rhs => rw [star_dotProduct, star_star, star_mulVec, hW.eq]
  rw [dotProduct_comm, ← dotProduct_mulVec, dotProduct_comm]

theorem qform_add_left (W : Op) (x₁ x₂ y : Ket) :
    qform W (x₁ + x₂) y = qform W x₁ y + qform W x₂ y := by
  simp [qform, star_add, add_dotProduct]

theorem qform_add_right (W : Op) (x y₁ y₂ : Ket) :
    qform W x (y₁ + y₂) = qform W x y₁ + qform W x y₂ := by
  simp [qform, mulVec_add, dotProduct_add]

theorem qform_smul_left (W : Op) (c : ℂ) (x y : Ket) :
    qform W (c • x) y = star c * qform W x y := by
  simp [qform, star_smul, smul_dotProduct]

theorem qform_smul_right (W : Op) (c : ℂ) (x y : Ket) :
    qform W x (c • y) = c * qform W x y := by
  simp [qform, mulVec_smul, dotProduct_smul]

theorem qenergy_add_parallelogram {W : Op} (x y : Ket) :
    qenergy W (x + y) + qenergy W (x - y) = 2 * qenergy W x + 2 * qenergy W y := by
  have he (s : ℂ) : qform W (x + s • y) (x + s • y) =
      qform W x x + s * qform W x y + star s * qform W y x +
      (star s * s) * qform W y y := by
    rw [qform_add_left, qform_add_right, qform_add_right,
      qform_smul_left, qform_smul_right, qform_smul_left, qform_smul_right]
    ring
  have hp := he 1
  have hm := he (-1)
  simp only [one_smul, neg_one_smul, star_one, star_neg, one_mul, neg_mul,
    mul_neg, neg_neg, ← sub_eq_add_neg] at hp hm
  change (qform W (x + y) (x + y)).re + (qform W (x - y) (x - y)).re =
    2 * (qform W x x).re + 2 * (qform W y y).re
  rw [hp, hm]
  simp only [Complex.add_re, Complex.sub_re]
  ring

theorem qenergy_add_expand {W : Op} (hW : W.IsHermitian) (x y : Ket) :
    qenergy W (x + y) = qenergy W x + qenergy W y + 2 * (qform W x y).re := by
  change (qform W (x + y) (x + y)).re =
    (qform W x x).re + (qform W y y).re + 2 * (qform W x y).re
  rw [qform_add_left, qform_add_right, qform_add_right, qform_herm hW x y]
  simp only [Complex.add_re, Complex.star_def, Complex.conj_re]
  ring

theorem qenergy_smul (W : Op) (c : ℂ) (x : Ket) :
    qenergy W (c • x) = ‖c‖^2 * qenergy W x := by
  change (qform W (c • x) (c • x)).re = ‖c‖^2 * (qform W x x).re
  rw [qform_smul_left, qform_smul_right, ← mul_assoc, Complex.star_def,
    Complex.conj_mul', ← Complex.ofReal_pow, Complex.re_ofReal_mul]

theorem qenergy_prod_nonneg {W : Op} (hpos : PositiveOnProducts (pairing W)) (a b : LocalVec) :
    0 ≤ qenergy W (productVec a b) := by
  rw [qenergy_eq_pairing]; exact hpos a b

theorem qenergy_basis (W : Op) (i j : Tri) :
    qenergy W (productVec (Pi.single i 1) (Pi.single j 1)) = (W (i, j) (i, j)).re := by
  have he : productVec (Pi.single i 1) (Pi.single j 1) = Pi.single (i, j) 1 := by
    funext ⟨a, b⟩
    fin_cases i <;> fin_cases j <;> fin_cases a <;> fin_cases b <;> simp [productVec]
  rw [he]
  change (star (Pi.single (i, j) (1 : ℂ)) ⬝ᵥ (W *ᵥ Pi.single (i, j) (1 : ℂ))).re = _
  simp only [dotProduct, mulVec, Pi.star_apply, Pi.single_apply, mul_ite, mul_one, mul_zero,
    ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
    apply_ite star, star_one, star_zero]

theorem basis_diag_nonneg {W : Op} (hpos : PositiveOnProducts (pairing W)) (i j : Tri) :
    0 ≤ (W (i, j) (i, j)).re := by
  rw [← qenergy_basis]; exact qenergy_prod_nonneg hpos _ _

/-! ### 2. Elementary two-phase product test (`lem:product-test`) -/

private theorem quad_min {x y c : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (h : ∀ t : ℝ, 0 < t → c ≤ x / t + y * t) : c ≤ 2 * √(x * y) := by
  by_cases hx0 : x = 0
  · subst hx0; simp only [zero_mul, Real.sqrt_zero, mul_zero]
    by_contra! hc
    have ht := h (c / (2 * (y + 1))) (by positivity)
    rw [zero_div, zero_add] at ht
    have hy1 : y * (c / (2 * (y + 1))) ≤ c / 2 := by
      have hpos : 0 < y + 1 := by linarith
      rw [show y * (c / (2 * (y + 1))) = (y / (y + 1)) * (c / 2) by field_simp [hpos.ne']]
      exact mul_le_of_le_one_left (by linarith) ((div_le_one hpos).mpr (by linarith))
    linarith
  · by_cases hy0 : y = 0
    · subst hy0; simp only [mul_zero, Real.sqrt_zero, mul_zero]
      by_contra! hc
      have ht := h (2 * x / c) (by positivity)
      rw [zero_mul, add_zero] at ht
      have hx1 : x / (2 * x / c) = c / 2 := by field_simp [hx0, hc.ne']
      linarith
    · have hxp : 0 < x := hx.lt_of_ne (Ne.symm hx0)
      have hyp : 0 < y := hy.lt_of_ne (Ne.symm hy0)
      have ht := h (√(x / y)) (Real.sqrt_pos.mpr (div_pos hxp hyp))
      have h1 : x / √(x / y) = √(x * y) := by
        rw [div_eq_iff (Real.sqrt_pos.mpr (div_pos hxp hyp)).ne',
          ← Real.sqrt_mul (mul_nonneg hx hy),
          show x * y * (x / y) = x^2 by field_simp [hyp.ne'],
          Real.sqrt_sq hx]
      have h2 : y * √(x / y) = √(x * y) := by
        calc y * √(x / y) = √(y^2) * √(x / y) := by rw [Real.sqrt_sq hy]
          _ = √(y^2 * (x / y)) := (Real.sqrt_mul (sq_nonneg y) _).symm
          _ = √(x * y) := by congr 1; field_simp [hyp.ne']
      linarith

private theorem exists_unit_neg_norm (z : ℂ) : ∃ u : ℂ, ‖u‖ = 1 ∧ (u * z).re = -‖z‖ := by
  by_cases hz : z = 0
  · exact ⟨1, by simp, by simp [hz]⟩
  · have hpos : 0 < ‖z‖ := norm_pos_iff.mpr hz
    refine ⟨-(star z) / (‖z‖ : ℂ), ?_, ?_⟩
    · simp [Complex.norm_real, div_self hpos.ne']
    · have hne : (‖z‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hpos.ne'
      have he : -(star z) / (‖z‖ : ℂ) * z = (-(‖z‖ : ℝ) : ℂ) := by
        rw [div_mul_eq_mul_div, neg_mul, Complex.star_def, Complex.conj_mul',
          ← Complex.ofReal_pow, div_eq_iff hne]
        push_cast; ring
      rw [he]
      simp

private theorem exists_phase_pair (D H : ℂ) :
    ∃ w₁ w₂ : ℂ, ‖w₁‖ = 1 ∧ ‖w₂‖ = 1 ∧
      (w₁ * w₂ * D).re = -‖D‖ ∧ (star w₁ * w₂ * H).re = -‖H‖ := by
  obtain ⟨z₁, hz₁, hD⟩ := exists_unit_neg_norm D
  obtain ⟨z₂, hz₂, hH⟩ := exists_unit_neg_norm H
  obtain ⟨w₂, hw₂_sq⟩ := IsAlgClosed.exists_eq_mul_self (z₁ * z₂)
  have hw₂_norm : ‖w₂‖ = 1 := by
    have hsq : ‖w₂‖^2 = 1 := by
      have := congrArg norm hw₂_sq
      rw [norm_mul, norm_mul, hz₁, hz₂, mul_one] at this
      nlinarith [norm_nonneg w₂]
    nlinarith [norm_nonneg w₂]
  let w₁ : ℂ := z₁ * star w₂
  have hw₁_norm : ‖w₁‖ = 1 := by simp [w₁, hz₁, hw₂_norm]
  have hprod1 : w₁ * w₂ = z₁ := by
    dsimp only [w₁]
    have hww : star w₂ * w₂ = 1 := by
      rw [Complex.star_def, Complex.conj_mul', hw₂_norm]; norm_num
    rw [mul_assoc, hww, mul_one]
  have hprod2 : star w₁ * w₂ = z₂ := by
    dsimp only [w₁]
    rw [star_mul, star_star, show w₂ * star z₁ * w₂ = star z₁ * (w₂ * w₂) by ring,
      show w₂ * w₂ = z₁ * z₂ from hw₂_sq.symm]
    have hzz : star z₁ * z₁ = 1 := by
      rw [Complex.star_def, Complex.conj_mul', hz₁]; norm_num
    calc star z₁ * (z₁ * z₂) = (star z₁ * z₁) * z₂ := by ring
      _ = z₂ := by rw [hzz, one_mul]
  exact ⟨w₁, w₂, hw₁_norm, hw₂_norm, hprod1 ▸ hD, hprod2 ▸ hH⟩

/-- General two-phase product test (`lem:product-test`, `eq:product-test`):
holds for any block-positive Hermitian `W` and arbitrary local vectors `a₀, b₀, u, v`
with no `energy = 0` or orthogonality assumption. -/
theorem two_phase_product_test {W : Op} (hW : W.IsHermitian)
    (hpos : PositiveOnProducts (pairing W)) (a₀ b₀ u v : LocalVec) :
    ‖qform W (productVec a₀ b₀) (productVec u v)‖ +
    ‖qform W (productVec u b₀) (productVec a₀ v)‖ ≤
      √(qenergy W (productVec a₀ b₀) * qenergy W (productVec u v)) +
      √(qenergy W (productVec a₀ v) * qenergy W (productVec u b₀)) := by
  let p00 := productVec a₀ b₀
  let p01 := productVec a₀ v
  let p10 := productVec u b₀
  let p11 := productVec u v
  let a := qenergy W p00
  let A := qenergy W p01
  let B := qenergy W p10
  let C := qenergy W p11
  let D := qform W p00 p11
  let H := qform W p10 p01
  have ha : 0 ≤ a := qenergy_prod_nonneg hpos a₀ b₀
  have hA : 0 ≤ A := qenergy_prod_nonneg hpos a₀ v
  have hB : 0 ≤ B := qenergy_prod_nonneg hpos u b₀
  have hC : 0 ≤ C := qenergy_prod_nonneg hpos u v
  obtain ⟨w₁, w₂, hw₁, hw₂, hD, hH⟩ := exists_phase_pair D H
  have hmain (r s : ℝ) (hr : 0 < r) (hs : 0 < s) :
      2 * r * s * (‖D‖ + ‖H‖) ≤ a + (r * s)^2 * C + s^2 * A + r^2 * B := by
    let α : ℂ := (r : ℂ) * w₁
    let β : ℂ := (s : ℂ) * w₂
    let X : Ket := p00 + (α * β) • p11
    let Y : Ket := α • p10 + β • p01
    have hp_plus : productVec (a₀ + α • u) (b₀ + β • v) = X + Y := by
      funext ⟨i, j⟩
      simp only [productVec, X, Y, p00, p01, p10, p11, Pi.add_apply, Pi.smul_apply,
        smul_eq_mul]
      ring
    have hp_minus : productVec (a₀ + (-α) • u) (b₀ + (-β) • v) = X - Y := by
      funext ⟨i, j⟩
      simp only [productVec, X, Y, p00, p01, p10, p11, Pi.add_apply, Pi.sub_apply,
        Pi.smul_apply, smul_eq_mul]
      ring
    have hnn1 : 0 ≤ qenergy W (X + Y) := hp_plus ▸ qenergy_prod_nonneg hpos _ _
    have hnn2 : 0 ≤ qenergy W (X - Y) := hp_minus ▸ qenergy_prod_nonneg hpos _ _
    have hpar : 0 ≤ qenergy W X + qenergy W Y := by
      linarith [qenergy_add_parallelogram (W := W) X Y]
    have hα_norm : ‖α‖ = r := by simp [α, hw₁, abs_of_pos hr]
    have hβ_norm : ‖β‖ = s := by simp [β, hw₂, abs_of_pos hs]
    have hX : qenergy W X = a + (r * s)^2 * C - 2 * r * s * ‖D‖ := by
      dsimp only [X]
      rw [qenergy_add_expand hW, qenergy_smul, qform_smul_right, norm_mul, hα_norm, hβ_norm]
      have hre : (α * β * D).re = -(r * s * ‖D‖) := by
        rw [show α * β * D = ((r * s : ℝ) : ℂ) * (w₁ * w₂ * D) by dsimp only [α, β]; push_cast; ring,
          Complex.re_ofReal_mul, hD]; ring
      rw [hre]; ring
    have hY : qenergy W Y = s^2 * A + r^2 * B - 2 * r * s * ‖H‖ := by
      dsimp only [Y]
      rw [qenergy_add_expand hW, qenergy_smul, qenergy_smul, hα_norm, hβ_norm,
        qform_smul_left, qform_smul_right]
      have hre : (star α * (β * H)).re = -(r * s * ‖H‖) := by
        rw [show star α * (β * H) = ((r * s : ℝ) : ℂ) * (star w₁ * w₂ * H) by
            dsimp only [α, β]; rw [star_mul, Complex.star_def, Complex.conj_ofReal]; push_cast; ring,
          Complex.re_ofReal_mul, hH]; ring
      rw [hre]; ring
    linarith
  have htq (t q : ℝ) (ht : 0 < t) (hq : 0 < q) :
      2 * (‖D‖ + ‖H‖) ≤ (a / t + C * t) + (A * q + B / q) := by
    let r := √(t / q)
    let s := √(t * q)
    have hr : 0 < r := Real.sqrt_pos.mpr (div_pos ht hq)
    have hs : 0 < s := Real.sqrt_pos.mpr (mul_pos ht hq)
    have hrs : r * s = t := by
      dsimp only [r, s]
      rw [← Real.sqrt_mul (div_pos ht hq).le,
        show t / q * (t * q) = t^2 by field_simp [hq.ne'], Real.sqrt_sq ht.le]
    have hr2 : r^2 = t / q := Real.sq_sqrt (div_pos ht hq).le
    have hs2 : s^2 = t * q := Real.sq_sqrt (mul_pos ht hq).le
    have hm := hmain r s hr hs
    rw [hrs, hr2, hs2] at hm
    have hd := div_le_div_of_nonneg_right hm ht.le
    have hlhs : 2 * t * (‖D‖ + ‖H‖) / t = 2 * (‖D‖ + ‖H‖) := by field_simp [ht.ne']
    have hrhs : (a + t^2 * C + t * q * A + t / q * B) / t =
        (a / t + C * t) + (A * q + B / q) := by field_simp [ht.ne', hq.ne']; ring
    rw [show 2 * r * s * (‖D‖ + ‖H‖) / t = 2 * (‖D‖ + ‖H‖) by rw [mul_assoc 2 r s, hrs]; exact hlhs,
      hrhs] at hd
    linarith
  have h1 (q : ℝ) (hq : 0 < q) :
      2 * (‖D‖ + ‖H‖) - (A * q + B / q) ≤ 2 * √(a * C) :=
    quad_min ha hC fun t ht => by linarith [htq t q ht hq]
  have h2 : 2 * (‖D‖ + ‖H‖) - 2 * √(a * C) ≤ 2 * √(B * A) :=
    quad_min hB hA fun q hq => by linarith [h1 q hq]
  rw [mul_comm B A] at h2
  linarith

/-! ### 3. Two-dimensional subspace rank-≤2 vector and Schmidt form -/

def toLocalMat (v : Ket) : LocalOp := Matrix.of fun i j => v (i, j)

private theorem toLocalMat_smul (c : ℂ) (v : Ket) :
    toLocalMat (c • v) = c • toLocalMat v := rfl

private theorem toLocalMat_add (x y : Ket) :
    toLocalMat (x + y) = toLocalMat x + toLocalMat y := rfl

theorem rank_le_two_in_span {x y : Ket} (hli : ∀ α β : ℂ, α • x + β • y = 0 → α = 0 ∧ β = 0) :
    ∃ v : Ket, star v ⬝ᵥ v = 1 ∧ (toLocalMat v).det = 0 ∧ ∃ α β : ℂ, v = α • x + β • y := by
  have hex : ∃ α β : ℂ, (α ≠ 0 ∨ β ≠ 0) ∧ (toLocalMat (α • x + β • y)).det = 0 := by
    by_cases hy : (toLocalMat y).det = 0
    · exact ⟨0, 1, Or.inr one_ne_zero, by simpa using hy⟩
    · have hinv : IsUnit (toLocalMat y).det := isUnit_iff_ne_zero.mpr hy
      let M : LocalOp := -((toLocalMat y)⁻¹ * toLocalMat x)
      have hdeg : M.charpoly.degree ≠ 0 := by
        rw [Polynomial.degree_eq_natDegree M.charpoly_monic.ne_zero,
          Matrix.charpoly_natDegree_eq_dim]
        norm_num
      obtain ⟨c, hc⟩ := IsAlgClosed.exists_root M.charpoly hdeg
      have hdet0 : (Matrix.scalar Tri c - M).det = 0 := by
        rw [← Matrix.eval_charpoly]; exact hc
      have hprod : toLocalMat y * (Matrix.scalar Tri c - M) = toLocalMat (x + c • y) := by
        rw [toLocalMat_add, toLocalMat_smul]
        dsimp only [M]
        rw [sub_neg_eq_add, Matrix.mul_add, ← Matrix.mul_assoc,
          Matrix.mul_nonsing_inv _ hinv, Matrix.one_mul, Matrix.scalar_apply, add_comm]
        congr 1; ext i j; simp [Matrix.mul_diagonal, mul_comm]
      refine ⟨1, c, Or.inl one_ne_zero, ?_⟩
      rw [one_smul, ← hprod, Matrix.det_mul, hdet0, mul_zero]
  obtain ⟨α, β, hne, hdet⟩ := hex
  let v0 : Ket := α • x + β • y
  have hv0_ne : v0 ≠ 0 := by
    intro hz
    rcases hli α β hz with ⟨hα, hβ⟩
    exact hne.elim (fun h => h hα) (fun h => h hβ)
  have hnorm_pos : 0 < (star v0 ⬝ᵥ v0).re := by
    have hsum : (star v0 ⬝ᵥ v0).re = ∑ i : Ix, ‖v0 i‖^2 := by
      simp [dotProduct, Pi.star_apply, mul_comm, Complex.mul_conj, Complex.sq_norm,
        Complex.re_sum]
    rw [hsum]
    obtain ⟨i, hi⟩ : ∃ i : Ix, v0 i ≠ 0 := by
      by_contra h; push Not at h; exact hv0_ne (funext h)
    exact Finset.sum_pos' (fun _ _ => sq_nonneg _)
      ⟨i, Finset.mem_univ _, sq_pos_of_pos (norm_pos_iff.mpr hi)⟩
  let s : ℝ := (√(star v0 ⬝ᵥ v0).re)⁻¹
  have hs_pos : 0 < s := inv_pos.mpr (Real.sqrt_pos.mpr hnorm_pos)
  refine ⟨(s : ℂ) • v0, ?_, ?_, (s : ℂ) * α, (s : ℂ) * β, by dsimp only [v0]; module⟩
  · have hv0_real : star v0 ⬝ᵥ v0 = (((star v0 ⬝ᵥ v0).re : ℝ) : ℂ) := by
      simp [dotProduct, Pi.star_apply, mul_comm, Complex.mul_conj, Complex.sq_norm,
        Complex.re_sum, Complex.ofReal_sum]
    rw [star_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul,
      hv0_real, Complex.star_def, Complex.conj_ofReal]
    have hsq : s * (s * (star v0 ⬝ᵥ v0).re) = 1 := by
      dsimp only [s]
      rw [← mul_assoc, ← sq, inv_pow, Real.sq_sqrt hnorm_pos.le,
        inv_mul_cancel₀ hnorm_pos.ne']
    exact_mod_cast hsq
  · rw [toLocalMat_smul, Matrix.det_smul_of_tower, hdet, smul_zero]

/-! ### 4. Local unitary conjugation and canonical rank-≤2 Schmidt form -/

def kronOp (U V : Matrix Tri Tri ℂ) : Op := U ⊗ₖ V

theorem kron_unitary {U V : Matrix Tri Tri ℂ}
    (hU : Uᴴ * U = 1 ∧ U * Uᴴ = 1) (hV : Vᴴ * V = 1 ∧ V * Vᴴ = 1) :
    (kronOp U V)ᴴ * kronOp U V = 1 ∧ kronOp U V * (kronOp U V)ᴴ = 1 :=
  ⟨by unfold kronOp; rw [conjTranspose_kronecker, ← mul_kronecker_mul, hU.1, hV.1, one_kronecker_one],
   by unfold kronOp; rw [conjTranspose_kronecker, ← mul_kronecker_mul, hU.2, hV.2, one_kronecker_one]⟩

theorem kron_product (U V : Matrix Tri Tri ℂ) (a b : LocalVec) :
    kronOp U V *ᵥ productVec a b = productVec (U *ᵥ a) (V *ᵥ b) := by
  funext ⟨i, j⟩
  simp only [kronOp, mulVec, dotProduct, kroneckerMap_apply, productVec, Fintype.sum_prod_type]
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl; intro k _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl; intro l _; ring

theorem basis_unitary (f : Tri → LocalVec) (hf : Schmidt.iso f) :
    ∃ U : Matrix Tri Tri ℂ, (Uᴴ * U = 1 ∧ U * Uᴴ = 1) ∧ ∀ i, U *ᵥ f i = Pi.single i 1 := by
  let U : Matrix Tri Tri ℂ := Matrix.of fun i j => star (f i j)
  have hUU : U * Uᴴ = 1 := by
    ext i j
    have hij := hf i j
    simp only [U, Matrix.mul_apply, of_apply, conjTranspose_apply, star_star, one_apply]
    simpa [ip, dotProduct, Pi.star_apply] using hij
  have hU : Uᴴ * U = 1 ∧ U * Uᴴ = 1 :=
    ⟨(Matrix.mul_eq_one_comm_of_equiv (Equiv.refl _)).mp hUU, hUU⟩
  refine ⟨U, hU, fun i => ?_⟩
  funext k
  have hki := hf k i
  simp only [U, mulVec, dotProduct, of_apply, Pi.single_apply]
  simpa [ip, dotProduct, Pi.star_apply] using hki

theorem schmidt_rank_two_frame {v : Ket} (hv : star v ⬝ᵥ v = 1) (hdet : (toLocalMat v).det = 0) :
    ∃ (U V : Matrix Tri Tri ℂ) (p q : ℝ),
      (Uᴴ * U = 1 ∧ U * Uᴴ = 1) ∧ (Vᴴ * V = 1 ∧ V * Vᴴ = 1) ∧
      0 ≤ q ∧ q ≤ p ∧ p + q = 1 ∧
      kronOp U V *ᵥ v = fun ij => if ij = (0, 0) then (√p : ℂ) else if ij = (1, 1) then (√q : ℂ) else 0 := by
  obtain ⟨a, b, s, ha, hb, hanti, hs_nn, hs_sum, hveq⟩ := Schmidt.decomposition v hv
  obtain ⟨U, hU, hUa⟩ := basis_unitary a ha
  obtain ⟨V, hV, hVb⟩ := basis_unitary b hb
  have hKv : kronOp U V *ᵥ v =
      fun ij => if ij = (0, 0) then (s 0 : ℂ) else if ij = (1, 1) then (s 1 : ℂ) else
        if ij = (2, 2) then (s 2 : ℂ) else 0 := by
    rw [hveq, mulVec_sum]
    funext ⟨i, j⟩
    rw [Finset.sum_apply]
    simp only [mulVec_smul, kron_product, hUa, hVb, Pi.smul_apply, productVec, Pi.single_apply,
      Fin.sum_univ_three, Complex.real_smul]
    fin_cases i <;> fin_cases j <;> simp
  have hdet_Kv : (toLocalMat (kronOp U V *ᵥ v)).det = 0 := by
    have he : toLocalMat (kronOp U V *ᵥ v) = U * toLocalMat v * Vᵀ := by
      ext i j
      simp only [toLocalMat, of_apply, Matrix.mul_apply, transpose_apply,
        kronOp, mulVec, dotProduct, kroneckerMap_apply, Fintype.sum_prod_type, Finset.sum_mul]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro l _
      apply Finset.sum_congr rfl; intro k _; ring
    rw [he, Matrix.det_mul, Matrix.det_mul, hdet, mul_zero, zero_mul]
  have hs2_mul : s 0 * s 1 * s 2 = 0 := by
    have hdiag : toLocalMat (kronOp U V *ᵥ v) = Matrix.diagonal (fun i => (s i : ℂ)) := by
      ext i j; rw [hKv]; fin_cases i <;> fin_cases j <;> simp [toLocalMat, Matrix.diagonal_apply]
    rw [hdiag, Matrix.det_diagonal, Fin.prod_univ_three] at hdet_Kv
    exact_mod_cast hdet_Kv
  have hs2 : s 2 = 0 := by
    have h02 : s 2 ≤ s 0 := hanti (by decide : (0 : Tri) ≤ 2)
    have h12 : s 2 ≤ s 1 := hanti (by decide : (1 : Tri) ≤ 2)
    by_contra hne
    have hp : 0 < s 2 := (hs_nn 2).lt_of_ne (Ne.symm hne)
    have : 0 < s 0 * s 1 * s 2 :=
      mul_pos (mul_pos (hp.trans_le h02) (hp.trans_le h12)) hp
    linarith
  refine ⟨U, V, (s 0)^2, (s 1)^2, hU, hV, sq_nonneg _,
    pow_le_pow_left₀ (hs_nn 1) (hanti (by decide : (0 : Tri) ≤ 1)) 2, ?_, ?_⟩
  · simpa [Fin.sum_univ_three, hs2] using hs_sum
  · rw [hKv, Real.sqrt_sq (hs_nn 0), Real.sqrt_sq (hs_nn 1)]
    funext ⟨i, j⟩
    fin_cases i <;> fin_cases j <;> simp [hs2]

/-! ### 5. Phase averages and weighted two-phase bound on the 2-qubit block -/

def chiVec (p q : ℝ) : Ket :=
  fun ij => if ij = (0, 0) then (√p : ℂ) else if ij = (1, 1) then (√q : ℂ) else 0

def phaseChiVec (p q η : ℝ) : Ket :=
  fun ij => if ij = (0, 0) then (√p : ℂ) else if ij = (1, 1) then (√q : ℂ) else
    if ij = (2, 2) then (η : ℂ) else 0

theorem two_qubit_floor {W : Op} (hpos : PositiveOnProducts (pairing W))
    {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (hsum : p + q = 1) :
    0 ≤ (W (0, 0) (0, 0)).re + (W (0, 1) (0, 1)).re + (W (1, 0) (1, 0)).re +
      (W (1, 1) (1, 1)).re + 2 * qenergy W (chiVec p q) := by
  let a : Tri → LocalVec := ![√(√p) • Pi.single 0 1, √(√q) • Pi.single 1 1, 0]
  have hs := phase_pair a a
  have hdiag : diagKet a a = chiVec p q := by
    funext ⟨i, j⟩
    simp only [diagKet, productVec, a, Pi.add_apply, Pi.smul_apply, Pi.zero_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
      Matrix.head_cons, Pi.single_apply, smul_eq_mul, chiVec]
    have h1 : ((√(√p) : ℝ) : ℂ) * (√(√p) : ℂ) = (√p : ℂ) := by
      exact_mod_cast Real.mul_self_sqrt (Real.sqrt_nonneg p)
    have h2 : ((√(√q) : ℝ) : ℂ) * (√(√q) : ℂ) = (√q : ℂ) := by
      exact_mod_cast Real.mul_self_sqrt (Real.sqrt_nonneg q)
    fin_cases i <;> fin_cases j <;> simp [h1, h2]
  have hoff (i j : Tri) (hij : i ≠ j) :
      pairing W (offPair a a i j) =
        if (i, j) = (0, 1) ∨ (i, j) = (1, 0) then
          √(p * q) * (W (i, j) (i, j)).re
        else 0 := by
    simp only [offPair, if_neg hij, ← qenergy_eq_pairing]
    have hvec (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
        qenergy W (productVec (√(√x) • Pi.single i 1) (√(√y) • Pi.single j 1)) =
        √(x * y) * (W (i, j) (i, j)).re := by
      have he : productVec (√(√x) • Pi.single i 1) (√(√y) • Pi.single j 1) =
          (((√(√x) * √(√y) : ℝ)) : ℂ) • productVec (Pi.single i 1) (Pi.single j 1) := by
        funext ⟨r, s⟩; simp [productVec, Complex.real_smul, Complex.ofReal_mul]; ring
      rw [he, qenergy_smul, qenergy_basis, Complex.norm_real, Real.norm_eq_abs, sq_abs,
        mul_pow, Real.sq_sqrt (Real.sqrt_nonneg x), Real.sq_sqrt (Real.sqrt_nonneg y),
        ← Real.sqrt_mul hx]
    fin_cases i <;> fin_cases j <;> (try exact (hij rfl).elim)
    · simpa [a] using hvec p q hp hq
    · have : productVec (a 0) (a 2) = 0 := by funext ⟨r, s⟩; simp [a, productVec]
      simp [this, qenergy, qform]
    · simpa [a, mul_comm p q] using hvec q p hq hp
    · have : productVec (a 1) (a 2) = 0 := by funext ⟨r, s⟩; simp [a, productVec]
      simp [this, qenergy, qform]
    · have : productVec (a 2) (a 0) = 0 := by funext ⟨r, s⟩; simp [a, productVec]
      simp [this, qenergy, qform]
    · have : productVec (a 2) (a 1) = 0 := by funext ⟨r, s⟩; simp [a, productVec]
      simp [this, qenergy, qform]
  have hev := hs.evaluate hpos
  rw [hdiag] at hev
  have hsum_off : pairing W (∑ i, ∑ j, offPair a a i j) =
      √(p * q) * ((W (0, 1) (0, 1)).re + (W (1, 0) (1, 0)).re) := by
    simp only [map_sum]
    have h1 (i j : Tri) : pairing W (offPair a a i j) =
        if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) then √(p * q) * (W (i, j) (i, j)).re else 0 := by
      by_cases hij : i = j
      · subst hij
        rw [show offPair a a i i = 0 by simp [offPair], map_zero]
        fin_cases i <;> simp
      · rw [hoff i j hij]; simp [Prod.ext_iff]
    simp_rw [h1, Fin.sum_univ_three]
    norm_num [Fin.ext_iff]; ring
  rw [map_add, ← qenergy_eq_pairing, hsum_off] at hev
  have h01 := basis_diag_nonneg hpos 0 1
  have h10 := basis_diag_nonneg hpos 1 0
  have h00 := basis_diag_nonneg hpos 0 0
  have h11 := basis_diag_nonneg hpos 1 1
  have h2k : 2 * √(p * q) ≤ 1 := by
    apply le_of_sq_le_sq _ zero_le_one
    rw [mul_pow, Real.sq_sqrt (mul_nonneg hp hq)]
    nlinarith [sq_nonneg (p - q)]
  nlinarith

theorem phase_avg_three_real {W : Op} (hpos : PositiveOnProducts (pairing W))
    {p q η : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (hη : 0 ≤ η) :
    0 ≤ qenergy W (phaseChiVec p q η) +
      √(p * q) * ((W (0, 1) (0, 1)).re + (W (1, 0) (1, 0)).re) +
      √p * η * ((W (0, 2) (0, 2)).re + (W (2, 0) (2, 0)).re) +
      √q * η * ((W (1, 2) (1, 2)).re + (W (2, 1) (2, 1)).re) := by
  let a : Tri → LocalVec := ![√(√p) • Pi.single 0 1, √(√q) • Pi.single 1 1, √η • Pi.single 2 1]
  have hs := phase_pair a a
  have hdiag : diagKet a a = phaseChiVec p q η := by
    funext ⟨i, j⟩
    simp only [diagKet, productVec, a, Pi.add_apply, Pi.smul_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
      Matrix.head_cons, Pi.single_apply, smul_eq_mul, phaseChiVec]
    have h1 : ((√(√p) : ℝ) : ℂ) * (√(√p) : ℂ) = (√p : ℂ) := by
      exact_mod_cast Real.mul_self_sqrt (Real.sqrt_nonneg p)
    have h2 : ((√(√q) : ℝ) : ℂ) * (√(√q) : ℂ) = (√q : ℂ) := by
      exact_mod_cast Real.mul_self_sqrt (Real.sqrt_nonneg q)
    have h3 : ((√η : ℝ) : ℂ) * (√η : ℂ) = (η : ℂ) := by
      exact_mod_cast Real.mul_self_sqrt hη
    fin_cases i <;> fin_cases j <;> simp [h1, h2, h3]
  let c : Tri → ℝ := ![√p, √q, η]
  have hc_sq (i : Tri) : (∀ r : Tri, r = i →
      ((![√(√p), √(√q), √η] r : ℝ) : ℂ) * (![√(√p), √(√q), √η] r : ℝ) = (c r : ℂ)) := by
    intro r _; fin_cases r <;> simp [c] <;>
      exact_mod_cast (by first | exact Real.mul_self_sqrt (Real.sqrt_nonneg p)
                               | exact Real.mul_self_sqrt (Real.sqrt_nonneg q)
                               | exact Real.mul_self_sqrt hη)
  have hoff (i j : Tri) : pairing W (offPair a a i j) =
      if i = j then 0 else c i * c j * (W (i, j) (i, j)).re := by
    by_cases hij : i = j
    · subst hij; simp [offPair]
    · simp only [offPair, if_neg hij, ← qenergy_eq_pairing]
      have hvec : productVec (a i) (a j) =
          (((![√(√p), √(√q), √η] i * ![√(√p), √(√q), √η] j : ℝ)) : ℂ) •
          productVec (Pi.single i 1) (Pi.single j 1) := by
        funext ⟨x, y⟩
        fin_cases i <;> fin_cases j <;> (try exact (hij rfl).elim) <;>
          simp [a, productVec, Pi.single_apply, Complex.ofReal_mul, sq,
            show ((√(√p) : ℝ) : ℂ) * (√(√p) : ℂ) = (√p : ℂ) by exact_mod_cast Real.mul_self_sqrt (Real.sqrt_nonneg p),
            show ((√(√q) : ℝ) : ℂ) * (√(√q) : ℂ) = (√q : ℂ) by exact_mod_cast Real.mul_self_sqrt (Real.sqrt_nonneg q),
            show ((√η : ℝ) : ℂ) * (√η : ℂ) = (η : ℂ) by exact_mod_cast Real.mul_self_sqrt hη] <;> ring
      rw [hvec, qenergy_smul, qenergy_basis, Complex.norm_real, Real.norm_eq_abs, sq_abs]
      have hsc : (![√(√p), √(√q), √η] i * ![√(√p), √(√q), √η] j)^2 = c i * c j := by
        have h1 : ![√(√p), √(√q), √η] i ^ 2 = c i := by
          fin_cases i <;> simp [c, Real.sq_sqrt (Real.sqrt_nonneg _), Real.sq_sqrt hη]
        have h2 : ![√(√p), √(√q), √η] j ^ 2 = c j := by
          fin_cases j <;> simp [c, Real.sq_sqrt (Real.sqrt_nonneg _), Real.sq_sqrt hη]
        rw [mul_pow, h1, h2]
      rw [hsc]
  have hev := hs.evaluate hpos
  rw [hdiag, map_add, ← qenergy_eq_pairing] at hev
  simp_rw [map_sum, hoff, Fin.sum_univ_three] at hev
  norm_num [Fin.ext_iff] at hev
  rw [Real.sqrt_mul hp]
  have hev' : 0 ≤ qenergy W (phaseChiVec p q η) +
    (√p * √q * (W (0, 1) (0, 1)).re + √p * η * (W (0, 2) (0, 2)).re +
     √q * √p * (W (1, 0) (1, 0)).re + √q * η * (W (1, 2) (1, 2)).re +
     η * √p * (W (2, 0) (2, 0)).re + η * √q * (W (2, 1) (2, 1)).re) := by
    simpa [c, add_assoc] using hev
  linarith only [hev']

/-! ### 6. Weighted Euclidean two-phase bound for `lem:three` -/

private theorem two_by_two_psd_off {W : Op} (hW : W.IsHermitian)
    (hpos : PositiveOnProducts (pairing W)) (side : Bool) :
    let f (i : Tri) : Ket := if side then productVec (Pi.single 2 1) (Pi.single i 1)
                             else productVec (Pi.single i 1) (Pi.single 2 1)
    0 ≤ qenergy W (f 0) ∧ 0 ≤ qenergy W (f 1) ∧
    ‖qform W (f 0) (f 1)‖^2 ≤ qenergy W (f 0) * qenergy W (f 1) := by
  intro f
  have h0 : 0 ≤ qenergy W (f 0) := by cases side <;> exact qenergy_prod_nonneg hpos _ _
  have h1 : 0 ≤ qenergy W (f 1) := by cases side <;> exact qenergy_prod_nonneg hpos _ _
  refine ⟨h0, h1, ?_⟩
  let z := qform W (f 0) (f 1)
  obtain ⟨u, hu, hz⟩ := exists_unit_neg_norm z
  have hquad (t : ℝ) : 0 ≤ qenergy W (f 0) + t^2 * qenergy W (f 1) - 2 * t * ‖z‖ := by
    have hnn : 0 ≤ qenergy W (f 0 + (((t : ℂ) * u) • f 1)) := by
      have he : f 0 + ((t : ℂ) * u) • f 1 =
          if side then productVec (Pi.single 2 1) (Pi.single 0 1 + ((t : ℂ) * u) • Pi.single 1 1)
          else productVec (Pi.single 0 1 + ((t : ℂ) * u) • Pi.single 1 1) (Pi.single 2 1) := by
        cases side <;> funext ⟨i, j⟩ <;> simp [f, productVec] <;> ring
      rw [he]; split_ifs <;> exact qenergy_prod_nonneg hpos _ _
    rw [qenergy_add_expand hW, qenergy_smul, qform_smul_right] at hnn
    have hnorm : ‖(t : ℂ) * u‖^2 = t^2 := by simp [hu, Complex.norm_real]
    have hre : ((t : ℂ) * u * z).re = -(t * ‖z‖) := by
      rw [mul_assoc, Complex.re_ofReal_mul, hz]; ring
    rw [hnorm, hre] at hnn; linarith
  by_cases h1z : qenergy W (f 1) = 0
  · rw [h1z, mul_zero]
    have hn : ‖z‖ = 0 := by
      by_contra hne
      have hp : 0 < ‖z‖ := (norm_nonneg z).lt_of_ne (Ne.symm hne)
      have := hquad ((qenergy W (f 0) + 1) / (2 * ‖z‖))
      rw [h1z, mul_zero, add_zero] at this
      have he : 2 * ((qenergy W (f 0) + 1) / (2 * ‖z‖)) * ‖z‖ = qenergy W (f 0) + 1 := by
        field_simp [hp.ne']
      linarith
    exact le_of_eq (by rw [hn]; ring)
  · have h1p : 0 < qenergy W (f 1) := h1.lt_of_ne (Ne.symm h1z)
    have ht := hquad (‖z‖ / qenergy W (f 1))
    have hmul := mul_le_mul_of_nonneg_left ht h1p.le
    have he : qenergy W (f 1) * (qenergy W (f 0) + (‖z‖ / qenergy W (f 1))^2 * qenergy W (f 1) -
        2 * (‖z‖ / qenergy W (f 1)) * ‖z‖) =
        qenergy W (f 0) * qenergy W (f 1) - ‖z‖^2 := by
      field_simp [h1p.ne']; ring
    linarith

private def u6Def (p q : ℝ) (r : Fin 6) : LocalVec :=
  match r with
  | ⟨m, _⟩ => if hm' : m < 4 then ![((√(√p) : ℝ) : ℂ), ζ ⟨m, hm'⟩ * (√(√q) : ℂ), 0]
              else if m = 4 then Pi.single 0 1 else Pi.single 1 1

private def v6Def (p q : ℝ) (r : Fin 6) : LocalVec :=
  match r with
  | ⟨m, _⟩ => if hm' : m < 4 then ![((√(√p) : ℝ) : ℂ), star (ζ ⟨m, hm'⟩) * (√(√q) : ℂ), 0]
              else if m = 4 then Pi.single 0 1 else Pi.single 1 1

private def wt6Def (k : ℝ) (r : Fin 6) : ℝ := if r.val < 4 then (4 * k)⁻¹ else 1

private theorem six_pair_sum_M {p q : ℝ} (hp : 0 < p) (hq : 0 < q) :
    let k := √(p * q)
    let e0 : LocalVec := Pi.single 0 1
    let e1 : LocalVec := Pi.single 1 1
    ∑ r : Fin 6, wt6Def k r • outer (productVec (u6Def p q r) (v6Def p q r)) =
      (k⁻¹) • outer (chiVec p q) +
      (outer (productVec e0 e0) + outer (productVec e0 e1) +
       outer (productVec e1 e0) + outer (productVec e1 e1)) := by
  intro k e0 e1
  have hk_pos : 0 < k := Real.sqrt_pos.mpr (mul_pos hp hq)
  have hk_ne : (k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hk_pos.ne'
  have hζ_unit' (m : Fin 4) : ζ m * star (ζ m) = 1 := by fin_cases m <;> simp [ζ]
  have hsqrt4p : ((√(√p) : ℝ) : ℂ) * (√(√p) : ℂ) = (√p : ℂ) := by
    exact_mod_cast Real.mul_self_sqrt (Real.sqrt_nonneg p)
  have hsqrt4q : ((√(√q) : ℝ) : ℂ) * (√(√q) : ℂ) = (√q : ℂ) := by
    exact_mod_cast Real.mul_self_sqrt (Real.sqrt_nonneg q)
  have hchi_sq : (√p : ℂ) * (√q : ℂ) = (k : ℂ) := by
    exact_mod_cast (Real.sqrt_mul hp.le q).symm
  have hpp : (√p : ℂ) * (√p : ℂ) = (p : ℂ) := by exact_mod_cast Real.mul_self_sqrt hp.le
  have hqq : (√q : ℂ) * (√q : ℂ) = (q : ℂ) := by exact_mod_cast Real.mul_self_sqrt hq.le
  have h4pq_c : ((√(√p) * √(√q) : ℝ) : ℂ) * ((√(√p) * √(√q) : ℝ) : ℂ) = (k : ℂ) := by
    exact_mod_cast (show (√(√p) * √(√q)) * (√(√p) * √(√q)) = k by
      rw [show (√(√p) * √(√q)) * (√(√p) * √(√q)) = (√(√p))^2 * (√(√q))^2 by ring,
        Real.sq_sqrt (Real.sqrt_nonneg p), Real.sq_sqrt (Real.sqrt_nonneg q),
        ← Real.sqrt_mul hp.le])
  have hsq_4pq : ((√(√p) : ℝ) : ℂ)^2 * ((√(√q) : ℝ) : ℂ)^2 = (k : ℂ) := by
    exact_mod_cast (show (√(√p))^2 * (√(√q))^2 = k by
      rw [Real.sq_sqrt (Real.sqrt_nonneg p), Real.sq_sqrt (Real.sqrt_nonneg q),
        ← Real.sqrt_mul hp.le])
  have hkinv : (k : ℂ)⁻¹ * (k : ℂ) = 1 := inv_mul_cancel₀ hk_ne
  have h4eval_vec (m : Fin 4) (r s : Tri) :
      productVec (u6Def p q ⟨m.val, by omega⟩) (v6Def p q ⟨m.val, by omega⟩) (r, s) =
      if r = 0 ∧ s = 0 then (√p : ℂ)
      else if r = 1 ∧ s = 1 then (√q : ℂ)
      else if r = 0 ∧ s = 1 then star (ζ m) * ((√(√p) * √(√q) : ℝ) : ℂ)
      else if r = 1 ∧ s = 0 then ζ m * ((√(√p) * √(√q) : ℝ) : ℂ)
      else 0 := by
    fin_cases r <;> fin_cases s <;>
      simp [u6Def, v6Def, m.isLt, productVec, hsqrt4p, Complex.ofReal_mul]
    · ring
    · ring
    · rw [show ζ m * (√(√q) : ℂ) * ((starRingEnd ℂ) (ζ m) * (√(√q) : ℂ)) =
          (ζ m * star (ζ m)) * ((√(√q) : ℂ) * (√(√q) : ℂ)) by rw [Complex.star_def]; ring,
        hζ_unit', one_mul, hsqrt4q]
  ext ⟨i, j⟩ ⟨a, b⟩
  simp only [Matrix.sum_apply, Matrix.add_apply, Matrix.smul_apply, Complex.real_smul,
    outer, vecMulVec_apply, Pi.star_apply, Fin.sum_univ_six, wt6Def, Fin.isValue]
  have hlast : u6Def p q 4 = e0 ∧ v6Def p q 4 = e0 ∧ u6Def p q 5 = e1 ∧ v6Def p q 5 = e1 := by
    simp [u6Def, v6Def, e0, e1]
  rw [hlast.1, hlast.2.1, hlast.2.2.1, hlast.2.2.2]
  have h4sum : (4 * (k : ℂ))⁻¹ *
      ∑ m : Fin 4,
        productVec (u6Def p q ⟨m.val, by omega⟩) (v6Def p q ⟨m.val, by omega⟩) (i, j) *
        star (productVec (u6Def p q ⟨m.val, by omega⟩) (v6Def p q ⟨m.val, by omega⟩) (a, b)) =
      (k : ℂ)⁻¹ * (chiVec p q (i, j) * star (chiVec p q (a, b))) +
      productVec e0 e1 (i, j) * star (productVec e0 e1 (a, b)) +
      productVec e1 e0 (i, j) * star (productVec e1 e0 (a, b)) := by
    simp_rw [h4eval_vec]
    by_cases h2 : i = 2 ∨ j = 2 ∨ a = 2 ∨ b = 2
    · rcases h2 with rfl | rfl | rfl | rfl <;>
        simp [chiVec, e0, e1, productVec, Pi.single_apply, Fin.sum_univ_four]
    · have hlt2 (x : Tri) (hx : x ≠ 2) : x = 0 ∨ x = 1 := by fin_cases x <;> simp_all
      push Not at h2
      rcases hlt2 i h2.1 with rfl | rfl <;> rcases hlt2 j h2.2.1 with rfl | rfl <;>
        rcases hlt2 a h2.2.2.1 with rfl | rfl <;> rcases hlt2 b h2.2.2.2 with rfl | rfl <;>
        simp [chiVec, e0, e1, productVec, Pi.single_apply, Fin.sum_univ_four, ζ,
          Complex.conj_ofReal, hpp, hqq, hchi_sq, h4pq_c, Complex.I_sq] <;>
        ring_nf <;>
        simp [hkinv, hpp, hqq, hchi_sq, h4pq_c, Complex.I_sq, mul_assoc, hsq_4pq] <;>
        (try ring)
  have h4raw :
      ((if (0 : Fin 6).val < 4 then (4 * k)⁻¹ else 1 : ℝ) : ℂ) *
        (productVec (u6Def p q 0) (v6Def p q 0) (i, j) * star (productVec (u6Def p q 0) (v6Def p q 0) (a, b))) +
      ((if (1 : Fin 6).val < 4 then (4 * k)⁻¹ else 1 : ℝ) : ℂ) *
        (productVec (u6Def p q 1) (v6Def p q 1) (i, j) * star (productVec (u6Def p q 1) (v6Def p q 1) (a, b))) +
      ((if (2 : Fin 6).val < 4 then (4 * k)⁻¹ else 1 : ℝ) : ℂ) *
        (productVec (u6Def p q 2) (v6Def p q 2) (i, j) * star (productVec (u6Def p q 2) (v6Def p q 2) (a, b))) +
      ((if (3 : Fin 6).val < 4 then (4 * k)⁻¹ else 1 : ℝ) : ℂ) *
        (productVec (u6Def p q 3) (v6Def p q 3) (i, j) * star (productVec (u6Def p q 3) (v6Def p q 3) (a, b))) +
      ((if (4 : Fin 6).val < 4 then (4 * k)⁻¹ else 1 : ℝ) : ℂ) *
        (productVec e0 e0 (i, j) * star (productVec e0 e0 (a, b))) +
      ((if (5 : Fin 6).val < 4 then (4 * k)⁻¹ else 1 : ℝ) : ℂ) *
        (productVec e1 e1 (i, j) * star (productVec e1 e1 (a, b))) =
      (4 * (k : ℂ))⁻¹ * ∑ m : Fin 4,
        productVec (u6Def p q ⟨m.val, by omega⟩) (v6Def p q ⟨m.val, by omega⟩) (i, j) *
        star (productVec (u6Def p q ⟨m.val, by omega⟩) (v6Def p q ⟨m.val, by omega⟩) (a, b)) +
      productVec e0 e0 (i, j) * star (productVec e0 e0 (a, b)) +
      productVec e1 e1 (i, j) * star (productVec e1 e1 (a, b)) := by
    rw [Fin.sum_univ_four]
    have h0 : (0 : Fin 6).val < 4 := by decide
    have h1 : (1 : Fin 6).val < 4 := by decide
    have h2 : (2 : Fin 6).val < 4 := by decide
    have h3 : (3 : Fin 6).val < 4 := by decide
    have h4 : ¬(4 : Fin 6).val < 4 := by decide
    have h5 : ¬(5 : Fin 6).val < 4 := by decide
    simp only [h0, h1, h2, h3, h4, h5, ↓reduceIte,
      Complex.ofReal_inv, Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_one]
    have hf0 : (⟨(0 : Fin 4).val, by omega⟩ : Fin 6) = 0 := rfl
    have hf1 : (⟨(1 : Fin 4).val, by omega⟩ : Fin 6) = 1 := rfl
    have hf2 : (⟨(2 : Fin 4).val, by omega⟩ : Fin 6) = 2 := rfl
    have hf3 : (⟨(3 : Fin 4).val, by omega⟩ : Fin 6) = 3 := rfl
    rw [hf0, hf1, hf2, hf3]
    ring
  rw [h4raw, h4sum, Complex.ofReal_inv]; ring

private theorem six_pair_AB_le {W : Op} (hW : W.IsHermitian)
    (hpos : PositiveOnProducts (pairing W))
    {p q : ℝ} (hq : 0 < q) (hqp : q ≤ p) :
    let k := √(p * q)
    let e2 : LocalVec := Pi.single 2 1
    let L := ((W (2, 0) (2, 0)).re + (W (2, 1) (2, 1)).re +
              (W (0, 2) (0, 2)).re + (W (1, 2) (1, 2)).re) / 2
    ∑ r : Fin 6, wt6Def k r *
      (qenergy W (productVec e2 (v6Def p q r)) * qenergy W (productVec (u6Def p q r) e2)) ≤
      (1 + p / k) * L^2 := by
  intro k e2 L
  have hp : 0 < p := hq.trans_le hqp
  have hk_pos : 0 < k := Real.sqrt_pos.mpr (mul_pos hp hq)
  have hP := two_by_two_psd_off hW hpos true
  have hQ := two_by_two_psd_off hW hpos false
  let fP (i : Tri) : Ket := productVec e2 (Pi.single i 1)
  let fQ (i : Tri) : Ket := productVec (Pi.single i 1) e2
  let P00 := qenergy W (fP 0); let P11 := qenergy W (fP 1)
  let Q00 := qenergy W (fQ 0); let Q11 := qenergy W (fQ 1)
  let P01 := qform W (fP 0) (fP 1); let Q01 := qform W (fQ 0) (fQ 1)
  have hP00 : 0 ≤ P00 := by simpa [fP, e2] using hP.1
  have hP11 : 0 ≤ P11 := by simpa [fP, e2] using hP.2.1
  have hPoff : ‖P01‖^2 ≤ P00 * P11 := by simpa [fP, e2] using hP.2.2
  have hQ00 : 0 ≤ Q00 := by simpa [fQ, e2] using hQ.1
  have hQ11 : 0 ≤ Q11 := by simpa [fQ, e2] using hQ.2.1
  have hQoff : ‖Q01‖^2 ≤ Q00 * Q11 := by simpa [fQ, e2] using hQ.2.2
  have hA_m (m : Fin 4) : qenergy W (productVec e2 (v6Def p q ⟨m.val, by omega⟩)) =
      √p * P00 + √q * P11 + (√(√p) * √(√q)) * (2 * ((starRingEnd ℂ) (ζ m) * P01).re) := by
    have hv_eq : productVec e2 (v6Def p q ⟨m.val, by omega⟩) =
        ((√(√p) : ℝ) : ℂ) • fP 0 + (star (ζ m) * (√(√q) : ℂ)) • fP 1 := by
      funext ⟨i, j⟩; fin_cases j <;> simp [v6Def, m.isLt, fP, productVec] <;> ring
    rw [hv_eq, qenergy_add_expand hW, qenergy_smul, qenergy_smul,
      qform_smul_left, qform_smul_right]
    have hn0 : ‖((√(√p) : ℝ) : ℂ)‖^2 = √p := by
      rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, Real.sq_sqrt (Real.sqrt_nonneg p)]
    have hn1 : ‖star (ζ m) * (√(√q) : ℂ)‖^2 = √q := by
      have hzm : ‖ζ m‖ = 1 := by fin_cases m <;> simp [ζ]
      rw [norm_mul, norm_star, hzm, one_mul, Complex.norm_real, Real.norm_eq_abs,
        sq_abs, Real.sq_sqrt (Real.sqrt_nonneg q)]
    rw [hn0, hn1, Complex.star_def, Complex.conj_ofReal,
      show ((√(√p) : ℝ) : ℂ) * ((starRingEnd ℂ) (ζ m) * (√(√q) : ℂ) * P01) =
        ((√(√p) * √(√q) : ℝ) : ℂ) * ((starRingEnd ℂ) (ζ m) * P01) by push_cast; ring,
      Complex.re_ofReal_mul]
    ring
  have hB_m (m : Fin 4) : qenergy W (productVec (u6Def p q ⟨m.val, by omega⟩) e2) =
      √p * Q00 + √q * Q11 + (√(√p) * √(√q)) * (2 * (ζ m * Q01).re) := by
    have hu_eq : productVec (u6Def p q ⟨m.val, by omega⟩) e2 =
        ((√(√p) : ℝ) : ℂ) • fQ 0 + (ζ m * (√(√q) : ℂ)) • fQ 1 := by
      funext ⟨i, j⟩; fin_cases i <;> simp [u6Def, m.isLt, fQ, productVec] <;> ring
    rw [hu_eq, qenergy_add_expand hW, qenergy_smul, qenergy_smul,
      qform_smul_left, qform_smul_right]
    have hn0 : ‖((√(√p) : ℝ) : ℂ)‖^2 = √p := by
      rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, Real.sq_sqrt (Real.sqrt_nonneg p)]
    have hn1 : ‖ζ m * (√(√q) : ℂ)‖^2 = √q := by
      have hzm : ‖ζ m‖ = 1 := by fin_cases m <;> simp [ζ]
      rw [norm_mul, hzm, one_mul, Complex.norm_real, Real.norm_eq_abs,
        sq_abs, Real.sq_sqrt (Real.sqrt_nonneg q)]
    rw [hn0, hn1, Complex.star_def, Complex.conj_ofReal,
      show ((√(√p) : ℝ) : ℂ) * (ζ m * (√(√q) : ℂ) * Q01) =
        ((√(√p) * √(√q) : ℝ) : ℂ) * (ζ m * Q01) by push_cast; ring,
      Complex.re_ofReal_mul]
    ring
  have h4eval : (4 * k)⁻¹ * ∑ m : Fin 4,
      (qenergy W (productVec e2 (v6Def p q ⟨m.val, by omega⟩)) *
       qenergy W (productVec (u6Def p q ⟨m.val, by omega⟩) e2)) =
      (p * P00 * Q00 + q * P11 * Q11 + k * (P00 * Q11 + P11 * Q00) +
        2 * k * (P01 * Q01).re) / k := by
    simp_rw [hA_m, hB_m, Fin.sum_univ_four]
    have hk_eq : √p * √q = k := (Real.sqrt_mul hp.le q).symm
    have h4_eq : (√(√p) * √(√q))^2 = k := by
      rw [mul_pow, Real.sq_sqrt (Real.sqrt_nonneg p), Real.sq_sqrt (Real.sqrt_nonneg q), hk_eq]
    have hp_eq : √p * √p = p := Real.mul_self_sqrt hp.le
    have hq_eq : √q * √q = q := Real.mul_self_sqrt hq.le
    simp only [ζ, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.tail_cons, Matrix.head_cons, map_one, map_neg,
      Complex.conj_I, one_mul, neg_mul, Complex.neg_re, Complex.mul_re,
      Complex.I_re, Complex.I_im, zero_mul, zero_sub, neg_neg]
    field_simp [hk_pos.ne']
    linear_combination
      4 * (P00 * Q00 * hp_eq + P11 * Q11 * hq_eq + (P00 * Q11 + P11 * Q00) * hk_eq) +
      8 * (P01.re * Q01.re - P01.im * Q01.im) * h4_eq
  have hsum_eq : ∑ r : Fin 6, wt6Def k r *
      (qenergy W (productVec e2 (v6Def p q r)) * qenergy W (productVec (u6Def p q r) e2)) =
      (P00 + P11) * (Q00 + Q11) +
      (p * P00 * Q00 + q * P11 * Q11 + 2 * k * (P01 * Q01).re) / k := by
    have hsplit : ∑ r : Fin 6, wt6Def k r *
          (qenergy W (productVec e2 (v6Def p q r)) * qenergy W (productVec (u6Def p q r) e2)) =
        (4 * k)⁻¹ * ∑ m : Fin 4,
          (qenergy W (productVec e2 (v6Def p q ⟨m.val, by omega⟩)) *
           qenergy W (productVec (u6Def p q ⟨m.val, by omega⟩) e2)) +
        P00 * Q00 + P11 * Q11 := by
      simp [Fin.sum_univ_six, Fin.sum_univ_four, wt6Def, u6Def, v6Def]; ring
    rw [hsplit, h4eval]
    field_simp [hk_pos.ne']; ring
  rw [hsum_eq]
  have hre_bd : (P01 * Q01).re ≤ √(P00 * P11 * Q00 * Q11) := by
    have h1 : (P01 * Q01).re ≤ ‖P01 * Q01‖ := Complex.re_le_norm _
    have h2 : ‖P01 * Q01‖ = ‖P01‖ * ‖Q01‖ := norm_mul _ _
    have h3 : ‖P01‖ * ‖Q01‖ ≤ √(P00 * P11 * Q00 * Q11) := by
      apply le_of_sq_le_sq _ (Real.sqrt_nonneg _)
      rw [mul_pow, Real.sq_sqrt (mul_nonneg (mul_nonneg (mul_nonneg hP00 hP11) hQ00) hQ11)]
      linarith only [mul_le_mul hPoff hQoff (sq_nonneg _) (mul_nonneg hP00 hP11)]
    linarith only [h1, h2, h3]
  have hnum_bd : p * P00 * Q00 + q * P11 * Q11 + 2 * k * (P01 * Q01).re ≤
      p * (P00 + P11) * (Q00 + Q11) := by
    have h1 : q * P11 * Q11 ≤ p * P11 * Q11 := by
      have := mul_le_mul_of_nonneg_right hqp (mul_nonneg hP11 hQ11); linarith only [this]
    have hk_le_p : k ≤ p := by
      apply le_of_sq_le_sq _ hp.le
      rw [Real.sq_sqrt (mul_nonneg hp.le hq.le)]
      nlinarith only [hp, hqp]
    have h2 : 2 * k * (P01 * Q01).re ≤ 2 * p * √(P00 * P11 * Q00 * Q11) := by
      have hp_nn : 0 ≤ 2 * p := by linarith only [hp]
      have hk_nn : 0 ≤ 2 * k := by linarith only [hk_pos]
      by_cases hsign : 0 ≤ (P01 * Q01).re
      · exact mul_le_mul (by linarith only [hk_le_p]) hre_bd hsign hp_nn
      · exact (mul_nonpos_of_nonneg_of_nonpos hk_nn (le_of_not_ge hsign)).trans
          (mul_nonneg hp_nn (Real.sqrt_nonneg _))
    have h3 : 2 * √(P00 * P11 * Q00 * Q11) ≤ P00 * Q11 + P11 * Q00 := by
      have hnn_sum : 0 ≤ P00 * Q11 + P11 * Q00 :=
        add_nonneg (mul_nonneg hP00 hQ11) (mul_nonneg hP11 hQ00)
      have hnn_prod : 0 ≤ P00 * P11 * Q00 * Q11 :=
        mul_nonneg (mul_nonneg (mul_nonneg hP00 hP11) hQ00) hQ11
      apply le_of_sq_le_sq _ hnn_sum
      rw [mul_pow, Real.sq_sqrt hnn_prod]
      nlinarith only [sq_nonneg (P00 * Q11 - P11 * Q00)]
    have h4 := mul_le_mul_of_nonneg_left h3 hp.le
    linarith only [h1, h2, h4]
  have hL_eq : P00 + P11 + Q00 + Q11 = 2 * L := by
    have hbP (i : Tri) : qenergy W (fP i) = (W (2, i) (2, i)).re := qenergy_basis W 2 i
    have hbQ (i : Tri) : qenergy W (fQ i) = (W (i, 2) (i, 2)).re := qenergy_basis W i 2
    dsimp only [P00, P11, Q00, Q11, L]; rw [hbP, hbP, hbQ, hbQ]; ring
  have hamgm : (P00 + P11) * (Q00 + Q11) ≤ L^2 := by
    have hid : 4 * (L^2 - (P00 + P11) * (Q00 + Q11)) = ((P00 + P11) - (Q00 + Q11))^2 := by
      have h2L : (2 * L)^2 = (P00 + P11 + Q00 + Q11)^2 := by rw [hL_eq]
      linarith only [h2L, show (P00 + P11 + Q00 + Q11)^2 - 4 * (P00 + P11) * (Q00 + Q11) =
        ((P00 + P11) - (Q00 + Q11))^2 by ring, show 4 * L^2 = (2 * L)^2 by ring]
    linarith only [hid, sq_nonneg ((P00 + P11) - (Q00 + Q11))]
  have h1pk_nn : 0 ≤ 1 + p / k := add_nonneg zero_le_one (div_nonneg hp.le hk_pos.le)
  calc (P00 + P11) * (Q00 + Q11) +
          (p * P00 * Q00 + q * P11 * Q11 + 2 * k * (P01 * Q01).re) / k
      ≤ (P00 + P11) * (Q00 + Q11) + (p * (P00 + P11) * (Q00 + Q11)) / k :=
        add_le_add_right (div_le_div_of_nonneg_right hnum_bd hk_pos.le) _
    _ = (1 + p / k) * ((P00 + P11) * (Q00 + Q11)) := by ring
    _ ≤ (1 + p / k) * L^2 := mul_le_mul_of_nonneg_left hamgm h1pk_nn

private theorem weighted_minkowski6 (wt a x y : Fin 6 → ℝ) {X Y : ℝ}
    (hwt : ∀ r, 0 ≤ wt r) (ha : ∀ r, 0 ≤ a r) (hx : ∀ r, 0 ≤ x r) (hy : ∀ r, 0 ≤ y r)
    (hX : 0 ≤ X) (hY : 0 ≤ Y)
    (hpt : ∀ r, a r ≤ √(x r) + √(y r))
    (hx_sum : ∑ r, wt r * x r = X^2)
    (hy_sum : ∑ r, wt r * y r ≤ Y^2) :
    ∑ r, wt r * (a r)^2 ≤ (X + Y)^2 := by
  let Xr (r : Fin 6) : ℝ := √(wt r * x r)
  let Yr (r : Fin 6) : ℝ := √(wt r * y r)
  have hsq_pt (r : Fin 6) : wt r * (a r)^2 ≤ (Xr r + Yr r)^2 := by
    have h1 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (ha r) (hpt r) 2) (hwt r)
    have h2 : wt r * (√(x r) + √(y r))^2 = (Xr r + Yr r)^2 := by
      dsimp only [Xr, Yr]
      rw [Real.sqrt_mul (hwt r), Real.sqrt_mul (hwt r), ← mul_add, mul_pow,
        Real.sq_sqrt (hwt r)]
    linarith only [h1, h2]
  have hX2 : ∑ r, (Xr r)^2 = X^2 := by
    have he (r : Fin 6) : (Xr r)^2 = wt r * x r := Real.sq_sqrt (mul_nonneg (hwt r) (hx r))
    simp_rw [he]; exact hx_sum
  have hY2 : ∑ r, (Yr r)^2 ≤ Y^2 := by
    have he (r : Fin 6) : (Yr r)^2 = wt r * y r := Real.sq_sqrt (mul_nonneg (hwt r) (hy r))
    simp_rw [he]; exact hy_sum
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ Xr Yr
  rw [hX2] at hcs
  have hXY : ∑ r, Xr r * Yr r ≤ X * Y := by
    apply le_of_sq_le_sq _ (mul_nonneg hX hY)
    have := hcs.trans (mul_le_mul_of_nonneg_left hY2 (sq_nonneg X))
    linarith only [this, show (X * Y)^2 = X^2 * Y^2 by ring]
  calc ∑ r, wt r * (a r)^2
      ≤ ∑ r, (Xr r + Yr r)^2 := Finset.sum_le_sum fun r _ => hsq_pt r
    _ = ∑ r, (Xr r)^2 + ∑ r, (Yr r)^2 + 2 * ∑ r, Xr r * Yr r := by
        simp_rw [show ∀ r : Fin 6, (Xr r + Yr r)^2 = (Xr r)^2 + (Yr r)^2 + 2 * (Xr r * Yr r)
          by intro r; ring, Finset.sum_add_distrib, ← Finset.mul_sum]
    _ ≤ X^2 + Y^2 + 2 * (X * Y) := by linarith only [hX2, hY2, hXY]
    _ = (X + Y)^2 := by ring

theorem two_phase_weighted_test {W : Op} (hW : W.IsHermitian)
    (hpos : PositiveOnProducts (pairing W))
    {p q : ℝ} (hq : 0 < q) (hqp : q ≤ p) (hsum : p + q = 1) :
    let k := √(p * q)
    let χ := chiVec p q
    let T : Ket := fun ij => if ij.1 ≠ 2 ∧ ij.2 ≠ 2 then W ij (2, 2) else 0
    let d := (W (2, 2) (2, 2)).re
    let c := (W (0, 0) (0, 0)).re + (W (0, 1) (0, 1)).re +
             (W (1, 0) (1, 0)).re + (W (1, 1) (1, 1)).re
    let L := ((W (2, 0) (2, 0)).re + (W (2, 1) (2, 1)).re +
              (W (0, 2) (0, 2)).re + (W (1, 2) (1, 2)).re) / 2
    let D₀ := c + qenergy W χ / k
    0 ≤ d ∧ 0 ≤ D₀ ∧ 0 ≤ L ∧
      √((∑ ij : Ix, ‖T ij‖^2) + ‖star χ ⬝ᵥ T‖^2 / k) ≤ √(d * D₀) + √(1 + p / k) * L := by
  intro k χ T d c L D₀
  have _ := hsum
  have hp : 0 < p := hq.trans_le hqp
  have hk_pos : 0 < k := Real.sqrt_pos.mpr (mul_pos hp hq)
  have hdiag_nn := basis_diag_nonneg hpos
  have hd_nn : 0 ≤ d := hdiag_nn 2 2
  have hL_nn : 0 ≤ L := by
    dsimp only [L]; linarith [hdiag_nn 2 0, hdiag_nn 2 1, hdiag_nn 0 2, hdiag_nn 1 2]
  let e0 : LocalVec := Pi.single 0 1
  let e1 : LocalVec := Pi.single 1 1
  let e2 : LocalVec := Pi.single 2 1
  let u6 := u6Def p q
  let v6 := v6Def p q
  let wt := wt6Def k
  have hwt_nn (r : Fin 6) : 0 ≤ wt r := by
    dsimp only [wt, wt6Def]; split_ifs
    · exact inv_nonneg.mpr (mul_nonneg (by norm_num) hk_pos.le)
    · exact zero_le_one
  have hsum_M : ∑ r : Fin 6, wt r • outer (productVec (u6 r) (v6 r)) =
      (k⁻¹) • outer χ +
      (outer (productVec e0 e0) + outer (productVec e0 e1) +
       outer (productVec e1 e0) + outer (productVec e1 e1)) :=
    six_pair_sum_M hp hq
  have hsum_C : ∑ r : Fin 6, wt r * qenergy W (productVec (u6 r) (v6 r)) = D₀ := by
    have h1 : ∑ r : Fin 6, wt r * qenergy W (productVec (u6 r) (v6 r)) =
        pairing W (∑ r : Fin 6, wt r • outer (productVec (u6 r) (v6 r))) := by
      simp_rw [map_sum, map_smul, smul_eq_mul, qenergy_eq_pairing]
    rw [h1, hsum_M, map_add, map_smul, smul_eq_mul, ← qenergy_eq_pairing]
    have hbasis (i j : Tri) : pairing W (outer (productVec (Pi.single i 1) (Pi.single j 1))) =
        (W (i, j) (i, j)).re := by rw [← qenergy_eq_pairing, qenergy_basis]
    simp only [map_add, e0, e1, hbasis]
    dsimp only [D₀, c]; ring
  have hD0_nn : 0 ≤ D₀ := by
    rw [← hsum_C]
    exact Finset.sum_nonneg fun r _ => mul_nonneg (hwt_nn r) (qenergy_prod_nonneg hpos _ _)
  have hsum_T : ∑ r : Fin 6, wt r * ‖qform W (productVec e2 e2) (productVec (u6 r) (v6 r))‖^2 =
      (∑ ij : Ix, ‖T ij‖^2) + ‖star χ ⬝ᵥ T‖^2 / k := by
    have hform_T (r : Fin 6) :
        qform W (productVec e2 e2) (productVec (u6 r) (v6 r)) =
        star (star (productVec (u6 r) (v6 r)) ⬝ᵥ T) := by
      have hdot : qform W (productVec (u6 r) (v6 r)) (productVec e2 e2) =
          star (productVec (u6 r) (v6 r)) ⬝ᵥ T := by
        simp only [qform, dotProduct, mulVec, productVec, e2, Pi.single_apply, T]
        apply Finset.sum_congr rfl; intro ⟨i, j⟩ _
        have hw : ∑ p : Ix, W (i, j) p * ((if p.1 = 2 then (1 : ℂ) else 0) *
            (if p.2 = 2 then 1 else 0)) = W (i, j) (2, 2) := by
          simp [Fintype.sum_prod_type]
        rw [hw]
        have hu2 : u6 r 2 = 0 := by fin_cases r <;> simp [u6, u6Def]
        have hv2 : v6 r 2 = 0 := by fin_cases r <;> simp [v6, v6Def]
        by_cases hi : i = 2
        · subst hi; simp [productVec, hu2]
        · by_cases hj : j = 2
          · subst hj; simp [productVec, hv2]
          · simp [hi, hj]
      rw [← hdot, qform_herm hW]
    have houter_re (z : Ket) : (star T ⬝ᵥ (outer z *ᵥ T)).re = ‖star z ⬝ᵥ T‖^2 := by
      have hto : star T ⬝ᵥ (outer z *ᵥ T) = star (star z ⬝ᵥ T) * (star z ⬝ᵥ T) := by
        simp only [dotProduct, mulVec, outer, vecMulVec_apply, Pi.star_apply,
          star_sum, star_mul, star_star, Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro i _
        apply Finset.sum_congr rfl; intro j _; ring
      rw [hto, Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
    have hquad_T : (star T ⬝ᵥ ((∑ r : Fin 6, wt r • outer (productVec (u6 r) (v6 r))) *ᵥ T)).re =
        ∑ r : Fin 6, wt r * ‖star (productVec (u6 r) (v6 r)) ⬝ᵥ T‖^2 := by
      simp only [Matrix.sum_mulVec, dotProduct_sum, Complex.re_sum, Matrix.smul_mulVec,
        dotProduct_smul, Complex.real_smul, Complex.re_ofReal_mul]
      apply Finset.sum_congr rfl; intro r _; rw [houter_re]
    rw [show ∑ r : Fin 6, wt r * ‖qform W (productVec e2 e2) (productVec (u6 r) (v6 r))‖^2 =
          ∑ r : Fin 6, wt r * ‖star (productVec (u6 r) (v6 r)) ⬝ᵥ T‖^2 by
        apply Finset.sum_congr rfl; intro r _; rw [hform_T r, norm_star],
      ← hquad_T, hsum_M]
    simp only [Matrix.add_mulVec, Matrix.smul_mulVec, dotProduct_add, dotProduct_smul,
      Complex.add_re, Complex.real_smul, Complex.re_ofReal_mul, houter_re]
    have hbasis_T (i j : Tri) :
        star (productVec (Pi.single i 1) (Pi.single j 1)) ⬝ᵥ T = T (i, j) := by
      have he : productVec (Pi.single i 1) (Pi.single j 1) = Pi.single (i, j) 1 := by
        funext ⟨a, b⟩; fin_cases i <;> fin_cases j <;> fin_cases a <;> fin_cases b <;> simp [productVec]
      rw [he]
      simp only [dotProduct, Pi.star_apply, Pi.single_apply, apply_ite star, star_one, star_zero,
        ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    simp only [e0, e1, hbasis_T]
    have hT_sum : ∑ ij : Ix, ‖T ij‖^2 =
        ‖T (0, 0)‖^2 + ‖T (0, 1)‖^2 + ‖T (1, 0)‖^2 + ‖T (1, 1)‖^2 := by
      simp [Fintype.sum_prod_type, Fin.sum_univ_three, T]; ring
    rw [hT_sum]; ring
  have hAB_sum := six_pair_AB_le hW hpos hq hqp
  refine ⟨hd_nn, hD0_nn, hL_nn, ?_⟩
  have h1pk_nn : 0 ≤ 1 + p / k := add_nonneg zero_le_one (div_nonneg hp.le hk_pos.le)
  have hsq_le := weighted_minkowski6 wt
    (fun r => ‖qform W (productVec e2 e2) (productVec (u6 r) (v6 r))‖)
    (fun r => d * qenergy W (productVec (u6 r) (v6 r)))
    (fun r => qenergy W (productVec e2 (v6 r)) * qenergy W (productVec (u6 r) e2))
    (X := √(d * D₀)) (Y := √(1 + p / k) * L)
    hwt_nn
    (fun _ => norm_nonneg _)
    (fun r => mul_nonneg hd_nn (qenergy_prod_nonneg hpos _ _))
    (fun r => mul_nonneg (qenergy_prod_nonneg hpos _ _) (qenergy_prod_nonneg hpos _ _))
    (Real.sqrt_nonneg _)
    (mul_nonneg (Real.sqrt_nonneg _) hL_nn)
    (fun r => by
      have ht := two_phase_product_test hW hpos e2 e2 (u6 r) (v6 r)
      have hd_eq : qenergy W (productVec e2 e2) = d := qenergy_basis W 2 2
      rw [hd_eq] at ht
      linarith only [ht, norm_nonneg (qform W (productVec (u6 r) e2) (productVec e2 (v6 r)))])
    (by
      have he : ∑ r : Fin 6, wt r * (d * qenergy W (productVec (u6 r) (v6 r))) =
          d * ∑ r : Fin 6, wt r * qenergy W (productVec (u6 r) (v6 r)) := by
        rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro r _; ring
      rw [he, hsum_C, Real.sq_sqrt (mul_nonneg hd_nn hD0_nn)])
    (by rw [mul_pow, Real.sq_sqrt h1pk_nn]; exact hAB_sum)
  rw [hsum_T] at hsq_le
  have hT_nn : 0 ≤ (∑ ij : Ix, ‖T ij‖^2) + ‖star χ ⬝ᵥ T‖^2 / k :=
    add_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (div_nonneg (sq_nonneg _) hk_pos.le)
  have hrhs_nn : 0 ≤ √(d * D₀) + √(1 + p / k) * L :=
    add_nonneg (Real.sqrt_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) hL_nn)
  exact le_of_sq_le_sq (by rw [Real.sq_sqrt hT_nn]; exact hsq_le) hrhs_nn

/-! ### 7. Ky Fan bound on the sum of three largest eigenvalues -/

theorem ky_fan_three {V : Frame} (hv : Unitary V) {w : Spec} (hw : Monotone w)
    (f : Fin 3 → Ket)
    (hiso : ∀ i j : Fin 3, star (f i) ⬝ᵥ f j = if i = j then 1 else 0) :
    ∑ j : Fin 3, qenergy (orbit V w) (f j) ≤ w 6 + w 7 + w 8 := by
  let t (k : Fin 9) : ℝ := ∑ j : Fin 3, Complex.normSq (overlap (V.col k) (f j))
  have ht_nn (k : Fin 9) : 0 ≤ t k := Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _
  have ht_le1 (k : Fin 9) : t k ≤ 1 := by
    let v : Ket := V.col k - ∑ j : Fin 3, (star (f j) ⬝ᵥ V.col k) • f j
    have hnn : 0 ≤ (star v ⬝ᵥ v).re := by
      simp [dotProduct, Pi.star_apply, mul_comm, Complex.mul_conj, Complex.re_sum]
      exact Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _
    have hVk1 : star (V.col k) ⬝ᵥ V.col k = 1 := by
      change overlap (V.col k) (V.col k) = 1
      rw [overlap_matrix, hv.1, one_apply_eq]
    have hexp : star v ⬝ᵥ v = 1 - ∑ j : Fin 3, (star (f j) ⬝ᵥ V.col k) * (star (V.col k) ⬝ᵥ f j) := by
      let c (j : Fin 3) : ℂ := star (f j) ⬝ᵥ V.col k
      change star (V.col k - ∑ j, c j • f j) ⬝ᵥ (V.col k - ∑ j, c j • f j) = _
      simp only [star_sub, star_sum, star_smul, sub_dotProduct, dotProduct_sub,
        sum_dotProduct, dotProduct_sum, smul_dotProduct, dotProduct_smul, smul_eq_mul,
        hiso, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
        hVk1]
      have hsc (j : Fin 3) : star (c j) = star (V.col k) ⬝ᵥ f j := by
        dsimp only [c]; rw [star_dotProduct, star_star]
      simp_rw [hsc]
      have hfc (j : Fin 3) : star (f j) ⬝ᵥ V.col k = c j := rfl
      simp_rw [hfc]
      have hcomm : ∑ j : Fin 3, star (V.col k) ⬝ᵥ f j * c j = ∑ j : Fin 3, c j * (star (V.col k) ⬝ᵥ f j) :=
        Finset.sum_congr rfl fun j _ => mul_comm _ _
      rw [hcomm]; simp [sub_self]
    rw [hexp] at hnn
    have hsum_t : (∑ j : Fin 3, (star (f j) ⬝ᵥ V.col k) * (star (V.col k) ⬝ᵥ f j)).re = t k := by
      simp only [Complex.re_sum, t, overlap]
      apply Finset.sum_congr rfl; intro j _
      have : star (f j) ⬝ᵥ V.col k = star (star (V.col k) ⬝ᵥ f j) := by
        rw [star_dotProduct]
      rw [this, Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow,
        Complex.ofReal_re, Complex.normSq_eq_norm_sq]
    rw [Complex.sub_re, Complex.one_re, hsum_t] at hnn
    linarith
  have ht_sum : ∑ k : Fin 9, t k = 3 := by
    dsimp only [t]; rw [Finset.sum_comm]
    have hj (j : Fin 3) : ∑ k : Fin 9, Complex.normSq (overlap (V.col k) (f j)) = 1 := by
      have he : ∑ k : Fin 9, Complex.normSq (overlap (V.col k) (f j)) = (star (f j) ⬝ᵥ f j).re := by
        have hV1 := hv.2
        have hrec : ∑ k : Fin 9, outer (V.col k) = 1 := by
          ext p q; have := congrArg (fun M : Op => M p q) hV1
          simpa [Matrix.sum_apply, outer, vecMulVec_apply, Matrix.mul_apply,
            conjTranspose_apply, one_apply] using this
        have h1 : pairing (∑ k : Fin 9, outer (V.col k)) (outer (f j)) =
            (star (f j) ⬝ᵥ f j).re := by
          rw [hrec]; change (Matrix.trace (1 * outer (f j))).re = _
          rw [Matrix.one_mul]; simp [Matrix.trace, diag_apply, outer, vecMulVec_apply,
            dotProduct, mul_comm, Complex.re_sum]
        rw [← h1, show pairing (∑ k : Fin 9, outer (V.col k)) (outer (f j)) =
            ∑ k : Fin 9, pairing (outer (V.col k)) (outer (f j)) by
          change (Matrix.trace ((∑ k : Fin 9, outer (V.col k)) * outer (f j))).re = _
          rw [Finset.sum_mul, trace_sum, Complex.re_sum]; rfl]
        apply Finset.sum_congr rfl; intro k _
        have : pairing (outer (V.col k)) (outer (f j)) =
            Complex.normSq (overlap (V.col k) (f j)) := by
          change tr (outer (V.col k) * outer (f j)) = _
          rw [trace_pair]
        exact this.symm
      rw [he, hiso j j]; simp
    simp_rw [hj]; norm_num
  have hLHS : ∑ j : Fin 3, qenergy (orbit V w) (f j) = ∑ k : Fin 9, w k * t k := by
    simp_rw [qenergy_eq_pairing, spectral_price]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro k _; rw [← Finset.mul_sum]
  rw [hLHS]
  let ind (k : Fin 9) : ℝ := if (6 : Fin 9) ≤ k then 1 else 0
  have hind_sum : ∑ k : Fin 9, ind k = 3 := by
    have : (Finset.univ.filter (fun k : Fin 9 => (6 : Fin 9) ≤ k)).card = 3 := by decide
    simp [ind, Finset.sum_boole, this]
  have htop : ∑ k : Fin 9, w k * ind k = w 6 + w 7 + w 8 := by
    simp [ind, Fin.sum_univ_succ]; ring
  have hdiff : (w 6 + w 7 + w 8) - ∑ k : Fin 9, w k * t k =
      ∑ k : Fin 9, (w k - w 6) * (ind k - t k) := by
    rw [← htop, ← Finset.sum_sub_distrib]
    have hzero : ∑ k : Fin 9, w 6 * (ind k - t k) = 0 := by
      rw [← Finset.mul_sum, Finset.sum_sub_distrib, hind_sum, ht_sum, sub_self, mul_zero]
    rw [← sub_zero (∑ k : Fin 9, (w k * ind k - w k * t k)), ← hzero, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl; intro k _; ring
  have hnn : 0 ≤ ∑ k : Fin 9, (w k - w 6) * (ind k - t k) := by
    apply Finset.sum_nonneg; intro k _
    by_cases hk : (6 : Fin 9) ≤ k
    · exact mul_nonneg (sub_nonneg.mpr (hw hk)) (by simp [ind, hk]; linarith [ht_le1 k])
    · exact mul_nonneg_of_nonpos_of_nonpos
        (sub_nonpos.mpr (hw (le_of_not_ge hk))) (by simp [ind, hk]; linarith [ht_nn k])
  linarith

#print axioms two_phase_product_test
#print axioms rank_le_two_in_span
#print axioms schmidt_rank_two_frame
#print axioms two_qubit_floor
#print axioms phase_avg_three_real
#print axioms two_phase_weighted_test
#print axioms ky_fan_three
end Qutrit.Three
