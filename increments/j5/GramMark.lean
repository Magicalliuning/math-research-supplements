import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Matrix.Normed

/-! A direct Gram-factor proof for the marked entry estimate in Li–Wang
U117 (18). No singular-value decomposition of the cross matrix is used. -/
noncomputable section
open Matrix WithLp
open scoped MatrixOrder ComplexOrder Matrix.Norms.Frobenius InnerProductSpace
namespace Qutrit.U117

variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K]

def sqLen (x : I → ℂ) : ℝ := ‖toLp 2 x‖^2

theorem sqLen_nn (x : I → ℂ) : 0 ≤ sqLen x := sq_nonneg _

theorem sqLen_sum (x : I → ℂ) : sqLen x = ∑ i, ‖x i‖^2 := by
  rw [sqLen,PiLp.norm_eq_of_L2,Real.sq_sqrt]
  exact Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem fsum (A : Matrix I J ℂ) : ‖A‖^2 = ∑ i, ∑ j, ‖A i j‖^2 := by
  rw [frobenius_norm_def,← Real.sqrt_eq_rpow]
  simp_rw [Real.rpow_two]
  rw [Real.sq_sqrt]
  exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem gram_trace (A : Matrix I J ℂ) : (A*Aᴴ).trace = ((‖A‖^2 : ℝ) : ℂ) := by
  rw [fsum]
  simp only [Matrix.trace, diag_apply, Matrix.mul_apply, conjTranspose_apply,
    Complex.star_def, Complex.mul_conj,Complex.sq_norm,Complex.ofReal_sum]

theorem sqLen_dot (x : I → ℂ) : star x ⬝ᵥ x = (sqLen x : ℂ) := by
  rw [sqLen_sum]
  simp [dotProduct, mul_comm, Complex.mul_conj,Complex.sq_norm]

theorem eval_gram (A : Matrix I J ℂ) (x : I → ℂ) :
    star x ⬝ᵥ ((A*Aᴴ) *ᵥ x) = (sqLen (Aᴴ *ᵥ x) : ℂ) := by
  rw [← sqLen_dot,← mulVec_mulVec,dotProduct_mulVec (star x) A,star_mulVec,
    conjTranspose_conjTranspose]

theorem sqLen_mul (A : Matrix I J ℂ) (z : J → ℂ) :
    sqLen (A *ᵥ z) ≤ ‖A‖^2 * sqLen z := by
  have h := frobenius_norm_mul A (replicateCol Unit z)
  have he : A * replicateCol Unit z = replicateCol Unit (A *ᵥ z) := by
    ext i j
    rfl
  rw [he,frobenius_norm_replicateCol,frobenius_norm_replicateCol] at h
  simpa only [sqLen, mul_pow] using pow_le_pow_left₀ (norm_nonneg _) h 2

theorem psd_trace_eval {A : Matrix I I ℂ} (ha : A.PosSemidef)
    {z : I → ℂ} (hz : sqLen z ≤ 1) :
    (star z ⬝ᵥ (A *ᵥ z)).re ≤ A.trace.re := by
  classical
  obtain ⟨C,hc⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp ha.nonneg
  let B := Cᴴ
  have he : A = B*Bᴴ := by rw [hc,star_eq_conjTranspose]; simp [B]
  rw [he,eval_gram,gram_trace,Complex.ofReal_re,Complex.ofReal_re]
  exact le_trans (sqLen_mul _ _) (by
    rw [frobenius_norm_conjTranspose]
    exact mul_le_of_le_one_right (sq_nonneg _) hz)

theorem mark_gram (R S : Matrix I J ℂ) (h : ‖R‖^2 * ‖S‖^2 ≤ 1)
    {u : I → ℂ} (hu : sqLen u ≤ 1) :
    sqLen (Rᴴ *ᵥ u) ≤ ‖R‖^2 * ((1-‖R*Sᴴ‖^2)+sqLen ((R*Sᴴ)ᴴ *ᵥ u)) := by
  let Y := R*Sᴴ
  have hp : (R*Rᴴ - (‖R‖^2 : ℝ) • (Y*Yᴴ)).PosSemidef := by
    apply PosSemidef.of_dotProduct_mulVec_nonneg
    · exact (isHermitian_mul_conjTranspose_self R).sub
        ((isHermitian_mul_conjTranspose_self Y).smul (by rfl))
    intro z
    rw [sub_mulVec, smul_mulVec, dotProduct_sub, dotProduct_smul,eval_gram,eval_gram]
    rw [Complex.real_smul,← Complex.ofReal_mul,← Complex.ofReal_sub]
    have hh : ‖R‖^2 * sqLen (Yᴴ *ᵥ z) ≤ sqLen (Rᴴ *ᵥ z) := by
      rw [show Yᴴ = S*Rᴴ by simp [Y],← mulVec_mulVec]
      exact le_trans (mul_le_mul_of_nonneg_left (sqLen_mul S _) (sq_nonneg _))
        (by rw [← mul_assoc]; exact mul_le_of_le_one_left (sqLen_nn _) h)
    exact_mod_cast sub_nonneg.mpr hh
  have hv := psd_trace_eval hp hu
  rw [sub_mulVec,smul_mulVec,dotProduct_sub,dotProduct_smul,eval_gram,eval_gram,
    trace_sub,trace_smul,gram_trace,gram_trace] at hv
  simp only [Complex.real_smul,← Complex.ofReal_mul,Complex.sub_re,Complex.ofReal_re] at hv
  change _ ≤ ‖R‖^2 * ((1-‖Y‖^2)+sqLen (Yᴴ *ᵥ u))
  linarith

#print axioms mark_gram
end Qutrit.U117

namespace Qutrit.U117
open Matrix WithLp
open scoped MatrixOrder ComplexOrder Matrix.Norms.Frobenius InnerProductSpace
variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K]

theorem dot_sq_le (u v : J → ℂ) :
    ‖star u ⬝ᵥ v‖^2 ≤ sqLen u * sqLen v := by
  have hh := norm_inner_le_norm (𝕜 := ℂ) (toLp 2 u : EuclideanSpace ℂ J)
    (toLp 2 v : EuclideanSpace ℂ J)
  rw [EuclideanSpace.inner_eq_star_dotProduct,dotProduct_comm] at hh
  simpa only [sqLen,mul_pow] using pow_le_pow_left₀ (norm_nonneg _) hh 2

theorem cross_mark (R S : Matrix I J ℂ) (h : ‖R‖^2 * ‖S‖^2 ≤ 1)
    {u v : I → ℂ} (hu : sqLen u ≤ 1) (hv : sqLen v ≤ 1) :
    let Y := R*Sᴴ
    ‖star u ⬝ᵥ (Y *ᵥ v)‖^2 ≤
      (1-‖Y‖^2 + (sqLen (Yᴴ *ᵥ u)+sqLen (Y *ᵥ v))/2)^2 := by
  let Y := R*Sᴴ
  have hh : ‖Y‖^2 ≤ 1 := by
    have h0 := pow_le_pow_left₀ (norm_nonneg _) (frobenius_norm_mul R Sᴴ) 2
    rw [mul_pow,frobenius_norm_conjTranspose] at h0
    exact h0.trans h
  have he : star u ⬝ᵥ (Y *ᵥ v) = star (Rᴴ *ᵥ u) ⬝ᵥ (Sᴴ *ᵥ v) := by
    unfold Y
    rw [← mulVec_mulVec, dotProduct_mulVec, star_mulVec,conjTranspose_conjTranspose]
  let p := 1-‖Y‖^2 + sqLen (Yᴴ *ᵥ u)
  let q := 1-‖Y‖^2 + sqLen (Y *ᵥ v)
  have hp : 0 ≤ p := add_nonneg (sub_nonneg.mpr hh) (sqLen_nn _)
  have hq : 0 ≤ q := add_nonneg (sub_nonneg.mpr hh) (sqLen_nn _)
  have h1 : sqLen (Rᴴ *ᵥ u) ≤ ‖R‖^2*p := mark_gram R S h hu
  have h2 : sqLen (Sᴴ *ᵥ v) ≤ ‖S‖^2*q := by
    have he' : S*Rᴴ = Yᴴ := by simp [Y]
    have hv' := mark_gram S R (by rwa [mul_comm]) hv
    rw [he',frobenius_norm_conjTranspose,conjTranspose_conjTranspose] at hv'
    exact hv'
  change ‖star u ⬝ᵥ (Y *ᵥ v)‖^2 ≤ _
  rw [he]
  calc
    _ ≤ _ := dot_sq_le _ _
    _ ≤ (‖R‖^2*p)*(‖S‖^2*q) := mul_le_mul h1 h2 (sqLen_nn _) (by positivity)
    _ = (‖R‖^2*‖S‖^2)*(p*q) := by ring
    _ ≤ p*q := mul_le_of_le_one_left (mul_nonneg hp hq) h
    _ ≤ ((p+q)/2)^2 := by nlinarith [sq_nonneg (p-q)]
    _ = _ := by unfold p q; ring

def join (P : Matrix I J ℂ) (Q : Matrix I K ℂ) : Matrix I (J ⊕ K) ℂ :=
  Matrix.of fun i j => Sum.elim (P i) (Q i) j

theorem join_sq (P : Matrix I J ℂ) (Q : Matrix I K ℂ) :
    ‖join P Q‖^2 = ‖P‖^2 + ‖Q‖^2 := by
  simp only [fsum,join,Matrix.of_apply,Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,
    Finset.sum_add_distrib]

omit [Fintype I] in
theorem join_cross (P R : Matrix I J ℂ) (Q S : Matrix I K ℂ) :
    join P S * (join R Q)ᴴ = P*Rᴴ + S*Qᴴ := by
  ext i j
  simp only [Matrix.mul_apply,conjTranspose_apply,Matrix.add_apply,join,
    of_apply,Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr]

theorem mixed_mark (P₀ P₁ : Matrix I J ℂ) (V₀ V₁ : Matrix I K ℂ)
    (h0 : ‖P₀‖^2+‖V₀‖^2=1) (h1 : ‖P₁‖^2+‖V₁‖^2=1)
    {u v : I → ℂ} (hu : sqLen u ≤ 1) (hv : sqLen v ≤ 1) :
    let Y := P₀*P₁ᴴ+V₁*V₀ᴴ
    ‖star u ⬝ᵥ (Y *ᵥ v)‖^2 ≤
      (1-‖Y‖^2 + (sqLen (Yᴴ *ᵥ u)+sqLen (Y *ᵥ v))/2)^2 := by
  have h : ‖join P₀ V₁‖^2 * ‖join P₁ V₀‖^2 ≤ 1 := by
    rw [join_sq,join_sq]
    have hh : (‖P₀‖^2+‖V₁‖^2) + (‖P₁‖^2+‖V₀‖^2) = 2 := by linarith
    nlinarith [sq_nonneg ((‖P₀‖^2+‖V₁‖^2) - (‖P₁‖^2+‖V₀‖^2))]
  simpa only [join_cross] using cross_mark _ _ h hu hv

#print axioms mixed_mark
end Qutrit.U117
