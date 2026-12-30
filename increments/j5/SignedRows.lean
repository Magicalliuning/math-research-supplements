import SignedPlan
import BalancedPair

/-! A rowwise Bessel estimate permits the maximum of two squared costs.
This is where orthogonality within each retained row is used. -/
noncomputable section
open Matrix
open scoped Real MatrixOrder ComplexOrder ComplexConjugate
namespace Qutrit.U171
open U711 U117 U126

theorem weighted_two {x y : LocalVec} (ho : star x ⬝ᵥ y = 0)
    {r s t : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s) (hx : r * sqLen x ≤ t) (hy : s * sqLen y ≤ t)
    (z : LocalVec) : r*‖star x ⬝ᵥ z‖^2 + s*‖star y ⬝ᵥ z‖^2 ≤ t * sqLen z := by
  let T := mark2 r s x y
  have hp : T.PosSemidef := mark2_pos hr hs _ _
  have ht : 0 ≤ t := (mul_nonneg hr (sqLen_nn x)).trans hx
  have hsq : T * T = mark2 (r * (r*sqLen x)) (s * (s*sqLen y)) x y := by
    have ho' : star y ⬝ᵥ x = 0 := by rw [Matrix.star_dotProduct y x,ho,star_zero]
    have he (w : LocalVec) : mark w * mark w = sqLen w • mark w := by
      rw [mark,vecMulVec_mul_vecMulVec,sqLen_dot,vecMulVec_smul]
      ext i j
      rw [Matrix.smul_apply,Matrix.smul_apply,Complex.real_smul,smul_eq_mul]
    have hf (u v : LocalVec) (h : star u ⬝ᵥ v = 0) : mark u * mark v = 0 := by
      simp [mark,vecMulVec_mul_vecMulVec,h]
    unfold T mark2
    rw [Matrix.add_mul,Matrix.mul_add,Matrix.mul_add]
    simp only [Matrix.smul_mul,Matrix.mul_smul,hf x y ho,hf y x ho',he,
      smul_zero,zero_add,add_zero,smul_smul]
  have hu : energy T z ^ 2 ≤ sqLen z * sqLen (T *ᵥ z) := by
    have he := pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_re_le_norm (star z ⬝ᵥ (T *ᵥ z))) 2
    rw [sq_abs] at he
    exact he.trans (dot_sq_le ..)
  have hv : sqLen (T *ᵥ z) ≤ t * energy T z := by
    have he := energy_of_gram T z
    rw [hp.1.eq,hsq,mark2_energy] at he
    rw [← he,show T = mark2 r s x y from rfl,mark2_energy]
    linarith only [mul_le_mul_of_nonneg_left hx
      (mul_nonneg hr (sq_nonneg ‖star x ⬝ᵥ z‖)),
      mul_le_mul_of_nonneg_left hy (mul_nonneg hs (sq_nonneg ‖star y ⬝ᵥ z‖))]
  rw [← mark2_energy]
  change energy T z ≤ _
  rcases (energy_nonneg hp z).eq_or_lt with h|h
  · rw [← h]; exact mul_nonneg ht (sqLen_nn _)
  apply le_of_mul_le_mul_right _ h
  linarith only [hu,mul_le_mul_of_nonneg_left hv (sqLen_nn z)]

theorem signed_bound {x y : LocalVec} (ho : star x ⬝ᵥ y = 0) (b : ℝ) :
    RowBound x y (1-b^2) (-(2*b)) (cost b (sqLen x) (sqLen y)) := by
  refine ⟨cost_nonneg b _ _ (sqLen_nn x),?_⟩
  intro z
  rw [neg_sq]
  exact weighted_two ho (sq_nonneg _) (sq_nonneg _) (le_max_left _ _) (le_max_right _ _) z

theorem signed_gram {x y u v : LocalVec} (ho : star u ⬝ᵥ v = 0) (A B : ℝ) :
    U711.cross x y u v A B * (U711.cross x y u v A B)ᴴ =
      mark2 (A^2 * sqLen u) (B^2 * sqLen v) x y := by
  have ho' : star v ⬝ᵥ u = 0 := by rw [Matrix.star_dotProduct v u,ho,star_zero]
  have he (a c : LocalVec) : dy a c * dy c a = sqLen c • mark a := by
    rw [dy,dy,vecMulVec_mul_vecMulVec,sqLen_dot,vecMulVec_smul]
    ext i j
    rw [Matrix.smul_apply,Matrix.smul_apply,Complex.real_smul,smul_eq_mul];rfl
  have hf (a c d e : LocalVec) (h : star c ⬝ᵥ d = 0) : dy a c * dy d e = 0 := by
    simp [dy,vecMulVec_mul_vecMulVec,h]
  simp only [U711.cross,conjTranspose_add,conjTranspose_smul,star_trivial,dy_adj]
  rw [Matrix.add_mul,Matrix.mul_add,Matrix.mul_add]
  simp only [Matrix.smul_mul,Matrix.mul_smul,hf x u v y ho,hf y v u x ho',he,smul_zero,
    zero_add,add_zero,smul_smul,mark2,sq,mul_assoc]

theorem signed_cross {x y u v : LocalVec}
    (ho : star u ⬝ᵥ v = 0) (ho' : star x ⬝ᵥ y = 0)
    {A B t : ℝ} (hx : A^2*sqLen u*sqLen x ≤ t) (hy : B^2*sqLen v*sqLen y ≤ t)
    (z w : LocalVec) :
    ‖evalC (U711.cross x y u v A B) z w‖^2 ≤ t * (sqLen z * sqLen w) := by
  let X := U711.cross x y u v A B
  have he : sqLen (Xᴴ *ᵥ z) ≤ t * sqLen z := by
    unfold X
    rw [← energy_of_gram,signed_gram ho,mark2_energy]
    exact weighted_two ho' (mul_nonneg (sq_nonneg _) (sqLen_nn _))
      (mul_nonneg (sq_nonneg _) (sqLen_nn _)) hx hy z
  rw [evalC,adjoint_inner,← mul_assoc]
  exact (dot_sq_le _ _).trans (mul_le_mul_of_nonneg_right he (sqLen_nn _))

#print axioms signed_bound
#print axioms signed_cross
end Qutrit.U171
