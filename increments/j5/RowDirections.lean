import EffectEdge

/-! Normalized rank-one directions for an orthogonal family. A zero row
uses the zero matrix. No completion of an orthonormal basis is needed. -/
noncomputable section
open Matrix
open scoped MatrixOrder ComplexOrder Matrix.Norms.Frobenius Real
namespace Qutrit.U126
open Qutrit.U117
variable {I : Type} [Fintype I] [DecidableEq I]

def direction (v : I → ℂ) := (sqLen v)⁻¹ • mark v

omit [DecidableEq I] in
theorem direction_pos (v : I → ℂ) : (direction v).PosSemidef :=
  (posSemidef_vecMulVec_self_star _).smul (inv_nonneg.mpr (sqLen_nn v))

omit [DecidableEq I] in
theorem direction_eq (v : I → ℂ) : mark v = sqLen v • direction v := by
  by_cases hv : sqLen v = 0
  · have hz : v = 0 := congrArg (fun p : EuclideanSpace ℂ I => p.ofLp)
      (norm_eq_zero.mp (sq_eq_zero_iff.mp hv))
    rw [hv,zero_smul,hz]
    simp [mark]
  · rw [direction,smul_inv_smul₀ hv]

omit [DecidableEq I] in
theorem direction_zero {v w : I → ℂ} (h : star v ⬝ᵥ w = 0) :
    direction v * direction w = 0 := by
  rw [direction,direction,Matrix.smul_mul,Matrix.mul_smul,mark,mark,
    vecMulVec_mul_vecMulVec,h]
  simp

omit [DecidableEq I] in
theorem direction_square (v : I → ℂ) : direction v * direction v = direction v := by
  rw [direction,Matrix.smul_mul,Matrix.mul_smul,mark_sq,smul_smul,smul_smul]
  by_cases hv : sqLen v = 0
  · simp [hv]
  · rw [mul_assoc,inv_mul_cancel₀ hv, mul_one]

theorem three_directions {x y z : I → ℂ} (hxy : star x ⬝ᵥ y = 0)
    (hxz : star x ⬝ᵥ z = 0) (hyz : star y ⬝ᵥ z = 0) :
    (1 - (direction x + direction y + direction z)).PosSemidef := by
  let P := direction x + direction y + direction z
  have hm : P.IsHermitian :=
    ((direction_pos x).1.add (direction_pos y).1).add (direction_pos z).1
  have hyx : star y ⬝ᵥ x = 0 := by rw [star_dotProduct,hxy,star_zero]
  have hzx : star z ⬝ᵥ x = 0 := by rw [star_dotProduct,hxz,star_zero]
  have hzy : star z ⬝ᵥ y = 0 := by rw [star_dotProduct,hyz,star_zero]
  have he : P*P = P := by
    simp only [P,Matrix.add_mul,Matrix.mul_add,direction_square,direction_zero hxy,
      direction_zero hxz,direction_zero hyz,direction_zero hyx,direction_zero hzx,
      direction_zero hzy,zero_add,add_zero]
  have hp := posSemidef_conjTranspose_mul_self (1-P)
  rwa [conjTranspose_sub,conjTranspose_one,hm.eq,Matrix.sub_mul,Matrix.one_mul,
    Matrix.mul_sub,Matrix.mul_one,he,sub_self,sub_zero] at hp

theorem unspent {b p q s : ℝ} (h : Range b) (hp : 0 ≤ p) (hq : 0 ≤ q) (hs : 0 ≤ s)
    (h1 : p+q+s=1) {x y z : I → ℂ} (hx : sqLen x = p)
    (hxy : star x ⬝ᵥ y = 0) (hxz : star x ⬝ᵥ z = 0) (hyz : star y ⬝ᵥ z = 0) :
    (1 + alpha b • mark x - (rowCost b p q (direction x) (direction y) +
      rowCost b p s (direction x) (direction z))).PosSemidef := by
  have he := (three_directions hxy hxz hyz).smul (h.A_nn hp)
  have hq' := (direction_pos x).smul (sub_nonneg.mpr (h.B_sum hp hq hs h1))
  have hm : mark x = p • direction x := by rw [← hx,← direction_eq]
  rw [hm,rowCost,rowCost]
  convert he.add hq' using 1
  have hu : e b p s = 1 - A b p - e b p q := by linarith [h.e_sum hp h1]
  rw [hu]
  module
#print axioms unspent
end Qutrit.U126
