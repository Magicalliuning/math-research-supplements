import EigenBall

/-! An open purity bound rules out a zero witness price. The
strictness comes from the state and a nonzero residual trace. -/
noncomputable section
open Matrix
open scoped ComplexOrder
namespace Qutrit.ConditionalBall
open Qutrit.WeakProjection
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {X C W : Mat ι} {z : Vec ι}

theorem bound_strict {κ : ℝ} (hl : 0 < limit (Fintype.card ι) κ)
    (hx : X.IsHermitian) (ht : X.trace.re = 1)
    (hball : limit (Fintype.card ι) κ * pay X X < κ)
    (hc : C.IsHermitian) (hu : C.trace.re = 1) (hk : C *ᵥ z = 0)
    (hz : star z ⬝ᵥ z = 1) (hn : pay C C ≤ κ) :
    0 < κ*pay X (ray z) + pay X C := by
  have hp := square_nonnegative (error_herm κ (limit (Fintype.card ι) κ) hx hc z)
  have he := diagonal_identity κ ht hu hk hz
  dsimp only at he
  apply pos_of_mul_pos_right _ (show 0 ≤ 2*limit (Fintype.card ι) κ by positivity)
  linarith only [hp,he,hn,mul_neg_of_pos_of_neg hl (sub_neg.mpr hball)]

theorem eigen_positive {κ μ : ℝ} (hl : 0 < limit (Fintype.card ι) κ)
    (hx : X.PosSemidef) (ht : X.trace.re = 1)
    (hball : limit (Fintype.card ι) κ * pay X X < κ)
    (hw : W.IsHermitian) (hu : W.trace.re = 1)
    (he : W *ᵥ z = (μ : ℂ) • z) (hz : star z ⬝ᵥ z = 1)
    (hm : μ < 1) (hm' : κ*(1-μ) ≤ μ)
    (hn : pay (W-μ • ray z) (W-μ • ray z) ≤ κ*(1-μ)^2) : 0 < pay X W := by
  let d := 1-μ
  let C := W-μ • ray z
  have hd : 0 < d := sub_pos.mpr hm
  have hc : C.IsHermitian := hw.sub ((ray_herm z).smul (by rfl))
  have htr : C.trace.re = d := by
    rw [show C = W-μ • ray z from rfl,trace_sub,Complex.sub_re,hu,trace_re_smul,ray,
      trace_vecMulVec,dotProduct_comm,hz,Complex.one_re,mul_one]
  have hkill : C *ᵥ z = 0 := by
    rw [show C = W-μ • ray z from rfl,sub_mulVec,he,smul_mulVec,ray_unit hz]
    exact sub_eq_zero.mpr (by ext i;simp [Complex.real_smul])
  have htrace : (d⁻¹ • C).trace.re = 1 := by
    rw [trace_re_smul,htr,inv_mul_cancel₀ hd.ne']
  have h₀ : (d⁻¹ • C) *ᵥ z = 0 := by rw [smul_mulVec,hkill,smul_zero]
  have hp : pay (d⁻¹ • C) (d⁻¹ • C) ≤ κ := by
    rw [pay_smul,pay_flip,pay_smul,← mul_assoc,← sq,inv_pow,← div_eq_inv_mul]
    exact (div_le_iff₀ (sq_pos_of_pos hd)).mpr hn
  have hb := bound_strict hl hx.1 ht hball (hc.smul (by rfl)) htrace h₀ hz hp
  rw [pay_smul] at hb
  have h₁ := mul_pos hd hb
  rw [mul_add,← mul_assoc d d⁻¹,mul_inv_cancel₀ hd.ne',one_mul] at h₁
  have hsub : pay X C = pay X W - μ*pay X (ray z) := by
    rw [← pay_smul];simp only [C,pay,Matrix.mul_sub,trace_sub,Complex.sub_re]
  have he₁ : 0 ≤ pay X (ray z) := by
    rw [pay_ray];exact (Complex.nonneg_iff.mp (hx.dotProduct_mulVec_nonneg z)).1
  have h₂ := mul_le_mul_of_nonneg_right hm' he₁
  unfold d at h₁
  linarith only [h₁,h₂,hsub]

#print axioms bound_strict
#print axioms eigen_positive
end Qutrit.ConditionalBall
