import ConditionalBall

/-! A quantitative dual inner bound in arbitrary finite dimension.
It suffices to control one eigencomponent and its orthogonal residual.
No positivity of the residual is assumed. -/
noncomputable section
open Matrix
open scoped ComplexOrder
namespace Qutrit.ConditionalBall
open Qutrit.WeakProjection
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {X C W : Mat ι} {z : Vec ι}

theorem zero_norm (hc : C.IsHermitian) (h : pay C C ≤ 0) : C = 0 := by
  have htr := (posSemidef_self_mul_conjTranspose C).trace_nonneg
  have he : (C*Cᴴ).trace.re ≤ 0 := by rw [hc.eq]; exact h
  apply Matrix.trace_mul_conjTranspose_self_eq_zero_iff.mp
  apply le_antisymm _ htr
  rw [Complex.nonpos_iff]
  exact ⟨he,by have hh := (Complex.nonneg_iff.mp htr).2;simpa using hh.symm⟩

theorem scaled_bound {κ d : ℝ} (hl : 0 < limit (Fintype.card ι) κ)
    (hx : X.IsHermitian) (ht : X.trace.re = 1)
    (hball : limit (Fintype.card ι) κ * pay X X ≤ κ)
    (hc : C.IsHermitian) (hd : 0 ≤ d) (hu : C.trace.re = d) (hk : C *ᵥ z = 0)
    (hz : star z ⬝ᵥ z = 1) (hn : pay C C ≤ κ*d^2) :
    0 ≤ (κ*d)*pay X (ray z) + pay X C := by
  rcases hd.eq_or_lt with he|he
  · rw [← he,zero_pow (by decide : 2 ≠ 0),mul_zero] at hn
    rw [← he,zero_norm hc hn]
    simp [pay]
  have htrace : (d⁻¹ • C).trace.re = 1 := by
    rw [trace_re_smul,hu,inv_mul_cancel₀ he.ne']
  have horth : (d⁻¹ • C) *ᵥ z = 0 := by rw [smul_mulVec,hk,smul_zero]
  have hp : pay (d⁻¹ • C) (d⁻¹ • C) ≤ κ := by
    rw [pay_smul,pay_flip,pay_smul,← mul_assoc,← sq,inv_pow,← div_eq_inv_mul]
    exact (div_le_iff₀ (sq_pos_of_pos he)).mpr hn
  have hb := bound hl hx ht hball (hc.smul (by rfl)) htrace horth hz hp
  rw [pay_smul] at hb
  have h₁ := mul_nonneg he.le hb
  rw [mul_add,← mul_assoc d d⁻¹,mul_inv_cancel₀ he.ne',one_mul] at h₁
  linarith only [h₁]

theorem eigen_lower {κ μ : ℝ} (hl : 0 < limit (Fintype.card ι) κ)
    (hx : X.IsHermitian) (ht : X.trace.re = 1)
    (hball : limit (Fintype.card ι) κ * pay X X ≤ κ)
    (hw : W.IsHermitian) (hu : W.trace.re = 1)
    (he : W *ᵥ z = (μ : ℂ) • z) (hz : star z ⬝ᵥ z = 1) (hm : μ ≤ 1)
    (hn : pay (W-μ • ray z) (W-μ • ray z) ≤ κ*(1-μ)^2) :
    (μ-κ*(1-μ))*pay X (ray z) ≤ pay X W := by
  have htr : (W-μ • ray z).trace.re = 1-μ := by
    rw [trace_sub,Complex.sub_re,hu,trace_re_smul,ray,trace_vecMulVec,dotProduct_comm,
      hz,Complex.one_re,mul_one]
  have hkill : (W-μ • ray z) *ᵥ z = 0 := by
    rw [sub_mulVec,he,smul_mulVec,ray_unit hz]
    exact sub_eq_zero.mpr (by ext i;simp [Complex.real_smul])
  have h := scaled_bound hl hx ht hball (hw.sub ((ray_herm z).smul (by rfl)))
    (sub_nonneg.mpr hm) htr hkill hz hn
  have hsub : pay X (W-μ • ray z) = pay X W - μ*pay X (ray z) := by
    rw [← pay_smul];simp only [pay,Matrix.mul_sub,trace_sub,Complex.sub_re]
  rw [hsub] at h
  linarith only [h]

theorem eigen_nonnegative {κ μ : ℝ} (hl : 0 < limit (Fintype.card ι) κ)
    (hx : X.PosSemidef) (ht : X.trace.re = 1)
    (hball : limit (Fintype.card ι) κ * pay X X ≤ κ)
    (hw : W.IsHermitian) (hu : W.trace.re = 1)
    (he : W *ᵥ z = (μ : ℂ) • z) (hz : star z ⬝ᵥ z = 1)
    (hm : μ ≤ 1) (hm' : κ*(1-μ) ≤ μ)
    (hn : pay (W-μ • ray z) (W-μ • ray z) ≤ κ*(1-μ)^2) : 0 ≤ pay X W := by
  have hp : 0 ≤ pay X (ray z) := by
    rw [pay_ray]
    exact (Complex.nonneg_iff.mp (hx.dotProduct_mulVec_nonneg z)).1
  exact (mul_nonneg (sub_nonneg.mpr hm') hp).trans
    (eigen_lower hl hx.1 ht hball hw hu he hz hm hn)

#print axioms zero_norm
#print axioms scaled_bound
#print axioms eigen_lower
#print axioms eigen_nonnegative
end Qutrit.ConditionalBall
