import Mathlib
namespace ShortContact
open scoped RealInnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem extension_bonus (d δ h : ℝ) (e : E) (hd : h = d - δ) :
    d*(‖((4:ℝ)/5) • e‖^2+‖((3:ℝ)/4) • e‖^2) -
    δ*‖((4:ℝ)/5) • e - ((3:ℝ)/4) • e‖^2 =
    (6*d/5 + h/400)*‖e‖^2 := by
  rw [← sub_smul, norm_smul, norm_smul, norm_smul, hd]
  norm_num [Real.norm_eq_abs]
  ring

theorem cheap_slot (s d h : ℝ) (hs : 5 < s) (ht : s < 26/5)
    (hd : (s-1)*d = 8) (hh : 0 < h) (hu : h < 2) :
    0 < 25/24*(s-1-6*d/5-h/400) ∧ 25/24*(s-1-6*d/5-h/400) < 2 := by
  have hp : 0 < d := by
    by_contra! hn
    nlinarith only [hd,mul_nonpos_of_nonneg_of_nonpos
      (show 0 ≤ s-1 by linarith) hn]
  have hl : 40/21 < d := by nlinarith
  have hr : d < 2 := by nlinarith
  constructor <;> linarith

theorem competitor_price (s d h e p q r : ℝ)
    (test : (1 + 6*d/5 + h/400)*e + h/16*q + r ≤ s*e - 24/25*p) :
    p ≤ 25/24*((s-1-6*d/5-h/400)*e - h/16*q - r) := by
  linarith

/-- A completion of the square which needs only a preimage, not an inverse. -/
theorem range_square (T : E →ₗ[ℝ] E) (v z b : E) (a : ℝ)
    (ht : ∀ x y, ⟪T x,y⟫ = ⟪x,T y⟫) (hw : T z = b) :
    a + 2*⟪b,v⟫ + ⟪T v,v⟫ =
    a - ⟪b,z⟫ + ⟪T (v+z),v+z⟫ := by
  rw [map_add,inner_add_left,inner_add_right,inner_add_right,ht v z,hw,
    real_inner_comm b v]
  ring

theorem singular_cross (a b : ℝ)
    (h : ∀ t : ℝ, 0 ≤ a + 2*t*b) : b = 0 := by
  by_contra ne
  have e := h ((-a-1)/(2*b))
  rw [mul_comm (2:ℝ) ((_ : ℝ)/(2*b)), mul_assoc,
    div_mul_cancel₀ _ (mul_ne_zero (by norm_num) ne : (2:ℝ)*b ≠ 0)] at e
  linarith

theorem retained_margin (α c a u v g : ℝ)
    (ha : α < 2) (hc : 6 < c) (hu : 0 ≤ u) (hv : v ≤ α*u)
    (hg : g ≤ a - u/3) : v ≤ c*(a-g) := by
  nlinarith only [hv, mul_le_mul_of_nonneg_right ha.le hu,
    mul_le_mul_of_nonneg_right hc.le hu,
    mul_le_mul_of_nonneg_left hg (show 0 ≤ c by linarith)]

#print axioms extension_bonus
#print axioms cheap_slot
#print axioms competitor_price
#print axioms range_square
#print axioms singular_cross
#print axioms retained_margin
end ShortContact
