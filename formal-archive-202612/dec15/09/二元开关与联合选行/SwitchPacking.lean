import Mathlib.Tactic

namespace Erdos564SwitchPacking
open Finset

/-- The contribution of identical projected choices cannot be made
    arbitrarily small by changing their distribution. -/
theorem projection_cost {ι : Type*} (S : Finset ι) (p w : ι → ℝ)
    (hw : ∀ i ∈ S, 0 < w i) (hp : ∑ i ∈ S, p i = 1)
    (hW : 0 < ∑ i ∈ S, w i) :
    1 ≤ (∑ i ∈ S, p i ^ 2 / w i) * (∑ i ∈ S, w i) := by
  let W := ∑ i ∈ S, w i
  have h : ∑ i ∈ S, (2 * W * p i - w i) ≤
      ∑ i ∈ S, (p i ^ 2 / w i) * W ^ 2 := by
    apply sum_le_sum
    intro i hi
    have he := hw i hi
    rw [div_mul_eq_mul_div, le_div_iff₀ he]
    nlinarith only [sq_nonneg (W * p i - w i)]
  rw [sum_sub_distrib, ← mul_sum, hp, ← sum_mul] at h
  change 2 * W * 1 - W ≤ _ at h
  apply le_of_mul_le_mul_right _ hW
  change 1 * W ≤ (∑ i ∈ S, p i ^ 2 / w i) * W * W
  linarith only [h]

/-- Two possible partial assignments share one unbiased bit.
    Both slices of the allowed set are nonempty, of size at most four. -/
theorem slice_ratio (a b : ℝ) (ha : 1 ≤ a) (ha' : a ≤ 4)
    (hb : 1 ≤ b) (hb' : b ≤ 4) :
    25 * (2 * (a^2+b^2)) ≤ 34 * (a+b)^2 := by
  nlinarith only [mul_nonneg (by linarith : 0 ≤ 4*a-b)
    (by linarith : 0 ≤ 4*b-a)]

theorem rates :
    (5:ℚ)^3 < 2*4^3 ∧ (34:ℚ)^2 < 2*25^2 ∧
    (157:ℚ)^4 * 8 ≥ 256^4 ∧ (93:ℚ)^2 * 8 ≥ 256^2 ∧
    (5:ℚ)^4 > 2*4^4 ∧ (107:ℚ)/108 * (1001/1000)^2 < 199/200 := by
  norm_num

theorem endpoint (C L q : ℝ) (hC : 0 ≤ C) (hL : 1 ≤ L) :
    (2*q-C-L-4)/3 + 1/2 - q + q/6 ≤ -q/6 := by
  linarith

theorem core_overlap (x y : ℝ) (hx : x ≤ 1) (hy : y ≤ 1/2)
    (hx' : 0 ≤ x) (hy' : 0 ≤ y) :
    3/4 * (x^2 + y^2) ≤ 15/16 := by
  nlinarith [mul_nonneg hx' (sub_nonneg.mpr hx),
    mul_nonneg hy' (sub_nonneg.mpr hy)]

/-- x is the fraction of common positions. For large x a positive
    fraction of triples have at least five admissible bit strings. -/
theorem row_overlap (x bonus : ℝ) (hx : x ≤ 1) (hb : 0 ≤ bonus)
    (h : 7/8 ≤ x → 1/108 ≤ bonus) :
    x^2 + 3/2*x*(1-x) - bonus ≤ 107/108 := by
  by_cases h' : 7/8 ≤ x
  · have hp := h h'
    nlinarith [sq_nonneg (1-x)]
  · nlinarith [sq_nonneg (1-x)]

#print axioms projection_cost
#print axioms slice_ratio
#print axioms rates
#print axioms endpoint
#print axioms core_overlap
#print axioms row_overlap
end Erdos564SwitchPacking
