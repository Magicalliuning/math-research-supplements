import Mathlib

namespace Conditional
theorem phase (t : ℝ) (ht : 0 < t) :
    (3+t)^2 < 3*(2+(1+t)^2) := by
  nlinarith [sq_pos_of_pos ht]

theorem commonTest (t : ℝ) (ht : 384/1000 ≤ t) (hu : t ≤ 385/1000) :
    2147/1000 ≤ 2+t^2 ∧ 2+t^2 ≤ 2149/1000 ∧
    63/1000 ≤ (1-t)^2/6 ∧
    715/1000 ≤ (2+t^2)/3 ∧ 431/1000 ≤ (1+2*t^2)/3 ∧
    (656/1000)^2 ≤ (1+2*t^2)/3 := by
  have h := mul_nonneg (sub_nonneg.mpr ht) (sub_nonneg.mpr hu)
  have k := sq_nonneg (t-384/1000)
  refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> nlinarith

theorem localBound (t a b z : ℝ) (ht : 384/1000 ≤ t) (hu : t ≤ 385/1000)
    (ha : 715/1000 ≤ a) (hb : 431/1000 ≤ b) (hz : 656/1000 ≤ z) :
    (1+2*t)^2/(9*a) + 1/4 + (1-4*t)^2/(36*b) + (1+2*t)^2/(6*z) ≤ 156/100 := by
  have h := mul_nonneg (sub_nonneg.mpr ht) (sub_nonneg.mpr hu)
  have f : (1+2*t)^2/(9*a) ≤ 49/100 := by
    apply (div_le_iff₀ (by linarith : 0 < 9*a)).mpr
    nlinarith
  have g : (1-4*t)^2/(36*b) ≤ 2/100 := by
    apply (div_le_iff₀ (by linarith : 0 < 36*b)).mpr
    nlinarith
  have k : (1+2*t)^2/(6*z) ≤ 8/10 := by
    apply (div_le_iff₀ (by linarith : 0 < 6*z)).mpr
    nlinarith
  linarith

theorem gap (s d n u p : ℝ) (hs : 519/100 ≤ s)
    (hd : d ≤ 191/100) (h : 2147/1000 ≤ n)
    (hu : u ≤ 156/100)
    (hp : p ≤ 2*(n-63/1000)) (pos : 0 ≤ p) :
    2*u+d*p < (s-1/50)*n := by
  nlinarith [mul_nonneg (sub_nonneg.mpr hs) (show 0 ≤ n by linarith),
    mul_nonneg (sub_nonneg.mpr hd) pos]

#print axioms phase
#print axioms commonTest
#print axioms localBound
#print axioms gap
end Conditional
