import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
namespace Rise
theorem capNorm :
    (1:ℝ)+(224/1000)^2+(39/100)^2 < (1097/1000)^2 ∧
    4/5 < (10*(45/100:ℝ)^2-1-5*(45/100:ℝ)^4) := by norm_num

theorem factor (a U : ℝ) :
    8*a*(U+1)-(3*U+a)*(a+1) = (5*a-3)*U+a*(7-a) := by ring

theorem ordered (a U z w : ℝ) (h : a ≤ U) (he : z ≤ w) :
    (U+w)*(a+z) ≤ (U+z)*(a+w) := by
  linarith [mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr he)]

theorem scaleLow (x y u t : ℝ) (hu : 0 ≤ u) (ht : 0 ≤ t)
    (h : (1+t/2)*x ≤ y) :
    (1+t)*max (x-u) 0 ^2 ≤ max (y-u) 0 ^2 := by
  have hl : (1+t/2)*max (x-u) 0 ≤ max (y-u) 0 := by
    rcases le_total (x-u) 0 with h'|h'
    · rw [max_eq_right h',mul_zero]
      exact le_max_right _ _
    · rw [max_eq_left h']
      apply le_trans _ (le_max_left _ _)
      linarith [mul_nonneg ht hu]
  have hp : 0 ≤ (1+t/2)*max (x-u) 0 :=
    mul_nonneg (by linarith) (le_max_right _ _)
  have hsq := mul_self_le_mul_self hp hl
  linarith [sq_nonneg (t*max (x-u) 0)]

theorem scaleHigh (x y j t : ℝ) (hj : 0 ≤ j) (ht : 0 ≤ t)
    (h : y ≤ (1+t)*x) :
    2*y+j ≤ (1+t)*(2*x+j) := by
  linarith [mul_nonneg hj ht]

theorem forced (A U b c : ℝ) (h : A ≤ U) (hu : 0 < U) (hb : 0 < b)
    (ht : U^2+b^2 ≤ A*U+c*b) : b ≤ c := by
  by_contra! hn
  nlinarith [mul_nonneg (sub_nonneg.mpr h) hu.le,
    mul_pos (sub_pos.mpr hn) hb]

theorem transfer (A U a b c d N : ℝ) (h : A ≤ U) (ha : 0 ≤ a)
    (hb : 0 ≤ b) (hw : d ≤ c) (ht : N ≤ A*a-c*b) : N ≤ U*a-d*b := by
  linarith [mul_nonneg (sub_nonneg.mpr h) ha,mul_nonneg (sub_nonneg.mpr hw) hb]

theorem meanMove (l r : ℝ) :
    (r^3-l^3)/3 * (9*(l+r)) =
      (r^2-l^2)/2 * 6*(l^2+l*r+r^2) := by ring

#print axioms capNorm
#print axioms factor
#print axioms ordered
#print axioms scaleLow
#print axioms scaleHigh
#print axioms forced
#print axioms transfer
#print axioms meanMove
end Rise
