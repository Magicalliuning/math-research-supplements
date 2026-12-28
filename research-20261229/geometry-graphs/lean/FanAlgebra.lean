import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Six positive triangle weights for a square. Values on each diagonal
may be used alone, or with either pair of opposite sides. -/
noncomputable section
namespace SquareFan

def budget (a b R T L B P M : ℝ) :=
  (1-a^2)*(R+L)+(1-b^2)*(T+B)+(a+b)^2*P+(a-b)^2*M

theorem assemble (a b m R T L B P M : ℝ)
    (ha : -1 ≤ a ∧ a ≤ 1) (hb : -1 ≤ b ∧ b ≤ 1)
    (hf : 4*m ≤ R+T+L+B)
    (hp : m ≤ P) (hm : m ≤ M)
    (hpr : 3*m ≤ R+L+P) (hmr : 3*m ≤ R+L+M)
    (hpt : 3*m ≤ T+B+P) (hmt : 3*m ≤ T+B+M) :
    4*m ≤ budget a b R T L B P M := by
  let d := min P M
  have hd : m ≤ d := le_min hp hm
  have hr : 3*m ≤ R+L+d := by
    unfold d
    rcases le_total P M with h|h
    · rwa [min_eq_left h]
    · rwa [min_eq_right h]
  have ht : 3*m ≤ T+B+d := by
    unfold d
    rcases le_total P M with h|h
    · rwa [min_eq_left h]
    · rwa [min_eq_right h]
  have h₁ := mul_le_mul_of_nonneg_left (show d ≤ P from min_le_left _ _) (sq_nonneg (a+b))
  have h₂ := mul_le_mul_of_nonneg_left (show d ≤ M from min_le_right _ _) (sq_nonneg (a-b))
  unfold budget
  rcases le_total (a^2) (b^2) with h|h
  · have ht' : 0 ≤ 1-b^2 := by
      nlinarith only [mul_nonneg (sub_nonneg.mpr hb.2) (show 0 ≤ 1+b by linarith [hb.1])]
    linarith only [h₁,h₂,mul_le_mul_of_nonneg_left hf ht',
      mul_le_mul_of_nonneg_left hr (sub_nonneg.mpr h),
      mul_le_mul_of_nonneg_left hd (show 0 ≤ 3*a^2+b^2 by positivity)]
  · have hr' : 0 ≤ 1-a^2 := by
      nlinarith only [mul_nonneg (sub_nonneg.mpr ha.2) (show 0 ≤ 1+a by linarith [ha.1])]
    linarith only [h₁,h₂,mul_le_mul_of_nonneg_left hf hr',
      mul_le_mul_of_nonneg_left ht (sub_nonneg.mpr h),
      mul_le_mul_of_nonneg_left hd (show 0 ≤ a^2+3*b^2 by positivity)]

theorem fan_cancel (a b R T L B P M r t l s u v w z : ℝ)
    (hR : 2*(1-a)*R = 2*r+u-v)
    (hT : 2*(1-b)*T = 2*t+v-w)
    (hL : 2*(1+a)*L = 2*l+w-z)
    (hB : 2*(1+b)*B = 2*s+z-u)
    (hP : -2*(a+b)*P = u-w)
    (hM : 2*(a-b)*M = v-z) :
    budget a b R T L B P M = r+t+l+s + a*(r-l)+b*(t-s) := by
  unfold budget
  linear_combination ((1+a)/2)*hR + ((1+b)/2)*hT + ((1-a)/2)*hL +
    ((1-b)/2)*hB - ((a+b)/2)*hP - ((b-a)/2)*hM

#print axioms assemble
#print axioms fan_cancel
end SquareFan
