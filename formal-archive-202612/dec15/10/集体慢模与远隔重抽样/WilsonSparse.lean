import Mathlib

namespace WilsonSparse

/-- Two independent marks, each minimal against at least m other sites. -/
theorem pair_bound {m q : ℝ} (hm : 1 ≤ m)
    (h : m*q ≤ 2) (hq : 0 ≤ q) : q^2 ≤ 4/m^2 := by
  have hh : 0 < m := by linarith
  rw [le_div_iff₀ (by positivity : 0 < m^2)]
  nlinarith [pow_le_pow_left₀ (mul_nonneg hh.le hq) h 2]

theorem lower_form {x c y b : ℝ} (hc : 0 < c) (h1 : 0 ≤ x)
    (h2 : x^2 ≤ y*b) (h3 : y ≤ c*x) (hb : 0 ≤ b) : x ≤ c*b := by
  by_cases hz : x = 0
  · rw [hz]
    positivity
  have hx := lt_of_le_of_ne h1 (Ne.symm hz)
  apply le_of_mul_le_mul_left _ hx
  nlinarith only [h2, mul_le_mul_of_nonneg_right h3 hb]

theorem resolvent_bounds {t a b x : ℝ} (ht : 0 < t) (ha : 0 ≤ a)
    (hb : 0 ≤ b) (hx : 0 ≤ x) :
    0 ≤ 1 / (t + x / (1+a+b*x)) - 1 / (t+x) ∧
    1 / (t + x / (1+a+b*x)) - 1 / (t+x) ≤ a/t + b := by
  have hp : 0 < 1+a+b*x := by positivity
  have hq : 0 < t + x/(1+a+b*x) := by positivity
  have hr : 0 < t+x := by positivity
  have h1 : 0 < t*(1+a+b*x)+x := by positivity
  have he : 1 / (t + x / (1+a+b*x)) - 1 / (t+x) =
       (a+b*x)*x / ((t*(1+a+b*x)+x)*(t+x)) := by
    field_simp
    ring
  rw [he]
  refine ⟨by positivity, ?_⟩
  calc
    _ ≤ (a+b*x)*x / ((t+x)*(t+x)) := by
      apply div_le_div_of_nonneg_left (by positivity) (by positivity)
      gcongr
      nlinarith [mul_nonneg ht.le (show 0 ≤ a+b*x by positivity)]
    _ ≤ _ := by
      field_simp
      nlinarith only [show 0 ≤ a*t^2 + a*t*x + a*x^2 + b*t^3 + 2*b*t^2*x by positivity]

#print axioms pair_bound
#print axioms lower_form
#print axioms resolvent_bounds
end WilsonSparse
