import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

namespace YangMillsStarRadial
open MeasureTheory Set
noncomputable section

/-- The upper tangent and the lower quadratic primitive bound the same
log-partition increment. The two monotonicity hypotheses are stated separately. -/
theorem potential_sandwich (L A : ℝ → ℝ) (hL : ∀ t, HasDerivAt L (A t) t)
    (cA : Continuous A) (inc : MonotoneOn A (Ici 0))
    (ratio : ∀ x t : ℝ, 0 ≤ x → x ≤ t → 0 < t → A t * x ≤ A x * t)
    {β r : ℝ} (hb : 0 < β) (hr : 0 ≤ r) (hr6 : r ≤ 6) :
    let d := 6-r
    let Y := (36-r^2)/2
    let V := L (6*β) - L (β*r)
    0 ≤ V - β*A (6*β)/6*Y ∧ V - β*A (6*β)/6*Y ≤ β*A (6*β)*d^2/12 := by
  dsimp only
  let a := β*r
  let b := 6*β
  have ha : 0 ≤ a := mul_nonneg hb.le hr
  have hb' : 0 < b := by dsimp [b]; positivity
  have hab : a ≤ b := by dsimp [a,b]; nlinarith [mul_nonneg hb.le (sub_nonneg.mpr hr6)]
  let k := A b / b
  have lo : (∫ x in a..b, k*x) ≤ ∫ x in a..b, A x := by
    apply intervalIntegral.integral_mono_on hab (continuous_const.mul continuous_id |>.intervalIntegrable _ _) (cA.intervalIntegrable _ _)
    intro x hx
    change A b / b * x ≤ A x
    rw [div_mul_eq_mul_div,div_le_iff₀ hb']
    exact ratio x b (ha.trans hx.1) hx.2 hb'
  have hi : (∫ x in a..b, A x) ≤ ∫ _ in a..b, A b := by
    apply intervalIntegral.integral_mono_on hab (cA.intervalIntegrable _ _) (continuous_const.intervalIntegrable _ _)
    intro x hx
    exact inc (ha.trans hx.1) hb'.le hx.2
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hL t) (cA.intervalIntegrable a b)
  rw [h,intervalIntegral.integral_const] at hi
  rw [intervalIntegral.integral_const_mul,integral_id,h] at lo
  dsimp [k,a,b] at lo hi
  constructor
  · apply sub_nonneg.mpr
    convert lo using 1
    field_simp
    ring
  · nlinarith

/-- Conditional energy of a six-staple source, relative to its flat value. -/
theorem observable_bounds (A : ℝ → ℝ) (inc : MonotoneOn A (Ici 0))
    (qinc : MonotoneOn (fun t => t*(1-A t)) (Ici 0))
    {β r : ℝ} (hb : 0 < β) (hr : 0 ≤ r) (hr6 : r ≤ 6) :
    A (6*β)*(6-r) ≤ (6-r*A (β*r))-(6-6*A (6*β)) ∧
      (6-r*A (β*r))-(6-6*A (6*β)) ≤ 6-r := by
  have ha : 0 ≤ β*r := mul_nonneg hb.le hr
  have ht : 0 ≤ 6*β := by positivity
  have h : β*r ≤ 6*β := by nlinarith [mul_nonneg hb.le (sub_nonneg.mpr hr6)]
  have h₁ := inc ha ht h
  have h₂ := qinc ha ht h
  dsimp at h₂
  constructor
  · nlinarith [mul_nonneg hr (sub_nonneg.mpr h₁)]
  · apply (mul_le_mul_iff_right₀ hb).mp
    nlinarith

/-- The Haar identity A(t)/t = E(1-X²)/3 and 1-X² ≤ 2(1-X)
give the lower input at t=6. The limiting Gamma mean gives the upper input. -/
theorem coefficient_bounds (A : ℝ → ℝ)
    (qinc : MonotoneOn (fun t => t*(1-A t)) (Ici 0))
    (qupper : ∀ t : ℝ, 0 ≤ t → t*(1-A t) ≤ 3/2)
    (anchor : 3*A 6 ≤ 12*(1-A 6)) {β : ℝ} (hb : 1 ≤ β) :
    β-1/4 ≤ β*A (6*β) ∧ β*A (6*β) ≤ β-1/5 := by
  have ht : 0 ≤ 6*β := by linarith
  have hi := qupper _ ht
  have lo := qinc (show 0 ≤ (6:ℝ) by norm_num) ht (show 6 ≤ 6*β by linarith)
  dsimp at lo
  constructor <;> nlinarith

end
end YangMillsStarRadial
