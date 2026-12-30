import YangMillsPlaquettePhase
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

namespace YangMillsPhaseBounds
open MeasureTheory YangMillsPlaquettePhase
noncomputable section

/-- The radial angular integrand changes by a controlled factor everywhere
on the segment from a mode to a distant endpoint. Here b includes |cos θ|. -/
theorem tilted_chord {a b x y t : ℝ} (hb : 0 ≤ b) (hx : |x| ≤ 1) (hy : |y| ≤ 1)
    (ht : 0 ≤ t) (h1 : t ≤ 1) :
    (1-t)*Real.exp (-t*(2*|a|+b))*
      (Real.exp (a*x)*Real.sqrt (1-x^2)*Real.cosh (b*Real.sqrt (1-x^2))) ≤
    Real.exp (a*((1-t)*x+t*y))*Real.sqrt (1-((1-t)*x+t*y)^2)*
      Real.cosh (b*Real.sqrt (1-((1-t)*x+t*y)^2)) := by
  let r := Real.sqrt (1-x^2)
  let R := Real.sqrt (1-((1-t)*x+t*y)^2)
  have nr : 0 ≤ r := Real.sqrt_nonneg _
  have nr' : 0 ≤ R := Real.sqrt_nonneg _
  have r1 : r ≤ 1 := Real.sqrt_le_one.mpr (by nlinarith [sq_nonneg x])
  have nt : 0 ≤ 1-t := sub_nonneg.mpr h1
  have hr : (1-t)*r ≤ R := latitude_chord hx hy ht h1
  have diff : |y-x| ≤ 2 := by linarith [abs_sub y x]
  have ab : -(2*|a|) ≤ a*(y-x) := by
    have h := mul_le_mul_of_nonneg_left diff (abs_nonneg a)
    rw [← abs_mul] at h
    linarith [(abs_le.mp h).1]
  have first : Real.exp (-2*t*|a|)*Real.exp (a*x) ≤ Real.exp (a*((1-t)*x+t*y)) := by
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    nlinarith [mul_le_mul_of_nonneg_left ab ht]
  have cos1 := cosh_shrink (mul_nonneg hb nr) ht
  have cos2 : Real.cosh ((1-t)*(b*r)) ≤ Real.cosh (b*R) := by
    rw [Real.cosh_le_cosh,abs_of_nonneg (mul_nonneg nt (mul_nonneg hb nr)),abs_of_nonneg (mul_nonneg hb nr')]
    nlinarith [mul_le_mul_of_nonneg_left hr hb]
  have small : Real.exp (-t*b) ≤ Real.exp (-t*(b*r)) := by
    apply Real.exp_le_exp.mpr
    nlinarith [mul_le_mul_of_nonneg_left r1 (mul_nonneg ht hb)]
  have last := (mul_le_mul_of_nonneg_right small (Real.cosh_pos _).le).trans (cos1.trans cos2)
  have final := mul_le_mul (mul_le_mul first hr (mul_nonneg nt nr) (Real.exp_pos _).le)
    last (by positivity) (mul_nonneg (Real.exp_pos _).le nr')
  rw [show -t*(2*|a|+b) = -2*t*|a|+ -t*b by ring,Real.exp_add]
  change _ ≤ Real.exp (a*((1-t)*x+t*y))*R*Real.cosh (b*R)
  calc
    _ = Real.exp (-2*t*|a|)*Real.exp (a*x)*((1-t)*r)*(Real.exp (-t*b)*Real.cosh (b*r)) := by dsimp only [r]; ring
    _ ≤ _ := final

theorem peak_from_interval (f : ℝ → ℝ) {a b c M : ℝ} (hab : a ≤ b)
    (hf : IntervalIntegrable f volume a b) (localFloor : ∀ x ∈ Set.Icc a b, c*M ≤ f x)
    (mass : (∫ x in a..b, f x) ≤ 1) (hp : 0 < (b-a)*c) : M ≤ 1/((b-a)*c) := by
  have z := (intervalIntegral.integral_mono_on hab (intervalIntegrable_const) hf localFloor).trans mass
  rw [intervalIntegral.integral_const,smul_eq_mul] at z
  apply (le_div_iff₀ hp).mpr
  linarith

end
end YangMillsPhaseBounds
