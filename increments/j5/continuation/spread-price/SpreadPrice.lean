import SharpSpread
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp

/-! A direct consequence of the spread bound for every positive
denominator, without a ratio restriction on the last two eigenvalues. -/
noncomputable section
open scoped Real
namespace Qutrit.Ranges

theorem average_nn {x : Spec} (hx : Feasible x) : 0 ≤ average x := by
  unfold average firstSum
  exact div_nonneg (Finset.sum_nonneg fun i _ => hx.2.1 i.castSucc) (by norm_num)

theorem spread_nn (x : Spec) : 0 ≤ spread x := Finset.sum_nonneg fun i _ => sq_nonneg _

theorem plane_cost {x : Spec} (hx : Feasible x) {e : ℝ} (he : 0 < e) :
    √(1/e) * √(spread x) ≤ average x + x 8/e := by
  have hd := hx.2.1 8
  have hm := average_nn hx
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,Real.sq_sqrt (by positivity),Real.sq_sqrt (spread_nn x)]
  have h₁ := mul_le_mul_of_nonneg_left (feasible_spread hx) (show 0 ≤ 1/e by positivity)
  have h₂ : 1/e*(4*average x*x 8) ≤ (average x+x 8/e)^2 := by
    rw [show 1/e*(4*average x*x 8) = 4*average x*(x 8/e) by ring]
    linarith only [sq_nonneg (average x-x 8/e)]
  exact h₁.trans h₂

theorem comparison_second {x : Spec} (hx : Feasible x) {e : ℝ} (he : 0 < e)
    (he' : e ≤ 1/5) :
    max (2.220:ℝ) (√(2/(3*e))) * √(spread x) ≤ average x + x 8/e := by
  refine le_trans (mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _)) (plane_cost hx he)
  refine max_le ?_ (Real.sqrt_le_sqrt ?_)
  · apply le_of_sq_le_sq _ (Real.sqrt_nonneg _)
    rw [Real.sq_sqrt (by positivity : 0 ≤ 1/e),le_div_iff₀ he]
    linarith only [he']
  · rw [div_le_div_iff₀ (by positivity : 0 < 3*e) he]
    linarith only [he]

theorem moment_split (x : Spec) :
    (∑ i, x i ^ 2) = spread x + 8*average x^2 + x 8^2 := by
  rw [Fin.sum_univ_castSucc,spread_eq,average]
  change firstSquares x + x 8 ^ 2 = _
  ring

theorem trace_split (x : Spec) : (∑ i, x i) = 8*average x+x 8 := by
  rw [Fin.sum_univ_castSucc,average]
  change firstSum x+x 8 = _
  ring

theorem spectral_purity {x : Spec} (hx : Feasible x) :
    8 * (∑ i, x i ^ 2) ≤ (∑ i, x i)^2 + 2*(∑ i, x i)*x 8 + 5*x 8^2 := by
  rw [moment_split,trace_split]
  linear_combination 8 * feasible_spread hx

theorem comparison_first {x : Spec} (ht : (∑ i, x i) = 1)
    (hp : (∑ i, x i ^ 2) ≤ 8001/64000) (hl : x 8 ≤ 24/1000) :
    1.202 * √(spread x) ≤ average x := by
  rw [trace_split] at ht
  rw [moment_split] at hp
  have hm : 12/100 ≤ average x := by linarith only [ht,hl]
  apply le_of_sq_le_sq _ (by linarith only [hm])
  rw [mul_pow,Real.sq_sqrt (spread_nn x)]
  have h₁ := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 12/100) hm 2
  linarith only [h₁,hp,sq_nonneg (x 8)]

theorem band_test {x : Spec} (hx : Feasible x) (ht : (∑ i, x i) = 1)
    (hp : (∑ i, x i ^ 2) ≤ 8001/64000) (hl : x 8 ≤ 24/1000) {e : ℝ}
    (he : 0 < e) (he' : e ≤ 1/5) :
    1.202*√(spread x) ≤ average x ∧
    max (2.220:ℝ) (√(2/(3*e))) * √(spread x) ≤ average x + x 8/e :=
  ⟨comparison_first ht hp hl,comparison_second hx he he'⟩

#print axioms plane_cost
#print axioms comparison_second
#print axioms spectral_purity
#print axioms comparison_first
#print axioms band_test
end Qutrit.Ranges
