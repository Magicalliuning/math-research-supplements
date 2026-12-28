import YangMillsWilsonTaylor
import Mathlib
namespace YangMillsElectricDegrees
open YangMillsWilsonTaylor
noncomputable section

private theorem series (x : ℝ) : HasSum (fun j : ℕ => x^j / j.factorial) (Real.exp x) := by
  simpa only [← Real.exp_eq_exp_ℝ] using NormedSpace.expSeries_div_hasSum_exp x

theorem tilted_tail (K : ℕ) {x t : ℝ} (hx : 0 ≤ x) (ht : 1 ≤ t) :
    t^K * (Real.exp x - partialExp K x) ≤ Real.exp (t*x) := by
  have ht₀ : 0 ≤ t := zero_le_one.trans ht
  let a (y : ℝ) (j : ℕ) := y^j / j.factorial
  have hs (y : ℝ) := (series y).summable
  have eqn (y : ℝ) : partialExp K y + ∑' j, a y (j+K) = Real.exp y := by
    simpa only [partialExp, a, (series y).tsum_eq] using (hs y).sum_add_tsum_nat_add K
  have sh (y : ℝ) : Summable (fun j => a y (j+K)) := (summable_nat_add_iff K).2 (hs y)
  have hterm (j : ℕ) : t^K * a x (j+K) ≤ a (t*x) (j+K) := by
    unfold a
    rw [mul_pow, mul_div_assoc']
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ ht (Nat.le_add_left _ _)) (by positivity)) (by positivity)
  have h := ((sh x).mul_left (t^K)).tsum_le_tsum hterm (sh (t*x))
  rw [tsum_mul_left] at h
  have h₀ : 0 ≤ partialExp K (t*x) := Finset.sum_nonneg (fun _ _ => by positivity)
  rw [show Real.exp x-partialExp K x = ∑' j, a x (j+K) by linarith [eqn x]]
  exact h.trans (by linarith [eqn (t*x)])

/-- A freely chosen exponential tilt of the actual Taylor tail. Large
electric representations require many tensor factors. -/
theorem poisson_price (K : ℕ) {x t : ℝ} (hx : 0≤x) (ht : 1≤t) :
    1-keep K x ≤ Real.exp ((t-1)*x)/t^K := by
  have tpos : 0<t := zero_lt_one.trans_le ht
  apply (le_div_iff₀ (pow_pos tpos _)).mpr
  rw [show (t-1)*x=t*x-x by ring,Real.exp_sub]
  apply (le_div_iff₀ (Real.exp_pos x)).mpr
  unfold keep
  have eqn : (1-partialExp K x/Real.exp x)*t^K*Real.exp x =
      t^K*(Real.exp x-partialExp K x) := by field_simp

  rw [eqn]
  exact tilted_tail K hx ht

theorem clock_range {z β : ℝ} (hz : 0≤z) (hb : 0<β) :
    z*Real.log (1+z/β) ≤ z^2/β := by
  have h := Real.log_le_sub_one_of_pos (show 0<1+z/β by positivity)
  have b := mul_le_mul_of_nonneg_left h hz
  nlinarith only [b,show z*(z/β)=z^2/β by ring]

end
end YangMillsElectricDegrees
