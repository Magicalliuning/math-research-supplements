import Mathlib

namespace YangMillsPhysicalTilt
open MeasureTheory Set Filter
open scoped ENNReal
noncomputable section

/-- Tilting the reference energy distribution by a nonnegative
nondecreasing factor reduces each normalized lower-tail probability. -/
theorem lower_tail (μ : Measure ℝ) [IsProbabilityMeasure μ] (f : ℝ → ℝ)
    (hf : Monotone f) (hi : Integrable f μ) (m : ℝ) :
    (∫ x in Iic m,f x ∂μ) ≤ μ.real (Iic m)*(∫ x,f x ∂μ) := by
  have lo : (∫ x in Iic m,f x ∂μ) ≤ μ.real (Iic m)*f m := by
    have h := setIntegral_mono_on (μ:=μ) hi.integrableOn (integrable_const (f m)).integrableOn measurableSet_Iic (fun x hx => hf hx)
    simpa [smul_eq_mul] using h
  have up : μ.real (Ioi m)*f m ≤ ∫ x in Ioi m,f x ∂μ := by
    have h := setIntegral_mono_on (μ:=μ) (integrable_const (f m)).integrableOn hi.integrableOn measurableSet_Ioi (fun x hx => hf (le_of_lt hx))
    simpa [smul_eq_mul] using h
  have total := integral_add_compl (s:=Iic m) measurableSet_Iic hi
  rw [compl_Iic] at total
  have prob := measureReal_add_measureReal_compl (μ:=μ) (s:=Iic m) measurableSet_Iic
  rw [compl_Iic] at prob
  have h1 := mul_le_mul_of_nonneg_right lo (measureReal_nonneg (μ:=μ) (s:=Ioi m))
  have h2 := mul_le_mul_of_nonneg_left up (measureReal_nonneg (μ:=μ) (s:=Iic m))
  have eq : μ.real (Iic m)+μ.real (Ioi m)=1 := by simpa using prob
  have swap : (∫ x in Iic m,f x ∂μ)*μ.real (Ioi m) ≤ μ.real (Iic m)*(∫ x in Ioi m,f x ∂μ) := by
    nlinarith only [h1,h2]
  rw [←total]
  nlinarith only [swap,congrArg (fun z : ℝ => z * ∫ x in Iic m,f x ∂μ) eq]

/-- Scaling the positive energy-axis integral gives the all-time
relative heat estimate after the common denominator is retained. -/
theorem normalized_heat {k : ℕ} (t u z z' a b : ℝ)
    (ht : 0 < t) (hu : 0 ≤ u) (hz : 0 < z)
    (earlier : t^k*z=a) (later : (t+u)^k*z'=b) (order : b ≤ a) :
    z'/z ≤ (t/(t+u))^k := by
  rw [div_pow]
  apply (div_le_div_iff₀ hz (pow_pos (by linarith) k)).mpr
  linarith only [order,earlier,later,show z'*(t+u)^k=(t+u)^k*z' by ring]

/-- Finite dyadic annuli for the rapidity-averaged interference term.
The cumulative O(u^2) recoil budget and cubic Fourier decay leave
a summable geometric series, including when both packets are unbounded fields. -/
theorem dyadic_budget (N : ℕ) (mass w : ℕ → ℝ) {L C A : ℝ}
    (hL : 0 < L) (hC : 0 ≤ C)
    (hn : ∀ n, 0 ≤ mass n)
    (shell : ∀ n, mass n ≤ A*((2:ℝ)^(n+1)/L)^2)
    (osc : ∀ n, w n ≤ C/((2:ℝ)^n)^3) :
    ∑ n ∈ Finset.range N, w n*mass n ≤ (8*C*A/L^2) := by
  have one (n : ℕ) : w n*mass n ≤ (4*C*A/L^2)*(1/2:ℝ)^n := by
    have h := (mul_le_mul_of_nonneg_right (osc n) (hn n)).trans
      (mul_le_mul_of_nonneg_left (shell n) (by positivity))
    apply h.trans_eq
    rw [one_div,inv_pow,pow_succ]
    field_simp; ring
  have s := Finset.sum_le_sum (s:=Finset.range N) fun n _ => one n
  rw [←Finset.mul_sum] at s
  have ha : 0 ≤ A := by
    have h := (hn 0).trans (shell 0)
    exact nonneg_of_mul_nonneg_left h (sq_pos_of_pos (by positivity))
  have geo : (∑ n ∈ Finset.range N,(1/2:ℝ)^n) ≤ 2 := by
    have h := geom_sum_mul (x:=(1/2:ℝ)) N
    nlinarith only [h,pow_nonneg (by norm_num : (0:ℝ) ≤ 1/2) N]
  exact s.trans ((mul_le_mul_of_nonneg_left geo (by positivity)).trans_eq (by ring))
end
end YangMillsPhysicalTilt
