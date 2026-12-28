import YangMillsHausdorff
import Mathlib

namespace YangMillsWilsonBandScaling
open MeasureTheory Filter Set
open scoped Topology
noncomputable section

/-- If x=hE, the tilted limiting density is exp(-x) K x^7/7!.
Its Hausdorff moments at u=exp(-x) are K/(n+1)^8. -/
theorem laplace_seven {t : ℝ} (ht : 0<t) :
    (∫ x in Ioi (0:ℝ), x^7*Real.exp (-(t*x))) = 5040/t^8 := by
  have ev := Real.integral_rpow_mul_exp_neg_mul_Ioi (a:=(7:ℝ)+1) (by norm_num) ht
  norm_num at ev
  simpa [div_eq_mul_inv,mul_comm,neg_mul,Real.rpow_natCast] using ev

theorem band_integral (a b K : ℝ) :
    (∫ x in a..b, (K/5040)*x^7) = K*(b^8-a^8)/40320 := by
  rw [intervalIntegral.integral_const_mul,integral_pow]
  norm_num
  ring

/-- Convergence of all positive-time scaled heat readings identifies
the weak limit of the tilted measures, which live on [0,1]. -/
theorem tilted_limit {ν : ℕ → FiniteMeasure unitInterval} {μ : FiniteMeasure unitInterval}
    (K : ℝ) (C : ℕ → ℕ → ℝ) (h : ℕ → ℕ)
    (idn : ∀ i n, YangMillsHausdorff.moment (ν i) n = (h i:ℝ)^8 * C i ((n+1)*h i))
    (kernel : ∀ n : ℕ, YangMillsHausdorff.moment μ n = K / ((n:ℝ)+1)^8)
    (readings : ∀ n : ℕ, Tendsto (fun i => (h i:ℝ)^8 * C i ((n+1)*h i)) atTop
      (𝓝 (K / ((n:ℝ)+1)^8))) : Tendsto ν atTop (𝓝 μ) := by
  apply YangMillsHausdorff.weak_of_moments
  intro n
  simp only [idn,kernel]
  exact readings n

/-- The computed moving band carries strictly positive weight. -/
theorem positive_band {K a b : ℝ} (hk : 0 < K) (ha : 0 ≤ a) (hb : a<b) :
    0 < K*(b^8-a^8)/40320 := by
  have h : a^8 < b^8 := pow_lt_pow_left₀ hb ha (by decide)
  positivity [sub_pos.mpr h]

/-- If the physical cutoff eventually lies below a/h, then a band
[a/h,b/h] cannot test that cutoff; all energies here use lattice units. -/
theorem scale_separation {D h a m : ℝ} (hD : 0<D) (hh : 0<h)
    (separated : m*h < a*D) : m/D < a/h := (div_lt_div_iff₀ hD hh).mpr separated

end
end YangMillsWilsonBandScaling
