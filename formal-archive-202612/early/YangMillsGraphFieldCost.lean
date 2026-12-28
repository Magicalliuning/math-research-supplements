import YangMillsPacketLimit
import Mathlib

namespace YangMillsGraphFieldCost
open MeasureTheory Filter
open scoped Topology
open OMA.S_wpc_yang_mills_existence_and_mass_gap.YangMills
noncomputable section

/-- Bound the norm of a damped or band-projected superposition by the sum
of its local costs, for arbitrary overlaps, signs, and locations. -/
theorem projected_sum {ι X : Type*} [SeminormedAddCommGroup X]
    (s : Finset ι) (v : ι → X) (cost : ι → ℝ) (δ : ℝ)
    (localBound : ∀ i ∈ s, ‖v i‖ ≤ δ * cost i) :
    ‖∑ i ∈ s, v i‖ ≤ δ * ∑ i ∈ s, cost i := by
  exact (norm_sum_le ..).trans (by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum localBound)

/-- A nonvanishing readout forces the total atomic cost to diverge along
the whole sequence on which that readout converges. -/
theorem cost_diverges (q δ c : ℕ → ℝ) {a : ℝ} (ha : 0 < a)
    (read : Tendsto q atTop (𝓝 a)) (small : Tendsto δ atTop (𝓝 0))
    (hc : ∀ n, 0 ≤ c n) (hd : ∀ n, 0 ≤ δ n)
    (bd : ∀ n, q n ≤ δ n*(c n)^2) : Tendsto c atTop atTop := by
  apply tendsto_atTop.mpr
  intro b
  let B := max b 1
  have hB : b ≤ B := le_max_left _ _
  have test : Tendsto (fun n => δ n*B^2) atTop (𝓝 0) := by
    simpa using small.mul_const (B^2)
  filter_upwards [read.eventually (lt_mem_nhds (show a/2<a by linarith)),
      test.eventually (gt_mem_nhds (half_pos ha))] with n hn ht
  by_contra! h
  have sq : (c n)^2 ≤ B^2 := pow_le_pow_left₀ (hc n) ((le_of_lt h).trans hB) 2
  exact (not_lt_of_ge ((bd n).trans (mul_le_mul_of_nonneg_left sq (hd n)))) (ht.trans hn)

/-- Interface to the *same* hierarchy's spectral measure. No relationship
between its Hilbert space and a finite-volume vacuum is presumed. -/
theorem field_cost_diverges {g : GaugeGroup} {C : WilsonFamily g} (T : Hierarchy C)
    (v : T.H.carrier) (hv : v ≠ 0) (τ : ℝ) (q δ c : ℕ → ℝ)
    (integ : Integrable (fun p => Real.exp (-τ*time p)) (T.theory.energyMomentum.diagonal v))
    (read : Tendsto q atTop (𝓝 (∫ p, Real.exp (-τ*time p) ∂T.theory.energyMomentum.diagonal v)))
    (small : Tendsto δ atTop (𝓝 0)) (hc : ∀ n, 0 ≤ c n) (hd : ∀ n, 0 ≤ δ n)
    (bd : ∀ n, q n ≤ δ n*(c n)^2) : Tendsto c atTop atTop := by
  have nn : 0 ≤ ∫ p, Real.exp (-τ*time p) ∂T.theory.energyMomentum.diagonal v := integral_nonneg
    (fun p => (Real.exp_pos (-τ*time p)).le)
  apply cost_diverges q δ c _ read small hc hd bd
  apply lt_of_le_of_ne nn
  intro zero
  apply hv
  apply YangMillsPacketLimit.no_nonzero_heat_limit T.theory.energyMomentum v τ q integ _ read
  simpa only [← zero] using read

end
end YangMillsGraphFieldCost
