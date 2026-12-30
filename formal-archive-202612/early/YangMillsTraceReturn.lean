import Mathlib

namespace YangMillsTraceReturn
open MeasureTheory Filter Set
open scoped ENNReal NNReal Topology
noncomputable section

/-- Write the physical trace mass-squared law away from zero as s² dη,
where the inverse-moment law η is finite on a fixed low-mass slice. -/
theorem slice_mass (η : Measure ℝ≥0) (r : ℝ≥0) :
    (∫⁻ s in Ioc 0 r, (s:ℝ≥0∞)^2 ∂η) ≤ (r:ℝ≥0∞)^2*η (Ioc 0 r) := by
  calc _ ≤ ∫⁻ _ in Ioc 0 r, (r:ℝ≥0∞)^2 ∂η := by
          apply lintegral_mono_ae
          filter_upwards [ae_restrict_mem (μ:=η) measurableSet_Ioc] with s hs
          exact pow_le_pow_left' (by exact_mod_cast hs.2 : (s:ℝ≥0∞)≤r) 2
       _ = _ := by simp

/-- At finite resolution split the two-copy expectation at energy 2M.
The three-dimensional return volume and the two trace mass weights
give power eleven when the positive-time difference is held fixed. -/
theorem finite_return {C M mass tail error y : ℝ} (hC : 0≤C) (hM : 0≤M)
    (hm : 0 ≤ mass) (slice : mass≤(4*M^2)^2*tail)
    (budget : y≤C*M^3*mass^2+error) :
    y ≤ 256*C*M^11*tail^2+error := by
  apply budget.trans
  have sq := pow_le_pow_left₀ hm slice 2
  have h := mul_le_mul_of_nonneg_left sq (show 0≤C*M^3 by positivity)
  nlinarith only [h]

/-- Along M=2^(-j), n=40j, the stop-band error divided by M¹¹
vanishes geometrically, uniformly in the choice of normalized trace. -/
theorem leakage_ratio :
    Tendsto (fun j : ℕ => (6561/8192:ℝ)^(40*j)*(2:ℝ)^(11*j)) atTop (𝓝 0) := by
  have h : (0:ℝ)≤(6561/8192:ℝ)^40*2^11 := by positivity
  have h' : (6561/8192:ℝ)^40*2^11<1 := by norm_num
  simpa only [pow_mul,←mul_pow] using (tendsto_pow_atTop_nhds_zero_of_lt_one h h')

/-- No convergence rate on the actual inverse-moment tail is required
for the simultaneous scaled physical readout to tend to zero. -/
theorem scaled_vanish (v tail err : ℕ → ℝ) (C : ℝ)
    (hv : ∀ n, 0≤v n) (bound : ∀ n, v n≤C*(tail n)^2+err n)
    (ht : Tendsto tail atTop (𝓝 0)) (he : Tendsto err atTop (𝓝 0)) :
    Tendsto v atTop (𝓝 0) := by
  apply squeeze_zero hv bound
  simpa using ((ht.pow 2).const_mul C).add he

end
end YangMillsTraceReturn
