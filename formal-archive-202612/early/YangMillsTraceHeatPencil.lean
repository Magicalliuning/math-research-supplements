import YangMillsNonvacuum

namespace YangMillsTraceHeatPencil
open Filter Set
open OMA.S_wpc_yang_mills_existence_and_mass_gap.YangMills
open scoped Topology
noncomputable section

def normal (r : ℝ) := r^8 * (Real.log r)^2

theorem scaled {C : ℝ → ℝ} {A c : ℝ} (hc : 0 < c)
    (law : Tendsto (fun r => normal r * C r) (𝓝[>] 0) (𝓝 A)) :
    Tendsto (fun r => normal r * C (c*r)) (𝓝[>] 0) (𝓝 (A/c^8)) := by
  have scale : Tendsto (fun r : ℝ => c*r) (𝓝[>] 0) (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · have f : Continuous (fun r : ℝ => c*r) := by fun_prop
      have h₀ : Tendsto (fun r : ℝ => c*r) (𝓝[>] (0:ℝ)) (𝓝 (c*0)) :=
        (f.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
      rw [mul_zero] at h₀
      exact h₀
    · filter_upwards [self_mem_nhdsWithin] with r hr
      exact mul_pos hc hr
  let D := fun r => c^8 * (1 + Real.log c * (Real.log r)⁻¹)^2
  have den : Tendsto D (𝓝[>] 0) (𝓝 (c^8)) := by
    have inv := (tendsto_inv_atBot_zero (𝕜 := ℝ)).comp Real.tendsto_log_nhdsGT_zero
    simpa [D, Function.comp_def] using (tendsto_const_nhds (x := c^8)).mul
      (((tendsto_const_nhds (x := (1:ℝ))).add (inv.const_mul (Real.log c))).pow 2)
  have lim := (law.comp scale).div den (pow_ne_zero _ hc.ne')
  apply lim.congr'
  filter_upwards [self_mem_nhdsWithin,den.eventually_ne (pow_ne_zero _ hc.ne'),
    Real.tendsto_log_nhdsGT_zero.eventually (eventually_lt_atBot (0:ℝ))] with r hr nz neg
  change normal (c*r)*C (c*r)/D r = normal r*C (c*r)
  apply (div_eq_iff nz).mpr
  unfold normal D
  rw [Real.log_mul hc.ne' (show r ≠ 0 from (show 0 < r from hr).ne')]
  field_simp [ne_of_lt neg]
  ring

/-- A directly checked limit of the same selected traceTwo in the
original problem signature, with physical time steps r -> 0+. -/
theorem actual_trace_ratio {g : GaugeGroup} {W : WilsonFamily g} (T : Hierarchy W)
    (tr : T.TraceTest) :
    Tendsto (fun r : ℝ => ((T.traceTwo (3*r)).re - (T.traceTwo (4*r)).re) /
      ((T.traceTwo (2*r)).re - (T.traceTwo (3*r)).re)) (𝓝[>] 0) (𝓝 (11795/322816 : ℝ)) := by
  let A : ℝ := 3 * (Module.finrank ℝ g.lieAlgebra : ℝ) / Real.pi^4
  have pos : 0 < A := tr.amplitudePositive
  let C := fun r => (T.traceTwo r).re
  have law : Tendsto (fun r => normal r * C r) (𝓝[>] 0) (𝓝 A) := by
    have h := Complex.continuous_re.continuousAt.tendsto.comp tr.shortDistance
    change Tendsto (fun r : ℝ => ((r^8*(Real.log r⁻¹)^2) • T.traceTwo r).re) (𝓝[>] 0) (𝓝 ((A:ℂ).re)) at h
    simpa only [Complex.smul_re,smul_eq_mul,Complex.ofReal_re,Real.log_inv,neg_sq,normal,C] using h
  have l₂ := scaled (c := 2) (by norm_num) law
  have l₃ := scaled (c := 3) (by norm_num) law
  have l₄ := scaled (c := 4) (by norm_num) law
  have dn : A/2^8-A/3^8 ≠ 0 := by norm_num; linarith
  have lim := (l₃.sub l₄).div (l₂.sub l₃) dn
  have val : (A/3^8-A/4^8)/(A/2^8-A/3^8) = 11795/322816 := by
    apply (div_eq_iff dn).mpr; ring
  rw [val] at lim
  apply lim.congr'
  filter_upwards [self_mem_nhdsWithin,Real.tendsto_log_nhdsGT_zero.eventually (eventually_lt_atBot (0:ℝ))] with r hr hl
  have nz : normal r ≠ 0 := mul_ne_zero (pow_ne_zero _ (show 0 < r from hr).ne') (pow_ne_zero _ (ne_of_lt hl))
  change (normal r*C (3*r)-normal r*C (4*r))/(normal r*C (2*r)-normal r*C (3*r)) = _
  rw [← mul_sub, ← mul_sub, mul_div_mul_left _ _ nz]
end
end YangMillsTraceHeatPencil
