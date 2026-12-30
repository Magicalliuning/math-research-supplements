import YangMillsPeriodicHeat

/-! Finite-circle second differences bound the positive spectral weight of
each physical interior window. Both directions of thermal propagation have
the same sign after differencing. -/
namespace YangMillsThermalCurvature
open MeasureTheory Filter Set YangMillsPeriodicHeat
open scoped Topology
noncomputable section

def decay (s E : ℝ) := Real.exp (-s * max E 0)
def curvature (σ : FiniteMeasure ℝ) (b L s u : ℝ) :=
  reading σ b L s - 2 * reading σ b L (s+u) + reading σ b L (s+2*u)

theorem forward_difference (s u E : ℝ) :
    decay s E - 2*decay (s+u) E + decay (s+2*u) E =
      decay s E * (1-decay u E)^2 := by
  have step (r v : ℝ) : decay (r+v) E = decay r E * decay v E := by
    unfold decay
    rw [← Real.exp_add]
    congr 1
    ring
  rw [show s+2*u = (s+u)+u by ring,step (s+u) u,step s u]
  ring

private theorem integ (σ : FiniteMeasure ℝ) {s : ℝ} (hs : 0 ≤ s) :
    Integrable (decay s) (σ : Measure ℝ) := by
  have hc : Continuous (decay s) := Real.continuous_exp.comp (continuous_const.mul (continuous_id.max continuous_const))
  apply (integrable_const (1:ℝ)).mono' hc.aestronglyMeasurable
  filter_upwards with E
  change ‖Real.exp (-s * max E 0)‖ ≤ 1
  rw [Real.norm_of_nonneg (Real.exp_pos _).le]
  exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hs) (le_max_right ..))

private theorem heat_diff (σ : FiniteMeasure ℝ) {s u : ℝ} (hs : 0 ≤ s) (hu : 0 ≤ u) :
    heat σ s - 2*heat σ (s+u) + heat σ (s+2*u) =
      ∫ E, decay s E * (1-decay u E)^2 ∂(σ : Measure ℝ) := by
  let μ : Measure ℝ := σ
  have i0 := integ σ hs
  have i1 := (integ σ (s:=s+u) (by linarith)).const_mul 2
  have i2 := integ σ (s:=s+2*u) (by linarith)
  change (∫ E, decay s E ∂μ) - 2*(∫ E, decay (s+u) E ∂μ) + (∫ E, decay (s+2*u) E ∂μ) = _
  have h01 : Integrable (fun E => decay s E - 2 * decay (s+u) E) (σ : Measure ℝ) := i0.sub i1
  rw [← integral_const_mul,← integral_sub i0 i1,← integral_add h01 i2]
  exact integral_congr_ae (Eventually.of_forall fun E => forward_difference s u E)

theorem window_lower (σ : FiniteMeasure ℝ) (b L : ℝ) {s u a d : ℝ}
    (hs : 0 ≤ s) (hu : 0 ≤ u) (hL : s+2*u ≤ L) (ha : 0 ≤ a) :
    (Real.exp (-s*d) * (1-Real.exp (-u*a))^2) * (σ : Measure ℝ).real (Icc a d) ≤
      curvature σ b L s u := by
  let μ : Measure ℝ := σ
  let S := Icc a d
  let W (E : ℝ) := decay s E * (1-decay u E)^2
  let A := Real.exp (-s*d) * (1-Real.exp (-u*a))^2
  have rev := heat_diff σ (s:=L-(s+2*u)) (by linarith) hu
  rw [show L-(s+2*u)+u = L-(s+u) by ring,show L-(s+2*u)+2*u = L-s by ring] at rev
  have nr : 0 ≤ ∫ E, decay (L-(s+2*u)) E * (1-decay u E)^2 ∂μ :=
    integral_nonneg fun E => mul_nonneg (Real.exp_pos _).le (sq_nonneg _)
  have forw := heat_diff σ hs hu
  have le : (∫ E, W E ∂μ) ≤ curvature σ b L s u := by
    unfold curvature reading
    change heat σ s - 2*heat σ (s+u) + heat σ (s+2*u) = ∫ E, W E ∂μ at forw
    linarith
  apply le_trans _ le
  have hbound : ∀ E, S.indicator (fun _ => A) E ≤ W E := by
    intro E
    by_cases hE : E ∈ S
    · rw [indicator_of_mem hE]
      have hnn : 0 ≤ E := ha.trans hE.1
      have bs : Real.exp (-s*d) ≤ decay s E := by
        unfold decay
        rw [max_eq_left hnn]
        exact Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hE.2 (neg_nonpos.mpr hs))
      have bu : decay u E ≤ Real.exp (-u*a) := by
        unfold decay
        rw [max_eq_left hnn]
        exact Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hE.1 (neg_nonpos.mpr hu))
      have bn : 0 ≤ 1-Real.exp (-u*a) := sub_nonneg.mpr (Real.exp_le_one_iff.mpr
        (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hu) ha))
      exact mul_le_mul bs (pow_le_pow_left₀ bn (sub_le_sub_left bu _) 2) (sq_nonneg _) (Real.exp_pos _).le
    · rw [indicator_of_notMem hE]
      exact mul_nonneg (Real.exp_pos _).le (sq_nonneg _)
  have iW : Integrable W μ := by
    have h := ((integ σ hs).sub ((integ σ (s:=s+u) (by linarith)).const_mul 2)).add
      (integ σ (s:=s+2*u) (by linarith))
    exact h.congr (Eventually.of_forall fun E => forward_difference s u E)
  have h := integral_mono ((integrable_const (μ:=μ) A).indicator measurableSet_Icc) iW hbound
  rw [integral_indicator measurableSet_Icc,setIntegral_const,smul_eq_mul,mul_comm] at h
  exact h

/-- A sparse late-time upper bound on the periodic observable itself suffices
for each fixed physical window; the cutoff threshold may depend on time. -/
theorem window_tendsto_of_curvature {ι : Type*} {G : Filter ι} (σ : ι → FiniteMeasure ℝ)
    (b L : ι → ℝ) (hL : Tendsto L G atTop) {u a d : ℝ} (hu : 0 < u) (ha : 0 < a)
    (estimate : ∀ ε : ℝ, 0 < ε → ∃ s : ℝ, 0 ≤ s ∧ ∀ᶠ i in G,
      curvature (σ i) (b i) (L i) s u ≤ ε * Real.exp (-s*d)) :
    Tendsto (fun i => (σ i : Measure ℝ) (Icc a d)) G (𝓝 0) := by
  let D := (1-Real.exp (-u*a))^2
  have hD : 0 < D := sq_pos_of_pos (sub_pos.mpr (Real.exp_lt_one_iff.mpr
    (mul_neg_of_neg_of_pos (neg_lt_zero.mpr hu) ha)))
  have h : Tendsto (fun i => (σ i : Measure ℝ).real (Icc a d)) G (𝓝 0) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    obtain ⟨s,hs,hc⟩ := estimate (ε/2 * D) (mul_pos (half_pos hε) hD)
    filter_upwards [hc,hL.eventually_ge_atTop (s+2*u)] with i hi hli
    have bd := (window_lower (σ i) (b i) (L i) (d:=d) hs hu.le hli ha.le).trans hi
    change Real.exp (-s*d)*D * _ ≤ (ε/2*D)*Real.exp (-s*d) at bd
    rw [mul_assoc,mul_comm (ε/2*D)] at bd
    have v := (mul_le_mul_iff_right₀ (Real.exp_pos _)).mp bd
    rw [mul_comm (ε/2)] at v
    have z := (mul_le_mul_iff_right₀ hD).mp v
    rw [Real.dist_eq,sub_zero,abs_of_nonneg measureReal_nonneg]
    exact z.trans_lt (half_lt_self hε)
  have he := ENNReal.continuous_ofReal.continuousAt.tendsto.comp h
  change Tendsto (fun i => ENNReal.ofReal ((σ i : Measure ℝ).real (Icc a d))) G (𝓝 (ENNReal.ofReal 0)) at he
  simpa only [Measure.real,ENNReal.ofReal_toReal (measure_ne_top _ _),
    ENNReal.ofReal_zero] using he

end
end YangMillsThermalCurvature
