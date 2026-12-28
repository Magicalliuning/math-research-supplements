import Closure

noncomputable section
open MeasureTheory Set Filter
namespace Wang

variable {E G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
    [BorelSpace E] [SecondCountableTopology E]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [MeasurableSpace G]
    [BorelSpace G] [SecondCountableTopology G]
    {η : Measure G} [IsProbabilityMeasure η] {μ : Measure E} [IsProbabilityMeasure μ]
    {A : Set G} {K : Set E} {z₀ : G} {m k : ℕ} {r : G → ℝ}

/-- One affine lower bound on the radius is enough. This allows variation
of individual section sizes while the total width remains sufficient. -/
theorem Weighted.extend (h : Weighted η k z₀) (g : Weighted μ m 0) (hm : 0 < m)
    (ha : IsCompact A) (hk : IsCompact K)
    (ha' : ∀ᵐ z ∂η, z ∈ A) (hk' : ∀ᵐ x ∂μ, x ∈ K)
    (hr : Continuous r) (hr' : ∀ z ∈ A, r z ∈ Icc (0:ℝ) 1)
    (L : G →ₗ[ℝ] ℝ) (a : ℝ) (hl : ∀ z ∈ A, a + L z ≤ r z)
    (hcap : (m:ℝ) ≤ (k:ℝ) * (a + L z₀)) :
    Weighted ((η.prod μ).map (stretch r (fun _ => 0))) k (z₀,0) := by
  intro n w T ht hw hs
  obtain ⟨ρ,hρ,hz,hρm⟩ := h w T ht hw hs
  have haZ : ∀ᵐ z ∂ρ, ∀ i, z i ∈ A := by
    apply ae_all_iff.mpr
    intro i
    apply ae_of_ae_map (measurable_pi_apply i).aemeasurable
    rwa [hρm]
  rw [Prod.smul_mk,smul_zero]
  apply section_joint ha hk ha' hk' g hr continuous_const
  refine ⟨ρ,hρ,?_,hρm⟩
  filter_upwards [hz,haZ] with z hz hza
  have he : (∑ i, w i * L (z i)) = (∑ i, w i) * L z₀ := by
    simpa only [map_sum,map_smul,smul_eq_mul] using congrArg L
      (show ∑ i, w i • z i = (∑ i, w i) • z₀ from hz)
  let W := ∑ i, w i * r (z i)
  have hb : (m:ℝ)*T ≤ W := calc
    _ ≤ (k:ℝ) * (a + L z₀) * T := mul_le_mul_of_nonneg_right hcap ht.le
    _ = ∑ i, w i * (a + L (z i)) := by
      simp only [mul_add,Finset.sum_add_distrib, ← Finset.sum_mul,he,hs]
      ring
    _ ≤ W := Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
      (hl _ (hza i)) (hw i).1
  have hm' : (0:ℝ) < m := by positivity
  have hh : T ≤ W / m := (le_div_iff₀ hm').mpr (by rwa [mul_comm])
  refine ⟨hz,by simp,W/m,ht.trans_le hh,?_,(mul_div_cancel₀ W hm'.ne').symm⟩
  intro i
  exact ⟨mul_nonneg (hw i).1 (hr' _ (hza i)).1,
    (mul_le_of_le_one_right (hw i).1 (hr' _ (hza i)).2).trans ((hw i).2.trans hh)⟩

omit [SecondCountableTopology G] [NormedSpace ℝ G] [IsProbabilityMeasure η]
  [IsProbabilityMeasure μ] in
theorem band_support (ha : IsCompact A) (hk : IsCompact K)
    (ha' : ∀ᵐ z ∂η, z ∈ A) (hk' : ∀ᵐ x ∂μ, x ∈ K) (hr : Continuous r) :
    ∀ᵐ p ∂(η.prod μ).map (stretch r (fun _ => 0)), p ∈ band A K r (fun _ => 0) := by
  have hf : Continuous (stretch r (fun _ => (0:E))) := stretch_cont hr continuous_const
  apply (ae_map_iff hf.measurable.aemeasurable ((ha.prod hk).image hf).measurableSet).mpr
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae ha',
    Measure.quasiMeasurePreserving_snd.ae hk'] with p hp hq
  exact ⟨p,⟨hp,hq⟩,rfl⟩

end Wang
