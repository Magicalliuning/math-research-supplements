import Closure

noncomputable section
open MeasureTheory Set Filter SimplexCone
namespace Wang
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
    [BorelSpace E] [SecondCountableTopology E] [FiniteDimensional ℝ E]
    {M : Measure E} [M.IsAddHaarMeasure] {K : Set E}

/-- The marginal of the height is obtained from section volume. No assumption
on the centroid of the base is needed. -/
lemma pyramid_law (hk : Body K) (M : Measure E) [M.IsAddHaarMeasure] :
    ((beta (Module.finrank ℝ E + 1)).prod (uniform M K)).map
        (stretch (fun z : ℝ => 1-z) (fun _ => 0)) =
      uniform (volume.prod M) (pyramid K) := by
  have := hk.prob M
  have := beta_prob (Nat.zero_lt_succ (Module.finrank ℝ E))
  apply band_uniform volume M isCompact_Icc hk.1 (continuous_const.sub continuous_id)
    continuous_const (fun _ hz => sub_nonneg.mpr hz.2)
    (a := ((Module.finrank ℝ E + 1 : ℕ) : ℝ)) (by positivity)
  rw [beta, Measure.restrict_congr_set Ioo_ae_eq_Icc]
  simp only [dens, Nat.add_sub_cancel, Pi.sub_apply, id_eq]

omit [FiniteDimensional ℝ E] in
theorem Weighted.pyramid_law_mix {d : ℕ} (hd : 0 < d) {μ : Measure E}
    [IsProbabilityMeasure μ] (hk : IsCompact K) (hμ : ∀ᵐ x ∂μ, x ∈ K)
    {c : E} (h : Weighted μ d c) :
    Weighted (((beta d).prod μ).map (stretch (fun z : ℝ => 1-z) (fun _ => 0)))
      (d+1) (1 / ((d:ℝ)+1), (1-1/((d:ℝ)+1)) • c) := by
  intro n w T ht hw hs
  have := beta_prob hd
  obtain ⟨ρ,hρ,hz,hm⟩ := height_joint hd w ht hw hs
  have hz' : ∀ᵐ z ∂ρ, ∀ i, z i ∈ Ioo (0:ℝ) 1 := by
    apply ae_all_iff.mpr
    intro i
    apply ae_of_ae_map (measurable_pi_apply i).aemeasurable
    rw [hm]
    exact beta_ae d
  rw [Prod.smul_mk]
  apply section_joint isCompact_Icc hk ((beta_ae d).mono fun _ hx =>
    Ioo_subset_Icc_self hx) hμ h (continuous_const.sub continuous_id) continuous_const
  refine ⟨ρ,hρ,?_,hm⟩
  filter_upwards [hz,hz'] with z hz hz'
  change ∑ i, w i * z i = T at hz
  have hs' : (∑ i, w i) = ((d:ℝ)+1)*T := by simpa using hs
  have h1 : (∑ i, w i) * (1 / ((d:ℝ)+1)) = T := by
    rw [hs']
    field_simp
  have h2 : (∑ i, w i * (1-z i)) = (d:ℝ)*T := by
    simp only [mul_sub,mul_one,Finset.sum_sub_distrib,hz,hs']
    ring
  refine ⟨hz.trans h1.symm,?_,T,ht,?_,h2⟩
  · simp only [Pi.sub_apply, id_eq, zero_add,smul_smul,← Finset.sum_smul,h2]
    congr 1
    rw [mul_sub,mul_one,h1,hs']
    ring
  · intro i
    exact ⟨mul_nonneg (hw i).1 (sub_nonneg.mpr (hz' i).2.le),
      (mul_le_of_le_one_right (hw i).1 (sub_le_self _ (hz' i).1.le)).trans (hw i).2⟩

/-- One extra dimension costs exactly one extra unit in the
sufficient total-weight bound. -/
theorem MixBody.pyramid (h : MixBody M K) :
    MixBody (volume.prod M) (Wang.pyramid K) := by
  obtain ⟨hk,c,hc⟩ := h
  have := hk.prob M
  refine ⟨hk.pyramid_body, ?_⟩
  rw [← pyramid_law hk M,Module.finrank_prod,Module.finrank_self,Nat.add_comm 1]
  let t := (1:ℝ) / (((Module.finrank ℝ E + 1 : ℕ) : ℝ)+1)
  exact ⟨(t,(1-t) • c), Weighted.pyramid_law_mix (Nat.zero_lt_succ (Module.finrank ℝ E))
    hk.1 (hk.support M) hc⟩

end Wang
