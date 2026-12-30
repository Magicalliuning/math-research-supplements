import Height
import PyramidGeometry

noncomputable section
open MeasureTheory Set Filter SimplexCone
open scoped ENNReal
namespace Wang

variable {E G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
    [BorelSpace E] [SecondCountableTopology E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [MeasurableSpace G]
    [BorelSpace G] [SecondCountableTopology G] [FiniteDimensional ℝ G]
    {M : Measure E} [M.IsAddHaarMeasure] {N : Measure G} [N.IsAddHaarMeasure]
    {K : Set E} {A : Set G}

omit [FiniteDimensional ℝ E] [SecondCountableTopology E] [BorelSpace E] in
theorem Body.prob (h : Body K) (M : Measure E) [M.IsAddHaarMeasure] :
    IsProbabilityMeasure (uniform M K) := by
  have h0 : M K ≠ 0 := ne_of_gt ((isOpen_interior.measure_pos M h.2.2).trans_le
    (measure_mono interior_subset))
  constructor
  simp only [uniform, Measure.smul_apply, smul_eq_mul, Measure.restrict_apply_univ,
    ENNReal.inv_mul_cancel h0 h.1.measure_lt_top.ne]

omit [FiniteDimensional ℝ E] [SecondCountableTopology E] [M.IsAddHaarMeasure] in
lemma Body.support (h : Body K) (M : Measure E) :
    ∀ᵐ x ∂uniform M K, x ∈ K := by
  have he : ∀ᵐ x ∂M.restrict K, x ∈ K := ae_restrict_mem h.1.measurableSet
  rw [ae_iff, uniform, Measure.smul_apply, ae_iff.mp he, smul_zero]

def MixBody (M : Measure E) (K : Set E) : Prop :=
  Body K ∧ ∃ c : E, Weighted (uniform M K) (Module.finrank ℝ E + 1) c

omit [BorelSpace E] in
lemma uniform_prod (h : Body K) (g : Body A) (M : Measure E) [M.IsAddHaarMeasure]
    (N : Measure G) [N.IsAddHaarMeasure] :
    (uniform M K).prod (uniform N A) = uniform (M.prod N) (K ×ˢ A) := by
  have := h.prob M
  have := g.prob N
  apply uniform_unique (a := (M K)⁻¹ * (N A)⁻¹)
  rw [show uniform M K = (M K)⁻¹ • M.restrict K from rfl, Measure.prod_smul_left, uniform, Measure.prod_smul_right,
    Measure.prod_restrict, smul_smul]

theorem MixBody.prod (h : MixBody M K) (g : MixBody N A) :
    MixBody (M.prod N) (K ×ˢ A) := by
  obtain ⟨hk,x,hx⟩ := h
  obtain ⟨ha,y,hy⟩ := g
  have := hk.prob M
  have := ha.prob N
  refine ⟨hk.prod ha,(x,y),?_⟩
  rw [← uniform_prod hk ha, Module.finrank_prod]
  apply Weighted.prod
  · exact hx.weaken (by omega) (by omega)
  · exact hy.weaken (by omega) (by omega)

omit [FiniteDimensional ℝ E] [SecondCountableTopology E] in
lemma uniform_image (h : Body K) (M : Measure E) [M.IsAddHaarMeasure]
    (N : Measure G) [N.IsAddHaarMeasure] (e : E ≃L[ℝ] G) :
    (uniform M K).map e = uniform N (e '' K) := by
  have hp : Tendsto e (cocompact E) (cocompact G) := by
    intro s hs
    obtain ⟨C,hC,hsub⟩ := mem_cocompact.mp hs
    refine mem_cocompact.mpr ⟨e.symm '' C,hC.image e.symm.continuous,?_⟩
    intro x hx
    exact hsub (fun he => hx ⟨e x,he,e.symm_apply_apply x⟩)
  have hH : (M.map e).IsAddHaarMeasure :=
    Measure.isAddHaarMeasure_map M e.toLinearEquiv.toAddEquiv.toAddMonoidHom
      e.continuous e.surjective hp
  let a : ℝ≥0∞ := ↑((M.map e).addHaarScalarFactor N)
  have he : M.map e = a • N := Measure.isAddLeftInvariant_eq_smul (M.map e) N
  have := h.prob M
  have : IsProbabilityMeasure ((uniform M K).map e) :=
    Measure.isProbabilityMeasure_map e.continuous.measurable.aemeasurable
  have hr : (M.restrict K).map e = (M.map e).restrict (e '' K) := by
    rw [Measure.restrict_map e.continuous.measurable (h.1.image e.continuous).measurableSet,
      preimage_image_eq K e.injective]
  apply uniform_unique (a := (M K)⁻¹ * a)
  rw [uniform, Measure.map_smul, hr, he, Measure.restrict_smul, smul_smul]

omit [SecondCountableTopology E] [FiniteDimensional ℝ E] in
theorem MixBody.image (h : MixBody M K) (N : Measure G) [N.IsAddHaarMeasure]
    (e : E ≃L[ℝ] G) : MixBody N (e '' K) := by
  obtain ⟨hk,c,hc⟩ := h
  refine ⟨hk.image e,e c,?_⟩
  rw [← uniform_image hk M N e, ← e.toLinearEquiv.finrank_eq]
  exact hc.linear e.toContinuousLinearMap

lemma interval_body : MixBody volume (Icc (0:ℝ) 1) := by
  have h : Body (Icc (0:ℝ) 1) := by
    refine ⟨isCompact_Icc,convex_Icc _ _,?_⟩
    rw [interior_Icc]
    exact nonempty_Ioo.mpr zero_lt_one
  have he : beta 1 = uniform volume (Icc (0:ℝ) 1) := by
    unfold beta uniform
    rw [Measure.restrict_congr_set Ioo_ae_eq_Icc,Real.volume_Icc]
    simp [dens,show (fun s : ℝ => (1:ℝ≥0∞)) = 1 from rfl,withDensity_one]
  refine ⟨h,1/(((1:ℕ):ℝ)+1),?_⟩
  rw [← he,Module.finrank_self]
  exact height_weighted (d := 1) (by decide)

end Wang
