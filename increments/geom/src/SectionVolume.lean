import Sections
import Mathlib.MeasureTheory.Measure.Haar.Unique

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Pointwise
namespace Wang

def uniform {X : Type} [MeasurableSpace X] (M : Measure X) (K : Set X) :=
  (M K)⁻¹ • M.restrict K

lemma uniform_unique {X : Type} [MeasurableSpace X] {M μ : Measure X}
    {K : Set X} [h : IsProbabilityMeasure μ] {a : ℝ≥0∞}
    (he : μ = a • M.restrict K) : μ = uniform M K := by
  have hn := h.measure_univ
  rw [he, Measure.smul_apply, smul_eq_mul, Measure.restrict_apply_univ] at hn
  rw [he, ENNReal.eq_inv_of_mul_eq_one_left hn]
  rfl

variable {E G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
    [BorelSpace E] [SecondCountableTopology E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup G] [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G]

def band (A : Set G) (K : Set E) (r : G → ℝ) (u : G → E) :=
  stretch r u '' (A ×ˢ K)

omit [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] [FiniteDimensional ℝ E]
  [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G] [NormedAddCommGroup G] in
lemma band_slice {A : Set G} {z : G} (hz : z ∈ A) (K : Set E) (r : G → ℝ) (u : G → E) :
    Prod.mk z ⁻¹' band A K r u = (fun x => u z + r z • x) '' K := by
  ext y
  constructor
  · rintro ⟨⟨t,x⟩,hx,h⟩
    change (t,u t + r t • x) = (z,y) at h
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
    exact ⟨x,hx.2,rfl⟩
  · rintro ⟨x,hx,rfl⟩
    exact ⟨(z,x),⟨hz,hx⟩,rfl⟩

omit [SecondCountableTopology E] in
lemma slice_volume (M : Measure E) [M.IsAddHaarMeasure] (S : Set E)
    (b : E) {a : ℝ} (ha : 0 ≤ a) :
    M ((fun x => b + a • x) '' S) = ENNReal.ofReal (a ^ Module.finrank ℝ E) * M S := by
  rw [← image_image, image_add_left, measure_preimage_add, image_smul,
    Measure.addHaar_smul_of_nonneg M ha]

omit [SecondCountableTopology G] in
/-- The unnormalised formula, valid also at zero radius. -/
theorem band_volume (N : Measure G) [SFinite N] (M : Measure E)
    [M.IsAddHaarMeasure] [SFinite M] {A : Set G} {K : Set E}
    (ha : IsCompact A) (hk : IsCompact K) {r : G → ℝ} {u : G → E}
    (hr : Continuous r) (hu : Continuous u) (hr' : ∀ z ∈ A, 0 ≤ r z)
    {a : ℝ} (ha' : 0 ≤ a) :
    (((N.restrict A).withDensity (fun z => ENNReal.ofReal
      (a * r z ^ Module.finrank ℝ E))).prod (M.restrict K)).map (stretch r u) =
      ENNReal.ofReal a • (N.prod M).restrict (band A K r u) := by
  have hf := stretch_cont hr hu
  have hb : MeasurableSet (band A K r u) := ((ha.prod hk).image hf).measurableSet
  have hsub : band A K r u ⊆ A ×ˢ (univ : Set E) := by
    rintro _ ⟨p,hp,rfl⟩
    exact ⟨hp.1,mem_univ _⟩
  have hd : Measurable (fun z => ENNReal.ofReal (a * r z ^ Module.finrank ℝ E)) :=
    (continuous_const.mul (hr.pow _)).measurable.ennreal_ofReal
  have he : (N.prod M).restrict (band A K r u) =
      ((N.restrict A).prod M).restrict (band A K r u) := by
    rw [Measure.restrict_prod_eq_prod_univ, Measure.restrict_restrict_of_subset hsub]
  rw [he]
  ext S hs
  rw [Measure.map_apply hf.measurable hs, Measure.prod_apply (hf.measurable hs),
    lintegral_withDensity_eq_lintegral_mul _ hd
      (measurable_measure_prodMk_left (hf.measurable hs)),
    Measure.smul_apply, smul_eq_mul, Measure.restrict_apply hs, Measure.prod_apply (hs.inter hb),
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem ha.measurableSet] with z hz
  let f (x : E) := u z + r z • x
  change ENNReal.ofReal (a * r z ^ Module.finrank ℝ E) *
    M.restrict K (f ⁻¹' (Prod.mk z ⁻¹' S)) =
    ENNReal.ofReal a * M (Prod.mk z ⁻¹' (S ∩ band A K r u))
  rw [Measure.restrict_apply' hk.measurableSet, inter_comm, preimage_inter, band_slice hz,
    inter_comm (Prod.mk z ⁻¹' S), ← image_inter_preimage, slice_volume M _ _ (hr' z hz),
    ENNReal.ofReal_mul ha', mul_assoc]

omit [SecondCountableTopology G] in
theorem band_uniform (N : Measure G) [SFinite N] (M : Measure E)
    [M.IsAddHaarMeasure] [SFinite M] {A : Set G} {K : Set E}
    (ha : IsCompact A) (hk : IsCompact K) {r : G → ℝ} {u : G → E}
    (hr : Continuous r) (hu : Continuous u) (hr' : ∀ z ∈ A, 0 ≤ r z)
    {a : ℝ} (ha' : 0 ≤ a) {η : Measure G} [IsProbabilityMeasure η]
    [IsProbabilityMeasure (uniform M K)]
    (he : η = (N.restrict A).withDensity (fun z =>
      ENNReal.ofReal (a * r z ^ Module.finrank ℝ E))) :
    (η.prod (uniform M K)).map (stretch r u) = uniform (N.prod M) (band A K r u) := by
  have : IsProbabilityMeasure ((η.prod (uniform M K)).map (stretch r u)) :=
    Measure.isProbabilityMeasure_map (stretch_cont hr hu).measurable.aemeasurable
  apply uniform_unique (a := (M K)⁻¹ * ENNReal.ofReal a)
  rw [uniform, Measure.prod_smul_right, Measure.map_smul, he,
    band_volume N M ha hk hr hu hr' ha', smul_smul]

end Wang
