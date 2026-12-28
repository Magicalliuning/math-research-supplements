import Minorant

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal
namespace Wang

/-- A density on a region, with its constant of proportionality left implicit. -/
def Profile {X : Type} [MeasurableSpace X] (N : Measure X) (A : Set X)
    (f : X → ℝ) (η : Measure X) : Prop :=
  ∃ a : ℝ≥0∞, η = a • (N.restrict A).withDensity (fun z => ENNReal.ofReal (f z))

lemma Profile.finish {X : Type} [MeasurableSpace X] {N η : Measure X}
    [IsProbabilityMeasure η] {A : Set X} (h : Profile N A (fun _ => 1) η) :
    η = uniform N A := by
  obtain ⟨a,ha⟩ := h
  apply uniform_unique (a := a)
  simpa only [ENNReal.ofReal_one,show (fun _ : X => (1:ℝ≥0∞)) = 1 from rfl,
    withDensity_one] using ha

variable {E G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
    [BorelSpace E] [SecondCountableTopology E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup G] [MeasurableSpace G] [BorelSpace G]
    {N : Measure G} [SFinite N] {M : Measure E} [M.IsAddHaarMeasure]
    {A : Set G} {K : Set E} {r f g : G → ℝ} {η : Measure G}

/-- Remove one factor of the projected density by adding an actual
volume coordinate. The remaining profile can be used in the next step. -/
theorem Profile.extend (h : Profile N A f η)
    (ha : IsCompact A) (hk : Body K) (hr : Continuous r) (hg : Continuous g)
    (hr' : ∀ z ∈ A, 0 ≤ r z) (hg' : ∀ z ∈ A, 0 ≤ g z)
    (he : ∀ z ∈ A, f z = g z * r z ^ Module.finrank ℝ E) :
    Profile (N.prod M) (band A K r (fun _ => 0)) (fun z => g z.1)
      ((η.prod (uniform M K)).map (stretch r (fun _ => 0))) := by
  obtain ⟨a,heq⟩ := h
  let b := fun z => ENNReal.ofReal (g z)
  let N' := N.withDensity b
  have hb : Measurable b := hg.measurable.ennreal_ofReal
  have hi : η = a • (N'.restrict A).withDensity
      (fun z => ENNReal.ofReal ((1:ℝ) * r z ^ Module.finrank ℝ E)) := by
    unfold N'
    rw [heq,restrict_withDensity ha.measurableSet,← withDensity_mul _ (g := fun z => ENNReal.ofReal ((1:ℝ) * r z ^ Module.finrank ℝ E)) hb
      (continuous_const.mul (hr.pow _)).measurable.ennreal_ofReal]
    apply congrArg (a • ·)
    apply withDensity_congr_ae
    filter_upwards [ae_restrict_mem ha.measurableSet] with z hz
    simp only [Pi.mul_apply,b,one_mul,he z hz,ENNReal.ofReal_mul (hg' z hz)]
  have hj : N'.prod M = (N.prod M).withDensity (fun z => b z.1) := by
    simpa only [withDensity_one,Pi.one_apply,mul_one] using
      (prod_withDensity (μ := N) (ν := M) hb (g := 1) measurable_one)
  have hl := band_volume N' M ha hk.1 hr (u := fun _ => 0) continuous_const hr'
    (a := 1) zero_le_one
  have hK := hk.prob M
  have hp : MeasurableSet (band A K r (fun _ => 0)) :=
    ((ha.prod hk.1).image (stretch_cont hr continuous_const)).measurableSet
  refine ⟨a * (M K)⁻¹,?_⟩
  rw [hi,Measure.prod_smul_left,uniform,Measure.prod_smul_right,
    Measure.map_smul,Measure.map_smul,hl,ENNReal.ofReal_one,one_smul,hj,
    restrict_withDensity hp,smul_smul]

end Wang
