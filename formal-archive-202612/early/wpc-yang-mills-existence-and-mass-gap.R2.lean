import OMAStatements.S_wpc_yang_mills_existence_and_mass_gap

-- Credit: @Magicalliuning

/-!
# Yang–Mills mass gap from cyclic-word decay and a nonvacuum state

The integral in H1 is the first Euclidean-time difference with the zero mode
removed, multiplied by the exponential of the proposed common rate times
time. Fatou's lemma excludes low energies on each word. Density removes
the band from the full Hilbert space. W0 turns H2 into a finite upper
cutoff. Both physical hypotheses are left open.
-/

namespace OMA.R_wpc_yang_mills_existence_and_mass_gap_R2

open OMA.S_wpc_yang_mills_existence_and_mass_gap
open OMA.S_wpc_yang_mills_existence_and_mass_gap.YangMills
open Filter Set MeasureTheory
open scoped NNReal ENNReal Topology

private theorem time_measurable : Measurable time :=
  (PiLp.continuous_apply 2 (fun _ : Axis => ℝ) timeAxis).measurable

private theorem band_measurable (a : ℝ) :
    MeasurableSet {p : Spacetime | 0 < time p ∧ time p < a} :=
  (measurableSet_lt measurable_const time_measurable).inter
    (measurableSet_lt time_measurable measurable_const)

/-- Fatou's lemma turns a repeatedly attained finite bound into an empty open band. -/
theorem band_null_of_moment_bound (μ : Measure Spacetime) (m : ℝ)
    (h : ∃ K : ℝ≥0, ∃ᶠ n : ℕ in atTop, (∫⁻ p in {p : Spacetime | 0 < time p},
        ENNReal.ofReal (Real.exp ((m - time p) * (n : ℝ))) ∂μ) ≤ K) :
    μ {p : Spacetime | 0 < time p ∧ time p < m} = 0 := by
  obtain ⟨K, hK⟩ := h
  let ν := μ.restrict {p : Spacetime | 0 < time p}
  let f (n : ℕ) (p : Spacetime) := ENNReal.ofReal (Real.exp ((m - time p) * (n : ℝ)))
  have hf (n : ℕ) : Measurable (f n) :=
    ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp
      ((measurable_const.sub time_measurable).mul measurable_const))
  have hfin : (∫⁻ p, liminf (fun n => f n p) atTop ∂ν) < ⊤ :=
    (lintegral_liminf_le hf).trans_lt
      ((liminf_le_of_frequently_le' hK).trans_lt ENNReal.coe_lt_top)
  have hpt : ∀ᵐ p ∂ν, ¬ time p < m := by
    filter_upwards [ae_lt_top (Measurable.liminf hf) hfin.ne] with p hp
    intro hlt
    have ht : Tendsto (fun n : ℕ => (m - time p) * (n : ℝ)) atTop atTop :=
      Filter.Tendsto.const_mul_atTop (sub_pos.mpr hlt) tendsto_natCast_atTop_atTop
    have he : Tendsto (fun n => f n p) atTop (𝓝 ⊤) :=
      ENNReal.tendsto_ofReal_atTop.comp (Real.tendsto_exp_atTop.comp ht)
    rw [he.liminf_eq] at hp
    exact lt_irrefl _ hp
  have hnull : ν {p : Spacetime | time p < m} = 0 := by
    simpa [ae_iff] using hpt
  change (μ.restrict _) _ = 0 at hnull
  rw [Measure.restrict_apply (measurableSet_lt time_measurable measurable_const)] at hnull
  simpa only [Set.inter_comm, Set.ofPred_and] using hnull

private theorem projection_apply_eq_zero_iff {H : HilbertSpace}
    (E : EnergyMomentumMeasure H) {s : Set Spacetime} (hs : MeasurableSet s)
    (v : H.carrier) : E.projection s v = 0 ↔ E.diagonal v s = 0 := by
  have hcomp := E.intersection hs hs
  rw [Set.inter_self] at hcomp
  have hid : E.projection s (E.projection s v) = E.projection s v :=
    DFunLike.congr_fun hcomp v
  have hdual := (E.projection s).adjoint_inner_left (E.projection s v) v
  rw [E.selfAdjoint hs, hid, ← E.diagonalIdentity hs] at hdual
  constructor
  · intro h
    rw [h] at hdual
    have hr : (E.diagonal v).real s = 0 := by exact_mod_cast (by simpa using hdual.symm : ((E.diagonal v).real s : ℂ) = 0)
    exact ((ENNReal.toReal_eq_zero_iff _).mp hr).resolve_right (measure_ne_top _ _)
  · intro h
    apply (inner_self_eq_zero (𝕜 := ℂ)).mp
    simpa [Measure.real, h] using hdual

/-- Any nonzero positive-energy weight has a nonzero finite cutoff. -/
theorem finite_cutoff_of_positive_weight {H : HilbertSpace}
    (E : EnergyMomentumMeasure H) (v : H.carrier)
    (hv : E.diagonal v {p : Spacetime | 0 < time p} ≠ 0) :
    ∃ cutoff : ℝ, 0 < cutoff ∧
      E.projection {p | 0 < time p ∧ time p < cutoff} ≠ 0 := by
  by_contra! h
  apply hv
  have heq : {p : Spacetime | 0 < time p} =
      ⋃ n : ℕ, {p : Spacetime | 0 < time p ∧ time p < (n : ℝ) + 1} := by
    ext p
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion]
    constructor
    · intro hp
      obtain ⟨n, hn⟩ := exists_nat_gt (time p)
      exact ⟨n, hp, by linarith⟩
    · rintro ⟨_, hp, _⟩
      exact hp
  rw [heq]
  apply measure_iUnion_null
  intro n
  apply (projection_apply_eq_zero_iff E (band_measurable _) v).mp
  rw [h ((n : ℝ) + 1) (by positivity)]
  rfl

theorem band_null_of_difference_bound (μ : Measure Spacetime) (m : ℝ)
    (h : ∃ K : ℝ≥0, ∃ᶠ n : ℕ in atTop,
      (∫⁻ p in {p : Spacetime | 0 < time p},
        ENNReal.ofReal (Real.exp ((m - time p) * (n : ℝ))) ∂(μ.withDensity (fun q : Spacetime => ENNReal.ofReal (1 - Real.exp (-time q))))) ≤ K) :
    μ {p : Spacetime | 0 < time p ∧ time p < m} = 0 := by
  have hmeas : Measurable (fun q : Spacetime => ENNReal.ofReal (1 - Real.exp (-time q))) :=
    ENNReal.measurable_ofReal.comp
      (measurable_const.sub (Real.measurable_exp.comp time_measurable.neg))
  have hnull := (withDensity_apply_eq_zero (μ := μ) hmeas).mp
    (band_null_of_moment_bound _ _ h)
  have subset : {p : Spacetime | 0 < time p ∧ time p < m} ⊆ {p | (fun q : Spacetime => ENNReal.ofReal (1 - Real.exp (-time q))) p ≠ 0} := by
    intro p hp
    apply ne_of_gt
    exact ENNReal.ofReal_pos.mpr (sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hp.1)))
  rwa [Set.inter_eq_right.mpr subset] at hnull

/-- In a W0 theory, any vector outside the vacuum line detects positive
energy. This supplies the finite-cutoff hypothesis without an energy estimate. -/
theorem positive_weight_of_nonvacuum {H : HilbertSpace} {L : FieldLabels}
    (T : WightmanTheory H L) (h0 : T.W0) (v : H.carrier)
    (hv : ¬ ∃ z : ℂ, z • T.fields.vacuum.1 = v) :
    T.energyMomentum.diagonal v {p : Spacetime | 0 < time p} ≠ 0 := by
  intro hzero
  apply hv
  apply h0.uniqueVacuum
  have hspace : Continuous spatial :=
    (PiLp.continuous_toLp 2 _).comp (continuous_pi (fun i : SpaceAxis =>
      PiLp.continuous_apply 2 (fun _ : Axis => ℝ) i.castSucc))
  have hcone : MeasurableSet forwardCone :=
    measurableSet_le hspace.norm.measurable time_measurable
  have hoff := (projection_apply_eq_zero_iff _ hcone.compl v).mp
    (by rw [h0.positiveEnergy]; rfl)
  have hc : ∀ᵐ p ∂T.energyMomentum.diagonal v, p ∈ forwardCone := by
    apply ae_iff.mpr
    convert hoff using 2
    ext p
    simp
  have ht : ∀ᵐ p ∂T.energyMomentum.diagonal v, time p ≤ 0 := by
    simpa [ae_iff, not_le] using hzero
  have hatom : ∀ᵐ p ∂T.energyMomentum.diagonal v, p = 0 := by
    filter_upwards [hc, ht] with p hp ht
    change ‖spatial p‖ ≤ time p at hp
    have hs : spatial p = 0 := norm_le_zero_iff.mp (hp.trans ht)
    have htime : time p = 0 := le_antisymm ht ((norm_nonneg _).trans hp)
    ext i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · exact htime
    · exact congrArg (fun a : Space => a j) hs
  intro x
  have hchar : charFun (T.energyMomentum.diagonal v) x =
      charFun (T.energyMomentum.diagonal v) 0 := by
    rw [charFun_apply, charFun_apply]
    apply integral_congr_ae
    filter_upwards [hatom] with p hp
    simp [hp]
  rw [h0.spectralRepresentation, h0.spectralRepresentation, T.translations.identity] at hchar
  change inner ℂ v (T.translations.operator x v) = inner ℂ v v at hchar
  have hn : ‖v - T.translations.operator x v‖ ^ 2 = 0 := by
    rw [norm_sub_sq (𝕜 := ℂ), hchar, T.translations.unitary, ← norm_sq_eq_re_inner]
    ring
  have hn₁ : ‖v - T.translations.operator x v‖ = 0 := by nlinarith
  exact (sub_eq_zero.mp (norm_eq_zero.mp hn₁)).symm

private theorem gap_of_word_band_null {H : HilbertSpace} {L : FieldLabels}
    (T : WightmanTheory H L) (hD : T.fields.DomainAxioms) (m : ℝ) (hm : 0 < m)
    (nullBand : ∀ w : List (L.carrier × YangMills.TestFunction),
      T.energyMomentum.diagonal (T.fields.vector w).1
        {p : Spacetime | 0 < time p ∧ time p < m} = 0)
    (excitation : ∃ v : H.carrier,
      T.energyMomentum.diagonal v {p : Spacetime | 0 < time p} ≠ 0) :
    PositiveFiniteMassGap T := by
  let P := T.energyMomentum.projection {p | 0 < time p ∧ time p < m}
  have hker : T.fields.domain ≤ P.ker := by
    rw [hD.cyclicVacuum, Submodule.span_le]
    rintro _ ⟨w, rfl⟩
    exact (projection_apply_eq_zero_iff _ (band_measurable m) _).mpr
      (nullBand w)
  have hz : P = 0 := by
    apply ContinuousLinearMap.ext
    intro v
    have hv : v ∈ P.ker :=
      closure_minimal (show (T.fields.domain : Set H.carrier) ⊆ P.ker from hker)
        P.isClosed_ker (hD.denseDomain v)
    exact hv
  obtain ⟨v, hv⟩ := excitation
  obtain ⟨c, hc, hnonzero⟩ := finite_cutoff_of_positive_weight _ v hv
  exact ⟨m, c, hm, hc, hz, hnonzero⟩

/-- Construct the continuum hierarchy with a common positive exponent for its
one-step Euclidean time differences on cyclic field words. The finite bounds
and the arbitrarily large integer times may depend on the word. -/
def H1 : Prop :=
  ∀ g : GaugeGroup, g.IsSimple →
    ∃ C : WilsonFamily g, WilsonRegularity C ∧
    ∃ order : ℕ → ℕ, StrictMono order ∧
    ∃ T : Hierarchy C, T.Properties order ∧ HasCurvatureFieldContent T ∧
      HasTranslationStressTensor T ∧ ∃ m : ℝ, 0 < m ∧
      ∀ w : List (T.labels.carrier × YangMills.TestFunction), ∃ K : ℝ≥0,
        ∃ᶠ n : ℕ in atTop, (∫⁻ p in {p : Spacetime | 0 < time p},
        ENNReal.ofReal (Real.exp ((m - time p) * (n : ℝ))) ∂((T.theory.energyMomentum.diagonal (T.theory.fields.vector w).1).withDensity
          (fun q : Spacetime => ENNReal.ofReal (1 - Real.exp (-time q))))) ≤ K

/-- Rule out a one-dimensional vacuum Hilbert space from the reconstructed
field content and stress tensor. No rate of decay is assumed here. -/
def H2 : Prop :=
  ∀ (g : GaugeGroup), g.IsSimple → ∀ (C : WilsonFamily g), WilsonRegularity C →
    ∀ (order : ℕ → ℕ), StrictMono order → ∀ T : Hierarchy C,
    T.Properties order → HasCurvatureFieldContent T → HasTranslationStressTensor T →
    ∃ v : T.H.carrier, ¬ ∃ z : ℂ, z • T.theory.fields.vacuum.1 = v

theorem main : H1 → H2 → type_of% @OMA.S_wpc_yang_mills_existence_and_mass_gap.main := by
  intro cluster nontrivialState g hg
  obtain ⟨C, hC, order, ho, T, ht, hfields, hstress, m, hm, decay⟩ := cluster g hg
  obtain ⟨v, hv⟩ := nontrivialState g hg C hC order ho T ht hfields hstress
  refine ⟨C, hC, order, ho, T, ht, hfields, hstress, ?_⟩
  exact gap_of_word_band_null T.theory ht.reconstruction.wightman.w1.domain m hm
    (fun w => band_null_of_difference_bound _ m (decay w))
    ⟨v, positive_weight_of_nonvacuum T.theory ht.reconstruction.wightman.w0 v hv⟩

end OMA.R_wpc_yang_mills_existence_and_mass_gap_R2
