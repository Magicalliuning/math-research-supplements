import YangMillsInteriorWindows

/-! A positive physical heat time damps unbounded ultraviolet mass. Compact
energy windows still see the same word spectrum. The weak compactified
limit need only agree with the selected word inside the unit interval. -/
namespace YangMillsDampedWindows
open OMA.S_wpc_yang_mills_existence_and_mass_gap
open OMA.S_wpc_yang_mills_existence_and_mass_gap.YangMills
open MeasureTheory Filter Set
open scoped Topology ENNReal
noncomputable section

def coordinate (τ : ℝ) (hτ : 0 ≤ τ) (E : ℝ) : unitInterval :=
  ⟨Real.exp (-(τ * max E 0)), (Real.exp_pos _).le,
    Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hτ (le_max_right ..)))⟩

def density (t E : ℝ) := ENNReal.ofReal (Real.exp (-(t * max E 0)))

theorem continuous_coordinate (τ : ℝ) (hτ : 0 ≤ τ) : Continuous (coordinate τ hτ) := by
  apply Continuous.subtype_mk
  exact Real.continuous_exp.comp (continuous_const.mul (continuous_id.max continuous_const)).neg

private theorem density_meas (t : ℝ) : Measurable (density t) :=
  ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp
    (measurable_const.mul (measurable_id.max measurable_const)).neg)

private theorem density_le_one {t : ℝ} (ht : 0 ≤ t) (E : ℝ) : density t E ≤ 1 :=
  ENNReal.ofReal_le_one.mpr (Real.exp_le_one_iff.mpr
    (neg_nonpos.mpr (mul_nonneg ht (le_max_right ..))))

theorem damped_le (μ : Measure ℝ) {t : ℝ} (ht : 0 ≤ t) : μ.withDensity (density t) ≤ μ := by
  calc
    _ ≤ μ.withDensity (1 : ℝ → ℝ≥0∞) :=
      withDensity_mono (Eventually.of_forall fun E => density_le_one ht E)
    _ = μ := withDensity_one

def encoded (t τ : ℝ) (ht : 0 ≤ t) (hτ : 0 ≤ τ) (μ : FiniteMeasure ℝ) :
    FiniteMeasure unitInterval :=
  FiniteMeasure.map
    (⟨(μ : Measure ℝ).withDensity (density t), isFiniteMeasure_of_le (μ : Measure ℝ) (damped_le μ ht)⟩ :
      FiniteMeasure ℝ) (coordinate τ hτ)

/-- Powers of the compact coordinate are heat correlations sampled at fixed
positive physical times after the initial damping. -/
theorem moment_encoded (μ : FiniteMeasure ℝ) {t τ : ℝ} (ht : 0 ≤ t) (hτ : 0 ≤ τ) (n : ℕ) :
    (∫ x : unitInterval, (x : ℝ)^n ∂(encoded t τ ht hτ μ : Measure unitInterval)) =
    ∫ E : ℝ, Real.exp (-((t+(n:ℝ)*τ) * max E 0)) ∂(μ : Measure ℝ) := by
  change (∫ x : unitInterval, (x : ℝ)^n ∂(((μ : Measure ℝ).withDensity (density t)).map
    (coordinate τ hτ))) = _
  have hn : Continuous (fun x : unitInterval => (x : ℝ)^n) := continuous_subtype_val.pow n
  rw [integral_map (continuous_coordinate τ hτ).measurable.aemeasurable hn.aestronglyMeasurable]
  rw [integral_withDensity_eq_integral_toReal_smul (density_meas t)
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top) _]
  apply integral_congr_ae
  filter_upwards with E
  change (ENNReal.ofReal (Real.exp (-(t*max E 0)))).toReal * Real.exp (-(τ*max E 0))^n = _
  rw [ENNReal.toReal_ofReal (Real.exp_pos _).le, ← Real.exp_nat_mul, ← Real.exp_add]
  congr 1
  ring

theorem moment_encoded_of_nonnegative (μ : FiniteMeasure ℝ) {t τ : ℝ} (ht : 0 ≤ t) (hτ : 0 ≤ τ)
    (n : ℕ) (hn : ∀ᵐ E ∂(μ : Measure ℝ), 0 ≤ E) :
    (∫ x : unitInterval, (x : ℝ)^n ∂(encoded t τ ht hτ μ : Measure unitInterval)) =
      ∫ E : ℝ, Real.exp (-((t+(n:ℝ)*τ) * E)) ∂(μ : Measure ℝ) := by
  rw [moment_encoded μ ht hτ n]
  apply integral_congr_ae
  filter_upwards [hn] with E hE
  rw [max_eq_left hE]

private theorem closed_preimage {τ a b : ℝ} (hτ : 0 < τ) (ha : 0 < a) (hb : a ≤ b) :
    coordinate τ hτ.le ⁻¹' Icc (coordinate τ hτ.le b) (coordinate τ hτ.le a) = Icc a b := by
  ext E
  change (_ ≤ Real.exp (-(τ*max E 0)) ∧ Real.exp (-(τ*max E 0)) ≤ _) ↔ _
  simp only [coordinate,Real.exp_le_exp,neg_le_neg_iff,mul_le_mul_iff_right₀ hτ,
    max_eq_left ha.le,max_eq_left (ha.le.trans hb),le_max_iff,max_le_iff,
    not_le_of_gt ha,or_false,ha.le.trans hb,and_true,mem_Icc]
  exact and_comm

private theorem open_preimage {τ a b : ℝ} (hτ : 0 < τ) (ha : 0 < a) (hb : a < b) :
    coordinate τ hτ.le ⁻¹' Ioo (coordinate τ hτ.le b) (coordinate τ hτ.le a) = Ioo a b := by
  ext E
  change (_ < Real.exp (-(τ*max E 0)) ∧ Real.exp (-(τ*max E 0)) < _) ↔ _
  simp only [coordinate,Real.exp_lt_exp,neg_lt_neg_iff,mul_lt_mul_iff_right₀ hτ,
    max_eq_left ha.le,max_eq_left (ha.trans hb).le,lt_max_iff,max_lt_iff,
    not_lt_of_ge ha.le,or_false,ha.trans hb,and_true,mem_Ioo]
  exact and_comm

private theorem encoded_closed (μ : FiniteMeasure ℝ) {t τ a b : ℝ}
    (ht : 0 ≤ t) (hτ : 0 < τ) (ha : 0 < a) (hb : a ≤ b) :
    (encoded t τ ht hτ.le μ : Measure unitInterval)
      (Icc (coordinate τ hτ.le b) (coordinate τ hτ.le a)) =
      ((μ : Measure ℝ).withDensity (density t)) (Icc a b) := by
  change (((μ : Measure ℝ).withDensity (density t)).map (coordinate τ hτ.le))
    (Icc (coordinate τ hτ.le b) (coordinate τ hτ.le a)) = _
  rw [Measure.map_apply (continuous_coordinate τ hτ.le).measurable measurableSet_Icc,
    closed_preimage hτ ha hb]

private theorem damped_null_iff (μ : Measure ℝ) (t : ℝ) (S : Set ℝ) :
    μ.withDensity (density t) S = 0 ↔ μ S = 0 := by
  rw [withDensity_apply_eq_zero (density_meas t)]
  have eq : {x | density t x ≠ 0} = univ :=
    eq_univ_of_forall fun x => (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne'
  rw [eq,univ_inter]

theorem encoded_open_null (μ : FiniteMeasure ℝ) {t τ a b : ℝ}
    (ht : 0 ≤ t) (hτ : 0 < τ) (ha : 0 < a) (hb : a < b) :
    (encoded t τ ht hτ.le μ : Measure unitInterval)
      (Ioo (coordinate τ hτ.le b) (coordinate τ hτ.le a)) = 0 ↔
      (μ : Measure ℝ) (Ioo a b) = 0 := by
  change (((μ : Measure ℝ).withDensity (density t)).map (coordinate τ hτ.le))
    (Ioo (coordinate τ hτ.le b) (coordinate τ hτ.le a)) = 0 ↔ _
  rw [Measure.map_apply (continuous_coordinate τ hτ.le).measurable measurableSet_Ioo,
    open_preimage hτ ha hb]
  exact damped_null_iff _ _ _

/-- The inverse damping cost is bounded at the upper endpoint of each
fixed positive finite window. -/
theorem window_bounds (μ : FiniteMeasure ℝ) {t τ a b : ℝ}
    (ht : 0 ≤ t) (hτ : 0 < τ) (ha : 0 < a) (hb : a ≤ b) :
    let W := (encoded t τ ht hτ.le μ : Measure unitInterval)
      (Icc (coordinate τ hτ.le b) (coordinate τ hτ.le a))
    (μ : Measure ℝ) (Icc a b) ≤ ENNReal.ofReal (Real.exp (t*b)) * W ∧
      W ≤ (μ : Measure ℝ) (Icc a b) := by
  dsimp only
  rw [encoded_closed μ ht hτ ha hb]
  refine ⟨?_, damped_le μ ht _⟩
  rw [withDensity_apply _ measurableSet_Icc,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  calc
    _ = ∫⁻ _ in Icc a b, (1 : ℝ≥0∞) ∂(μ : Measure ℝ) := by simp
    _ ≤ _ := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem (μ := (μ : Measure ℝ)) (measurableSet_Icc (a := a) (b := b))] with E hE
      simp only [density,← ENNReal.ofReal_mul (Real.exp_pos _).le,← Real.exp_add,
        max_eq_left (ha.le.trans hE.1)]
      apply ENNReal.one_le_ofReal.mpr
      apply Real.one_le_exp_iff.mpr
      exact sub_nonneg.mpr (mul_le_mul_of_nonneg_left hE.2 ht)

variable {ι : Type*} {l : Filter ι}

theorem window_tendsto_iff (ν : ι → FiniteMeasure ℝ) {t τ a b : ℝ}
    (ht : 0 ≤ t) (hτ : 0 < τ) (ha : 0 < a) (hb : a ≤ b) :
    Tendsto (fun i => (encoded t τ ht hτ.le (ν i) : Measure unitInterval)
      (Icc (coordinate τ hτ.le b) (coordinate τ hτ.le a))) l (𝓝 0) ↔
      Tendsto (fun i => (ν i : Measure ℝ) (Icc a b)) l (𝓝 0) := by
  constructor
  · intro h
    have big := ENNReal.Tendsto.const_mul (a := ENNReal.ofReal (Real.exp (t*b))) h
      (Or.inr ENNReal.ofReal_ne_top)
    rw [mul_zero] at big
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds big
      (fun _ => bot_le) (fun i => (window_bounds (ν i) ht hτ ha hb).1)
  · intro h
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h
      (fun _ => bot_le) (fun i => (window_bounds (ν i) ht hτ ha hb).2)

variable [l.NeBot]

theorem open_null {ν : ι → FiniteMeasure unitInterval} {μ : FiniteMeasure unitInterval}
    (hw : Tendsto ν l (𝓝 μ)) {S : Set unitInterval} (hs : IsOpen S)
    (hz : Tendsto (fun i => (ν i : Measure unitInterval) S) l (𝓝 0)) :
    (μ : Measure unitInterval) S = 0 := by
  have ht : Tendsto (fun i => (ν i : Measure unitInterval) univ) l
      (𝓝 ((μ : Measure unitInterval) univ)) := by
    simpa only [FiniteMeasure.mass, FiniteMeasure.ennreal_coeFn_eq_coeFn_toMeasure]
      using ENNReal.tendsto_coe.mpr hw.mass
  have hc : Tendsto (fun i => (ν i : Measure unitInterval) Sᶜ) l
      (𝓝 ((μ : Measure unitInterval) univ)) := by
    simpa only [measure_compl hs.measurableSet (measure_ne_top _ _), tsub_zero]
      using ENNReal.Tendsto.sub ht hz (Or.inr ENNReal.zero_ne_top)
  have hb := FiniteMeasure.limsup_measure_closed_le_of_tendsto hw hs.isClosed_compl
  rw [hc.limsup_eq] at hb
  calc
    (μ : Measure unitInterval) S = (μ : Measure unitInterval) Sᶜᶜ := by rw [compl_compl]
    _ = (μ : Measure unitInterval) univ - (μ : Measure unitInterval) Sᶜ :=
      measure_compl hs.measurableSet.compl (measure_ne_top _ _)
    _ = 0 := tsub_eq_zero_of_le hb

theorem interior_subset {τ a b : ℝ} (hτ : 0 < τ) (ha : 0 < a) :
    Icc (coordinate τ hτ.le b) (coordinate τ hτ.le a) ⊆ Ioo 0 1 := by
  intro x hx
  have lo : (0 : unitInterval) < coordinate τ hτ.le b := Real.exp_pos _
  have hi : coordinate τ hτ.le a < (1 : unitInterval) := by
    change Real.exp (-(τ * max a 0)) < 1
    rw [max_eq_left ha.le,Real.exp_lt_one_iff]
    exact neg_neg_of_pos (mul_pos hτ ha)
  exact ⟨lo.trans_le hx.1,hx.2.trans_lt hi⟩

private theorem mass_agree {u v : Measure unitInterval}
    (h : u.restrict (Ioo 0 1) = v.restrict (Ioo 0 1))
    {S : Set unitInterval} (hs : MeasurableSet S) (hi : S ⊆ Ioo 0 1) : u S = v S := by
  have eq := congrArg (fun M : Measure unitInterval => M S) h
  simpa only [Measure.restrict_apply hs,inter_eq_left.mpr hi] using eq

/-- Only the interior part of the compactified limit is identified. Mass at
zero (escaped to infinite energy) or at one (zero energy) is unrestricted. -/
theorem null_iff_damped_windows (ν : ι → FiniteMeasure ℝ) (μ : FiniteMeasure ℝ)
    (ξ : FiniteMeasure unitInterval) {t τ : ℝ} (ht : 0 < t) (hτ : 0 < τ) (m : ℝ)
    (weak : Tendsto (fun i => encoded t τ ht.le hτ.le (ν i)) l (𝓝 ξ))
    (identify : (ξ : Measure unitInterval).restrict (Ioo 0 1) =
      (encoded t τ ht.le hτ.le μ : Measure unitInterval).restrict (Ioo 0 1)) :
    (μ : Measure ℝ) (Ioo 0 m) = 0 ↔ ∀ a b : ℝ, 0 < a → a ≤ b → b < m →
      Tendsto (fun i => (ν i : Measure ℝ) (Icc a b)) l (𝓝 0) := by
  constructor
  · intro hz a b ha hab hb
    apply (window_tendsto_iff ν ht.le hτ ha hab).mp
    apply tendsto_of_le_liminf_of_limsup_le bot_le
    apply (FiniteMeasure.limsup_measure_closed_le_of_tendsto weak isClosed_Icc).trans
    rw [mass_agree identify measurableSet_Icc (interior_subset hτ ha),
      encoded_closed μ ht.le hτ ha hab]
    apply le_of_eq
    apply (damped_null_iff _ _ _).mpr
    have sub : Icc a b ⊆ Ioo (0 : ℝ) m := fun _ hx => ⟨ha.trans_le hx.1,hx.2.trans_lt hb⟩
    exact measure_mono_null sub hz
  · intro hz
    apply (YangMillsInteriorWindows.null_iff_interior_windows (l := l) (μ := μ)
      (ν := fun _ : ι => μ) tendsto_const_nhds m).mpr
    intro a b ha hab hb
    let A := a/2
    let B := (b+m)/2
    have ha' : 0 < A := by dsimp [A]; linarith
    have hleft : A < a := by dsimp [A]; linarith
    have hright : b < B := by dsimp [B]; linarith
    have hab' : A < B := (hleft.trans_le hab).trans hright
    have hb' : B < m := by dsimp [B]; linarith
    have closedZero := (window_tendsto_iff ν ht.le hτ ha' hab'.le).mpr (hz _ _ ha' hab'.le hb')
    have openZero : (ξ : Measure unitInterval)
        (Ioo (coordinate τ hτ.le B) (coordinate τ hτ.le A)) = 0 := by
      apply open_null weak isOpen_Ioo
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds closedZero
        (fun _ => bot_le) (fun _ => measure_mono Ioo_subset_Icc_self)
    rw [mass_agree identify measurableSet_Ioo (Ioo_subset_Icc_self.trans (interior_subset hτ ha'))] at openZero
    have z := (encoded_open_null μ ht.le hτ ha' hab').mp openZero
    have sub : Icc a b ⊆ Ioo A B := fun _ h => ⟨hleft.trans_le h.1,h.2.trans_lt hright⟩
    rw [measure_mono_null sub z]
    exact tendsto_const_nhds

variable {g : GaugeGroup} {C : WilsonFamily g}

theorem wordEnergy_nonnegative (T : Hierarchy C) (R : T.Reconstructed)
    (w : List (T.labels.carrier × YangMills.TestFunction)) :
    ∀ᵐ E ∂(YangMillsInteriorWindows.wordEnergy T w : Measure ℝ), 0 ≤ E := by
  let v := (T.theory.fields.vector w).1
  let μ := T.theory.energyMomentum.diagonal v
  have tm : Measurable time :=
    (PiLp.continuous_apply 2 (fun _ : Axis => ℝ) timeAxis).measurable
  have sp : Continuous spatial :=
    (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i : SpaceAxis =>
      PiLp.continuous_apply 2 (fun _ : Axis => ℝ) i.castSucc)
  have hc : MeasurableSet forwardCone := measurableSet_le sp.norm.measurable tm
  have h := T.theory.energyMomentum.diagonalIdentity hc.compl v
  rw [R.wightman.w0.positiveEnergy] at h
  have hr : μ.real forwardConeᶜ = 0 := by
    exact_mod_cast (by simpa using h : (((μ.real forwardConeᶜ) : ℝ) : ℂ) = 0)
  have hz : μ forwardConeᶜ = 0 :=
    ((ENNReal.toReal_eq_zero_iff _).mp hr).resolve_right (measure_ne_top _ _)
  apply ae_iff.mpr
  change μ.map time {x : ℝ | ¬ 0 ≤ x} = 0
  have hset : MeasurableSet {x : ℝ | ¬ 0 ≤ x} := (measurableSet_Ici (a := (0 : ℝ))).compl
  rw [Measure.map_apply tm hset]
  apply measure_mono_null _ hz
  intro p hp hcone
  exact hp ((norm_nonneg _).trans hcone)

/-- A compactified positive-time identification with this theory, together
with interior word estimates, exactly tests the original open PVM band. -/
theorem band_iff_damped_windows (T : Hierarchy C) (R : T.Reconstructed) (m : ℝ)
    {t τ : ℝ} (ht : 0 < t) (hτ : 0 < τ)
    (ν : List (T.labels.carrier × YangMills.TestFunction) → ι → FiniteMeasure ℝ)
    (ξ : List (T.labels.carrier × YangMills.TestFunction) → FiniteMeasure unitInterval)
    (weak : ∀ w, Tendsto (fun i => encoded t τ ht.le hτ.le (ν w i)) l (𝓝 (ξ w)))
    (identify : ∀ w, (ξ w : Measure unitInterval).restrict (Ioo 0 1) =
      (encoded t τ ht.le hτ.le (YangMillsInteriorWindows.wordEnergy T w) : Measure unitInterval).restrict (Ioo 0 1)) :
    T.theory.energyMomentum.projection {p | 0 < time p ∧ time p < m} = 0 ↔
      ∀ (w : List (T.labels.carrier × YangMills.TestFunction)) (a b : ℝ),
        0 < a → a ≤ b → b < m →
        Tendsto (fun i => (ν w i : Measure ℝ) (Icc a b)) l (𝓝 0) := by
  have fixed := YangMillsInteriorWindows.band_iff_interior_windows (l := l) T R m
    (fun w (_ : ι) => YangMillsInteriorWindows.wordEnergy T w) (fun _ => tendsto_const_nhds)
  have scalar (w : List (T.labels.carrier × YangMills.TestFunction)) :=
    YangMillsInteriorWindows.null_iff_interior_windows (l := l)
      (μ := YangMillsInteriorWindows.wordEnergy T w)
      (ν := fun _ : ι => YangMillsInteriorWindows.wordEnergy T w) tendsto_const_nhds m
  constructor
  · intro hp w
    apply (null_iff_damped_windows (ν w) _ (ξ w) ht hτ m (weak w) (identify w)).mp
    exact (scalar w).mpr (fixed.mp hp w)
  · intro hp
    apply fixed.mpr
    intro w
    apply (scalar w).mp
    exact (null_iff_damped_windows (ν w) _ (ξ w) ht hτ m (weak w) (identify w)).mpr (hp w)

end
end YangMillsDampedWindows
#print axioms YangMillsDampedWindows.window_bounds
#print axioms YangMillsDampedWindows.window_tendsto_iff
#print axioms YangMillsDampedWindows.null_iff_damped_windows
#print axioms YangMillsDampedWindows.band_iff_damped_windows
#print axioms YangMillsDampedWindows.moment_encoded
#print axioms YangMillsDampedWindows.moment_encoded_of_nonnegative
#print axioms YangMillsDampedWindows.wordEnergy_nonnegative
#print axioms YangMillsDampedWindows.encoded_open_null
#print axioms YangMillsDampedWindows.open_null
#print axioms YangMillsDampedWindows.interior_subset
