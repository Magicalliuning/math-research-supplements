import YangMillsPeriodicHeat
import YangMillsPhaseWindows
import YangMillsDampedWindows

namespace YangMillsThermalBridge
open MeasureTheory Filter Set
open YangMillsDampedWindows YangMillsPeriodicHeat
open OMA.S_wpc_yang_mills_existence_and_mass_gap
open OMA.S_wpc_yang_mills_existence_and_mass_gap.YangMills
open scoped Topology ENNReal
noncomputable section

def effective (σ : FiniteMeasure ℝ) (b L : ℝ) {t τ : ℝ} (ht : 0 ≤ t) (hτ : 0 ≤ τ) :
    FiniteMeasure unitInterval :=
  let θ := encoded t τ ht hτ σ
  let c := ENNReal.ofReal (b + heat σ (L-t))
  ⟨(θ : Measure _) + c • Measure.dirac (1 : unitInterval), by
    let : IsFiniteMeasure (c • Measure.dirac (1 : unitInterval)) := (Measure.dirac _).smul_finite ENNReal.ofReal_ne_top
    infer_instance⟩

theorem effective_moment (σ : FiniteMeasure ℝ) {b : ℝ} (hb : 0 ≤ b) (L : ℝ) {t τ : ℝ}
    (ht : 0 ≤ t) (hτ : 0 ≤ τ) (n : ℕ) :
    YangMillsHausdorff.moment (effective σ b L ht hτ) n =
      heat σ (t+(n:ℝ)*τ) + (b + heat σ (L-t)) := by
  let c := ENNReal.ofReal (b + heat σ (L-t))
  let θ := encoded t τ ht hτ σ
  let f (x : unitInterval) := (x:ℝ)^n
  have cf : Continuous f := continuous_subtype_val.pow n
  have hi : Integrable f (θ : Measure _) :=
    cf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hd : Integrable f (c • Measure.dirac (1 : unitInterval)) :=
    (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
  change (∫ x, f x ∂((θ : Measure _) + c • Measure.dirac (1 : unitInterval))) = _
  rw [integral_add_measure hi hd,integral_smul_measure,integral_dirac]
  have a : (∫ x, f x ∂(θ : Measure _)) = heat σ (t+(n:ℝ)*τ) := by
    simpa only [f,θ,heat,neg_mul] using moment_encoded σ ht hτ n
  simp [a,c,f,ENNReal.toReal_ofReal (add_nonneg hb (heat_nonneg ..))]

variable {ι : Type*} {G : Filter ι}

theorem weak_of_periodic_readings (σ : ι → FiniteMeasure ℝ) (b L : ι → ℝ)
    (hb : ∀ i, 0 ≤ b i) (hL : Tendsto L G atTop) {t τ : ℝ} (ht : 0 ≤ t) (hτ : 0 ≤ τ)
    (μ : FiniteMeasure unitInterval)
    (h : ∀ n : ℕ, Tendsto (fun i => reading (σ i) (b i) (L i) (t+(n:ℝ)*τ)) G
      (𝓝 (YangMillsHausdorff.moment μ n))) :
    Tendsto (fun i => effective (σ i) (b i) (L i) ht hτ) G (𝓝 μ) := by
  have base : Tendsto (fun i => reading (σ i) (b i) (L i) t) G (𝓝 (YangMillsHausdorff.moment μ 0)) := by
    simpa using h 0
  have bound := base.eventually_le_const (lt_add_one _)
  apply YangMillsHausdorff.weak_of_moments
  intro n
  have hz := freeze_backward σ b L hb hL ht bound (mul_nonneg (Nat.cast_nonneg n) hτ)
  have hm := (h n).sub hz
  simpa only [effective_moment _ (hb _) _ ht hτ n,sub_sub_cancel,sub_zero] using hm

theorem effective_window (σ : FiniteMeasure ℝ) (b L : ℝ) {t τ a d : ℝ}
    (ht : 0 ≤ t) (hτ : 0 < τ) (ha : 0 < a) :
    (effective σ b L ht hτ.le : Measure unitInterval)
      (Icc (coordinate τ hτ.le d) (coordinate τ hτ.le a)) =
      (encoded t τ ht hτ.le σ : Measure unitInterval)
        (Icc (coordinate τ hτ.le d) (coordinate τ hτ.le a)) := by
  let S := Icc (coordinate τ hτ.le d) (coordinate τ hτ.le a)
  have outside : (1 : unitInterval) ∉ S := fun h =>
    lt_irrefl (1 : unitInterval) ((interior_subset hτ ha h).2)
  change ((_ : Measure unitInterval) + _ • Measure.dirac (1 : unitInterval)) S = _
  simp [Measure.add_apply,Measure.smul_apply,Set.indicator_of_notMem outside]
  rfl

variable [G.NeBot] {g : GaugeGroup} {C : WilsonFamily g}

/-- For one selected hierarchy, finite periodic readings may converge to the
unselected phase average. Word identification at the selected phase and a
common interior-window estimate are explicit physical hypotheses. -/
theorem band_of_averaged_periodic_windows (T : Hierarchy C) (R : T.Reconstructed)
    (m : ℝ) {t τ : ℝ} (ht : 0 < t) (hτ : 0 < τ)
    (σ : List (T.labels.carrier × YangMills.TestFunction) → ι → FiniteMeasure ℝ)
    (b : List (T.labels.carrier × YangMills.TestFunction) → ι → ℝ)
    (L : ι → ℝ) (hL : Tendsto L G atTop) (hb : ∀ w i, 0 ≤ b w i)
    (φ : List (T.labels.carrier × YangMills.TestFunction) → T.Character → FiniteMeasure unitInterval)
    (μ : List (T.labels.carrier × YangMills.TestFunction) → FiniteMeasure unitInterval)
    (continuousMoments : ∀ w n, Continuous (fun j => YangMillsHausdorff.moment (φ w j) n))
    (average : ∀ w n, (∫ j, YangMillsHausdorff.moment (φ w j) n ∂T.phaseMeasure) =
      YangMillsHausdorff.moment (μ w) n)
    (reads : ∀ w (n : ℕ), Tendsto (fun i => reading (σ w i) (b w i) (L i) (t+(n:ℝ)*τ)) G
      (𝓝 (YangMillsHausdorff.moment (μ w) n)))
    (selected : ∀ w, φ w T.selected = encoded t τ ht.le hτ.le (YangMillsInteriorWindows.wordEnergy T w))
    (infrared : ∀ w (a d : ℝ), 0 < a → a ≤ d → d < m →
      Tendsto (fun i => (σ w i : Measure ℝ) (Icc a d)) G (𝓝 0)) :
    T.theory.energyMomentum.projection {p | 0 < time p ∧ time p < m} = 0 := by
  let : IsProbabilityMeasure T.phaseMeasure := R.normalized
  let : T.phaseMeasure.IsOpenPosMeasure := R.fullSupport
  rw [YangMillsInfrared.band_iff_word_contractions T R m]
  intro w n
  apply YangMillsInfrared.contraction_of_band_null
  let M := YangMillsInteriorWindows.wordEnergy T w
  have tm := (PiLp.continuous_apply 2 (fun _ : Axis => ℝ) timeAxis).measurable
  have ew : (M : Measure ℝ) (Ioo 0 m) =
      T.theory.energyMomentum.diagonal (T.theory.fields.vector w).1 {p | 0 < time p ∧ time p < m} :=
    Measure.map_apply tm measurableSet_Ioo
  rw [← ew]
  apply (YangMillsInteriorWindows.null_iff_interior_windows (l := G) (μ := M) (ν := fun _ => M)
    tendsto_const_nhds m).mpr
  intro a d ha had hdm
  let A := a/2
  let D := (d+m)/2
  have hA : 0 < A := by dsimp [A]; linarith
  have ha' : A < a := by dsimp [A]; linarith
  have hd' : d < D := by dsimp [D]; linarith
  have hD : D < m := by dsimp [D]; linarith
  have hAD := (ha'.trans_le had).trans hd'
  have hc := (window_tendsto_iff (σ w) ht.le hτ hA hAD.le).mpr (infrared w A D hA hAD.le hD)
  let lo := coordinate τ hτ.le D
  let hi := coordinate τ hτ.le A
  have closedZero : Tendsto (fun i => (effective (σ w i) (b w i) (L i) ht.le hτ.le : Measure _)
      (Icc lo hi)) G (𝓝 0) := by
    simpa only [lo,hi,effective_window _ _ _ ht.le hτ hA] using hc
  have hz : (μ w : Measure _) (Ioo lo hi) = 0 := by
    apply open_null (weak_of_periodic_readings (σ w) (b w) L (hb w) hL ht.le hτ.le (μ w) (reads w)) isOpen_Ioo
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds closedZero
      (fun _ => bot_le) (fun _ => measure_mono Ioo_subset_Icc_self)
  have hp := YangMillsPhaseWindows.phase_window_zero T.phaseMeasure (φ w) (μ w)
    (continuousMoments w) (average w) lo hi hz T.selected
  rw [selected] at hp
  have hwin := (encoded_open_null M ht.le hτ hA hAD).mp hp
  have sub : Icc a d ⊆ Ioo A D := fun _ hx => ⟨ha'.trans_le hx.1,hx.2.trans_lt hd'⟩
  rw [measure_mono_null sub hwin]
  exact tendsto_const_nhds

end
end YangMillsThermalBridge
