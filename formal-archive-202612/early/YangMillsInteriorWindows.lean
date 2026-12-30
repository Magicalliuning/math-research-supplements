import YangMillsInfrared
import Mathlib.MeasureTheory.Measure.Portmanteau

/-! Compact physical energy windows for the cyclic words of one reconstructed
theory. The weak convergence of each finite-lattice scalar spectral measure
to the energy marginal of that word in this same theory is an explicit input. -/
namespace YangMillsInteriorWindows
open OMA.S_wpc_yang_mills_existence_and_mass_gap
open OMA.S_wpc_yang_mills_existence_and_mass_gap.YangMills
open MeasureTheory Filter Set
open scoped Topology ENNReal
noncomputable section

variable {ι : Type*} {l : Filter ι} [l.NeBot]

private theorem open_null_of_tendsto_zero
    {ν : ι → FiniteMeasure ℝ} {μ : FiniteMeasure ℝ} (hw : Tendsto ν l (𝓝 μ))
    {S : Set ℝ} (hs : IsOpen S)
    (hz : Tendsto (fun i => (ν i : Measure ℝ) S) l (𝓝 0)) : (μ : Measure ℝ) S = 0 := by
  have ht : Tendsto (fun i => (ν i : Measure ℝ) univ) l (𝓝 ((μ : Measure ℝ) univ)) := by
    simpa only [FiniteMeasure.mass, FiniteMeasure.ennreal_coeFn_eq_coeFn_toMeasure]
      using ENNReal.tendsto_coe.mpr hw.mass
  have hc : Tendsto (fun i => (ν i : Measure ℝ) Sᶜ) l (𝓝 ((μ : Measure ℝ) univ)) := by
    simpa only [measure_compl hs.measurableSet (measure_ne_top _ _), tsub_zero]
      using ENNReal.Tendsto.sub ht hz (Or.inr ENNReal.zero_ne_top)
  have hb := FiniteMeasure.limsup_measure_closed_le_of_tendsto hw hs.isClosed_compl
  rw [hc.limsup_eq] at hb
  calc
    (μ : Measure ℝ) S = (μ : Measure ℝ) Sᶜᶜ := by rw [compl_compl]
    _ = (μ : Measure ℝ) univ - (μ : Measure ℝ) Sᶜ :=
      measure_compl hs.measurableSet.compl (measure_ne_top _ _)
    _ = 0 := tsub_eq_zero_of_le hb

/-- All closed physical windows strictly inside an open interval have
vanishing approximating mass exactly when the weak limit has a void there. -/
theorem null_iff_interior_windows
    {ν : ι → FiniteMeasure ℝ} {μ : FiniteMeasure ℝ} (hw : Tendsto ν l (𝓝 μ)) (m : ℝ) :
    (μ : Measure ℝ) (Ioo 0 m) = 0 ↔
      ∀ a b : ℝ, 0 < a → a ≤ b → b < m →
        Tendsto (fun i => (ν i : Measure ℝ) (Icc a b)) l (𝓝 0) := by
  constructor
  · intro hz a b ha _ hb
    have sub : Icc a b ⊆ Ioo (0 : ℝ) m := fun _ hx => ⟨ha.trans_le hx.1,hx.2.trans_lt hb⟩
    have hc : (μ : Measure ℝ) (Icc a b) = 0 := measure_mono_null sub hz
    apply tendsto_of_le_liminf_of_limsup_le bot_le
    exact (FiniteMeasure.limsup_measure_closed_le_of_tendsto hw isClosed_Icc).trans_eq hc
  · intro h
    let J := {q : ℚ × ℚ // 0 < (q.1 : ℝ) ∧ (q.1 : ℝ) ≤ q.2 ∧ (q.2 : ℝ) < m}
    have cover : Ioo 0 m = ⋃ q : J, Ioo (q.val.1 : ℝ) (q.val.2 : ℝ) := by
      ext x
      rw [mem_iUnion]
      constructor
      · intro hx
        obtain ⟨a,ha,hax⟩ := exists_rat_btwn hx.1
        obtain ⟨b,hxb,hb⟩ := exists_rat_btwn hx.2
        exact ⟨⟨(a,b),ha,(hax.trans hxb).le,hb⟩,hax,hxb⟩
      · rintro ⟨q,hq⟩
        exact ⟨q.property.1.trans hq.1,hq.2.trans q.property.2.2⟩
    rw [cover]
    apply measure_iUnion_null
    intro q
    apply open_null_of_tendsto_zero hw isOpen_Ioo
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (h _ _ q.property.1 q.property.2.1 q.property.2.2) (fun _ => bot_le)
      (fun _ => measure_mono Ioo_subset_Icc_self)

variable {g : GaugeGroup} {C : WilsonFamily g}

def wordEnergy (T : Hierarchy C) (w : List (T.labels.carrier × YangMills.TestFunction)) :
    FiniteMeasure ℝ :=
  ⟨(T.theory.energyMomentum.diagonal (T.theory.fields.vector w).1).map time, inferInstance⟩

private theorem wordEnergy_apply (T : Hierarchy C)
    (w : List (T.labels.carrier × YangMills.TestFunction)) (m : ℝ) :
    (wordEnergy T w : Measure ℝ) (Ioo 0 m) =
      T.theory.energyMomentum.diagonal (T.theory.fields.vector w).1
        {p | 0 < time p ∧ time p < m} := by
  exact Measure.map_apply
    (PiLp.continuous_apply 2 (fun _ : Axis => ℝ) timeAxis).measurable measurableSet_Ioo

/-- Once each physical energy marginal converges weakly to the selected
word of the same reconstructed theory, its full spectral projection vanishes
exactly when each compact interior window has vanishing word mass. -/
theorem band_iff_interior_windows (T : Hierarchy C) (R : T.Reconstructed) (m : ℝ)
    (ν : List (T.labels.carrier × YangMills.TestFunction) → ι → FiniteMeasure ℝ)
    (identify : ∀ w, Tendsto (ν w) l (𝓝 (wordEnergy T w))) :
    T.theory.energyMomentum.projection {p | 0 < time p ∧ time p < m} = 0 ↔
      ∀ (w : List (T.labels.carrier × YangMills.TestFunction)) (a b : ℝ),
        0 < a → a ≤ b → b < m →
        Tendsto (fun i => (ν w i : Measure ℝ) (Icc a b)) l (𝓝 0) := by
  rw [YangMillsInfrared.band_iff_word_contractions T R m]
  constructor
  · intro hs w
    apply (null_iff_interior_windows (identify w) m).mp
    rw [wordEnergy_apply]
    exact YangMillsInfrared.band_null_of_contraction _ m (hs w)
  · intro hs w n
    apply YangMillsInfrared.contraction_of_band_null
    rw [← wordEnergy_apply]
    exact (null_iff_interior_windows (identify w) m).mpr (hs w)

end
end YangMillsInteriorWindows
#print axioms YangMillsInteriorWindows.null_iff_interior_windows
#print axioms YangMillsInteriorWindows.band_iff_interior_windows
