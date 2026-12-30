import YangMillsMovingWindow

namespace YangMillsMixedPackets
open MeasureTheory Filter Set
open OMA.S_wpc_yang_mills_existence_and_mass_gap.YangMills
open YangMillsLightfrontWindow
open scoped ENNReal Topology
noncomputable section

/-- A positive signal survives the phase integral when it persists
pointwise on an open set. The starting scale may depend on the phase. -/
theorem mixed_liminf_pos {I : Type*} [TopologicalSpace I] [MeasurableSpace I]
    (π : Measure I) [π.IsOpenPosMeasure] (d : ℕ → I → ℝ≥0∞)
    (hm : ∀ n, Measurable (d n)) {U : Set I} (hop : IsOpen U)
    (hne : U.Nonempty) (signal : ∀ i ∈ U, 0 < liminf (fun n => d n i) atTop) :
    0 < liminf (fun n => ∫⁻ i, d n i ∂π) atTop := by
  apply lt_of_lt_of_le _ (lintegral_liminf_le hm)
  by_contra! zero
  have eq := (lintegral_eq_zero_iff (Measurable.liminf hm)).mp (le_antisymm zero bot_le)
  have sub : U ⊆ {i | ¬ (liminf (fun n => d n i) atTop = 0)} :=
    fun i hi => (signal i hi).ne'
  exact (hop.measure_pos π hne).ne' (measure_mono_null sub (ae_iff.mp eq))

/-- A sparse small unselected reading excludes the band in the specified
phase, even if that phase is a singleton of measure zero. -/
theorem selected_gap_of_mixture {H : HilbertSpace} {L : FieldLabels}
    (T : WightmanTheory H L) (M : ℝ) {I : Type*} [TopologicalSpace I] [MeasurableSpace I]
    (π : Measure I) [π.IsOpenPosMeasure] (selected : I) (d : ℕ → I → ℝ≥0∞)
    (hm : ∀ n, Measurable (d n))
    (detect : T.energyMomentum.projection (band (M/2))≠0 →
      ∃ U : Set I, IsOpen U ∧ selected ∈ U ∧ ∀ i ∈ U, 0 < liminf (fun n => d n i) atTop)
    (small : liminf (fun n => ∫⁻ i, d n i ∂π) atTop = 0) :
    T.energyMomentum.projection (band (M/2))=0 := by
  by_contra h
  obtain ⟨U,hu,hsel,hs⟩ := detect h
  exact (mixed_liminf_pos π d hm hu ⟨selected,hsel⟩ hs).ne' small
end
end YangMillsMixedPackets
