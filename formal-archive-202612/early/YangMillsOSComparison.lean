import YangMillsOSRatio

namespace YangMillsOSComparison
open OMA.S_wpc_yang_mills_existence_and_mass_gap
open OMA.S_wpc_yang_mills_existence_and_mass_gap.YangMills
open MeasureTheory Filter Set YangMillsPhaseInfrared YangMillsOrderedHeat YangMillsOSLocalization YangMillsOSRatio
open scoped Topology
noncomputable section

/-- Compare three genuine readings for each fixed localizing test, at
cofinally many physical shifts, and take the prescribed continuum limits. -/
theorem band_of_ratio {g : GaugeGroup} {C : WilsonFamily g} {order : ℕ → ℕ}
    (T : Hierarchy C) (P : T.Properties order) (m : ℝ)
    {K : HilbertSpace} (E : EnergyMomentumMeasure K)
    (J : T.H.carrier →L[ℂ] K.carrier) (hj : Function.Injective J)
    (links : ∀ x, J (T.theory.energyMomentum.projection {p | 0 < time p ∧ time p < m} x) =
      E.projection {p | 0 < time p ∧ time p < m} (J x))
    {ι : Type*} (v : ι → K.carrier) (hd : Dense (Submodule.span ℂ (range v) : Set K.carrier))
    (z : ι → ℕ → K.carrier) (hz : ∀ i, Tendsto (z i) atTop (𝓝 (v i)))
    (M : ι → ℕ → T.Character → Measure Spacetime) [∀ j k i, IsFiniteMeasure (M j k i)]
    (sel : ∀ j k, M j k T.selected = E.diagonal (z j k))
    (hc : ∀ j k n, Continuous (fun i => heat (M j k i) n))
    (A : ι → ℕ → ℕ → WilsonProbe C)
    (reads : ∀ j k n, (A j k n).limitReading T = ∫ i, heat (M j k i) n ∂T.phaseMeasure)
    (cmp : ∀ j k, ∃ᶠ n : ℕ in atTop, ∀ ε : ℝ, 0 < ε →
      ∃ᶠ b in cutoffs, finiteDefect (A j k) order m n b ≤ ε) :
    T.theory.energyMomentum.projection {p | 0 < time p ∧ time p < m} = 0 := by
  apply band_of_localized_wilson T P m E J hj links v hd z hz M sel hc A reads
  exact fun j k => bound_of_cofinal_comparison P (A j k) (M j k) m (hc j k) (reads j k) (cmp j k)

/-- If the selected spectrum enters this band, a single fixed smearing
violates the proposed ratio at every sufficiently late physical time, on an
eventual set of cutoffs. The cutoff threshold can depend on that time. -/
theorem persistent_witness {g : GaugeGroup} {C : WilsonFamily g} {order : ℕ → ℕ}
    (T : Hierarchy C) (P : T.Properties order) (m : ℝ)
    {K : HilbertSpace} (E : EnergyMomentumMeasure K)
    (J : T.H.carrier →L[ℂ] K.carrier) (hj : Function.Injective J)
    (links : ∀ x, J (T.theory.energyMomentum.projection {p | 0 < time p ∧ time p < m} x) =
      E.projection {p | 0 < time p ∧ time p < m} (J x))
    {ι : Type*} (v : ι → K.carrier) (hd : Dense (Submodule.span ℂ (range v) : Set K.carrier))
    (z : ι → ℕ → K.carrier) (hz : ∀ i, Tendsto (z i) atTop (𝓝 (v i)))
    (M : ι → ℕ → T.Character → Measure Spacetime) [∀ j k i, IsFiniteMeasure (M j k i)]
    (sel : ∀ j k, M j k T.selected = E.diagonal (z j k))
    (hc : ∀ j k n, Continuous (fun i => heat (M j k i) n))
    (A : ι → ℕ → ℕ → WilsonProbe C)
    (reads : ∀ j k n, (A j k n).limitReading T = ∫ i, heat (M j k i) n ∂T.phaseMeasure)
    (nonempty : T.theory.energyMomentum.projection {p | 0 < time p ∧ time p < m} ≠ 0) :
    ∃ j k, ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n : ℕ in atTop, ∀ᶠ b in cutoffs,
      δ < (Real.exp m)^n * finiteDefect (A j k) order m n b := by
  by_contra h
  apply nonempty
  apply band_of_localized_wilson T P m E J hj links v hd z hz M sel hc A reads
  intro j k
  rcases finite_alternative P (A j k) (M j k) m (hc j k) (reads j k) with ⟨B,hB⟩ | hD
  · exact ⟨B,Frequently.of_forall hB⟩
  · exact False.elim (h ⟨j,k,hD⟩)

end
end YangMillsOSComparison
