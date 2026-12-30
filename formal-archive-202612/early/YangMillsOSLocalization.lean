import YangMillsOrderedHeat

/-! Test a reconstructed theory on localized OS vectors. The phase average
is taken before the ordered Wilson limits are used to bound its difference.
The assumption about long times concerns the actual two finite readings. -/
namespace YangMillsOSLocalization
open OMA.S_wpc_yang_mills_existence_and_mass_gap
open OMA.S_wpc_yang_mills_existence_and_mass_gap.YangMills
open MeasureTheory Filter Set YangMillsPhaseInfrared YangMillsOrderedHeat
open scoped Topology
noncomputable section

/-- Probability smears supported in shrinking neighborhoods recover a
continuous Hilbert-valued plant in norm. The probability can vary with k. -/
theorem smear_tendsto {X V : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    (v : X → V) (x : X) (h : ContinuousAt v x)
    (ν : ℕ → Measure X) [∀ k, IsProbabilityMeasure (ν k)]
    (hv : ∀ k, Integrable v (ν k))
    (shrink : ∀ U ∈ 𝓝 x, ∀ᶠ k : ℕ in atTop, ∀ᵐ y ∂ν k, y ∈ U) :
    Tendsto (fun k => ∫ y, v y ∂ν k) atTop (𝓝 (v x)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have U := h.preimage_mem_nhds (Metric.ball_mem_nhds (v x) (half_pos hε))
  filter_upwards [shrink _ U] with k hk
  have eq : (∫ _y : X, v x ∂ν k) = v x := by simp
  rw [dist_eq_norm, ← eq, ← integral_sub (hv k) (integrable_const _)]
  apply lt_of_le_of_lt _ (half_lt_self hε)
  have bd := norm_integral_le_of_norm_le_const (μ := ν k) (f := fun y => v y - v x)
    (C := ε/2) (hk.mono fun y hy => le_of_lt (show ‖v y - v x‖ < ε/2 by simpa only [Set.mem_preimage, Metric.mem_ball, dist_eq_norm] using hy))
  simpa using bd

/-- A bounded map annihilating all the local averages annihilates the
entire chamber as soon as the unsmeared generators have dense span. -/
theorem zero_of_total_limits {K : HilbertSpace} {ι : Type*}
    (v : ι → K.carrier) (hd : Dense (Submodule.span ℂ (range v) : Set K.carrier))
    (z : ι → ℕ → K.carrier) (hz : ∀ i, Tendsto (z i) atTop (𝓝 (v i)))
    (Q : K.carrier →L[ℂ] K.carrier) (hQ : ∀ i k, Q (z i k) = 0) : Q = 0 := by
  have hker : Submodule.span ℂ (range v) ≤ Q.ker := by
    rw [Submodule.span_le]
    rintro _ ⟨i,rfl⟩
    exact Q.isClosed_ker.mem_of_tendsto (hz i) (Eventually.of_forall (hQ i))
  ext x
  exact closure_minimal (show (Submodule.span ℂ (range v) : Set K.carrier) ⊆ Q.ker from hker)
    Q.isClosed_ker (hd x)

/-- The physical attachment need only be injective on physical vectors. -/
theorem pullback_zero {H K : HilbertSpace}
    (J : H.carrier →L[ℂ] K.carrier) (hj : Function.Injective J)
    (P : H.carrier →L[ℂ] H.carrier) (Q : K.carrier →L[ℂ] K.carrier)
    (intertwines : ∀ x, J (P x) = Q (J x)) (hq : Q = 0) : P = 0 := by
  ext x
  apply hj
  simpa [hq] using intertwines x

private theorem diagonal_zero_apply {K : HilbertSpace} (E : EnergyMomentumMeasure K)
    (B : Set Spacetime) (hB : MeasurableSet B) (z : K.carrier) (h : E.diagonal z B = 0) :
    E.projection B z = 0 := by
  let Q := E.projection B
  have hi := E.intersection hB hB
  rw [Set.inter_self] at hi
  have hid : Q (Q z) = Q z := DFunLike.congr_fun hi z
  have eq := Q.adjoint_inner_left (Q z) z
  rw [show Q.adjoint = Q from E.selfAdjoint hB,hid,← E.diagonalIdentity hB] at eq
  apply (inner_self_eq_zero (𝕜 := ℂ)).mp
  simpa only [Measure.real,h,ENNReal.toReal_zero,Complex.ofReal_zero] using eq

/-- Each mollifier and generator may have its own amplitude and sparse
sequence of long times. No finite-volume spectral representation is assumed. -/
theorem band_of_localized_wilson {g : GaugeGroup} {C : WilsonFamily g} {order : ℕ → ℕ}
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
    (estimate : ∀ j k, ∃ B : ℝ, ∃ᶠ n : ℕ in atTop, ∀ᶠ b in cutoffs,
      (Real.exp m)^n * ((A j k n).finiteReading b.2 (order b.1) -
        (A j k (n+1)).finiteReading b.2 (order b.1)) ≤ B) :
    T.theory.energyMomentum.projection {p | 0 < time p ∧ time p < m} = 0 := by
  let : IsProbabilityMeasure T.phaseMeasure := P.reconstruction.normalized
  let : T.phaseMeasure.IsOpenPosMeasure := P.reconstruction.fullSupport
  let : cutoffs.NeBot := ⟨fun h => by
    have hf : ∀ᶠ _b in cutoffs, False := h.symm ▸ (by simp)
    obtain ⟨_,hh⟩ := (eventually_curry_iff.mp hf).exists
    exact hh.exists.elim fun _ => id⟩
  have ht : Measurable time := (PiLp.continuous_apply 2 (fun _ : Axis => ℝ) timeAxis).measurable
  apply pullback_zero J hj _ _ links
  apply zero_of_total_limits v hd z hz
  intro j k
  apply diagonal_zero_apply _ _ ((measurableSet_lt measurable_const ht).inter
    (measurableSet_lt ht measurable_const))
  rw [← sel j k]
  apply band_null_of_phase_average T.phaseMeasure (M j k) m (hc j k) _ T.selected
  obtain ⟨B,hB⟩ := estimate j k
  refine ⟨B,hB.mono ?_⟩
  intro n hn
  rw [← reads j k n, ← reads j k (n+1)]
  exact le_of_tendsto (tendsto_const_nhds.mul
    ((probe_limit P (A j k n)).sub (probe_limit P (A j k (n+1))))) hn

end
end YangMillsOSLocalization
