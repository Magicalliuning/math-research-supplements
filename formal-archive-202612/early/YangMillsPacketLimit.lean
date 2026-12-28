import YangMillsSpectralCompression

namespace YangMillsPacketLimit
open OMA.S_wpc_yang_mills_existence_and_mass_gap.YangMills
open MeasureTheory Filter Set
open scoped Topology
noncomputable section

/-- A normalized family whose positive-time readout vanishes cannot
represent any nonzero vector in this particular physical Hilbert space
under an identification preserving that single heat quadratic form. -/
theorem no_nonzero_heat_limit {H : HilbertSpace} (P : EnergyMomentumMeasure H)
    (v : H.carrier) (τ : ℝ) (x : ℕ → ℝ)
    (intg : Integrable (fun p => Real.exp (-τ*time p)) (P.diagonal v))
    (vanish : Tendsto x atTop (𝓝 0))
    (identify : Tendsto x atTop (𝓝 (∫ p, Real.exp (-τ*time p) ∂(P.diagonal v)))) : v = 0 := by
  have hz := tendsto_nhds_unique identify vanish
  have ha := (integral_eq_zero_iff_of_nonneg_ae
    (ae_of_all (P.diagonal v) fun p => (Real.exp_pos (-τ*time p)).le) intg).mp hz
  have none : ∀ᵐ _ ∂(P.diagonal v), False := ha.mono fun p hp => (Real.exp_pos _).ne' hp
  have null : P.diagonal v univ = 0 := by simpa using ae_iff.mp none
  have mass := YangMillsSpectralCompression.total_mass P v
  rw [Measure.real,null,ENNReal.toReal_zero] at mass
  exact norm_eq_zero.mp (by nlinarith only [mass,norm_nonneg v])

end
end YangMillsPacketLimit
