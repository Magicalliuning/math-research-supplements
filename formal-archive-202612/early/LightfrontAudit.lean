import YangMillsMaxwellChannel
import YangMillsSelectedGradient
import YangMillsStrictReadings
import YangMillsFiniteShift
import YangMillsPhaseCompression
import YangMillsAngularCap
import YangMillsRGRectangle

open OMA.S_wpc_yang_mills_existence_and_mass_gap
open OMA.S_wpc_yang_mills_existence_and_mass_gap.YangMills
open YangMillsLightfrontWindow YangMillsDampedGradient MeasureTheory Set
noncomputable section

variable {H : HilbertSpace} {L : FieldLabels} (T : WightmanTheory H L) (w : T.W0)

example (m : ℝ) (hm : 0 < m) :
    T.energyMomentum.projection {p | 0 < time p ∧ time p < m} = 0 ↔
    T.energyMomentum.projection {p | 1 < time p+p 0 ∧ time p+p 0 < 3 ∧ |time p-p 0| < m^2/3} = 0 :=
  band_iff_window T w hm

example {m : ℝ} (hm : 0 < m) :
    T.energyMomentum.projection {p | 0 < time p ∧ time p < m} = 0 ↔
    ∀ v, (∫ p, (|p 0| * Real.exp (-time p))^2 ∂T.energyMomentum.diagonal v) ≤
      (Real.sqrt ((1+Real.sqrt (1+4*m^2))/2)*Real.exp (-((1+Real.sqrt (1+4*m^2))/2)))^2*‖v‖^2 :=
  YangMillsMassThreshold.band_iff_sharp_gram T w hm

example (v : H.carrier) (hv : v ≠ 0) :
    (∫ p, (|p 0| * Real.exp (-time p))^2 ∂T.energyMomentum.diagonal v) < Real.exp (-1)^2*‖v‖^2 :=
  YangMillsStrictReadings.individual_strict T w hv

example {g : GaugeGroup} {C : WilsonFamily g} (S : Hierarchy C) (R : S.Reconstructed) (tr : S.TraceTest)
    (waves : YangMillsNonvacuum.TwoPointMultilinear S) :
    PositiveFiniteMassGap S.theory ↔ ∃ c ∈ Ico (0:ℝ) 1, ∀ v,
      (∫ p, (|p 0| * Real.exp (-time p))^2 ∂S.theory.energyMomentum.diagonal v) ≤
      (c*Real.exp (-1))^2*‖v‖^2 :=
  YangMillsSelectedGradient.selected_iff S R tr waves

example {k : ℝ} (hk : k ≠ 0) :
    T.energyMomentum.projection {p | time p+p 0=k} = 0 ∧
    T.energyMomentum.projection {p | time p-p 0=k} = 0 :=
  ⟨YangMillsNullSlices.plus_level_zero T w hk,YangMillsNullSlices.minus_level_zero T w hk⟩

example {m : ℝ} (hm : 0 < m) (bound : ∀ v,
    (∫ p, Real.exp (-time p)*(1-Real.cos (p 0)) ∂T.energyMomentum.diagonal v) ≤
      Real.exp (-Real.sqrt ((Real.pi/2)^2+m^2))*‖v‖^2) :
    T.energyMomentum.projection {p | 0 < time p ∧ time p < m} = 0 :=
  YangMillsFiniteShift.band_of_gram T w hm bound

end

#print axioms YangMillsAngularCap.fraction_le
#print axioms YangMillsAngularCap.sharp
#print axioms YangMillsAxialLorentz.components
#print axioms YangMillsAxialLorentz.spatial_sq
#print axioms YangMillsAxialLorentz.time_nonneg_of_cone
#print axioms YangMillsAxialLorentz.axial_le_time
#print axioms YangMillsAxialLorentz.dual_action
#print axioms YangMillsDampedGradient.ceiling
#print axioms YangMillsDampedGradient.at_energy
#print axioms YangMillsDampedGradient.band_of_deficit
#print axioms YangMillsDampedGradient.transverse_lower
#print axioms YangMillsDampedGradient.gram_iff
#print axioms YangMillsDampedGradient.gap_iff_gram
#print axioms YangMillsFiniteShift.profile_le
#print axioms YangMillsFiniteShift.cone_ceiling
#print axioms YangMillsFiniteShift.band_of_gram
#print axioms YangMillsLightfrontWindow.window_open
#print axioms YangMillsLightfrontWindow.band_open
#print axioms YangMillsLightfrontWindow.in_cone
#print axioms YangMillsLightfrontWindow.stretch_visible
#print axioms YangMillsLightfrontWindow.stretch_plus
#print axioms YangMillsLightfrontWindow.stretch_minus
#print axioms YangMillsLightfrontWindow.band_iff_window
#print axioms YangMillsMassThreshold.band_iff_sharp
#print axioms YangMillsMassThreshold.band_iff_sharp_gram
#print axioms YangMillsMomentumCovariance.commute
#print axioms YangMillsMomentumCovariance.diagonal_map
#print axioms YangMillsMomentumCovariance.zero_iff_null
#print axioms YangMillsMomentumCovariance.open_zero
#print axioms YangMillsMomentumCovariance.push_visible
#print axioms YangMillsNullSlices.plus_level_zero
#print axioms YangMillsNullSlices.minus_level_zero
#print axioms YangMillsPhaseCompression.character_nonneg
#print axioms YangMillsPhaseCompression.compressed_margin
#print axioms YangMillsRGRectangle.remainder_counterexample
#print axioms YangMillsRGRectangle.wedge_bound
#print axioms YangMillsSelectedGradient.selected_iff
#print axioms YangMillsSharpGradient.peak_ge
#print axioms YangMillsSharpGradient.peak_eq
#print axioms YangMillsSharpGradient.envelope
#print axioms YangMillsSpectralCompression.compressed
#print axioms YangMillsSpectralCompression.readings_iff
#print axioms YangMillsSpectralCompression.total_mass
#print axioms YangMillsStrictReadings.ae_strict
#print axioms YangMillsStrictReadings.individual_strict
#print axioms YangMillsRGRectangle.fixed_curve

section Published
open OMA.S_wpc_yang_mills_existence_and_mass_gap.YangMills
open YangMillsLightfrontWindow MeasureTheory
example {H : HilbertSpace} {L : FieldLabels} (T : WightmanTheory H L)
    (w : T.W0) {m : ℝ} (hm : 0 < m) :
    T.energyMomentum.projection (band m) = 0 ↔
    ∀ v, (∫ p, (YangMillsDampedGradient.weight p)^2 ∂T.energyMomentum.diagonal v) ≤
      (YangMillsMassThreshold.threshold m)^2 * ‖v‖^2 :=
  YangMillsMassThreshold.band_iff_sharp_gram T w hm
end Published

#print axioms YangMillsMaxwellChannel.on_shell
#print axioms YangMillsMaxwellChannel.contraction
#print axioms YangMillsMaxwellChannel.normalized_limit
