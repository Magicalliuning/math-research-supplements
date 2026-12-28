import YangMillsWilsonTaylor
import YangMillsTaylorReading
import YangMillsTaylorFisher
import YangMillsWilsonPressureStep
import YangMillsTorusPivots
import YangMillsTaylorTransfer
import YangMillsFiniteShift

open OMA.S_wpc_yang_mills_existence_and_mass_gap.YangMills
open YangMillsWilsonTaylor YangMillsWilsonLink MeasureTheory
noncomputable section
example {g : GaugeGroup} {l : ℕ+} (C : WilsonFamily g) (K : ℕ) {β ε : ℝ} (hb : 0 ≤ β)
    (budget : Fintype.card (Face l) * (Real.exp (2*β)/2^K) ≤ ε) (he : ε < 1)
    {F : Configuration g l → ℝ} (hF : Continuous F) :
    |readTaylor C K β F - ∫ U, F U ∂wilsonLaw g l β C.haar| ≤
      ε/(1-ε)*∫ U, |F U| ∂wilsonLaw g l β C.haar := reading_error C K hb budget he hF

open OMA.S_wpc_yang_mills_existence_and_mass_gap
example {H : HilbertSpace} {L : FieldLabels} (T : WightmanTheory H L) (w : T.W0)
    {m : ℝ} (hm : 0 < m) (bound : ∀ v,
      (∫ p, Real.exp (-time p)*(1-Real.cos (p 0)) ∂T.energyMomentum.diagonal v) ≤
        Real.exp (-Real.sqrt ((Real.pi/2)^2+m^2))*‖v‖^2) :
    T.energyMomentum.projection {p | 0 < time p ∧ time p < m} = 0 :=
  YangMillsFiniteShift.band_of_gram T w hm bound
end

-- Executable incidence checks on original positive-direction periodic edge labels.
#eval [2,3,4,6,8].map fun L => (L,YangMillsTorusPivots.certificate L)

#print axioms YangMillsWilsonTaylor.tail
#print axioms YangMillsWilsonTaylor.keep_bounds
#print axioms YangMillsWilsonTaylor.product_loss
#print axioms YangMillsWilsonTaylor.periodic_loss
#print axioms YangMillsWilsonTaylor.actual_weights
#print axioms YangMillsWilsonTaylor.retention_cont
#print axioms YangMillsWilsonTaylor.reading_error
#print axioms YangMillsWilsonPressureStep.exponential_reading
#print axioms YangMillsWilsonPressureStep.pressure_face
#print axioms YangMillsWilsonPressureStep.tree_stack_difference
#print axioms YangMillsTorusPivots.rank_step
#print axioms YangMillsTaylorFisher.radial_laplacian
#print axioms YangMillsTaylorFisher.log_mixture
#print axioms YangMillsTaylorFisher.face_floor
#print axioms YangMillsTaylorFisher.hardy_budget
#print axioms YangMillsTaylorFisher.separation
#print axioms YangMillsTaylorTransfer.relative_norm
#print axioms YangMillsTaylorTransfer.normalize
#print axioms YangMillsTaylorTransfer.telescoping
#print axioms YangMillsTaylorTransfer.shifted_error
#print axioms YangMillsFiniteShift.band_of_gram
