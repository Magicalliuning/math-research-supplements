import YangMillsCenterSheet
import YangMillsWilsonDrop
import YangMillsSourceBudget
open OMA.S_wpc_yang_mills_existence_and_mass_gap.YangMills
open YangMillsCenterSheet MeasureTheory
example {g : GaugeGroup} {l : ℕ+} (C : WilsonFamily g) (z : g.image) (hz : z.val.val = -1)
    (a : Links l) {β : ℝ} (hβ : 0 ≤ β) (h : ℝ) (B : Configuration g l → ℝ)
    (hB : ∀ U, B (flip z a U) = B U) (hpos : ∀ U, 0 ≤ B U)
    (hi : Integrable B (wilsonLaw g l β C.haar)) :
    (∫ U, if flux a U ≤ -h then B U else 0 ∂wilsonLaw g l β C.haar) ≤
      Real.exp (-2*β*h) * ∫ U, B U ∂wilsonLaw g l β C.haar :=
  weighted_tail_le C z hz a hβ h B hB hpos hi
#print axioms YangMillsCenterSheet.action_flip
#print axioms YangMillsCenterSheet.flux_flip
#print axioms YangMillsCenterSheet.weighted_tail
#print axioms YangMillsCenterSheet.weighted_tail_le
#print axioms YangMillsWilsonDrop.shear_preserves
#print axioms YangMillsWilsonDrop.gain_tail
#print axioms YangMillsWilsonDrop.shear_gain_tail
#print axioms YangMillsSourceBudget.sublinear_budget
#print axioms YangMillsSourceBudget.vanishing_of_fixed_gain
