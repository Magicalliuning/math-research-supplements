import YangMillsNonvacuum
import YangMillsMassThreshold

namespace YangMillsSelectedGradient
open OMA.S_wpc_yang_mills_existence_and_mass_gap

open OMA.S_wpc_yang_mills_existence_and_mass_gap.YangMills
open MeasureTheory Set YangMillsDampedGradient

variable {g : GaugeGroup} {C : WilsonFamily g}

theorem selected_iff (T : Hierarchy C) (R : T.Reconstructed) (tr : T.TraceTest)
    (waves : YangMillsNonvacuum.TwoPointMultilinear T) :
    PositiveFiniteMassGap T.theory ↔ ∃ c ∈ Ico (0:ℝ) 1,
      ∀ v, (∫ p, (weight p)^2 ∂T.theory.energyMomentum.diagonal v) ≤
        (c*Real.exp (-1))^2 * ‖v‖^2 :=
  (YangMillsNonvacuum.gap_iff_empty_band T R tr waves).trans (gap_iff_gram T.theory R.wightman.w0)

end YangMillsSelectedGradient
