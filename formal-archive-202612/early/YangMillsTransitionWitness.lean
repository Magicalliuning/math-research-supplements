import YangMillsOrientedTransitions
import YangMillsOrientedDefect

namespace YangMillsTransitionWitness
open YangMillsOSRatio YangMillsOrientedTransitions YangMillsOrientedDefect
open MeasureTheory Set
noncomputable section

/-- A finite-circle three-time observation in a single operator ordering
quantifies forward low transition weight, without identifying the two
operator orderings and without subtracting the zero-energy sector. -/
theorem gibbs_window {I : Type*} [Countable I] (E : I → ℝ) (B : I → I → ℂ)
    (bL Z : ℝ) (hz : 0 ≤ Z) (h : Summable (major E B bL Z))
    {s m : ℝ} (hs : 0 ≤ s) (hm : 0 ≤ m) (hL : s+2 ≤ bL) :
    4 * Real.exp m * defect m (spectralTrace E B bL Z s)
      (spectralTrace E B bL Z (s+1)) (spectralTrace E B bL Z (s+2)) ≤
        (Real.exp m - 1)^2 * (spectrum E B bL Z h : Measure ℝ).real (Ioo 0 m) := by
  rw [oriented_trace E B bL Z hz h hs (by linarith),
    oriented_trace E B bL Z hz h (s:=s+1) (by linarith) (by linarith),
    oriented_trace E B bL Z hz h (s:=s+2) (by linarith) hL]
  exact oriented_window _ _ _ hm hs hL

end
end YangMillsTransitionWitness
