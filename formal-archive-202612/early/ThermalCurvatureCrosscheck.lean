import YangMillsCurvatureBracket

namespace YangMillsThermalResponse
open YangMillsCurvatureBracket

/-- At temporal coupling two the rotationally averaged original-period
curvature is strictly negative, even though the maximal low-momentum
plaquette branch has strictly positive relative curvature. -/
theorem trace_price_two :
    (upper 2).1 ≤ 1019/1000 ∧ 1072/1000 ≤ (lower 2).2.1 ∧
    (upper 2).2.2 ≤ 1155/1000 := by decide +kernel

theorem trace_negative_two {tA t0 tS : ℝ}
    (ha : tA ≤ 1019/1000) (hb : 1072/1000 ≤ t0) (hs : tS ≤ 1155/1000) :
    (tA-2*t0+12*(tS-t0))/4 < -(3/100:ℝ) := by linarith

#print axioms trace_price_two
#print axioms trace_negative_two
end YangMillsThermalResponse
