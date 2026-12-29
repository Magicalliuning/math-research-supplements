import Extensions2X0

namespace V13.Registry

set_option maxHeartbeats 2000000
set_option maxRecDepth 9000

theorem not1_0 (h : pending) : reject t1_0 := by
  apply step _ (by decide)
  intro a
  fin_cases a
  · exact transfer (q:=t2_0) ![0,1] (by decide +kernel) (not2_0 h)

end V13.Registry
