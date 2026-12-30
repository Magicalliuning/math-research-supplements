import Extensions3X0

namespace V13.Registry

set_option maxHeartbeats 2000000
set_option maxRecDepth 9000

theorem not2_0 (h : pending) : reject t2_0 := by
  apply step _ (by decide)
  intro a
  fin_cases a
  · exact transfer (q:=t3_0) ![0,1,2] (by decide +kernel) (not3_0 h)
  · exact transfer (q:=t3_1) ![0,1,2] (by decide +kernel) (not3_1 h)

end V13.Registry
