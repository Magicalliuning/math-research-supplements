import Extensions4X0

namespace V13.Registry

set_option maxHeartbeats 2000000
set_option maxRecDepth 9000

theorem not3_0 (h : pending) : reject t3_0 := by
  apply step _ (by decide)
  intro a
  fin_cases a
  · exact transfer (q:=t4_0) ![0,1,2,3] (by decide +kernel) (not4_0 h)
  · exact transfer (q:=t4_1) ![0,2,1,3] (by decide +kernel) (not4_1 h)
  · exact transfer (q:=t4_1) ![0,1,2,3] (by decide +kernel) (not4_1 h)

theorem not3_1 (h : pending) : reject t3_1 := by
  apply step _ (by decide)
  intro a
  fin_cases a
  · exact transfer (q:=t4_1) ![0,3,1,2] (by decide +kernel) (not4_1 h)
  · exact transfer (q:=t4_2) ![0,1,2,3] (by decide +kernel) (not4_2 h)
  · exact transfer (q:=t4_3) ![0,1,2,3] (by decide +kernel) (not4_3 h)

end V13.Registry
