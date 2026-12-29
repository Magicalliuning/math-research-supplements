import Extensions5X0

namespace V13.Registry

set_option maxHeartbeats 2000000
set_option maxRecDepth 9000

theorem not4_0 (h : pending) : reject t4_0 := by
  apply step _ (by decide)
  intro a
  fin_cases a
  · exact transfer (q:=t5_0) ![0,1,2,3,4] (by decide +kernel) (not5_0 h)
  · exact transfer (q:=t5_1) ![0,2,3,1,4] (by decide +kernel) (not5_1 h)
  · exact transfer (q:=t5_1) ![0,1,3,2,4] (by decide +kernel) (not5_1 h)
  · exact transfer (q:=t5_1) ![0,1,2,3,4] (by decide +kernel) (not5_1 h)

theorem not4_1 (h : pending) : reject t4_1 := by
  apply step _ (by decide)
  intro a
  fin_cases a
  · exact transfer (q:=t5_1) ![0,1,4,2,3] (by decide +kernel) (not5_1 h)
  · exact transfer (q:=t5_4) ![0,1,4,2,3] (by decide +kernel) (not5_4 h)
  · exact transfer (q:=t5_2) ![0,1,2,3,4] (by decide +kernel) (not5_2 h)
  · exact transfer (q:=t5_3) ![0,1,2,3,4] (by decide +kernel) (not5_3 h)

theorem not4_2 (h : pending) : reject t4_2 := by
  apply step _ (by decide)
  intro a
  fin_cases a
  · exact transfer (q:=t5_2) ![0,4,1,2,3] (by decide +kernel) (not5_2 h)
  · exact transfer (q:=t5_5) ![0,1,2,3,4] (by decide +kernel) (not5_5 h)
  · exact transfer (q:=t5_6) ![0,1,3,2,4] (by decide +kernel) (not5_6 h)
  · exact transfer (q:=t5_6) ![0,1,2,3,4] (by decide +kernel) (not5_6 h)

theorem not4_3 (h : pending) : reject t4_3 := by
  apply step _ (by decide)
  intro a
  fin_cases a
  · exact transfer (q:=t5_3) ![0,4,1,2,3] (by decide +kernel) (not5_3 h)
  · exact transfer (q:=t5_6) ![0,1,4,2,3] (by decide +kernel) (not5_6 h)
  · exact transfer (q:=t5_7) ![0,1,2,3,4] (by decide +kernel) (not5_7 h)
  · exact transfer (q:=t5_8) ![0,1,2,3,4] (by decide +kernel) (not5_8 h)

end V13.Registry
