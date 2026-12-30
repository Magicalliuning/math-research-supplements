import Extensions6X0
import Extensions6X1

namespace V13.Registry

set_option maxHeartbeats 2000000
set_option maxRecDepth 9000

theorem not5_0 (h : pending) : reject t5_0 := by
  apply step _ (by decide)
  intro a
  fin_cases a
  · exact transfer (q:=t6_0) ![0,1,2,3,4,5] (by decide +kernel) (not6_0 h)
  · exact transfer (q:=t6_1) ![0,2,3,4,1,5] (by decide +kernel) (not6_1 h)
  · exact transfer (q:=t6_1) ![0,1,3,4,2,5] (by decide +kernel) (not6_1 h)
  · exact transfer (q:=t6_1) ![0,1,2,4,3,5] (by decide +kernel) (not6_1 h)
  · exact transfer (q:=t6_1) ![0,1,2,3,4,5] (by decide +kernel) (not6_1 h)

theorem not5_1 (h : pending) : reject t5_1 := by
  apply step _ (by decide)
  intro a
  fin_cases a
  · exact transfer (q:=t6_1) ![0,1,2,5,3,4] (by decide +kernel) (not6_1 h)
  · exact transfer (q:=t6_4) ![0,2,1,5,3,4] (by decide +kernel) (not6_4 h)
  · exact transfer (q:=t6_4) ![0,1,2,5,3,4] (by decide +kernel) (not6_4 h)
  · exact transfer (q:=t6_2) ![0,1,2,3,4,5] (by decide +kernel) (not6_2 h)
  · exact transfer (q:=t6_3) ![0,1,2,3,4,5] (by decide +kernel) (not6_3 h)

theorem not5_2 (h : pending) : reject t5_2 := by
  apply step _ (by decide)
  intro a
  fin_cases a
  · exact transfer (q:=t6_2) ![0,1,5,2,3,4] (by decide +kernel) (not6_2 h)
  · exact transfer (q:=t6_9) ![0,1,5,2,3,4] (by decide +kernel) (not6_9 h)
  · exact transfer (q:=t6_5) ![0,1,2,3,4,5] (by decide +kernel) (not6_5 h)
  · exact transfer (q:=t6_6) ![0,1,2,4,3,5] (by decide +kernel) (not6_6 h)
  · exact transfer (q:=t6_6) ![0,1,2,3,4,5] (by decide +kernel) (not6_6 h)

theorem not5_3 (h : pending) : reject t5_3 := by
  apply step _ (by decide)
  intro a
  fin_cases a
  · exact transfer (q:=t6_3) ![0,1,5,2,3,4] (by decide +kernel) (not6_3 h)
  · exact transfer (q:=t6_10) ![0,1,5,2,3,4] (by decide +kernel) (not6_10 h)
  · exact transfer (q:=t6_6) ![0,1,2,5,3,4] (by decide +kernel) (not6_6 h)
  · exact transfer (q:=t6_7) ![0,1,2,3,4,5] (by decide +kernel) (not6_7 h)
  · exact transfer (q:=t6_8) ![0,1,2,3,4,5] (by decide +kernel) (not6_8 h)

theorem not5_4 (h : pending) : reject t5_4 := by
  apply step _ (by decide)
  intro a
  fin_cases a
  · exact transfer (q:=t6_4) ![0,5,1,2,3,4] (by decide +kernel) (not6_4 h)
  · exact transfer (q:=t6_9) ![0,3,4,1,2,5] (by decide +kernel) (not6_9 h)
  · exact transfer (q:=t6_10) ![0,3,4,1,2,5] (by decide +kernel) (not6_10 h)
  · exact transfer (q:=t6_9) ![0,1,2,3,4,5] (by decide +kernel) (not6_9 h)
  · exact transfer (q:=t6_10) ![0,1,2,3,4,5] (by decide +kernel) (not6_10 h)

theorem not5_5 (h : pending) : reject t5_5 := by
  apply step _ (by decide)
  intro a
  fin_cases a
  · exact transfer (q:=t6_5) ![0,5,1,2,3,4] (by decide +kernel) (not6_5 h)
  · exact transfer (q:=t6_11) ![0,1,2,3,4,5] (by decide +kernel) (not6_11 h)
  · exact transfer (q:=t6_12) ![0,1,3,4,2,5] (by decide +kernel) (not6_12 h)
  · exact transfer (q:=t6_12) ![0,1,2,4,3,5] (by decide +kernel) (not6_12 h)
  · exact transfer (q:=t6_12) ![0,1,2,3,4,5] (by decide +kernel) (not6_12 h)

theorem not5_6 (h : pending) : reject t5_6 := by
  apply step _ (by decide)
  intro a
  fin_cases a
  · exact transfer (q:=t6_6) ![0,5,1,2,3,4] (by decide +kernel) (not6_6 h)
  · exact transfer (q:=t6_12) ![0,1,2,5,3,4] (by decide +kernel) (not6_12 h)
  · exact transfer (q:=t6_15) ![0,1,2,5,3,4] (by decide +kernel) (not6_15 h)
  · exact transfer (q:=t6_13) ![0,1,2,3,4,5] (by decide +kernel) (not6_13 h)
  · exact transfer (q:=t6_14) ![0,1,2,3,4,5] (by decide +kernel) (not6_14 h)

theorem not5_7 (h : pending) : reject t5_7 := by
  apply step _ (by decide)
  intro a
  fin_cases a
  · exact transfer (q:=t6_7) ![0,5,1,2,3,4] (by decide +kernel) (not6_7 h)
  · exact transfer (q:=t6_13) ![0,1,5,2,3,4] (by decide +kernel) (not6_13 h)
  · exact transfer (q:=t6_16) ![0,1,2,3,4,5] (by decide +kernel) (not6_16 h)
  · exact transfer (q:=t6_17) ![0,1,2,4,3,5] (by decide +kernel) (not6_17 h)
  · exact transfer (q:=t6_17) ![0,1,2,3,4,5] (by decide +kernel) (not6_17 h)

theorem not5_8 (h : pending) : reject t5_8 := by
  apply step _ (by decide)
  intro a
  fin_cases a
  · exact transfer (q:=t6_8) ![0,5,1,2,3,4] (by decide +kernel) (not6_8 h)
  · exact transfer (q:=t6_14) ![0,1,5,2,3,4] (by decide +kernel) (not6_14 h)
  · exact transfer (q:=t6_17) ![0,1,2,5,3,4] (by decide +kernel) (not6_17 h)
  · exact transfer (q:=t6_18) ![0,1,2,3,4,5] (by decide +kernel) (not6_18 h)
  · exact transfer (q:=t6_19) ![0,1,2,3,4,5] (by decide +kernel) (not6_19 h)

end V13.Registry
