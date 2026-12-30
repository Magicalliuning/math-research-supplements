import Extensions7X0
import Extensions7X1
import Extensions7X2
import Extensions7X3

namespace V13.Registry

set_option maxHeartbeats 2000000
set_option maxRecDepth 9000

theorem not6_0 (h : pending) : reject t6_0 := by
  apply step _ (by decide)
  intro a
  fin_cases a
  · exact transfer (q:=t7_0) ![0,1,2,3,4,5,6] (by decide +kernel) (not7_0 h)
  · exact transfer (q:=t7_1) ![0,2,3,4,5,1,6] (by decide +kernel) (not7_1 h)
  · exact transfer (q:=t7_1) ![0,1,3,4,5,2,6] (by decide +kernel) (not7_1 h)
  · exact transfer (q:=t7_1) ![0,1,2,4,5,3,6] (by decide +kernel) (not7_1 h)
  · exact transfer (q:=t7_1) ![0,1,2,3,5,4,6] (by decide +kernel) (not7_1 h)
  · exact transfer (q:=t7_1) ![0,1,2,3,4,5,6] (by decide +kernel) (not7_1 h)

theorem not6_1 (h : pending) : reject t6_1 := by
  apply step _ (by decide)
  intro a
  fin_cases a
  · exact transfer (q:=t7_1) ![0,1,2,3,6,4,5] (by decide +kernel) (not7_1 h)
  · exact transfer (q:=t7_4) ![0,2,3,1,6,4,5] (by decide +kernel) (not7_4 h)
  · exact transfer (q:=t7_4) ![0,1,3,2,6,4,5] (by decide +kernel) (not7_4 h)
  · exact transfer (q:=t7_4) ![0,1,2,3,6,4,5] (by decide +kernel) (not7_4 h)
  · exact transfer (q:=t7_2) ![0,1,2,3,4,5,6] (by decide +kernel) (not7_2 h)
  · exact transfer (q:=t7_3) ![0,1,2,3,4,5,6] (by decide +kernel) (not7_3 h)

theorem not6_2 (h : pending) : reject t6_2 := by
  apply step _ (by decide)
  intro a
  fin_cases a
  · exact transfer (q:=t7_2) ![0,1,2,6,3,4,5] (by decide +kernel) (not7_2 h)
  · exact transfer (q:=t7_9) ![0,2,1,6,3,4,5] (by decide +kernel) (not7_9 h)
  · exact transfer (q:=t7_9) ![0,1,2,6,3,4,5] (by decide +kernel) (not7_9 h)
  · exact transfer (q:=t7_5) ![0,1,2,3,4,5,6] (by decide +kernel) (not7_5 h)
  · exact transfer (q:=t7_6) ![0,1,2,3,5,4,6] (by decide +kernel) (not7_6 h)
  · exact transfer (q:=t7_6) ![0,1,2,3,4,5,6] (by decide +kernel) (not7_6 h)

theorem not6_3 (h : pending) : reject t6_3 := by
  apply step _ (by decide)
  intro a
  fin_cases a
  · exact transfer (q:=t7_3) ![0,1,2,6,3,4,5] (by decide +kernel) (not7_3 h)
  · exact transfer (q:=t7_10) ![0,2,1,6,3,4,5] (by decide +kernel) (not7_10 h)
  · exact transfer (q:=t7_10) ![0,1,2,6,3,4,5] (by decide +kernel) (not7_10 h)
  · exact transfer (q:=t7_6) ![0,1,2,3,6,4,5] (by decide +kernel) (not7_6 h)
  · exact transfer (q:=t7_7) ![0,1,2,3,4,5,6] (by decide +kernel) (not7_7 h)
  · exact transfer (q:=t7_8) ![0,1,2,3,4,5,6] (by decide +kernel) (not7_8 h)

theorem not6_4 (h : pending) : reject t6_4 := by
  apply step _ (by decide)
  intro a
  fin_cases a
  · exact transfer (q:=t7_4) ![0,1,6,2,3,4,5] (by decide +kernel) (not7_4 h)
  · exact transfer (q:=t7_20) ![0,1,6,2,3,4,5] (by decide +kernel) (not7_20 h)
  · exact transfer (q:=t7_9) ![0,1,4,5,2,3,6] (by decide +kernel) (not7_9 h)
  · exact transfer (q:=t7_10) ![0,1,4,5,2,3,6] (by decide +kernel) (not7_10 h)
  · exact transfer (q:=t7_9) ![0,1,2,3,4,5,6] (by decide +kernel) (not7_9 h)
  · exact transfer (q:=t7_10) ![0,1,2,3,4,5,6] (by decide +kernel) (not7_10 h)

theorem not6_5 (h : pending) : reject t6_5 := by
  apply step _ (by decide)
  intro a
  fin_cases a
  · exact transfer (q:=t7_5) ![0,1,6,2,3,4,5] (by decide +kernel) (not7_5 h)
  · exact transfer (q:=t7_21) ![0,1,6,2,3,4,5] (by decide +kernel) (not7_21 h)
  · exact transfer (q:=t7_11) ![0,1,2,3,4,5,6] (by decide +kernel) (not7_11 h)
  · exact transfer (q:=t7_12) ![0,1,2,4,5,3,6] (by decide +kernel) (not7_12 h)
  · exact transfer (q:=t7_12) ![0,1,2,3,5,4,6] (by decide +kernel) (not7_12 h)
  · exact transfer (q:=t7_12) ![0,1,2,3,4,5,6] (by decide +kernel) (not7_12 h)

theorem not6_6 (h : pending) : reject t6_6 := by
  apply step _ (by decide)
  intro a
  fin_cases a
  · exact transfer (q:=t7_6) ![0,1,6,2,3,4,5] (by decide +kernel) (not7_6 h)
  · exact transfer (q:=t7_22) ![0,1,6,2,3,4,5] (by decide +kernel) (not7_22 h)
  · exact transfer (q:=t7_12) ![0,1,2,3,6,4,5] (by decide +kernel) (not7_12 h)
  · exact transfer (q:=t7_15) ![0,1,2,3,6,4,5] (by decide +kernel) (not7_15 h)
  · exact transfer (q:=t7_13) ![0,1,2,3,4,5,6] (by decide +kernel) (not7_13 h)
  · exact transfer (q:=t7_14) ![0,1,2,3,4,5,6] (by decide +kernel) (not7_14 h)

theorem not6_7 (h : pending) : reject t6_7 := by
  apply step _ (by decide)
  intro a
  fin_cases a
  · exact transfer (q:=t7_7) ![0,1,6,2,3,4,5] (by decide +kernel) (not7_7 h)
  · exact transfer (q:=t7_23) ![0,1,6,2,3,4,5] (by decide +kernel) (not7_23 h)
  · exact transfer (q:=t7_13) ![0,1,2,6,3,4,5] (by decide +kernel) (not7_13 h)
  · exact transfer (q:=t7_16) ![0,1,2,3,4,5,6] (by decide +kernel) (not7_16 h)
  · exact transfer (q:=t7_17) ![0,1,2,3,5,4,6] (by decide +kernel) (not7_17 h)
  · exact transfer (q:=t7_17) ![0,1,2,3,4,5,6] (by decide +kernel) (not7_17 h)

theorem not6_8 (h : pending) : reject t6_8 := by
  apply step _ (by decide)
  intro a
  fin_cases a
  · exact transfer (q:=t7_8) ![0,1,6,2,3,4,5] (by decide +kernel) (not7_8 h)
  · exact transfer (q:=t7_24) ![0,1,6,2,3,4,5] (by decide +kernel) (not7_24 h)
  · exact transfer (q:=t7_14) ![0,1,2,6,3,4,5] (by decide +kernel) (not7_14 h)
  · exact transfer (q:=t7_17) ![0,1,2,3,6,4,5] (by decide +kernel) (not7_17 h)
  · exact transfer (q:=t7_18) ![0,1,2,3,4,5,6] (by decide +kernel) (not7_18 h)
  · exact transfer (q:=t7_19) ![0,1,2,3,4,5,6] (by decide +kernel) (not7_19 h)

theorem not6_9 (h : pending) : reject t6_9 := by
  apply step _ (by decide)
  intro a
  fin_cases a
  · exact transfer (q:=t7_9) ![0,6,1,2,3,4,5] (by decide +kernel) (not7_9 h)
  · exact transfer (q:=t7_25) ![0,1,2,6,3,4,5] (by decide +kernel) (not7_25 h)
  · exact transfer (q:=t7_26) ![0,3,4,5,1,2,6] (by decide +kernel) (not7_26 h)
  · exact transfer (q:=t7_21) ![0,1,2,3,4,5,6] (by decide +kernel) (not7_21 h)
  · exact transfer (q:=t7_22) ![0,1,2,3,5,4,6] (by decide +kernel) (not7_22 h)
  · exact transfer (q:=t7_22) ![0,1,2,3,4,5,6] (by decide +kernel) (not7_22 h)

theorem not6_10 (h : pending) : reject t6_10 := by
  apply step _ (by decide)
  intro a
  fin_cases a
  · exact transfer (q:=t7_10) ![0,6,1,2,3,4,5] (by decide +kernel) (not7_10 h)
  · exact transfer (q:=t7_26) ![0,1,2,6,3,4,5] (by decide +kernel) (not7_26 h)
  · exact transfer (q:=t7_36) ![0,1,2,6,3,4,5] (by decide +kernel) (not7_36 h)
  · exact transfer (q:=t7_22) ![0,1,2,3,6,4,5] (by decide +kernel) (not7_22 h)
  · exact transfer (q:=t7_23) ![0,1,2,3,4,5,6] (by decide +kernel) (not7_23 h)
  · exact transfer (q:=t7_24) ![0,1,2,3,4,5,6] (by decide +kernel) (not7_24 h)

theorem not6_11 (h : pending) : reject t6_11 := by
  apply step _ (by decide)
  intro a
  fin_cases a
  · exact transfer (q:=t7_11) ![0,6,1,2,3,4,5] (by decide +kernel) (not7_11 h)
  · exact transfer (q:=t7_27) ![0,1,2,3,4,5,6] (by decide +kernel) (not7_27 h)
  · exact transfer (q:=t7_28) ![0,1,3,4,5,2,6] (by decide +kernel) (not7_28 h)
  · exact transfer (q:=t7_28) ![0,1,2,4,5,3,6] (by decide +kernel) (not7_28 h)
  · exact transfer (q:=t7_28) ![0,1,2,3,5,4,6] (by decide +kernel) (not7_28 h)
  · exact transfer (q:=t7_28) ![0,1,2,3,4,5,6] (by decide +kernel) (not7_28 h)

theorem not6_12 (h : pending) : reject t6_12 := by
  apply step _ (by decide)
  intro a
  fin_cases a
  · exact transfer (q:=t7_12) ![0,6,1,2,3,4,5] (by decide +kernel) (not7_12 h)
  · exact transfer (q:=t7_28) ![0,1,2,3,6,4,5] (by decide +kernel) (not7_28 h)
  · exact transfer (q:=t7_31) ![0,1,3,2,6,4,5] (by decide +kernel) (not7_31 h)
  · exact transfer (q:=t7_31) ![0,1,2,3,6,4,5] (by decide +kernel) (not7_31 h)
  · exact transfer (q:=t7_29) ![0,1,2,3,4,5,6] (by decide +kernel) (not7_29 h)
  · exact transfer (q:=t7_30) ![0,1,2,3,4,5,6] (by decide +kernel) (not7_30 h)

theorem not6_13 (h : pending) : reject t6_13 := by
  apply step _ (by decide)
  intro a
  fin_cases a
  · exact transfer (q:=t7_13) ![0,6,1,2,3,4,5] (by decide +kernel) (not7_13 h)
  · exact transfer (q:=t7_29) ![0,1,2,6,3,4,5] (by decide +kernel) (not7_29 h)
  · exact transfer (q:=t7_37) ![0,1,2,6,3,4,5] (by decide +kernel) (not7_37 h)
  · exact transfer (q:=t7_32) ![0,1,2,3,4,5,6] (by decide +kernel) (not7_32 h)
  · exact transfer (q:=t7_33) ![0,1,2,3,5,4,6] (by decide +kernel) (not7_33 h)
  · exact transfer (q:=t7_33) ![0,1,2,3,4,5,6] (by decide +kernel) (not7_33 h)

end V13.Registry
