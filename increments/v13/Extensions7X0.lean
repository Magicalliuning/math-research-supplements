import Extensions8X0
import Extensions8X1
import Extensions8X2
import Extensions8X3
import Extensions8X4
import Extensions8X5
import Extensions8X6
import Extensions8X7
import Extensions8X8

namespace V13.Registry

set_option maxHeartbeats 2000000
set_option maxRecDepth 9000

theorem not7_0 (h : pending) : reject t7_0 := by
  apply step _ (by decide)
  intro a
  fin_cases a
  · exact transfer (q:=t8_0) ![0,1,2,3,4,5,6,7] (by decide +kernel) (not8_0 h)
  · exact transfer (q:=t8_1) ![0,2,3,4,5,6,1,7] (by decide +kernel) (not8_1 h)
  · exact transfer (q:=t8_1) ![0,1,3,4,5,6,2,7] (by decide +kernel) (not8_1 h)
  · exact transfer (q:=t8_1) ![0,1,2,4,5,6,3,7] (by decide +kernel) (not8_1 h)
  · exact transfer (q:=t8_1) ![0,1,2,3,5,6,4,7] (by decide +kernel) (not8_1 h)
  · exact transfer (q:=t8_1) ![0,1,2,3,4,6,5,7] (by decide +kernel) (not8_1 h)
  · exact transfer (q:=t8_1) ![0,1,2,3,4,5,6,7] (by decide +kernel) (not8_1 h)

theorem not7_1 (h : pending) : reject t7_1 := by
  apply step _ (by decide)
  intro a
  fin_cases a
  · exact transfer (q:=t8_1) ![0,1,2,3,4,7,5,6] (by decide +kernel) (not8_1 h)
  · exact transfer (q:=t8_4) ![0,2,3,4,1,7,5,6] (by decide +kernel) (not8_4 h)
  · exact transfer (q:=t8_4) ![0,1,3,4,2,7,5,6] (by decide +kernel) (not8_4 h)
  · exact transfer (q:=t8_4) ![0,1,2,4,3,7,5,6] (by decide +kernel) (not8_4 h)
  · exact transfer (q:=t8_4) ![0,1,2,3,4,7,5,6] (by decide +kernel) (not8_4 h)
  · exact transfer (q:=t8_2) ![0,1,2,3,4,5,6,7] (by decide +kernel) (not8_2 h)
  · exact transfer (q:=t8_3) ![0,1,2,3,4,5,6,7] (by decide +kernel) (not8_3 h)

theorem not7_2 (h : pending) : reject t7_2 := by
  apply step _ (by decide)
  intro a
  fin_cases a
  · exact transfer (q:=t8_2) ![0,1,2,3,7,4,5,6] (by decide +kernel) (not8_2 h)
  · exact transfer (q:=t8_9) ![0,2,3,1,7,4,5,6] (by decide +kernel) (not8_9 h)
  · exact transfer (q:=t8_9) ![0,1,3,2,7,4,5,6] (by decide +kernel) (not8_9 h)
  · exact transfer (q:=t8_9) ![0,1,2,3,7,4,5,6] (by decide +kernel) (not8_9 h)
  · exact transfer (q:=t8_5) ![0,1,2,3,4,5,6,7] (by decide +kernel) (not8_5 h)
  · exact transfer (q:=t8_6) ![0,1,2,3,4,6,5,7] (by decide +kernel) (not8_6 h)
  · exact transfer (q:=t8_6) ![0,1,2,3,4,5,6,7] (by decide +kernel) (not8_6 h)

theorem not7_3 (h : pending) : reject t7_3 := by
  apply step _ (by decide)
  intro a
  fin_cases a
  · exact transfer (q:=t8_3) ![0,1,2,3,7,4,5,6] (by decide +kernel) (not8_3 h)
  · exact transfer (q:=t8_10) ![0,2,3,1,7,4,5,6] (by decide +kernel) (not8_10 h)
  · exact transfer (q:=t8_10) ![0,1,3,2,7,4,5,6] (by decide +kernel) (not8_10 h)
  · exact transfer (q:=t8_10) ![0,1,2,3,7,4,5,6] (by decide +kernel) (not8_10 h)
  · exact transfer (q:=t8_6) ![0,1,2,3,4,7,5,6] (by decide +kernel) (not8_6 h)
  · exact transfer (q:=t8_7) ![0,1,2,3,4,5,6,7] (by decide +kernel) (not8_7 h)
  · exact transfer (q:=t8_8) ![0,1,2,3,4,5,6,7] (by decide +kernel) (not8_8 h)

theorem not7_4 (h : pending) : reject t7_4 := by
  apply step _ (by decide)
  intro a
  fin_cases a
  · exact transfer (q:=t8_4) ![0,1,2,7,3,4,5,6] (by decide +kernel) (not8_4 h)
  · exact transfer (q:=t8_20) ![0,2,1,7,3,4,5,6] (by decide +kernel) (not8_20 h)
  · exact transfer (q:=t8_20) ![0,1,2,7,3,4,5,6] (by decide +kernel) (not8_20 h)
  · exact transfer (q:=t8_9) ![0,1,2,5,6,3,4,7] (by decide +kernel) (not8_9 h)
  · exact transfer (q:=t8_10) ![0,1,2,5,6,3,4,7] (by decide +kernel) (not8_10 h)
  · exact transfer (q:=t8_9) ![0,1,2,3,4,5,6,7] (by decide +kernel) (not8_9 h)
  · exact transfer (q:=t8_10) ![0,1,2,3,4,5,6,7] (by decide +kernel) (not8_10 h)

theorem not7_5 (h : pending) : reject t7_5 := by
  apply step _ (by decide)
  intro a
  fin_cases a
  · exact transfer (q:=t8_5) ![0,1,2,7,3,4,5,6] (by decide +kernel) (not8_5 h)
  · exact transfer (q:=t8_21) ![0,2,1,7,3,4,5,6] (by decide +kernel) (not8_21 h)
  · exact transfer (q:=t8_21) ![0,1,2,7,3,4,5,6] (by decide +kernel) (not8_21 h)
  · exact transfer (q:=t8_11) ![0,1,2,3,4,5,6,7] (by decide +kernel) (not8_11 h)
  · exact transfer (q:=t8_12) ![0,1,2,3,5,6,4,7] (by decide +kernel) (not8_12 h)
  · exact transfer (q:=t8_12) ![0,1,2,3,4,6,5,7] (by decide +kernel) (not8_12 h)
  · exact transfer (q:=t8_12) ![0,1,2,3,4,5,6,7] (by decide +kernel) (not8_12 h)

theorem not7_6 (h : pending) : reject t7_6 := by
  apply step _ (by decide)
  intro a
  fin_cases a
  · exact transfer (q:=t8_6) ![0,1,2,7,3,4,5,6] (by decide +kernel) (not8_6 h)
  · exact transfer (q:=t8_22) ![0,2,1,7,3,4,5,6] (by decide +kernel) (not8_22 h)
  · exact transfer (q:=t8_22) ![0,1,2,7,3,4,5,6] (by decide +kernel) (not8_22 h)
  · exact transfer (q:=t8_12) ![0,1,2,3,4,7,5,6] (by decide +kernel) (not8_12 h)
  · exact transfer (q:=t8_15) ![0,1,2,3,4,7,5,6] (by decide +kernel) (not8_15 h)
  · exact transfer (q:=t8_13) ![0,1,2,3,4,5,6,7] (by decide +kernel) (not8_13 h)
  · exact transfer (q:=t8_14) ![0,1,2,3,4,5,6,7] (by decide +kernel) (not8_14 h)

theorem not7_7 (h : pending) : reject t7_7 := by
  apply step _ (by decide)
  intro a
  fin_cases a
  · exact transfer (q:=t8_7) ![0,1,2,7,3,4,5,6] (by decide +kernel) (not8_7 h)
  · exact transfer (q:=t8_23) ![0,2,1,7,3,4,5,6] (by decide +kernel) (not8_23 h)
  · exact transfer (q:=t8_23) ![0,1,2,7,3,4,5,6] (by decide +kernel) (not8_23 h)
  · exact transfer (q:=t8_13) ![0,1,2,3,7,4,5,6] (by decide +kernel) (not8_13 h)
  · exact transfer (q:=t8_16) ![0,1,2,3,4,5,6,7] (by decide +kernel) (not8_16 h)
  · exact transfer (q:=t8_17) ![0,1,2,3,4,6,5,7] (by decide +kernel) (not8_17 h)
  · exact transfer (q:=t8_17) ![0,1,2,3,4,5,6,7] (by decide +kernel) (not8_17 h)

theorem not7_8 (h : pending) : reject t7_8 := by
  apply step _ (by decide)
  intro a
  fin_cases a
  · exact transfer (q:=t8_8) ![0,1,2,7,3,4,5,6] (by decide +kernel) (not8_8 h)
  · exact transfer (q:=t8_24) ![0,2,1,7,3,4,5,6] (by decide +kernel) (not8_24 h)
  · exact transfer (q:=t8_24) ![0,1,2,7,3,4,5,6] (by decide +kernel) (not8_24 h)
  · exact transfer (q:=t8_14) ![0,1,2,3,7,4,5,6] (by decide +kernel) (not8_14 h)
  · exact transfer (q:=t8_17) ![0,1,2,3,4,7,5,6] (by decide +kernel) (not8_17 h)
  · exact transfer (q:=t8_18) ![0,1,2,3,4,5,6,7] (by decide +kernel) (not8_18 h)
  · exact transfer (q:=t8_19) ![0,1,2,3,4,5,6,7] (by decide +kernel) (not8_19 h)

theorem not7_9 (h : pending) : reject t7_9 := by
  apply step _ (by decide)
  intro a
  fin_cases a
  · exact transfer (q:=t8_9) ![0,1,7,2,3,4,5,6] (by decide +kernel) (not8_9 h)
  · exact transfer (q:=t8_48) ![0,1,7,2,3,4,5,6] (by decide +kernel) (not8_48 h)
  · exact transfer (q:=t8_25) ![0,1,2,3,7,4,5,6] (by decide +kernel) (not8_25 h)
  · exact transfer (q:=t8_26) ![0,1,4,5,6,2,3,7] (by decide +kernel) (not8_26 h)
  · exact transfer (q:=t8_21) ![0,1,2,3,4,5,6,7] (by decide +kernel) (not8_21 h)
  · exact transfer (q:=t8_22) ![0,1,2,3,4,6,5,7] (by decide +kernel) (not8_22 h)
  · exact transfer (q:=t8_22) ![0,1,2,3,4,5,6,7] (by decide +kernel) (not8_22 h)

theorem not7_10 (h : pending) : reject t7_10 := by
  apply step _ (by decide)
  intro a
  fin_cases a
  · exact transfer (q:=t8_10) ![0,1,7,2,3,4,5,6] (by decide +kernel) (not8_10 h)
  · exact transfer (q:=t8_49) ![0,1,7,2,3,4,5,6] (by decide +kernel) (not8_49 h)
  · exact transfer (q:=t8_26) ![0,1,2,3,7,4,5,6] (by decide +kernel) (not8_26 h)
  · exact transfer (q:=t8_36) ![0,1,2,3,7,4,5,6] (by decide +kernel) (not8_36 h)
  · exact transfer (q:=t8_22) ![0,1,2,3,4,7,5,6] (by decide +kernel) (not8_22 h)
  · exact transfer (q:=t8_23) ![0,1,2,3,4,5,6,7] (by decide +kernel) (not8_23 h)
  · exact transfer (q:=t8_24) ![0,1,2,3,4,5,6,7] (by decide +kernel) (not8_24 h)

theorem not7_11 (h : pending) : reject t7_11 := by
  apply step _ (by decide)
  intro a
  fin_cases a
  · exact transfer (q:=t8_11) ![0,1,7,2,3,4,5,6] (by decide +kernel) (not8_11 h)
  · exact transfer (q:=t8_50) ![0,1,7,2,3,4,5,6] (by decide +kernel) (not8_50 h)
  · exact transfer (q:=t8_27) ![0,1,2,3,4,5,6,7] (by decide +kernel) (not8_27 h)
  · exact transfer (q:=t8_28) ![0,1,2,4,5,6,3,7] (by decide +kernel) (not8_28 h)
  · exact transfer (q:=t8_28) ![0,1,2,3,5,6,4,7] (by decide +kernel) (not8_28 h)
  · exact transfer (q:=t8_28) ![0,1,2,3,4,6,5,7] (by decide +kernel) (not8_28 h)
  · exact transfer (q:=t8_28) ![0,1,2,3,4,5,6,7] (by decide +kernel) (not8_28 h)

theorem not7_12 (h : pending) : reject t7_12 := by
  apply step _ (by decide)
  intro a
  fin_cases a
  · exact transfer (q:=t8_12) ![0,1,7,2,3,4,5,6] (by decide +kernel) (not8_12 h)
  · exact transfer (q:=t8_51) ![0,1,7,2,3,4,5,6] (by decide +kernel) (not8_51 h)
  · exact transfer (q:=t8_28) ![0,1,2,3,4,7,5,6] (by decide +kernel) (not8_28 h)
  · exact transfer (q:=t8_31) ![0,1,2,4,3,7,5,6] (by decide +kernel) (not8_31 h)
  · exact transfer (q:=t8_31) ![0,1,2,3,4,7,5,6] (by decide +kernel) (not8_31 h)
  · exact transfer (q:=t8_29) ![0,1,2,3,4,5,6,7] (by decide +kernel) (not8_29 h)
  · exact transfer (q:=t8_30) ![0,1,2,3,4,5,6,7] (by decide +kernel) (not8_30 h)

theorem not7_13 (h : pending) : reject t7_13 := by
  apply step _ (by decide)
  intro a
  fin_cases a
  · exact transfer (q:=t8_13) ![0,1,7,2,3,4,5,6] (by decide +kernel) (not8_13 h)
  · exact transfer (q:=t8_52) ![0,1,7,2,3,4,5,6] (by decide +kernel) (not8_52 h)
  · exact transfer (q:=t8_29) ![0,1,2,3,7,4,5,6] (by decide +kernel) (not8_29 h)
  · exact transfer (q:=t8_37) ![0,1,2,3,7,4,5,6] (by decide +kernel) (not8_37 h)
  · exact transfer (q:=t8_32) ![0,1,2,3,4,5,6,7] (by decide +kernel) (not8_32 h)
  · exact transfer (q:=t8_33) ![0,1,2,3,4,6,5,7] (by decide +kernel) (not8_33 h)
  · exact transfer (q:=t8_33) ![0,1,2,3,4,5,6,7] (by decide +kernel) (not8_33 h)

end V13.Registry
