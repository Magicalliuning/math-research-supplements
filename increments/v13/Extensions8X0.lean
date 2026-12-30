import Terminal0
import Terminal1
import Terminal2
import Terminal3
import Terminal4
import Terminal5
import Terminal6
import Terminal7

namespace V13.Registry

set_option maxHeartbeats 2000000
set_option maxRecDepth 9000

theorem not8_0 (h : pending) : reject t8_0 := by
  apply step _ (by decide)
  intro a
  fin_cases a
  · exact transfer (q:=t9_0) ![0,1,2,3,4,5,6,7,8] (by decide +kernel) (not9_0 h)
  · exact transfer (q:=t9_1) ![0,2,3,4,5,6,7,1,8] (by decide +kernel) (not9_1 h)
  · exact transfer (q:=t9_1) ![0,1,3,4,5,6,7,2,8] (by decide +kernel) (not9_1 h)
  · exact transfer (q:=t9_1) ![0,1,2,4,5,6,7,3,8] (by decide +kernel) (not9_1 h)
  · exact transfer (q:=t9_1) ![0,1,2,3,5,6,7,4,8] (by decide +kernel) (not9_1 h)
  · exact transfer (q:=t9_1) ![0,1,2,3,4,6,7,5,8] (by decide +kernel) (not9_1 h)
  · exact transfer (q:=t9_1) ![0,1,2,3,4,5,7,6,8] (by decide +kernel) (not9_1 h)
  · exact transfer (q:=t9_1) ![0,1,2,3,4,5,6,7,8] (by decide +kernel) (not9_1 h)

theorem not8_1 (h : pending) : reject t8_1 := by
  apply step _ (by decide)
  intro a
  fin_cases a
  · exact transfer (q:=t9_1) ![0,1,2,3,4,5,8,6,7] (by decide +kernel) (not9_1 h)
  · exact transfer (q:=t9_4) ![0,2,3,4,5,1,8,6,7] (by decide +kernel) (not9_4 h)
  · exact transfer (q:=t9_4) ![0,1,3,4,5,2,8,6,7] (by decide +kernel) (not9_4 h)
  · exact transfer (q:=t9_4) ![0,1,2,4,5,3,8,6,7] (by decide +kernel) (not9_4 h)
  · exact transfer (q:=t9_4) ![0,1,2,3,5,4,8,6,7] (by decide +kernel) (not9_4 h)
  · exact transfer (q:=t9_4) ![0,1,2,3,4,5,8,6,7] (by decide +kernel) (not9_4 h)
  · exact transfer (q:=t9_2) ![0,1,2,3,4,5,6,7,8] (by decide +kernel) (not9_2 h)
  · exact transfer (q:=t9_3) ![0,1,2,3,4,5,6,7,8] (by decide +kernel) (not9_3 h)

theorem not8_2 (h : pending) : reject t8_2 := by
  apply step _ (by decide)
  intro a
  fin_cases a
  · exact transfer (q:=t9_2) ![0,1,2,3,4,8,5,6,7] (by decide +kernel) (not9_2 h)
  · exact transfer (q:=t9_9) ![0,2,3,4,1,8,5,6,7] (by decide +kernel) (not9_9 h)
  · exact transfer (q:=t9_9) ![0,1,3,4,2,8,5,6,7] (by decide +kernel) (not9_9 h)
  · exact transfer (q:=t9_9) ![0,1,2,4,3,8,5,6,7] (by decide +kernel) (not9_9 h)
  · exact transfer (q:=t9_9) ![0,1,2,3,4,8,5,6,7] (by decide +kernel) (not9_9 h)
  · exact transfer (q:=t9_5) ![0,1,2,3,4,5,6,7,8] (by decide +kernel) (not9_5 h)
  · exact transfer (q:=t9_6) ![0,1,2,3,4,5,7,6,8] (by decide +kernel) (not9_6 h)
  · exact transfer (q:=t9_6) ![0,1,2,3,4,5,6,7,8] (by decide +kernel) (not9_6 h)

theorem not8_3 (h : pending) : reject t8_3 := by
  apply step _ (by decide)
  intro a
  fin_cases a
  · exact transfer (q:=t9_3) ![0,1,2,3,4,8,5,6,7] (by decide +kernel) (not9_3 h)
  · exact transfer (q:=t9_10) ![0,2,3,4,1,8,5,6,7] (by decide +kernel) (not9_10 h)
  · exact transfer (q:=t9_10) ![0,1,3,4,2,8,5,6,7] (by decide +kernel) (not9_10 h)
  · exact transfer (q:=t9_10) ![0,1,2,4,3,8,5,6,7] (by decide +kernel) (not9_10 h)
  · exact transfer (q:=t9_10) ![0,1,2,3,4,8,5,6,7] (by decide +kernel) (not9_10 h)
  · exact transfer (q:=t9_6) ![0,1,2,3,4,5,8,6,7] (by decide +kernel) (not9_6 h)
  · exact transfer (q:=t9_7) ![0,1,2,3,4,5,6,7,8] (by decide +kernel) (not9_7 h)
  · exact transfer (q:=t9_8) ![0,1,2,3,4,5,6,7,8] (by decide +kernel) (not9_8 h)

theorem not8_4 (h : pending) : reject t8_4 := by
  apply step _ (by decide)
  intro a
  fin_cases a
  · exact transfer (q:=t9_4) ![0,1,2,3,8,4,5,6,7] (by decide +kernel) (not9_4 h)
  · exact transfer (q:=t9_20) ![0,2,3,1,8,4,5,6,7] (by decide +kernel) (not9_20 h)
  · exact transfer (q:=t9_20) ![0,1,3,2,8,4,5,6,7] (by decide +kernel) (not9_20 h)
  · exact transfer (q:=t9_20) ![0,1,2,3,8,4,5,6,7] (by decide +kernel) (not9_20 h)
  · exact transfer (q:=t9_9) ![0,1,2,3,6,7,4,5,8] (by decide +kernel) (not9_9 h)
  · exact transfer (q:=t9_10) ![0,1,2,3,6,7,4,5,8] (by decide +kernel) (not9_10 h)
  · exact transfer (q:=t9_9) ![0,1,2,3,4,5,6,7,8] (by decide +kernel) (not9_9 h)
  · exact transfer (q:=t9_10) ![0,1,2,3,4,5,6,7,8] (by decide +kernel) (not9_10 h)

theorem not8_5 (h : pending) : reject t8_5 := by
  apply step _ (by decide)
  intro a
  fin_cases a
  · exact transfer (q:=t9_5) ![0,1,2,3,8,4,5,6,7] (by decide +kernel) (not9_5 h)
  · exact transfer (q:=t9_21) ![0,2,3,1,8,4,5,6,7] (by decide +kernel) (not9_21 h)
  · exact transfer (q:=t9_21) ![0,1,3,2,8,4,5,6,7] (by decide +kernel) (not9_21 h)
  · exact transfer (q:=t9_21) ![0,1,2,3,8,4,5,6,7] (by decide +kernel) (not9_21 h)
  · exact transfer (q:=t9_11) ![0,1,2,3,4,5,6,7,8] (by decide +kernel) (not9_11 h)
  · exact transfer (q:=t9_12) ![0,1,2,3,4,6,7,5,8] (by decide +kernel) (not9_12 h)
  · exact transfer (q:=t9_12) ![0,1,2,3,4,5,7,6,8] (by decide +kernel) (not9_12 h)
  · exact transfer (q:=t9_12) ![0,1,2,3,4,5,6,7,8] (by decide +kernel) (not9_12 h)

theorem not8_6 (h : pending) : reject t8_6 := by
  apply step _ (by decide)
  intro a
  fin_cases a
  · exact transfer (q:=t9_6) ![0,1,2,3,8,4,5,6,7] (by decide +kernel) (not9_6 h)
  · exact transfer (q:=t9_22) ![0,2,3,1,8,4,5,6,7] (by decide +kernel) (not9_22 h)
  · exact transfer (q:=t9_22) ![0,1,3,2,8,4,5,6,7] (by decide +kernel) (not9_22 h)
  · exact transfer (q:=t9_22) ![0,1,2,3,8,4,5,6,7] (by decide +kernel) (not9_22 h)
  · exact transfer (q:=t9_12) ![0,1,2,3,4,5,8,6,7] (by decide +kernel) (not9_12 h)
  · exact transfer (q:=t9_15) ![0,1,2,3,4,5,8,6,7] (by decide +kernel) (not9_15 h)
  · exact transfer (q:=t9_13) ![0,1,2,3,4,5,6,7,8] (by decide +kernel) (not9_13 h)
  · exact transfer (q:=t9_14) ![0,1,2,3,4,5,6,7,8] (by decide +kernel) (not9_14 h)

theorem not8_7 (h : pending) : reject t8_7 := by
  apply step _ (by decide)
  intro a
  fin_cases a
  · exact transfer (q:=t9_7) ![0,1,2,3,8,4,5,6,7] (by decide +kernel) (not9_7 h)
  · exact transfer (q:=t9_23) ![0,2,3,1,8,4,5,6,7] (by decide +kernel) (not9_23 h)
  · exact transfer (q:=t9_23) ![0,1,3,2,8,4,5,6,7] (by decide +kernel) (not9_23 h)
  · exact transfer (q:=t9_23) ![0,1,2,3,8,4,5,6,7] (by decide +kernel) (not9_23 h)
  · exact transfer (q:=t9_13) ![0,1,2,3,4,8,5,6,7] (by decide +kernel) (not9_13 h)
  · exact transfer (q:=t9_16) ![0,1,2,3,4,5,6,7,8] (by decide +kernel) (not9_16 h)
  · exact transfer (q:=t9_17) ![0,1,2,3,4,5,7,6,8] (by decide +kernel) (not9_17 h)
  · exact transfer (q:=t9_17) ![0,1,2,3,4,5,6,7,8] (by decide +kernel) (not9_17 h)

theorem not8_8 (h : pending) : reject t8_8 := by
  apply step _ (by decide)
  intro a
  fin_cases a
  · exact transfer (q:=t9_8) ![0,1,2,3,8,4,5,6,7] (by decide +kernel) (not9_8 h)
  · exact transfer (q:=t9_24) ![0,2,3,1,8,4,5,6,7] (by decide +kernel) (not9_24 h)
  · exact transfer (q:=t9_24) ![0,1,3,2,8,4,5,6,7] (by decide +kernel) (not9_24 h)
  · exact transfer (q:=t9_24) ![0,1,2,3,8,4,5,6,7] (by decide +kernel) (not9_24 h)
  · exact transfer (q:=t9_14) ![0,1,2,3,4,8,5,6,7] (by decide +kernel) (not9_14 h)
  · exact transfer (q:=t9_17) ![0,1,2,3,4,5,8,6,7] (by decide +kernel) (not9_17 h)
  · exact transfer (q:=t9_18) ![0,1,2,3,4,5,6,7,8] (by decide +kernel) (not9_18 h)
  · exact transfer (q:=t9_19) ![0,1,2,3,4,5,6,7,8] (by decide +kernel) (not9_19 h)

theorem not8_9 (h : pending) : reject t8_9 := by
  apply step _ (by decide)
  intro a
  fin_cases a
  · exact transfer (q:=t9_9) ![0,1,2,8,3,4,5,6,7] (by decide +kernel) (not9_9 h)
  · exact transfer (q:=t9_48) ![0,2,1,8,3,4,5,6,7] (by decide +kernel) (not9_48 h)
  · exact transfer (q:=t9_48) ![0,1,2,8,3,4,5,6,7] (by decide +kernel) (not9_48 h)
  · exact transfer (q:=t9_25) ![0,1,2,3,4,8,5,6,7] (by decide +kernel) (not9_25 h)
  · exact transfer (q:=t9_26) ![0,1,2,5,6,7,3,4,8] (by decide +kernel) (not9_26 h)
  · exact transfer (q:=t9_21) ![0,1,2,3,4,5,6,7,8] (by decide +kernel) (not9_21 h)
  · exact transfer (q:=t9_22) ![0,1,2,3,4,5,7,6,8] (by decide +kernel) (not9_22 h)
  · exact transfer (q:=t9_22) ![0,1,2,3,4,5,6,7,8] (by decide +kernel) (not9_22 h)

theorem not8_10 (h : pending) : reject t8_10 := by
  apply step _ (by decide)
  intro a
  fin_cases a
  · exact transfer (q:=t9_10) ![0,1,2,8,3,4,5,6,7] (by decide +kernel) (not9_10 h)
  · exact transfer (q:=t9_49) ![0,2,1,8,3,4,5,6,7] (by decide +kernel) (not9_49 h)
  · exact transfer (q:=t9_49) ![0,1,2,8,3,4,5,6,7] (by decide +kernel) (not9_49 h)
  · exact transfer (q:=t9_26) ![0,1,2,3,4,8,5,6,7] (by decide +kernel) (not9_26 h)
  · exact transfer (q:=t9_36) ![0,1,2,3,4,8,5,6,7] (by decide +kernel) (not9_36 h)
  · exact transfer (q:=t9_22) ![0,1,2,3,4,5,8,6,7] (by decide +kernel) (not9_22 h)
  · exact transfer (q:=t9_23) ![0,1,2,3,4,5,6,7,8] (by decide +kernel) (not9_23 h)
  · exact transfer (q:=t9_24) ![0,1,2,3,4,5,6,7,8] (by decide +kernel) (not9_24 h)

theorem not8_11 (h : pending) : reject t8_11 := by
  apply step _ (by decide)
  intro a
  fin_cases a
  · exact transfer (q:=t9_11) ![0,1,2,8,3,4,5,6,7] (by decide +kernel) (not9_11 h)
  · exact transfer (q:=t9_50) ![0,2,1,8,3,4,5,6,7] (by decide +kernel) (not9_50 h)
  · exact transfer (q:=t9_50) ![0,1,2,8,3,4,5,6,7] (by decide +kernel) (not9_50 h)
  · exact transfer (q:=t9_27) ![0,1,2,3,4,5,6,7,8] (by decide +kernel) (not9_27 h)
  · exact transfer (q:=t9_28) ![0,1,2,3,5,6,7,4,8] (by decide +kernel) (not9_28 h)
  · exact transfer (q:=t9_28) ![0,1,2,3,4,6,7,5,8] (by decide +kernel) (not9_28 h)
  · exact transfer (q:=t9_28) ![0,1,2,3,4,5,7,6,8] (by decide +kernel) (not9_28 h)
  · exact transfer (q:=t9_28) ![0,1,2,3,4,5,6,7,8] (by decide +kernel) (not9_28 h)

theorem not8_12 (h : pending) : reject t8_12 := by
  apply step _ (by decide)
  intro a
  fin_cases a
  · exact transfer (q:=t9_12) ![0,1,2,8,3,4,5,6,7] (by decide +kernel) (not9_12 h)
  · exact transfer (q:=t9_51) ![0,2,1,8,3,4,5,6,7] (by decide +kernel) (not9_51 h)
  · exact transfer (q:=t9_51) ![0,1,2,8,3,4,5,6,7] (by decide +kernel) (not9_51 h)
  · exact transfer (q:=t9_28) ![0,1,2,3,4,5,8,6,7] (by decide +kernel) (not9_28 h)
  · exact transfer (q:=t9_31) ![0,1,2,3,5,4,8,6,7] (by decide +kernel) (not9_31 h)
  · exact transfer (q:=t9_31) ![0,1,2,3,4,5,8,6,7] (by decide +kernel) (not9_31 h)
  · exact transfer (q:=t9_29) ![0,1,2,3,4,5,6,7,8] (by decide +kernel) (not9_29 h)
  · exact transfer (q:=t9_30) ![0,1,2,3,4,5,6,7,8] (by decide +kernel) (not9_30 h)

theorem not8_13 (h : pending) : reject t8_13 := by
  apply step _ (by decide)
  intro a
  fin_cases a
  · exact transfer (q:=t9_13) ![0,1,2,8,3,4,5,6,7] (by decide +kernel) (not9_13 h)
  · exact transfer (q:=t9_52) ![0,2,1,8,3,4,5,6,7] (by decide +kernel) (not9_52 h)
  · exact transfer (q:=t9_52) ![0,1,2,8,3,4,5,6,7] (by decide +kernel) (not9_52 h)
  · exact transfer (q:=t9_29) ![0,1,2,3,4,8,5,6,7] (by decide +kernel) (not9_29 h)
  · exact transfer (q:=t9_37) ![0,1,2,3,4,8,5,6,7] (by decide +kernel) (not9_37 h)
  · exact transfer (q:=t9_32) ![0,1,2,3,4,5,6,7,8] (by decide +kernel) (not9_32 h)
  · exact transfer (q:=t9_33) ![0,1,2,3,4,5,7,6,8] (by decide +kernel) (not9_33 h)
  · exact transfer (q:=t9_33) ![0,1,2,3,4,5,6,7,8] (by decide +kernel) (not9_33 h)

end V13.Registry
