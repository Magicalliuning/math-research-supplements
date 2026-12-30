import Attach7At0
import Attach7At1

namespace V13.BranchTen
open Registry (I Word)
set_option maxHeartbeats 2500000
set_option maxRecDepth 9000

theorem no6_0 (h : pending) : Family.reject 9 Registry.t6_0 := by
  apply Family.step _ (by decide)
  intro a
  fin_cases a
  · exact Family.transfer (q:=Registry.t7_0) ![0,1,2,3,4,5,6] (by decide +kernel) (no7_0 h)
  · exact Family.transfer (q:=Registry.t7_1) ![0,2,3,4,5,1,6] (by decide +kernel) (no7_1 h)
  · exact Family.transfer (q:=Registry.t7_1) ![0,1,3,4,5,2,6] (by decide +kernel) (no7_1 h)
  · exact Family.transfer (q:=Registry.t7_1) ![0,1,2,4,5,3,6] (by decide +kernel) (no7_1 h)
  · exact Family.transfer (q:=Registry.t7_1) ![0,1,2,3,5,4,6] (by decide +kernel) (no7_1 h)
  · exact Family.transfer (q:=Registry.t7_1) ![0,1,2,3,4,5,6] (by decide +kernel) (no7_1 h)

theorem no6_1 (h : pending) : Family.reject 9 Registry.t6_1 := by
  apply Family.step _ (by decide)
  intro a
  fin_cases a
  · exact Family.transfer (q:=Registry.t7_1) ![0,1,2,3,6,4,5] (by decide +kernel) (no7_1 h)
  · exact Family.transfer (q:=Registry.t7_4) ![0,2,3,1,6,4,5] (by decide +kernel) (no7_4 h)
  · exact Family.transfer (q:=Registry.t7_4) ![0,1,3,2,6,4,5] (by decide +kernel) (no7_4 h)
  · exact Family.transfer (q:=Registry.t7_4) ![0,1,2,3,6,4,5] (by decide +kernel) (no7_4 h)
  · exact Family.transfer (q:=Registry.t7_2) ![0,1,2,3,4,5,6] (by decide +kernel) (no7_2 h)
  · exact Family.transfer (q:=Registry.t7_3) ![0,1,2,3,4,5,6] (by decide +kernel) (no7_3 h)

theorem no6_2 (h : pending) : Family.reject 9 Registry.t6_2 := by
  apply Family.step _ (by decide)
  intro a
  fin_cases a
  · exact Family.transfer (q:=Registry.t7_2) ![0,1,2,6,3,4,5] (by decide +kernel) (no7_2 h)
  · exact Family.transfer (q:=Registry.t7_9) ![0,2,1,6,3,4,5] (by decide +kernel) (no7_9 h)
  · exact Family.transfer (q:=Registry.t7_9) ![0,1,2,6,3,4,5] (by decide +kernel) (no7_9 h)
  · exact Family.transfer (q:=Registry.t7_5) ![0,1,2,3,4,5,6] (by decide +kernel) (no7_5 h)
  · exact Family.transfer (q:=Registry.t7_6) ![0,1,2,3,5,4,6] (by decide +kernel) (no7_6 h)
  · exact Family.transfer (q:=Registry.t7_6) ![0,1,2,3,4,5,6] (by decide +kernel) (no7_6 h)

theorem no6_3 (h : pending) : Family.reject 9 Registry.t6_3 := by
  apply Family.step _ (by decide)
  intro a
  fin_cases a
  · exact Family.transfer (q:=Registry.t7_3) ![0,1,2,6,3,4,5] (by decide +kernel) (no7_3 h)
  · exact Family.transfer (q:=Registry.t7_10) ![0,2,1,6,3,4,5] (by decide +kernel) (no7_10 h)
  · exact Family.transfer (q:=Registry.t7_10) ![0,1,2,6,3,4,5] (by decide +kernel) (no7_10 h)
  · exact Family.transfer (q:=Registry.t7_6) ![0,1,2,3,6,4,5] (by decide +kernel) (no7_6 h)
  · exact Family.transfer (q:=Registry.t7_7) ![0,1,2,3,4,5,6] (by decide +kernel) (no7_7 h)
  · exact Family.transfer (q:=Registry.t7_8) ![0,1,2,3,4,5,6] (by decide +kernel) (no7_8 h)

theorem no6_4 (h : pending) : Family.reject 9 Registry.t6_4 := by
  apply Family.step _ (by decide)
  intro a
  fin_cases a
  · exact Family.transfer (q:=Registry.t7_4) ![0,1,6,2,3,4,5] (by decide +kernel) (no7_4 h)
  · exact Family.transfer (q:=Registry.t7_20) ![0,1,6,2,3,4,5] (by decide +kernel) (no7_20 h)
  · exact Family.transfer (q:=Registry.t7_9) ![0,1,4,5,2,3,6] (by decide +kernel) (no7_9 h)
  · exact Family.transfer (q:=Registry.t7_10) ![0,1,4,5,2,3,6] (by decide +kernel) (no7_10 h)
  · exact Family.transfer (q:=Registry.t7_9) ![0,1,2,3,4,5,6] (by decide +kernel) (no7_9 h)
  · exact Family.transfer (q:=Registry.t7_10) ![0,1,2,3,4,5,6] (by decide +kernel) (no7_10 h)

theorem no6_5 (h : pending) : Family.reject 9 Registry.t6_5 := by
  apply Family.step _ (by decide)
  intro a
  fin_cases a
  · exact Family.transfer (q:=Registry.t7_5) ![0,1,6,2,3,4,5] (by decide +kernel) (no7_5 h)
  · exact Family.transfer (q:=Registry.t7_21) ![0,1,6,2,3,4,5] (by decide +kernel) (no7_21 h)
  · exact Family.transfer (q:=Registry.t7_11) ![0,1,2,3,4,5,6] (by decide +kernel) (no7_11 h)
  · exact Family.transfer (q:=Registry.t7_12) ![0,1,2,4,5,3,6] (by decide +kernel) (no7_12 h)
  · exact Family.transfer (q:=Registry.t7_12) ![0,1,2,3,5,4,6] (by decide +kernel) (no7_12 h)
  · exact Family.transfer (q:=Registry.t7_12) ![0,1,2,3,4,5,6] (by decide +kernel) (no7_12 h)

theorem no6_6 (h : pending) : Family.reject 9 Registry.t6_6 := by
  apply Family.step _ (by decide)
  intro a
  fin_cases a
  · exact Family.transfer (q:=Registry.t7_6) ![0,1,6,2,3,4,5] (by decide +kernel) (no7_6 h)
  · exact Family.transfer (q:=Registry.t7_22) ![0,1,6,2,3,4,5] (by decide +kernel) (no7_22 h)
  · exact Family.transfer (q:=Registry.t7_12) ![0,1,2,3,6,4,5] (by decide +kernel) (no7_12 h)
  · exact Family.transfer (q:=Registry.t7_15) ![0,1,2,3,6,4,5] (by decide +kernel) (no7_15 h)
  · exact Family.transfer (q:=Registry.t7_13) ![0,1,2,3,4,5,6] (by decide +kernel) (no7_13 h)
  · exact Family.transfer (q:=Registry.t7_14) ![0,1,2,3,4,5,6] (by decide +kernel) (no7_14 h)

theorem no6_7 (h : pending) : Family.reject 9 Registry.t6_7 := by
  apply Family.step _ (by decide)
  intro a
  fin_cases a
  · exact Family.transfer (q:=Registry.t7_7) ![0,1,6,2,3,4,5] (by decide +kernel) (no7_7 h)
  · exact Family.transfer (q:=Registry.t7_23) ![0,1,6,2,3,4,5] (by decide +kernel) (no7_23 h)
  · exact Family.transfer (q:=Registry.t7_13) ![0,1,2,6,3,4,5] (by decide +kernel) (no7_13 h)
  · exact Family.transfer (q:=Registry.t7_16) ![0,1,2,3,4,5,6] (by decide +kernel) (no7_16 h)
  · exact Family.transfer (q:=Registry.t7_17) ![0,1,2,3,5,4,6] (by decide +kernel) (no7_17 h)
  · exact Family.transfer (q:=Registry.t7_17) ![0,1,2,3,4,5,6] (by decide +kernel) (no7_17 h)

theorem no6_8 (h : pending) : Family.reject 9 Registry.t6_8 := by
  apply Family.step _ (by decide)
  intro a
  fin_cases a
  · exact Family.transfer (q:=Registry.t7_8) ![0,1,6,2,3,4,5] (by decide +kernel) (no7_8 h)
  · exact Family.transfer (q:=Registry.t7_24) ![0,1,6,2,3,4,5] (by decide +kernel) (no7_24 h)
  · exact Family.transfer (q:=Registry.t7_14) ![0,1,2,6,3,4,5] (by decide +kernel) (no7_14 h)
  · exact Family.transfer (q:=Registry.t7_17) ![0,1,2,3,6,4,5] (by decide +kernel) (no7_17 h)
  · exact Family.transfer (q:=Registry.t7_18) ![0,1,2,3,4,5,6] (by decide +kernel) (no7_18 h)
  · exact Family.transfer (q:=Registry.t7_19) ![0,1,2,3,4,5,6] (by decide +kernel) (no7_19 h)

theorem no6_9 (h : pending) : Family.reject 9 Registry.t6_9 := by
  apply Family.step _ (by decide)
  intro a
  fin_cases a
  · exact Family.transfer (q:=Registry.t7_9) ![0,6,1,2,3,4,5] (by decide +kernel) (no7_9 h)
  · exact Family.transfer (q:=Registry.t7_25) ![0,1,2,6,3,4,5] (by decide +kernel) (no7_25 h)
  · exact Family.transfer (q:=Registry.t7_26) ![0,3,4,5,1,2,6] (by decide +kernel) (no7_26 h)
  · exact Family.transfer (q:=Registry.t7_21) ![0,1,2,3,4,5,6] (by decide +kernel) (no7_21 h)
  · exact Family.transfer (q:=Registry.t7_22) ![0,1,2,3,5,4,6] (by decide +kernel) (no7_22 h)
  · exact Family.transfer (q:=Registry.t7_22) ![0,1,2,3,4,5,6] (by decide +kernel) (no7_22 h)

theorem no6_10 (h : pending) : Family.reject 9 Registry.t6_10 := by
  apply Family.step _ (by decide)
  intro a
  fin_cases a
  · exact Family.transfer (q:=Registry.t7_10) ![0,6,1,2,3,4,5] (by decide +kernel) (no7_10 h)
  · exact Family.transfer (q:=Registry.t7_26) ![0,1,2,6,3,4,5] (by decide +kernel) (no7_26 h)
  · exact Family.transfer (q:=Registry.t7_36) ![0,1,2,6,3,4,5] (by decide +kernel) (no7_36 h)
  · exact Family.transfer (q:=Registry.t7_22) ![0,1,2,3,6,4,5] (by decide +kernel) (no7_22 h)
  · exact Family.transfer (q:=Registry.t7_23) ![0,1,2,3,4,5,6] (by decide +kernel) (no7_23 h)
  · exact Family.transfer (q:=Registry.t7_24) ![0,1,2,3,4,5,6] (by decide +kernel) (no7_24 h)

theorem no6_11 (h : pending) : Family.reject 9 Registry.t6_11 := by
  apply Family.step _ (by decide)
  intro a
  fin_cases a
  · exact Family.transfer (q:=Registry.t7_11) ![0,6,1,2,3,4,5] (by decide +kernel) (no7_11 h)
  · exact Family.transfer (q:=Registry.t7_27) ![0,1,2,3,4,5,6] (by decide +kernel) (no7_27 h)
  · exact Family.transfer (q:=Registry.t7_28) ![0,1,3,4,5,2,6] (by decide +kernel) (no7_28 h)
  · exact Family.transfer (q:=Registry.t7_28) ![0,1,2,4,5,3,6] (by decide +kernel) (no7_28 h)
  · exact Family.transfer (q:=Registry.t7_28) ![0,1,2,3,5,4,6] (by decide +kernel) (no7_28 h)
  · exact Family.transfer (q:=Registry.t7_28) ![0,1,2,3,4,5,6] (by decide +kernel) (no7_28 h)

theorem no6_12 (h : pending) : Family.reject 9 Registry.t6_12 := by
  apply Family.step _ (by decide)
  intro a
  fin_cases a
  · exact Family.transfer (q:=Registry.t7_12) ![0,6,1,2,3,4,5] (by decide +kernel) (no7_12 h)
  · exact Family.transfer (q:=Registry.t7_28) ![0,1,2,3,6,4,5] (by decide +kernel) (no7_28 h)
  · exact Family.transfer (q:=Registry.t7_31) ![0,1,3,2,6,4,5] (by decide +kernel) (no7_31 h)
  · exact Family.transfer (q:=Registry.t7_31) ![0,1,2,3,6,4,5] (by decide +kernel) (no7_31 h)
  · exact Family.transfer (q:=Registry.t7_29) ![0,1,2,3,4,5,6] (by decide +kernel) (no7_29 h)
  · exact Family.transfer (q:=Registry.t7_30) ![0,1,2,3,4,5,6] (by decide +kernel) (no7_30 h)

theorem no6_13 (h : pending) : Family.reject 9 Registry.t6_13 := by
  apply Family.step _ (by decide)
  intro a
  fin_cases a
  · exact Family.transfer (q:=Registry.t7_13) ![0,6,1,2,3,4,5] (by decide +kernel) (no7_13 h)
  · exact Family.transfer (q:=Registry.t7_29) ![0,1,2,6,3,4,5] (by decide +kernel) (no7_29 h)
  · exact Family.transfer (q:=Registry.t7_37) ![0,1,2,6,3,4,5] (by decide +kernel) (no7_37 h)
  · exact Family.transfer (q:=Registry.t7_32) ![0,1,2,3,4,5,6] (by decide +kernel) (no7_32 h)
  · exact Family.transfer (q:=Registry.t7_33) ![0,1,2,3,5,4,6] (by decide +kernel) (no7_33 h)
  · exact Family.transfer (q:=Registry.t7_33) ![0,1,2,3,4,5,6] (by decide +kernel) (no7_33 h)

theorem no6_14 (h : pending) : Family.reject 9 Registry.t6_14 := by
  apply Family.step _ (by decide)
  intro a
  fin_cases a
  · exact Family.transfer (q:=Registry.t7_14) ![0,6,1,2,3,4,5] (by decide +kernel) (no7_14 h)
  · exact Family.transfer (q:=Registry.t7_30) ![0,1,2,6,3,4,5] (by decide +kernel) (no7_30 h)
  · exact Family.transfer (q:=Registry.t7_38) ![0,1,2,6,3,4,5] (by decide +kernel) (no7_38 h)
  · exact Family.transfer (q:=Registry.t7_33) ![0,1,2,3,6,4,5] (by decide +kernel) (no7_33 h)
  · exact Family.transfer (q:=Registry.t7_34) ![0,1,2,3,4,5,6] (by decide +kernel) (no7_34 h)
  · exact Family.transfer (q:=Registry.t7_35) ![0,1,2,3,4,5,6] (by decide +kernel) (no7_35 h)

theorem no6_15 (h : pending) : Family.reject 9 Registry.t6_15 := by
  apply Family.step _ (by decide)
  intro a
  fin_cases a
  · exact Family.transfer (q:=Registry.t7_15) ![0,6,1,2,3,4,5] (by decide +kernel) (no7_15 h)
  · exact Family.transfer (q:=Registry.t7_31) ![0,1,6,2,3,4,5] (by decide +kernel) (no7_31 h)
  · exact Family.transfer (q:=Registry.t7_37) ![0,1,4,5,2,3,6] (by decide +kernel) (no7_37 h)
  · exact Family.transfer (q:=Registry.t7_38) ![0,1,4,5,2,3,6] (by decide +kernel) (no7_38 h)
  · exact Family.transfer (q:=Registry.t7_37) ![0,1,2,3,4,5,6] (by decide +kernel) (no7_37 h)
  · exact Family.transfer (q:=Registry.t7_38) ![0,1,2,3,4,5,6] (by decide +kernel) (no7_38 h)

theorem no6_16 (h : pending) : Family.reject 9 Registry.t6_16 := by
  apply Family.step _ (by decide)
  intro a
  fin_cases a
  · exact Family.transfer (q:=Registry.t7_16) ![0,6,1,2,3,4,5] (by decide +kernel) (no7_16 h)
  · exact Family.transfer (q:=Registry.t7_32) ![0,1,6,2,3,4,5] (by decide +kernel) (no7_32 h)
  · exact Family.transfer (q:=Registry.t7_39) ![0,1,2,3,4,5,6] (by decide +kernel) (no7_39 h)
  · exact Family.transfer (q:=Registry.t7_40) ![0,1,2,4,5,3,6] (by decide +kernel) (no7_40 h)
  · exact Family.transfer (q:=Registry.t7_40) ![0,1,2,3,5,4,6] (by decide +kernel) (no7_40 h)
  · exact Family.transfer (q:=Registry.t7_40) ![0,1,2,3,4,5,6] (by decide +kernel) (no7_40 h)

theorem no6_17 (h : pending) : Family.reject 9 Registry.t6_17 := by
  apply Family.step _ (by decide)
  intro a
  fin_cases a
  · exact Family.transfer (q:=Registry.t7_17) ![0,6,1,2,3,4,5] (by decide +kernel) (no7_17 h)
  · exact Family.transfer (q:=Registry.t7_33) ![0,1,6,2,3,4,5] (by decide +kernel) (no7_33 h)
  · exact Family.transfer (q:=Registry.t7_40) ![0,1,2,3,6,4,5] (by decide +kernel) (no7_40 h)
  · exact Family.transfer (q:=Registry.t7_43) ![0,1,2,3,6,4,5] (by decide +kernel) (no7_43 h)
  · exact Family.transfer (q:=Registry.t7_41) ![0,1,2,3,4,5,6] (by decide +kernel) (no7_41 h)
  · exact Family.transfer (q:=Registry.t7_42) ![0,1,2,3,4,5,6] (by decide +kernel) (no7_42 h)

theorem no6_18 (h : pending) : Family.reject 9 Registry.t6_18 := by
  apply Family.step _ (by decide)
  intro a
  fin_cases a
  · exact Family.transfer (q:=Registry.t7_18) ![0,6,1,2,3,4,5] (by decide +kernel) (no7_18 h)
  · exact Family.transfer (q:=Registry.t7_34) ![0,1,6,2,3,4,5] (by decide +kernel) (no7_34 h)
  · exact Family.transfer (q:=Registry.t7_41) ![0,1,2,6,3,4,5] (by decide +kernel) (no7_41 h)
  · exact Family.transfer (q:=Registry.t7_44) ![0,1,2,3,4,5,6] (by decide +kernel) (no7_44 h)
  · exact Family.transfer (q:=Registry.t7_45) ![0,1,2,3,5,4,6] (by decide +kernel) (no7_45 h)
  · exact Family.transfer (q:=Registry.t7_45) ![0,1,2,3,4,5,6] (by decide +kernel) (no7_45 h)

theorem no6_19 (h : pending) : Family.reject 9 Registry.t6_19 := by
  apply Family.step _ (by decide)
  intro a
  fin_cases a
  · exact Family.transfer (q:=Registry.t7_19) ![0,6,1,2,3,4,5] (by decide +kernel) (no7_19 h)
  · exact Family.transfer (q:=Registry.t7_35) ![0,1,6,2,3,4,5] (by decide +kernel) (no7_35 h)
  · exact Family.transfer (q:=Registry.t7_42) ![0,1,2,6,3,4,5] (by decide +kernel) (no7_42 h)
  · exact Family.transfer (q:=Registry.t7_45) ![0,1,2,3,6,4,5] (by decide +kernel) (no7_45 h)
  · exact Family.transfer (q:=Registry.t7_46) ![0,1,2,3,4,5,6] (by decide +kernel) (no7_46 h)
  · exact Family.transfer (q:=Registry.t7_47) ![0,1,2,3,4,5,6] (by decide +kernel) (no7_47 h)

end V13.BranchTen
