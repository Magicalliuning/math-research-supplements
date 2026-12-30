import Attach8At0
import Attach8At1
import Attach8At2
import Attach8At3
import Attach8At4

namespace V13.BranchTen
open Registry (I Word)
set_option maxHeartbeats 2500000
set_option maxRecDepth 9000

theorem no7_0 (h : pending) : Family.reject 9 Registry.t7_0 := by
  apply Family.step _ (by decide)
  intro a
  fin_cases a
  · exact Family.transfer (q:=Registry.t8_0) ![0,1,2,3,4,5,6,7] (by decide +kernel) (no8_0 h)
  · exact Family.transfer (q:=Registry.t8_1) ![0,2,3,4,5,6,1,7] (by decide +kernel) (no8_1 h)
  · exact Family.transfer (q:=Registry.t8_1) ![0,1,3,4,5,6,2,7] (by decide +kernel) (no8_1 h)
  · exact Family.transfer (q:=Registry.t8_1) ![0,1,2,4,5,6,3,7] (by decide +kernel) (no8_1 h)
  · exact Family.transfer (q:=Registry.t8_1) ![0,1,2,3,5,6,4,7] (by decide +kernel) (no8_1 h)
  · exact Family.transfer (q:=Registry.t8_1) ![0,1,2,3,4,6,5,7] (by decide +kernel) (no8_1 h)
  · exact Family.transfer (q:=Registry.t8_1) ![0,1,2,3,4,5,6,7] (by decide +kernel) (no8_1 h)

theorem no7_1 (h : pending) : Family.reject 9 Registry.t7_1 := by
  apply Family.step _ (by decide)
  intro a
  fin_cases a
  · exact Family.transfer (q:=Registry.t8_1) ![0,1,2,3,4,7,5,6] (by decide +kernel) (no8_1 h)
  · exact Family.transfer (q:=Registry.t8_4) ![0,2,3,4,1,7,5,6] (by decide +kernel) (no8_4 h)
  · exact Family.transfer (q:=Registry.t8_4) ![0,1,3,4,2,7,5,6] (by decide +kernel) (no8_4 h)
  · exact Family.transfer (q:=Registry.t8_4) ![0,1,2,4,3,7,5,6] (by decide +kernel) (no8_4 h)
  · exact Family.transfer (q:=Registry.t8_4) ![0,1,2,3,4,7,5,6] (by decide +kernel) (no8_4 h)
  · exact Family.transfer (q:=Registry.t8_2) ![0,1,2,3,4,5,6,7] (by decide +kernel) (no8_2 h)
  · exact Family.transfer (q:=Registry.t8_3) ![0,1,2,3,4,5,6,7] (by decide +kernel) (no8_3 h)

theorem no7_2 (h : pending) : Family.reject 9 Registry.t7_2 := by
  apply Family.step _ (by decide)
  intro a
  fin_cases a
  · exact Family.transfer (q:=Registry.t8_2) ![0,1,2,3,7,4,5,6] (by decide +kernel) (no8_2 h)
  · exact Family.transfer (q:=Registry.t8_9) ![0,2,3,1,7,4,5,6] (by decide +kernel) (no8_9 h)
  · exact Family.transfer (q:=Registry.t8_9) ![0,1,3,2,7,4,5,6] (by decide +kernel) (no8_9 h)
  · exact Family.transfer (q:=Registry.t8_9) ![0,1,2,3,7,4,5,6] (by decide +kernel) (no8_9 h)
  · exact Family.transfer (q:=Registry.t8_5) ![0,1,2,3,4,5,6,7] (by decide +kernel) (no8_5 h)
  · exact Family.transfer (q:=Registry.t8_6) ![0,1,2,3,4,6,5,7] (by decide +kernel) (no8_6 h)
  · exact Family.transfer (q:=Registry.t8_6) ![0,1,2,3,4,5,6,7] (by decide +kernel) (no8_6 h)

theorem no7_3 (h : pending) : Family.reject 9 Registry.t7_3 := by
  apply Family.step _ (by decide)
  intro a
  fin_cases a
  · exact Family.transfer (q:=Registry.t8_3) ![0,1,2,3,7,4,5,6] (by decide +kernel) (no8_3 h)
  · exact Family.transfer (q:=Registry.t8_10) ![0,2,3,1,7,4,5,6] (by decide +kernel) (no8_10 h)
  · exact Family.transfer (q:=Registry.t8_10) ![0,1,3,2,7,4,5,6] (by decide +kernel) (no8_10 h)
  · exact Family.transfer (q:=Registry.t8_10) ![0,1,2,3,7,4,5,6] (by decide +kernel) (no8_10 h)
  · exact Family.transfer (q:=Registry.t8_6) ![0,1,2,3,4,7,5,6] (by decide +kernel) (no8_6 h)
  · exact Family.transfer (q:=Registry.t8_7) ![0,1,2,3,4,5,6,7] (by decide +kernel) (no8_7 h)
  · exact Family.transfer (q:=Registry.t8_8) ![0,1,2,3,4,5,6,7] (by decide +kernel) (no8_8 h)

theorem no7_4 (h : pending) : Family.reject 9 Registry.t7_4 := by
  apply Family.step _ (by decide)
  intro a
  fin_cases a
  · exact Family.transfer (q:=Registry.t8_4) ![0,1,2,7,3,4,5,6] (by decide +kernel) (no8_4 h)
  · exact Family.transfer (q:=Registry.t8_20) ![0,2,1,7,3,4,5,6] (by decide +kernel) (no8_20 h)
  · exact Family.transfer (q:=Registry.t8_20) ![0,1,2,7,3,4,5,6] (by decide +kernel) (no8_20 h)
  · exact Family.transfer (q:=Registry.t8_9) ![0,1,2,5,6,3,4,7] (by decide +kernel) (no8_9 h)
  · exact Family.transfer (q:=Registry.t8_10) ![0,1,2,5,6,3,4,7] (by decide +kernel) (no8_10 h)
  · exact Family.transfer (q:=Registry.t8_9) ![0,1,2,3,4,5,6,7] (by decide +kernel) (no8_9 h)
  · exact Family.transfer (q:=Registry.t8_10) ![0,1,2,3,4,5,6,7] (by decide +kernel) (no8_10 h)

theorem no7_5 (h : pending) : Family.reject 9 Registry.t7_5 := by
  apply Family.step _ (by decide)
  intro a
  fin_cases a
  · exact Family.transfer (q:=Registry.t8_5) ![0,1,2,7,3,4,5,6] (by decide +kernel) (no8_5 h)
  · exact Family.transfer (q:=Registry.t8_21) ![0,2,1,7,3,4,5,6] (by decide +kernel) (no8_21 h)
  · exact Family.transfer (q:=Registry.t8_21) ![0,1,2,7,3,4,5,6] (by decide +kernel) (no8_21 h)
  · exact Family.transfer (q:=Registry.t8_11) ![0,1,2,3,4,5,6,7] (by decide +kernel) (no8_11 h)
  · exact Family.transfer (q:=Registry.t8_12) ![0,1,2,3,5,6,4,7] (by decide +kernel) (no8_12 h)
  · exact Family.transfer (q:=Registry.t8_12) ![0,1,2,3,4,6,5,7] (by decide +kernel) (no8_12 h)
  · exact Family.transfer (q:=Registry.t8_12) ![0,1,2,3,4,5,6,7] (by decide +kernel) (no8_12 h)

theorem no7_6 (h : pending) : Family.reject 9 Registry.t7_6 := by
  apply Family.step _ (by decide)
  intro a
  fin_cases a
  · exact Family.transfer (q:=Registry.t8_6) ![0,1,2,7,3,4,5,6] (by decide +kernel) (no8_6 h)
  · exact Family.transfer (q:=Registry.t8_22) ![0,2,1,7,3,4,5,6] (by decide +kernel) (no8_22 h)
  · exact Family.transfer (q:=Registry.t8_22) ![0,1,2,7,3,4,5,6] (by decide +kernel) (no8_22 h)
  · exact Family.transfer (q:=Registry.t8_12) ![0,1,2,3,4,7,5,6] (by decide +kernel) (no8_12 h)
  · exact Family.transfer (q:=Registry.t8_15) ![0,1,2,3,4,7,5,6] (by decide +kernel) (no8_15 h)
  · exact Family.transfer (q:=Registry.t8_13) ![0,1,2,3,4,5,6,7] (by decide +kernel) (no8_13 h)
  · exact Family.transfer (q:=Registry.t8_14) ![0,1,2,3,4,5,6,7] (by decide +kernel) (no8_14 h)

theorem no7_7 (h : pending) : Family.reject 9 Registry.t7_7 := by
  apply Family.step _ (by decide)
  intro a
  fin_cases a
  · exact Family.transfer (q:=Registry.t8_7) ![0,1,2,7,3,4,5,6] (by decide +kernel) (no8_7 h)
  · exact Family.transfer (q:=Registry.t8_23) ![0,2,1,7,3,4,5,6] (by decide +kernel) (no8_23 h)
  · exact Family.transfer (q:=Registry.t8_23) ![0,1,2,7,3,4,5,6] (by decide +kernel) (no8_23 h)
  · exact Family.transfer (q:=Registry.t8_13) ![0,1,2,3,7,4,5,6] (by decide +kernel) (no8_13 h)
  · exact Family.transfer (q:=Registry.t8_16) ![0,1,2,3,4,5,6,7] (by decide +kernel) (no8_16 h)
  · exact Family.transfer (q:=Registry.t8_17) ![0,1,2,3,4,6,5,7] (by decide +kernel) (no8_17 h)
  · exact Family.transfer (q:=Registry.t8_17) ![0,1,2,3,4,5,6,7] (by decide +kernel) (no8_17 h)

theorem no7_8 (h : pending) : Family.reject 9 Registry.t7_8 := by
  apply Family.step _ (by decide)
  intro a
  fin_cases a
  · exact Family.transfer (q:=Registry.t8_8) ![0,1,2,7,3,4,5,6] (by decide +kernel) (no8_8 h)
  · exact Family.transfer (q:=Registry.t8_24) ![0,2,1,7,3,4,5,6] (by decide +kernel) (no8_24 h)
  · exact Family.transfer (q:=Registry.t8_24) ![0,1,2,7,3,4,5,6] (by decide +kernel) (no8_24 h)
  · exact Family.transfer (q:=Registry.t8_14) ![0,1,2,3,7,4,5,6] (by decide +kernel) (no8_14 h)
  · exact Family.transfer (q:=Registry.t8_17) ![0,1,2,3,4,7,5,6] (by decide +kernel) (no8_17 h)
  · exact Family.transfer (q:=Registry.t8_18) ![0,1,2,3,4,5,6,7] (by decide +kernel) (no8_18 h)
  · exact Family.transfer (q:=Registry.t8_19) ![0,1,2,3,4,5,6,7] (by decide +kernel) (no8_19 h)

theorem no7_9 (h : pending) : Family.reject 9 Registry.t7_9 := by
  apply Family.step _ (by decide)
  intro a
  fin_cases a
  · exact Family.transfer (q:=Registry.t8_9) ![0,1,7,2,3,4,5,6] (by decide +kernel) (no8_9 h)
  · exact Family.transfer (q:=Registry.t8_48) ![0,1,7,2,3,4,5,6] (by decide +kernel) (no8_48 h)
  · exact Family.transfer (q:=Registry.t8_25) ![0,1,2,3,7,4,5,6] (by decide +kernel) (no8_25 h)
  · exact Family.transfer (q:=Registry.t8_26) ![0,1,4,5,6,2,3,7] (by decide +kernel) (no8_26 h)
  · exact Family.transfer (q:=Registry.t8_21) ![0,1,2,3,4,5,6,7] (by decide +kernel) (no8_21 h)
  · exact Family.transfer (q:=Registry.t8_22) ![0,1,2,3,4,6,5,7] (by decide +kernel) (no8_22 h)
  · exact Family.transfer (q:=Registry.t8_22) ![0,1,2,3,4,5,6,7] (by decide +kernel) (no8_22 h)

theorem no7_10 (h : pending) : Family.reject 9 Registry.t7_10 := by
  apply Family.step _ (by decide)
  intro a
  fin_cases a
  · exact Family.transfer (q:=Registry.t8_10) ![0,1,7,2,3,4,5,6] (by decide +kernel) (no8_10 h)
  · exact Family.transfer (q:=Registry.t8_49) ![0,1,7,2,3,4,5,6] (by decide +kernel) (no8_49 h)
  · exact Family.transfer (q:=Registry.t8_26) ![0,1,2,3,7,4,5,6] (by decide +kernel) (no8_26 h)
  · exact Family.transfer (q:=Registry.t8_36) ![0,1,2,3,7,4,5,6] (by decide +kernel) (no8_36 h)
  · exact Family.transfer (q:=Registry.t8_22) ![0,1,2,3,4,7,5,6] (by decide +kernel) (no8_22 h)
  · exact Family.transfer (q:=Registry.t8_23) ![0,1,2,3,4,5,6,7] (by decide +kernel) (no8_23 h)
  · exact Family.transfer (q:=Registry.t8_24) ![0,1,2,3,4,5,6,7] (by decide +kernel) (no8_24 h)

theorem no7_11 (h : pending) : Family.reject 9 Registry.t7_11 := by
  apply Family.step _ (by decide)
  intro a
  fin_cases a
  · exact Family.transfer (q:=Registry.t8_11) ![0,1,7,2,3,4,5,6] (by decide +kernel) (no8_11 h)
  · exact Family.transfer (q:=Registry.t8_50) ![0,1,7,2,3,4,5,6] (by decide +kernel) (no8_50 h)
  · exact Family.transfer (q:=Registry.t8_27) ![0,1,2,3,4,5,6,7] (by decide +kernel) (no8_27 h)
  · exact Family.transfer (q:=Registry.t8_28) ![0,1,2,4,5,6,3,7] (by decide +kernel) (no8_28 h)
  · exact Family.transfer (q:=Registry.t8_28) ![0,1,2,3,5,6,4,7] (by decide +kernel) (no8_28 h)
  · exact Family.transfer (q:=Registry.t8_28) ![0,1,2,3,4,6,5,7] (by decide +kernel) (no8_28 h)
  · exact Family.transfer (q:=Registry.t8_28) ![0,1,2,3,4,5,6,7] (by decide +kernel) (no8_28 h)

theorem no7_12 (h : pending) : Family.reject 9 Registry.t7_12 := by
  apply Family.step _ (by decide)
  intro a
  fin_cases a
  · exact Family.transfer (q:=Registry.t8_12) ![0,1,7,2,3,4,5,6] (by decide +kernel) (no8_12 h)
  · exact Family.transfer (q:=Registry.t8_51) ![0,1,7,2,3,4,5,6] (by decide +kernel) (no8_51 h)
  · exact Family.transfer (q:=Registry.t8_28) ![0,1,2,3,4,7,5,6] (by decide +kernel) (no8_28 h)
  · exact Family.transfer (q:=Registry.t8_31) ![0,1,2,4,3,7,5,6] (by decide +kernel) (no8_31 h)
  · exact Family.transfer (q:=Registry.t8_31) ![0,1,2,3,4,7,5,6] (by decide +kernel) (no8_31 h)
  · exact Family.transfer (q:=Registry.t8_29) ![0,1,2,3,4,5,6,7] (by decide +kernel) (no8_29 h)
  · exact Family.transfer (q:=Registry.t8_30) ![0,1,2,3,4,5,6,7] (by decide +kernel) (no8_30 h)

theorem no7_13 (h : pending) : Family.reject 9 Registry.t7_13 := by
  apply Family.step _ (by decide)
  intro a
  fin_cases a
  · exact Family.transfer (q:=Registry.t8_13) ![0,1,7,2,3,4,5,6] (by decide +kernel) (no8_13 h)
  · exact Family.transfer (q:=Registry.t8_52) ![0,1,7,2,3,4,5,6] (by decide +kernel) (no8_52 h)
  · exact Family.transfer (q:=Registry.t8_29) ![0,1,2,3,7,4,5,6] (by decide +kernel) (no8_29 h)
  · exact Family.transfer (q:=Registry.t8_37) ![0,1,2,3,7,4,5,6] (by decide +kernel) (no8_37 h)
  · exact Family.transfer (q:=Registry.t8_32) ![0,1,2,3,4,5,6,7] (by decide +kernel) (no8_32 h)
  · exact Family.transfer (q:=Registry.t8_33) ![0,1,2,3,4,6,5,7] (by decide +kernel) (no8_33 h)
  · exact Family.transfer (q:=Registry.t8_33) ![0,1,2,3,4,5,6,7] (by decide +kernel) (no8_33 h)

theorem no7_14 (h : pending) : Family.reject 9 Registry.t7_14 := by
  apply Family.step _ (by decide)
  intro a
  fin_cases a
  · exact Family.transfer (q:=Registry.t8_14) ![0,1,7,2,3,4,5,6] (by decide +kernel) (no8_14 h)
  · exact Family.transfer (q:=Registry.t8_53) ![0,1,7,2,3,4,5,6] (by decide +kernel) (no8_53 h)
  · exact Family.transfer (q:=Registry.t8_30) ![0,1,2,3,7,4,5,6] (by decide +kernel) (no8_30 h)
  · exact Family.transfer (q:=Registry.t8_38) ![0,1,2,3,7,4,5,6] (by decide +kernel) (no8_38 h)
  · exact Family.transfer (q:=Registry.t8_33) ![0,1,2,3,4,7,5,6] (by decide +kernel) (no8_33 h)
  · exact Family.transfer (q:=Registry.t8_34) ![0,1,2,3,4,5,6,7] (by decide +kernel) (no8_34 h)
  · exact Family.transfer (q:=Registry.t8_35) ![0,1,2,3,4,5,6,7] (by decide +kernel) (no8_35 h)

theorem no7_15 (h : pending) : Family.reject 9 Registry.t7_15 := by
  apply Family.step _ (by decide)
  intro a
  fin_cases a
  · exact Family.transfer (q:=Registry.t8_15) ![0,1,7,2,3,4,5,6] (by decide +kernel) (no8_15 h)
  · exact Family.transfer (q:=Registry.t8_54) ![0,1,7,2,3,4,5,6] (by decide +kernel) (no8_54 h)
  · exact Family.transfer (q:=Registry.t8_31) ![0,1,2,7,3,4,5,6] (by decide +kernel) (no8_31 h)
  · exact Family.transfer (q:=Registry.t8_37) ![0,1,2,5,6,3,4,7] (by decide +kernel) (no8_37 h)
  · exact Family.transfer (q:=Registry.t8_38) ![0,1,2,5,6,3,4,7] (by decide +kernel) (no8_38 h)
  · exact Family.transfer (q:=Registry.t8_37) ![0,1,2,3,4,5,6,7] (by decide +kernel) (no8_37 h)
  · exact Family.transfer (q:=Registry.t8_38) ![0,1,2,3,4,5,6,7] (by decide +kernel) (no8_38 h)

theorem no7_16 (h : pending) : Family.reject 9 Registry.t7_16 := by
  apply Family.step _ (by decide)
  intro a
  fin_cases a
  · exact Family.transfer (q:=Registry.t8_16) ![0,1,7,2,3,4,5,6] (by decide +kernel) (no8_16 h)
  · exact Family.transfer (q:=Registry.t8_55) ![0,1,7,2,3,4,5,6] (by decide +kernel) (no8_55 h)
  · exact Family.transfer (q:=Registry.t8_32) ![0,1,2,7,3,4,5,6] (by decide +kernel) (no8_32 h)
  · exact Family.transfer (q:=Registry.t8_39) ![0,1,2,3,4,5,6,7] (by decide +kernel) (no8_39 h)
  · exact Family.transfer (q:=Registry.t8_40) ![0,1,2,3,5,6,4,7] (by decide +kernel) (no8_40 h)
  · exact Family.transfer (q:=Registry.t8_40) ![0,1,2,3,4,6,5,7] (by decide +kernel) (no8_40 h)
  · exact Family.transfer (q:=Registry.t8_40) ![0,1,2,3,4,5,6,7] (by decide +kernel) (no8_40 h)

theorem no7_17 (h : pending) : Family.reject 9 Registry.t7_17 := by
  apply Family.step _ (by decide)
  intro a
  fin_cases a
  · exact Family.transfer (q:=Registry.t8_17) ![0,1,7,2,3,4,5,6] (by decide +kernel) (no8_17 h)
  · exact Family.transfer (q:=Registry.t8_56) ![0,1,7,2,3,4,5,6] (by decide +kernel) (no8_56 h)
  · exact Family.transfer (q:=Registry.t8_33) ![0,1,2,7,3,4,5,6] (by decide +kernel) (no8_33 h)
  · exact Family.transfer (q:=Registry.t8_40) ![0,1,2,3,4,7,5,6] (by decide +kernel) (no8_40 h)
  · exact Family.transfer (q:=Registry.t8_43) ![0,1,2,3,4,7,5,6] (by decide +kernel) (no8_43 h)
  · exact Family.transfer (q:=Registry.t8_41) ![0,1,2,3,4,5,6,7] (by decide +kernel) (no8_41 h)
  · exact Family.transfer (q:=Registry.t8_42) ![0,1,2,3,4,5,6,7] (by decide +kernel) (no8_42 h)

theorem no7_18 (h : pending) : Family.reject 9 Registry.t7_18 := by
  apply Family.step _ (by decide)
  intro a
  fin_cases a
  · exact Family.transfer (q:=Registry.t8_18) ![0,1,7,2,3,4,5,6] (by decide +kernel) (no8_18 h)
  · exact Family.transfer (q:=Registry.t8_57) ![0,1,7,2,3,4,5,6] (by decide +kernel) (no8_57 h)
  · exact Family.transfer (q:=Registry.t8_34) ![0,1,2,7,3,4,5,6] (by decide +kernel) (no8_34 h)
  · exact Family.transfer (q:=Registry.t8_41) ![0,1,2,3,7,4,5,6] (by decide +kernel) (no8_41 h)
  · exact Family.transfer (q:=Registry.t8_44) ![0,1,2,3,4,5,6,7] (by decide +kernel) (no8_44 h)
  · exact Family.transfer (q:=Registry.t8_45) ![0,1,2,3,4,6,5,7] (by decide +kernel) (no8_45 h)
  · exact Family.transfer (q:=Registry.t8_45) ![0,1,2,3,4,5,6,7] (by decide +kernel) (no8_45 h)

theorem no7_19 (h : pending) : Family.reject 9 Registry.t7_19 := by
  apply Family.step _ (by decide)
  intro a
  fin_cases a
  · exact Family.transfer (q:=Registry.t8_19) ![0,1,7,2,3,4,5,6] (by decide +kernel) (no8_19 h)
  · exact Family.transfer (q:=Registry.t8_58) ![0,1,7,2,3,4,5,6] (by decide +kernel) (no8_58 h)
  · exact Family.transfer (q:=Registry.t8_35) ![0,1,2,7,3,4,5,6] (by decide +kernel) (no8_35 h)
  · exact Family.transfer (q:=Registry.t8_42) ![0,1,2,3,7,4,5,6] (by decide +kernel) (no8_42 h)
  · exact Family.transfer (q:=Registry.t8_45) ![0,1,2,3,4,7,5,6] (by decide +kernel) (no8_45 h)
  · exact Family.transfer (q:=Registry.t8_46) ![0,1,2,3,4,5,6,7] (by decide +kernel) (no8_46 h)
  · exact Family.transfer (q:=Registry.t8_47) ![0,1,2,3,4,5,6,7] (by decide +kernel) (no8_47 h)

theorem no7_20 (h : pending) : Family.reject 9 Registry.t7_20 := by
  apply Family.step _ (by decide)
  intro a
  fin_cases a
  · exact Family.transfer (q:=Registry.t8_20) ![0,7,1,2,3,4,5,6] (by decide +kernel) (no8_20 h)
  · exact Family.transfer (q:=Registry.t8_48) ![0,3,4,5,6,1,2,7] (by decide +kernel) (no8_48 h)
  · exact Family.transfer (q:=Registry.t8_49) ![0,3,4,5,6,1,2,7] (by decide +kernel) (no8_49 h)
  · exact Family.transfer (q:=Registry.t8_48) ![0,1,2,5,6,3,4,7] (by decide +kernel) (no8_48 h)
  · exact Family.transfer (q:=Registry.t8_49) ![0,1,2,5,6,3,4,7] (by decide +kernel) (no8_49 h)
  · exact Family.transfer (q:=Registry.t8_48) ![0,1,2,3,4,5,6,7] (by decide +kernel) (no8_48 h)
  · exact Family.transfer (q:=Registry.t8_49) ![0,1,2,3,4,5,6,7] (by decide +kernel) (no8_49 h)

theorem no7_21 (h : pending) : Family.reject 9 Registry.t7_21 := by
  apply Family.step _ (by decide)
  intro a
  fin_cases a
  · exact Family.transfer (q:=Registry.t8_21) ![0,7,1,2,3,4,5,6] (by decide +kernel) (no8_21 h)
  · exact Family.transfer (q:=Registry.t8_59) ![0,1,2,7,3,4,5,6] (by decide +kernel) (no8_59 h)
  · exact Family.transfer (q:=Registry.t8_63) ![0,3,4,5,6,1,2,7] (by decide +kernel) (no8_63 h)
  · exact Family.transfer (q:=Registry.t8_50) ![0,1,2,3,4,5,6,7] (by decide +kernel) (no8_50 h)
  · exact Family.transfer (q:=Registry.t8_51) ![0,1,2,3,5,6,4,7] (by decide +kernel) (no8_51 h)
  · exact Family.transfer (q:=Registry.t8_51) ![0,1,2,3,4,6,5,7] (by decide +kernel) (no8_51 h)
  · exact Family.transfer (q:=Registry.t8_51) ![0,1,2,3,4,5,6,7] (by decide +kernel) (no8_51 h)

theorem no7_22 (h : pending) : Family.reject 9 Registry.t7_22 := by
  apply Family.step _ (by decide)
  intro a
  fin_cases a
  · exact Family.transfer (q:=Registry.t8_22) ![0,7,1,2,3,4,5,6] (by decide +kernel) (no8_22 h)
  · exact Family.transfer (q:=Registry.t8_60) ![0,1,2,7,3,4,5,6] (by decide +kernel) (no8_60 h)
  · exact Family.transfer (q:=Registry.t8_73) ![0,3,4,5,6,1,2,7] (by decide +kernel) (no8_73 h)
  · exact Family.transfer (q:=Registry.t8_51) ![0,1,2,3,4,7,5,6] (by decide +kernel) (no8_51 h)
  · exact Family.transfer (q:=Registry.t8_54) ![0,1,2,3,4,7,5,6] (by decide +kernel) (no8_54 h)
  · exact Family.transfer (q:=Registry.t8_52) ![0,1,2,3,4,5,6,7] (by decide +kernel) (no8_52 h)
  · exact Family.transfer (q:=Registry.t8_53) ![0,1,2,3,4,5,6,7] (by decide +kernel) (no8_53 h)

theorem no7_23 (h : pending) : Family.reject 9 Registry.t7_23 := by
  apply Family.step _ (by decide)
  intro a
  fin_cases a
  · exact Family.transfer (q:=Registry.t8_23) ![0,7,1,2,3,4,5,6] (by decide +kernel) (no8_23 h)
  · exact Family.transfer (q:=Registry.t8_61) ![0,1,2,7,3,4,5,6] (by decide +kernel) (no8_61 h)
  · exact Family.transfer (q:=Registry.t8_85) ![0,1,2,7,3,4,5,6] (by decide +kernel) (no8_85 h)
  · exact Family.transfer (q:=Registry.t8_52) ![0,1,2,3,7,4,5,6] (by decide +kernel) (no8_52 h)
  · exact Family.transfer (q:=Registry.t8_55) ![0,1,2,3,4,5,6,7] (by decide +kernel) (no8_55 h)
  · exact Family.transfer (q:=Registry.t8_56) ![0,1,2,3,4,6,5,7] (by decide +kernel) (no8_56 h)
  · exact Family.transfer (q:=Registry.t8_56) ![0,1,2,3,4,5,6,7] (by decide +kernel) (no8_56 h)

theorem no7_24 (h : pending) : Family.reject 9 Registry.t7_24 := by
  apply Family.step _ (by decide)
  intro a
  fin_cases a
  · exact Family.transfer (q:=Registry.t8_24) ![0,7,1,2,3,4,5,6] (by decide +kernel) (no8_24 h)
  · exact Family.transfer (q:=Registry.t8_62) ![0,1,2,7,3,4,5,6] (by decide +kernel) (no8_62 h)
  · exact Family.transfer (q:=Registry.t8_86) ![0,1,2,7,3,4,5,6] (by decide +kernel) (no8_86 h)
  · exact Family.transfer (q:=Registry.t8_53) ![0,1,2,3,7,4,5,6] (by decide +kernel) (no8_53 h)
  · exact Family.transfer (q:=Registry.t8_56) ![0,1,2,3,4,7,5,6] (by decide +kernel) (no8_56 h)
  · exact Family.transfer (q:=Registry.t8_57) ![0,1,2,3,4,5,6,7] (by decide +kernel) (no8_57 h)
  · exact Family.transfer (q:=Registry.t8_58) ![0,1,2,3,4,5,6,7] (by decide +kernel) (no8_58 h)

theorem no7_25 (h : pending) : Family.reject 9 Registry.t7_25 := by
  apply Family.step _ (by decide)
  intro a
  fin_cases a
  · exact Family.transfer (q:=Registry.t8_25) ![0,7,1,2,3,4,5,6] (by decide +kernel) (no8_25 h)
  · exact Family.transfer (q:=Registry.t8_59) ![0,4,5,6,1,2,3,7] (by decide +kernel) (no8_59 h)
  · exact Family.transfer (q:=Registry.t8_60) ![0,4,5,6,1,3,2,7] (by decide +kernel) (no8_60 h)
  · exact Family.transfer (q:=Registry.t8_60) ![0,4,5,6,1,2,3,7] (by decide +kernel) (no8_60 h)
  · exact Family.transfer (q:=Registry.t8_59) ![0,1,2,3,4,5,6,7] (by decide +kernel) (no8_59 h)
  · exact Family.transfer (q:=Registry.t8_60) ![0,1,2,3,4,6,5,7] (by decide +kernel) (no8_60 h)
  · exact Family.transfer (q:=Registry.t8_60) ![0,1,2,3,4,5,6,7] (by decide +kernel) (no8_60 h)

theorem no7_26 (h : pending) : Family.reject 9 Registry.t7_26 := by
  apply Family.step _ (by decide)
  intro a
  fin_cases a
  · exact Family.transfer (q:=Registry.t8_26) ![0,7,1,2,3,4,5,6] (by decide +kernel) (no8_26 h)
  · exact Family.transfer (q:=Registry.t8_63) ![0,1,2,3,7,4,5,6] (by decide +kernel) (no8_63 h)
  · exact Family.transfer (q:=Registry.t8_73) ![0,1,3,2,7,4,5,6] (by decide +kernel) (no8_73 h)
  · exact Family.transfer (q:=Registry.t8_73) ![0,1,2,3,7,4,5,6] (by decide +kernel) (no8_73 h)
  · exact Family.transfer (q:=Registry.t8_60) ![0,1,2,3,4,7,5,6] (by decide +kernel) (no8_60 h)
  · exact Family.transfer (q:=Registry.t8_61) ![0,1,2,3,4,5,6,7] (by decide +kernel) (no8_61 h)
  · exact Family.transfer (q:=Registry.t8_62) ![0,1,2,3,4,5,6,7] (by decide +kernel) (no8_62 h)

end V13.BranchTen
