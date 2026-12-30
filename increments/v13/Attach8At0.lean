import Attach9At0
import Attach9At1
import Attach9At2
import Attach9At3
import Attach9At4
import Attach9At5
import Attach9At6
import Attach9At7
import Attach9At8
import Attach9At9
import Attach9At10

namespace V13.BranchTen
open Registry (I Word)
set_option maxHeartbeats 2500000
set_option maxRecDepth 9000

theorem no8_0 (h : pending) : Family.reject 9 Registry.t8_0 := by
  apply Family.step _ (by decide)
  intro a
  fin_cases a
  · exact Family.transfer (q:=Registry.t9_0) ![0,1,2,3,4,5,6,7,8] (by decide +kernel) (no9_0 h)
  · exact Family.transfer (q:=Registry.t9_1) ![0,2,3,4,5,6,7,1,8] (by decide +kernel) (no9_1 h)
  · exact Family.transfer (q:=Registry.t9_1) ![0,1,3,4,5,6,7,2,8] (by decide +kernel) (no9_1 h)
  · exact Family.transfer (q:=Registry.t9_1) ![0,1,2,4,5,6,7,3,8] (by decide +kernel) (no9_1 h)
  · exact Family.transfer (q:=Registry.t9_1) ![0,1,2,3,5,6,7,4,8] (by decide +kernel) (no9_1 h)
  · exact Family.transfer (q:=Registry.t9_1) ![0,1,2,3,4,6,7,5,8] (by decide +kernel) (no9_1 h)
  · exact Family.transfer (q:=Registry.t9_1) ![0,1,2,3,4,5,7,6,8] (by decide +kernel) (no9_1 h)
  · exact Family.transfer (q:=Registry.t9_1) ![0,1,2,3,4,5,6,7,8] (by decide +kernel) (no9_1 h)

theorem no8_1 (h : pending) : Family.reject 9 Registry.t8_1 := by
  apply Family.step _ (by decide)
  intro a
  fin_cases a
  · exact Family.transfer (q:=Registry.t9_1) ![0,1,2,3,4,5,8,6,7] (by decide +kernel) (no9_1 h)
  · exact Family.transfer (q:=Registry.t9_4) ![0,2,3,4,5,1,8,6,7] (by decide +kernel) (no9_4 h)
  · exact Family.transfer (q:=Registry.t9_4) ![0,1,3,4,5,2,8,6,7] (by decide +kernel) (no9_4 h)
  · exact Family.transfer (q:=Registry.t9_4) ![0,1,2,4,5,3,8,6,7] (by decide +kernel) (no9_4 h)
  · exact Family.transfer (q:=Registry.t9_4) ![0,1,2,3,5,4,8,6,7] (by decide +kernel) (no9_4 h)
  · exact Family.transfer (q:=Registry.t9_4) ![0,1,2,3,4,5,8,6,7] (by decide +kernel) (no9_4 h)
  · exact Family.transfer (q:=Registry.t9_2) ![0,1,2,3,4,5,6,7,8] (by decide +kernel) (no9_2 h)
  · exact Family.transfer (q:=Registry.t9_3) ![0,1,2,3,4,5,6,7,8] (by decide +kernel) (no9_3 h)

theorem no8_2 (h : pending) : Family.reject 9 Registry.t8_2 := by
  apply Family.step _ (by decide)
  intro a
  fin_cases a
  · exact Family.transfer (q:=Registry.t9_2) ![0,1,2,3,4,8,5,6,7] (by decide +kernel) (no9_2 h)
  · exact Family.transfer (q:=Registry.t9_9) ![0,2,3,4,1,8,5,6,7] (by decide +kernel) (no9_9 h)
  · exact Family.transfer (q:=Registry.t9_9) ![0,1,3,4,2,8,5,6,7] (by decide +kernel) (no9_9 h)
  · exact Family.transfer (q:=Registry.t9_9) ![0,1,2,4,3,8,5,6,7] (by decide +kernel) (no9_9 h)
  · exact Family.transfer (q:=Registry.t9_9) ![0,1,2,3,4,8,5,6,7] (by decide +kernel) (no9_9 h)
  · exact Family.transfer (q:=Registry.t9_5) ![0,1,2,3,4,5,6,7,8] (by decide +kernel) (no9_5 h)
  · exact Family.transfer (q:=Registry.t9_6) ![0,1,2,3,4,5,7,6,8] (by decide +kernel) (no9_6 h)
  · exact Family.transfer (q:=Registry.t9_6) ![0,1,2,3,4,5,6,7,8] (by decide +kernel) (no9_6 h)

theorem no8_3 (h : pending) : Family.reject 9 Registry.t8_3 := by
  apply Family.step _ (by decide)
  intro a
  fin_cases a
  · exact Family.transfer (q:=Registry.t9_3) ![0,1,2,3,4,8,5,6,7] (by decide +kernel) (no9_3 h)
  · exact Family.transfer (q:=Registry.t9_10) ![0,2,3,4,1,8,5,6,7] (by decide +kernel) (no9_10 h)
  · exact Family.transfer (q:=Registry.t9_10) ![0,1,3,4,2,8,5,6,7] (by decide +kernel) (no9_10 h)
  · exact Family.transfer (q:=Registry.t9_10) ![0,1,2,4,3,8,5,6,7] (by decide +kernel) (no9_10 h)
  · exact Family.transfer (q:=Registry.t9_10) ![0,1,2,3,4,8,5,6,7] (by decide +kernel) (no9_10 h)
  · exact Family.transfer (q:=Registry.t9_6) ![0,1,2,3,4,5,8,6,7] (by decide +kernel) (no9_6 h)
  · exact Family.transfer (q:=Registry.t9_7) ![0,1,2,3,4,5,6,7,8] (by decide +kernel) (no9_7 h)
  · exact Family.transfer (q:=Registry.t9_8) ![0,1,2,3,4,5,6,7,8] (by decide +kernel) (no9_8 h)

theorem no8_4 (h : pending) : Family.reject 9 Registry.t8_4 := by
  apply Family.step _ (by decide)
  intro a
  fin_cases a
  · exact Family.transfer (q:=Registry.t9_4) ![0,1,2,3,8,4,5,6,7] (by decide +kernel) (no9_4 h)
  · exact Family.transfer (q:=Registry.t9_20) ![0,2,3,1,8,4,5,6,7] (by decide +kernel) (no9_20 h)
  · exact Family.transfer (q:=Registry.t9_20) ![0,1,3,2,8,4,5,6,7] (by decide +kernel) (no9_20 h)
  · exact Family.transfer (q:=Registry.t9_20) ![0,1,2,3,8,4,5,6,7] (by decide +kernel) (no9_20 h)
  · exact Family.transfer (q:=Registry.t9_9) ![0,1,2,3,6,7,4,5,8] (by decide +kernel) (no9_9 h)
  · exact Family.transfer (q:=Registry.t9_10) ![0,1,2,3,6,7,4,5,8] (by decide +kernel) (no9_10 h)
  · exact Family.transfer (q:=Registry.t9_9) ![0,1,2,3,4,5,6,7,8] (by decide +kernel) (no9_9 h)
  · exact Family.transfer (q:=Registry.t9_10) ![0,1,2,3,4,5,6,7,8] (by decide +kernel) (no9_10 h)

theorem no8_5 (h : pending) : Family.reject 9 Registry.t8_5 := by
  apply Family.step _ (by decide)
  intro a
  fin_cases a
  · exact Family.transfer (q:=Registry.t9_5) ![0,1,2,3,8,4,5,6,7] (by decide +kernel) (no9_5 h)
  · exact Family.transfer (q:=Registry.t9_21) ![0,2,3,1,8,4,5,6,7] (by decide +kernel) (no9_21 h)
  · exact Family.transfer (q:=Registry.t9_21) ![0,1,3,2,8,4,5,6,7] (by decide +kernel) (no9_21 h)
  · exact Family.transfer (q:=Registry.t9_21) ![0,1,2,3,8,4,5,6,7] (by decide +kernel) (no9_21 h)
  · exact Family.transfer (q:=Registry.t9_11) ![0,1,2,3,4,5,6,7,8] (by decide +kernel) (no9_11 h)
  · exact Family.transfer (q:=Registry.t9_12) ![0,1,2,3,4,6,7,5,8] (by decide +kernel) (no9_12 h)
  · exact Family.transfer (q:=Registry.t9_12) ![0,1,2,3,4,5,7,6,8] (by decide +kernel) (no9_12 h)
  · exact Family.transfer (q:=Registry.t9_12) ![0,1,2,3,4,5,6,7,8] (by decide +kernel) (no9_12 h)

theorem no8_6 (h : pending) : Family.reject 9 Registry.t8_6 := by
  apply Family.step _ (by decide)
  intro a
  fin_cases a
  · exact Family.transfer (q:=Registry.t9_6) ![0,1,2,3,8,4,5,6,7] (by decide +kernel) (no9_6 h)
  · exact Family.transfer (q:=Registry.t9_22) ![0,2,3,1,8,4,5,6,7] (by decide +kernel) (no9_22 h)
  · exact Family.transfer (q:=Registry.t9_22) ![0,1,3,2,8,4,5,6,7] (by decide +kernel) (no9_22 h)
  · exact Family.transfer (q:=Registry.t9_22) ![0,1,2,3,8,4,5,6,7] (by decide +kernel) (no9_22 h)
  · exact Family.transfer (q:=Registry.t9_12) ![0,1,2,3,4,5,8,6,7] (by decide +kernel) (no9_12 h)
  · exact Family.transfer (q:=Registry.t9_15) ![0,1,2,3,4,5,8,6,7] (by decide +kernel) (no9_15 h)
  · exact Family.transfer (q:=Registry.t9_13) ![0,1,2,3,4,5,6,7,8] (by decide +kernel) (no9_13 h)
  · exact Family.transfer (q:=Registry.t9_14) ![0,1,2,3,4,5,6,7,8] (by decide +kernel) (no9_14 h)

theorem no8_7 (h : pending) : Family.reject 9 Registry.t8_7 := by
  apply Family.step _ (by decide)
  intro a
  fin_cases a
  · exact Family.transfer (q:=Registry.t9_7) ![0,1,2,3,8,4,5,6,7] (by decide +kernel) (no9_7 h)
  · exact Family.transfer (q:=Registry.t9_23) ![0,2,3,1,8,4,5,6,7] (by decide +kernel) (no9_23 h)
  · exact Family.transfer (q:=Registry.t9_23) ![0,1,3,2,8,4,5,6,7] (by decide +kernel) (no9_23 h)
  · exact Family.transfer (q:=Registry.t9_23) ![0,1,2,3,8,4,5,6,7] (by decide +kernel) (no9_23 h)
  · exact Family.transfer (q:=Registry.t9_13) ![0,1,2,3,4,8,5,6,7] (by decide +kernel) (no9_13 h)
  · exact Family.transfer (q:=Registry.t9_16) ![0,1,2,3,4,5,6,7,8] (by decide +kernel) (no9_16 h)
  · exact Family.transfer (q:=Registry.t9_17) ![0,1,2,3,4,5,7,6,8] (by decide +kernel) (no9_17 h)
  · exact Family.transfer (q:=Registry.t9_17) ![0,1,2,3,4,5,6,7,8] (by decide +kernel) (no9_17 h)

theorem no8_8 (h : pending) : Family.reject 9 Registry.t8_8 := by
  apply Family.step _ (by decide)
  intro a
  fin_cases a
  · exact Family.transfer (q:=Registry.t9_8) ![0,1,2,3,8,4,5,6,7] (by decide +kernel) (no9_8 h)
  · exact Family.transfer (q:=Registry.t9_24) ![0,2,3,1,8,4,5,6,7] (by decide +kernel) (no9_24 h)
  · exact Family.transfer (q:=Registry.t9_24) ![0,1,3,2,8,4,5,6,7] (by decide +kernel) (no9_24 h)
  · exact Family.transfer (q:=Registry.t9_24) ![0,1,2,3,8,4,5,6,7] (by decide +kernel) (no9_24 h)
  · exact Family.transfer (q:=Registry.t9_14) ![0,1,2,3,4,8,5,6,7] (by decide +kernel) (no9_14 h)
  · exact Family.transfer (q:=Registry.t9_17) ![0,1,2,3,4,5,8,6,7] (by decide +kernel) (no9_17 h)
  · exact Family.transfer (q:=Registry.t9_18) ![0,1,2,3,4,5,6,7,8] (by decide +kernel) (no9_18 h)
  · exact Family.transfer (q:=Registry.t9_19) ![0,1,2,3,4,5,6,7,8] (by decide +kernel) (no9_19 h)

theorem no8_9 (h : pending) : Family.reject 9 Registry.t8_9 := by
  apply Family.step _ (by decide)
  intro a
  fin_cases a
  · exact Family.transfer (q:=Registry.t9_9) ![0,1,2,8,3,4,5,6,7] (by decide +kernel) (no9_9 h)
  · exact Family.transfer (q:=Registry.t9_48) ![0,2,1,8,3,4,5,6,7] (by decide +kernel) (no9_48 h)
  · exact Family.transfer (q:=Registry.t9_48) ![0,1,2,8,3,4,5,6,7] (by decide +kernel) (no9_48 h)
  · exact Family.transfer (q:=Registry.t9_25) ![0,1,2,3,4,8,5,6,7] (by decide +kernel) (no9_25 h)
  · exact Family.transfer (q:=Registry.t9_26) ![0,1,2,5,6,7,3,4,8] (by decide +kernel) (no9_26 h)
  · exact Family.transfer (q:=Registry.t9_21) ![0,1,2,3,4,5,6,7,8] (by decide +kernel) (no9_21 h)
  · exact Family.transfer (q:=Registry.t9_22) ![0,1,2,3,4,5,7,6,8] (by decide +kernel) (no9_22 h)
  · exact Family.transfer (q:=Registry.t9_22) ![0,1,2,3,4,5,6,7,8] (by decide +kernel) (no9_22 h)

theorem no8_10 (h : pending) : Family.reject 9 Registry.t8_10 := by
  apply Family.step _ (by decide)
  intro a
  fin_cases a
  · exact Family.transfer (q:=Registry.t9_10) ![0,1,2,8,3,4,5,6,7] (by decide +kernel) (no9_10 h)
  · exact Family.transfer (q:=Registry.t9_49) ![0,2,1,8,3,4,5,6,7] (by decide +kernel) (no9_49 h)
  · exact Family.transfer (q:=Registry.t9_49) ![0,1,2,8,3,4,5,6,7] (by decide +kernel) (no9_49 h)
  · exact Family.transfer (q:=Registry.t9_26) ![0,1,2,3,4,8,5,6,7] (by decide +kernel) (no9_26 h)
  · exact Family.transfer (q:=Registry.t9_36) ![0,1,2,3,4,8,5,6,7] (by decide +kernel) (no9_36 h)
  · exact Family.transfer (q:=Registry.t9_22) ![0,1,2,3,4,5,8,6,7] (by decide +kernel) (no9_22 h)
  · exact Family.transfer (q:=Registry.t9_23) ![0,1,2,3,4,5,6,7,8] (by decide +kernel) (no9_23 h)
  · exact Family.transfer (q:=Registry.t9_24) ![0,1,2,3,4,5,6,7,8] (by decide +kernel) (no9_24 h)

theorem no8_11 (h : pending) : Family.reject 9 Registry.t8_11 := by
  apply Family.step _ (by decide)
  intro a
  fin_cases a
  · exact Family.transfer (q:=Registry.t9_11) ![0,1,2,8,3,4,5,6,7] (by decide +kernel) (no9_11 h)
  · exact Family.transfer (q:=Registry.t9_50) ![0,2,1,8,3,4,5,6,7] (by decide +kernel) (no9_50 h)
  · exact Family.transfer (q:=Registry.t9_50) ![0,1,2,8,3,4,5,6,7] (by decide +kernel) (no9_50 h)
  · exact Family.transfer (q:=Registry.t9_27) ![0,1,2,3,4,5,6,7,8] (by decide +kernel) (no9_27 h)
  · exact Family.transfer (q:=Registry.t9_28) ![0,1,2,3,5,6,7,4,8] (by decide +kernel) (no9_28 h)
  · exact Family.transfer (q:=Registry.t9_28) ![0,1,2,3,4,6,7,5,8] (by decide +kernel) (no9_28 h)
  · exact Family.transfer (q:=Registry.t9_28) ![0,1,2,3,4,5,7,6,8] (by decide +kernel) (no9_28 h)
  · exact Family.transfer (q:=Registry.t9_28) ![0,1,2,3,4,5,6,7,8] (by decide +kernel) (no9_28 h)

theorem no8_12 (h : pending) : Family.reject 9 Registry.t8_12 := by
  apply Family.step _ (by decide)
  intro a
  fin_cases a
  · exact Family.transfer (q:=Registry.t9_12) ![0,1,2,8,3,4,5,6,7] (by decide +kernel) (no9_12 h)
  · exact Family.transfer (q:=Registry.t9_51) ![0,2,1,8,3,4,5,6,7] (by decide +kernel) (no9_51 h)
  · exact Family.transfer (q:=Registry.t9_51) ![0,1,2,8,3,4,5,6,7] (by decide +kernel) (no9_51 h)
  · exact Family.transfer (q:=Registry.t9_28) ![0,1,2,3,4,5,8,6,7] (by decide +kernel) (no9_28 h)
  · exact Family.transfer (q:=Registry.t9_31) ![0,1,2,3,5,4,8,6,7] (by decide +kernel) (no9_31 h)
  · exact Family.transfer (q:=Registry.t9_31) ![0,1,2,3,4,5,8,6,7] (by decide +kernel) (no9_31 h)
  · exact Family.transfer (q:=Registry.t9_29) ![0,1,2,3,4,5,6,7,8] (by decide +kernel) (no9_29 h)
  · exact Family.transfer (q:=Registry.t9_30) ![0,1,2,3,4,5,6,7,8] (by decide +kernel) (no9_30 h)

theorem no8_13 (h : pending) : Family.reject 9 Registry.t8_13 := by
  apply Family.step _ (by decide)
  intro a
  fin_cases a
  · exact Family.transfer (q:=Registry.t9_13) ![0,1,2,8,3,4,5,6,7] (by decide +kernel) (no9_13 h)
  · exact Family.transfer (q:=Registry.t9_52) ![0,2,1,8,3,4,5,6,7] (by decide +kernel) (no9_52 h)
  · exact Family.transfer (q:=Registry.t9_52) ![0,1,2,8,3,4,5,6,7] (by decide +kernel) (no9_52 h)
  · exact Family.transfer (q:=Registry.t9_29) ![0,1,2,3,4,8,5,6,7] (by decide +kernel) (no9_29 h)
  · exact Family.transfer (q:=Registry.t9_37) ![0,1,2,3,4,8,5,6,7] (by decide +kernel) (no9_37 h)
  · exact Family.transfer (q:=Registry.t9_32) ![0,1,2,3,4,5,6,7,8] (by decide +kernel) (no9_32 h)
  · exact Family.transfer (q:=Registry.t9_33) ![0,1,2,3,4,5,7,6,8] (by decide +kernel) (no9_33 h)
  · exact Family.transfer (q:=Registry.t9_33) ![0,1,2,3,4,5,6,7,8] (by decide +kernel) (no9_33 h)

theorem no8_14 (h : pending) : Family.reject 9 Registry.t8_14 := by
  apply Family.step _ (by decide)
  intro a
  fin_cases a
  · exact Family.transfer (q:=Registry.t9_14) ![0,1,2,8,3,4,5,6,7] (by decide +kernel) (no9_14 h)
  · exact Family.transfer (q:=Registry.t9_53) ![0,2,1,8,3,4,5,6,7] (by decide +kernel) (no9_53 h)
  · exact Family.transfer (q:=Registry.t9_53) ![0,1,2,8,3,4,5,6,7] (by decide +kernel) (no9_53 h)
  · exact Family.transfer (q:=Registry.t9_30) ![0,1,2,3,4,8,5,6,7] (by decide +kernel) (no9_30 h)
  · exact Family.transfer (q:=Registry.t9_38) ![0,1,2,3,4,8,5,6,7] (by decide +kernel) (no9_38 h)
  · exact Family.transfer (q:=Registry.t9_33) ![0,1,2,3,4,5,8,6,7] (by decide +kernel) (no9_33 h)
  · exact Family.transfer (q:=Registry.t9_34) ![0,1,2,3,4,5,6,7,8] (by decide +kernel) (no9_34 h)
  · exact Family.transfer (q:=Registry.t9_35) ![0,1,2,3,4,5,6,7,8] (by decide +kernel) (no9_35 h)

theorem no8_15 (h : pending) : Family.reject 9 Registry.t8_15 := by
  apply Family.step _ (by decide)
  intro a
  fin_cases a
  · exact Family.transfer (q:=Registry.t9_15) ![0,1,2,8,3,4,5,6,7] (by decide +kernel) (no9_15 h)
  · exact Family.transfer (q:=Registry.t9_54) ![0,2,1,8,3,4,5,6,7] (by decide +kernel) (no9_54 h)
  · exact Family.transfer (q:=Registry.t9_54) ![0,1,2,8,3,4,5,6,7] (by decide +kernel) (no9_54 h)
  · exact Family.transfer (q:=Registry.t9_31) ![0,1,2,3,8,4,5,6,7] (by decide +kernel) (no9_31 h)
  · exact Family.transfer (q:=Registry.t9_37) ![0,1,2,3,6,7,4,5,8] (by decide +kernel) (no9_37 h)
  · exact Family.transfer (q:=Registry.t9_38) ![0,1,2,3,6,7,4,5,8] (by decide +kernel) (no9_38 h)
  · exact Family.transfer (q:=Registry.t9_37) ![0,1,2,3,4,5,6,7,8] (by decide +kernel) (no9_37 h)
  · exact Family.transfer (q:=Registry.t9_38) ![0,1,2,3,4,5,6,7,8] (by decide +kernel) (no9_38 h)

theorem no8_16 (h : pending) : Family.reject 9 Registry.t8_16 := by
  apply Family.step _ (by decide)
  intro a
  fin_cases a
  · exact Family.transfer (q:=Registry.t9_16) ![0,1,2,8,3,4,5,6,7] (by decide +kernel) (no9_16 h)
  · exact Family.transfer (q:=Registry.t9_55) ![0,2,1,8,3,4,5,6,7] (by decide +kernel) (no9_55 h)
  · exact Family.transfer (q:=Registry.t9_55) ![0,1,2,8,3,4,5,6,7] (by decide +kernel) (no9_55 h)
  · exact Family.transfer (q:=Registry.t9_32) ![0,1,2,3,8,4,5,6,7] (by decide +kernel) (no9_32 h)
  · exact Family.transfer (q:=Registry.t9_39) ![0,1,2,3,4,5,6,7,8] (by decide +kernel) (no9_39 h)
  · exact Family.transfer (q:=Registry.t9_40) ![0,1,2,3,4,6,7,5,8] (by decide +kernel) (no9_40 h)
  · exact Family.transfer (q:=Registry.t9_40) ![0,1,2,3,4,5,7,6,8] (by decide +kernel) (no9_40 h)
  · exact Family.transfer (q:=Registry.t9_40) ![0,1,2,3,4,5,6,7,8] (by decide +kernel) (no9_40 h)

theorem no8_17 (h : pending) : Family.reject 9 Registry.t8_17 := by
  apply Family.step _ (by decide)
  intro a
  fin_cases a
  · exact Family.transfer (q:=Registry.t9_17) ![0,1,2,8,3,4,5,6,7] (by decide +kernel) (no9_17 h)
  · exact Family.transfer (q:=Registry.t9_56) ![0,2,1,8,3,4,5,6,7] (by decide +kernel) (no9_56 h)
  · exact Family.transfer (q:=Registry.t9_56) ![0,1,2,8,3,4,5,6,7] (by decide +kernel) (no9_56 h)
  · exact Family.transfer (q:=Registry.t9_33) ![0,1,2,3,8,4,5,6,7] (by decide +kernel) (no9_33 h)
  · exact Family.transfer (q:=Registry.t9_40) ![0,1,2,3,4,5,8,6,7] (by decide +kernel) (no9_40 h)
  · exact Family.transfer (q:=Registry.t9_43) ![0,1,2,3,4,5,8,6,7] (by decide +kernel) (no9_43 h)
  · exact Family.transfer (q:=Registry.t9_41) ![0,1,2,3,4,5,6,7,8] (by decide +kernel) (no9_41 h)
  · exact Family.transfer (q:=Registry.t9_42) ![0,1,2,3,4,5,6,7,8] (by decide +kernel) (no9_42 h)

theorem no8_18 (h : pending) : Family.reject 9 Registry.t8_18 := by
  apply Family.step _ (by decide)
  intro a
  fin_cases a
  · exact Family.transfer (q:=Registry.t9_18) ![0,1,2,8,3,4,5,6,7] (by decide +kernel) (no9_18 h)
  · exact Family.transfer (q:=Registry.t9_57) ![0,2,1,8,3,4,5,6,7] (by decide +kernel) (no9_57 h)
  · exact Family.transfer (q:=Registry.t9_57) ![0,1,2,8,3,4,5,6,7] (by decide +kernel) (no9_57 h)
  · exact Family.transfer (q:=Registry.t9_34) ![0,1,2,3,8,4,5,6,7] (by decide +kernel) (no9_34 h)
  · exact Family.transfer (q:=Registry.t9_41) ![0,1,2,3,4,8,5,6,7] (by decide +kernel) (no9_41 h)
  · exact Family.transfer (q:=Registry.t9_44) ![0,1,2,3,4,5,6,7,8] (by decide +kernel) (no9_44 h)
  · exact Family.transfer (q:=Registry.t9_45) ![0,1,2,3,4,5,7,6,8] (by decide +kernel) (no9_45 h)
  · exact Family.transfer (q:=Registry.t9_45) ![0,1,2,3,4,5,6,7,8] (by decide +kernel) (no9_45 h)

theorem no8_19 (h : pending) : Family.reject 9 Registry.t8_19 := by
  apply Family.step _ (by decide)
  intro a
  fin_cases a
  · exact Family.transfer (q:=Registry.t9_19) ![0,1,2,8,3,4,5,6,7] (by decide +kernel) (no9_19 h)
  · exact Family.transfer (q:=Registry.t9_58) ![0,2,1,8,3,4,5,6,7] (by decide +kernel) (no9_58 h)
  · exact Family.transfer (q:=Registry.t9_58) ![0,1,2,8,3,4,5,6,7] (by decide +kernel) (no9_58 h)
  · exact Family.transfer (q:=Registry.t9_35) ![0,1,2,3,8,4,5,6,7] (by decide +kernel) (no9_35 h)
  · exact Family.transfer (q:=Registry.t9_42) ![0,1,2,3,4,8,5,6,7] (by decide +kernel) (no9_42 h)
  · exact Family.transfer (q:=Registry.t9_45) ![0,1,2,3,4,5,8,6,7] (by decide +kernel) (no9_45 h)
  · exact Family.transfer (q:=Registry.t9_46) ![0,1,2,3,4,5,6,7,8] (by decide +kernel) (no9_46 h)
  · exact Family.transfer (q:=Registry.t9_47) ![0,1,2,3,4,5,6,7,8] (by decide +kernel) (no9_47 h)

theorem no8_20 (h : pending) : Family.reject 9 Registry.t8_20 := by
  apply Family.step _ (by decide)
  intro a
  fin_cases a
  · exact Family.transfer (q:=Registry.t9_20) ![0,1,8,2,3,4,5,6,7] (by decide +kernel) (no9_20 h)
  · exact Family.transfer (q:=Registry.t9_115) ![0,1,8,2,3,4,5,6,7] (by decide +kernel) (no9_115 h)
  · exact Family.transfer (q:=Registry.t9_48) ![0,1,4,5,6,7,2,3,8] (by decide +kernel) (no9_48 h)
  · exact Family.transfer (q:=Registry.t9_49) ![0,1,4,5,6,7,2,3,8] (by decide +kernel) (no9_49 h)
  · exact Family.transfer (q:=Registry.t9_48) ![0,1,2,3,6,7,4,5,8] (by decide +kernel) (no9_48 h)
  · exact Family.transfer (q:=Registry.t9_49) ![0,1,2,3,6,7,4,5,8] (by decide +kernel) (no9_49 h)
  · exact Family.transfer (q:=Registry.t9_48) ![0,1,2,3,4,5,6,7,8] (by decide +kernel) (no9_48 h)
  · exact Family.transfer (q:=Registry.t9_49) ![0,1,2,3,4,5,6,7,8] (by decide +kernel) (no9_49 h)

theorem no8_21 (h : pending) : Family.reject 9 Registry.t8_21 := by
  apply Family.step _ (by decide)
  intro a
  fin_cases a
  · exact Family.transfer (q:=Registry.t9_21) ![0,1,8,2,3,4,5,6,7] (by decide +kernel) (no9_21 h)
  · exact Family.transfer (q:=Registry.t9_116) ![0,1,8,2,3,4,5,6,7] (by decide +kernel) (no9_116 h)
  · exact Family.transfer (q:=Registry.t9_59) ![0,1,2,3,8,4,5,6,7] (by decide +kernel) (no9_59 h)
  · exact Family.transfer (q:=Registry.t9_63) ![0,1,4,5,6,7,2,3,8] (by decide +kernel) (no9_63 h)
  · exact Family.transfer (q:=Registry.t9_50) ![0,1,2,3,4,5,6,7,8] (by decide +kernel) (no9_50 h)
  · exact Family.transfer (q:=Registry.t9_51) ![0,1,2,3,4,6,7,5,8] (by decide +kernel) (no9_51 h)
  · exact Family.transfer (q:=Registry.t9_51) ![0,1,2,3,4,5,7,6,8] (by decide +kernel) (no9_51 h)
  · exact Family.transfer (q:=Registry.t9_51) ![0,1,2,3,4,5,6,7,8] (by decide +kernel) (no9_51 h)

theorem no8_22 (h : pending) : Family.reject 9 Registry.t8_22 := by
  apply Family.step _ (by decide)
  intro a
  fin_cases a
  · exact Family.transfer (q:=Registry.t9_22) ![0,1,8,2,3,4,5,6,7] (by decide +kernel) (no9_22 h)
  · exact Family.transfer (q:=Registry.t9_117) ![0,1,8,2,3,4,5,6,7] (by decide +kernel) (no9_117 h)
  · exact Family.transfer (q:=Registry.t9_60) ![0,1,2,3,8,4,5,6,7] (by decide +kernel) (no9_60 h)
  · exact Family.transfer (q:=Registry.t9_73) ![0,1,4,5,6,7,2,3,8] (by decide +kernel) (no9_73 h)
  · exact Family.transfer (q:=Registry.t9_51) ![0,1,2,3,4,5,8,6,7] (by decide +kernel) (no9_51 h)
  · exact Family.transfer (q:=Registry.t9_54) ![0,1,2,3,4,5,8,6,7] (by decide +kernel) (no9_54 h)
  · exact Family.transfer (q:=Registry.t9_52) ![0,1,2,3,4,5,6,7,8] (by decide +kernel) (no9_52 h)
  · exact Family.transfer (q:=Registry.t9_53) ![0,1,2,3,4,5,6,7,8] (by decide +kernel) (no9_53 h)

theorem no8_23 (h : pending) : Family.reject 9 Registry.t8_23 := by
  apply Family.step _ (by decide)
  intro a
  fin_cases a
  · exact Family.transfer (q:=Registry.t9_23) ![0,1,8,2,3,4,5,6,7] (by decide +kernel) (no9_23 h)
  · exact Family.transfer (q:=Registry.t9_118) ![0,1,8,2,3,4,5,6,7] (by decide +kernel) (no9_118 h)
  · exact Family.transfer (q:=Registry.t9_61) ![0,1,2,3,8,4,5,6,7] (by decide +kernel) (no9_61 h)
  · exact Family.transfer (q:=Registry.t9_85) ![0,1,2,3,8,4,5,6,7] (by decide +kernel) (no9_85 h)
  · exact Family.transfer (q:=Registry.t9_52) ![0,1,2,3,4,8,5,6,7] (by decide +kernel) (no9_52 h)
  · exact Family.transfer (q:=Registry.t9_55) ![0,1,2,3,4,5,6,7,8] (by decide +kernel) (no9_55 h)
  · exact Family.transfer (q:=Registry.t9_56) ![0,1,2,3,4,5,7,6,8] (by decide +kernel) (no9_56 h)
  · exact Family.transfer (q:=Registry.t9_56) ![0,1,2,3,4,5,6,7,8] (by decide +kernel) (no9_56 h)

theorem no8_24 (h : pending) : Family.reject 9 Registry.t8_24 := by
  apply Family.step _ (by decide)
  intro a
  fin_cases a
  · exact Family.transfer (q:=Registry.t9_24) ![0,1,8,2,3,4,5,6,7] (by decide +kernel) (no9_24 h)
  · exact Family.transfer (q:=Registry.t9_119) ![0,1,8,2,3,4,5,6,7] (by decide +kernel) (no9_119 h)
  · exact Family.transfer (q:=Registry.t9_62) ![0,1,2,3,8,4,5,6,7] (by decide +kernel) (no9_62 h)
  · exact Family.transfer (q:=Registry.t9_86) ![0,1,2,3,8,4,5,6,7] (by decide +kernel) (no9_86 h)
  · exact Family.transfer (q:=Registry.t9_53) ![0,1,2,3,4,8,5,6,7] (by decide +kernel) (no9_53 h)
  · exact Family.transfer (q:=Registry.t9_56) ![0,1,2,3,4,5,8,6,7] (by decide +kernel) (no9_56 h)
  · exact Family.transfer (q:=Registry.t9_57) ![0,1,2,3,4,5,6,7,8] (by decide +kernel) (no9_57 h)
  · exact Family.transfer (q:=Registry.t9_58) ![0,1,2,3,4,5,6,7,8] (by decide +kernel) (no9_58 h)

theorem no8_25 (h : pending) : Family.reject 9 Registry.t8_25 := by
  apply Family.step _ (by decide)
  intro a
  fin_cases a
  · exact Family.transfer (q:=Registry.t9_25) ![0,1,8,2,3,4,5,6,7] (by decide +kernel) (no9_25 h)
  · exact Family.transfer (q:=Registry.t9_120) ![0,1,8,2,3,4,5,6,7] (by decide +kernel) (no9_120 h)
  · exact Family.transfer (q:=Registry.t9_59) ![0,1,5,6,7,2,3,4,8] (by decide +kernel) (no9_59 h)
  · exact Family.transfer (q:=Registry.t9_60) ![0,1,5,6,7,2,4,3,8] (by decide +kernel) (no9_60 h)
  · exact Family.transfer (q:=Registry.t9_60) ![0,1,5,6,7,2,3,4,8] (by decide +kernel) (no9_60 h)
  · exact Family.transfer (q:=Registry.t9_59) ![0,1,2,3,4,5,6,7,8] (by decide +kernel) (no9_59 h)
  · exact Family.transfer (q:=Registry.t9_60) ![0,1,2,3,4,5,7,6,8] (by decide +kernel) (no9_60 h)
  · exact Family.transfer (q:=Registry.t9_60) ![0,1,2,3,4,5,6,7,8] (by decide +kernel) (no9_60 h)

theorem no8_26 (h : pending) : Family.reject 9 Registry.t8_26 := by
  apply Family.step _ (by decide)
  intro a
  fin_cases a
  · exact Family.transfer (q:=Registry.t9_26) ![0,1,8,2,3,4,5,6,7] (by decide +kernel) (no9_26 h)
  · exact Family.transfer (q:=Registry.t9_121) ![0,1,8,2,3,4,5,6,7] (by decide +kernel) (no9_121 h)
  · exact Family.transfer (q:=Registry.t9_63) ![0,1,2,3,4,8,5,6,7] (by decide +kernel) (no9_63 h)
  · exact Family.transfer (q:=Registry.t9_73) ![0,1,2,4,3,8,5,6,7] (by decide +kernel) (no9_73 h)
  · exact Family.transfer (q:=Registry.t9_73) ![0,1,2,3,4,8,5,6,7] (by decide +kernel) (no9_73 h)
  · exact Family.transfer (q:=Registry.t9_60) ![0,1,2,3,4,5,8,6,7] (by decide +kernel) (no9_60 h)
  · exact Family.transfer (q:=Registry.t9_61) ![0,1,2,3,4,5,6,7,8] (by decide +kernel) (no9_61 h)
  · exact Family.transfer (q:=Registry.t9_62) ![0,1,2,3,4,5,6,7,8] (by decide +kernel) (no9_62 h)

end V13.BranchTen
