import TenTips0
import TenTips1
import TenTips2
import TenTips3
import TenTips4
import TenTips5
import TenTips6
import TenTips7
import TenTips8
import TenTips9
import TenTips10

namespace V13.BranchTen
open Registry (I Word)
set_option maxHeartbeats 2500000
set_option maxRecDepth 9000

theorem no9_0 (h : pending) : Family.reject 9 Registry.t9_0 := by
  apply Family.step _ (by decide)
  intro a
  fin_cases a
  · exact Family.transfer (q:=t10_0) ![0,1,2,3,4,5,6,7,8,9] (by decide +kernel) (no10_0 h)
  · exact Family.transfer (q:=t10_1) ![0,2,3,4,5,6,7,8,1,9] (by decide +kernel) (no10_1 h)
  · exact Family.transfer (q:=t10_1) ![0,1,3,4,5,6,7,8,2,9] (by decide +kernel) (no10_1 h)
  · exact Family.transfer (q:=t10_1) ![0,1,2,4,5,6,7,8,3,9] (by decide +kernel) (no10_1 h)
  · exact Family.transfer (q:=t10_1) ![0,1,2,3,5,6,7,8,4,9] (by decide +kernel) (no10_1 h)
  · exact Family.transfer (q:=t10_1) ![0,1,2,3,4,6,7,8,5,9] (by decide +kernel) (no10_1 h)
  · exact Family.transfer (q:=t10_1) ![0,1,2,3,4,5,7,8,6,9] (by decide +kernel) (no10_1 h)
  · exact Family.transfer (q:=t10_1) ![0,1,2,3,4,5,6,8,7,9] (by decide +kernel) (no10_1 h)
  · exact Family.transfer (q:=t10_1) ![0,1,2,3,4,5,6,7,8,9] (by decide +kernel) (no10_1 h)

theorem no9_1 (h : pending) : Family.reject 9 Registry.t9_1 := by
  apply Family.step _ (by decide)
  intro a
  fin_cases a
  · exact Family.transfer (q:=t10_1) ![0,1,2,3,4,5,6,9,7,8] (by decide +kernel) (no10_1 h)
  · exact Family.transfer (q:=t10_4) ![0,2,3,4,5,6,1,9,7,8] (by decide +kernel) (no10_4 h)
  · exact Family.transfer (q:=t10_4) ![0,1,3,4,5,6,2,9,7,8] (by decide +kernel) (no10_4 h)
  · exact Family.transfer (q:=t10_4) ![0,1,2,4,5,6,3,9,7,8] (by decide +kernel) (no10_4 h)
  · exact Family.transfer (q:=t10_4) ![0,1,2,3,5,6,4,9,7,8] (by decide +kernel) (no10_4 h)
  · exact Family.transfer (q:=t10_4) ![0,1,2,3,4,6,5,9,7,8] (by decide +kernel) (no10_4 h)
  · exact Family.transfer (q:=t10_4) ![0,1,2,3,4,5,6,9,7,8] (by decide +kernel) (no10_4 h)
  · exact Family.transfer (q:=t10_2) ![0,1,2,3,4,5,6,7,8,9] (by decide +kernel) (no10_2 h)
  · exact Family.transfer (q:=t10_3) ![0,1,2,3,4,5,6,7,8,9] (by decide +kernel) (no10_3 h)

theorem no9_2 (h : pending) : Family.reject 9 Registry.t9_2 := by
  apply Family.step _ (by decide)
  intro a
  fin_cases a
  · exact Family.transfer (q:=t10_2) ![0,1,2,3,4,5,9,6,7,8] (by decide +kernel) (no10_2 h)
  · exact Family.transfer (q:=t10_9) ![0,2,3,4,5,1,9,6,7,8] (by decide +kernel) (no10_9 h)
  · exact Family.transfer (q:=t10_9) ![0,1,3,4,5,2,9,6,7,8] (by decide +kernel) (no10_9 h)
  · exact Family.transfer (q:=t10_9) ![0,1,2,4,5,3,9,6,7,8] (by decide +kernel) (no10_9 h)
  · exact Family.transfer (q:=t10_9) ![0,1,2,3,5,4,9,6,7,8] (by decide +kernel) (no10_9 h)
  · exact Family.transfer (q:=t10_9) ![0,1,2,3,4,5,9,6,7,8] (by decide +kernel) (no10_9 h)
  · exact Family.transfer (q:=t10_5) ![0,1,2,3,4,5,6,7,8,9] (by decide +kernel) (no10_5 h)
  · exact Family.transfer (q:=t10_6) ![0,1,2,3,4,5,6,8,7,9] (by decide +kernel) (no10_6 h)
  · exact Family.transfer (q:=t10_6) ![0,1,2,3,4,5,6,7,8,9] (by decide +kernel) (no10_6 h)

theorem no9_3 (h : pending) : Family.reject 9 Registry.t9_3 := by
  apply Family.step _ (by decide)
  intro a
  fin_cases a
  · exact Family.transfer (q:=t10_3) ![0,1,2,3,4,5,9,6,7,8] (by decide +kernel) (no10_3 h)
  · exact Family.transfer (q:=t10_10) ![0,2,3,4,5,1,9,6,7,8] (by decide +kernel) (no10_10 h)
  · exact Family.transfer (q:=t10_10) ![0,1,3,4,5,2,9,6,7,8] (by decide +kernel) (no10_10 h)
  · exact Family.transfer (q:=t10_10) ![0,1,2,4,5,3,9,6,7,8] (by decide +kernel) (no10_10 h)
  · exact Family.transfer (q:=t10_10) ![0,1,2,3,5,4,9,6,7,8] (by decide +kernel) (no10_10 h)
  · exact Family.transfer (q:=t10_10) ![0,1,2,3,4,5,9,6,7,8] (by decide +kernel) (no10_10 h)
  · exact Family.transfer (q:=t10_6) ![0,1,2,3,4,5,6,9,7,8] (by decide +kernel) (no10_6 h)
  · exact Family.transfer (q:=t10_7) ![0,1,2,3,4,5,6,7,8,9] (by decide +kernel) (no10_7 h)
  · exact Family.transfer (q:=t10_8) ![0,1,2,3,4,5,6,7,8,9] (by decide +kernel) (no10_8 h)

theorem no9_4 (h : pending) : Family.reject 9 Registry.t9_4 := by
  apply Family.step _ (by decide)
  intro a
  fin_cases a
  · exact Family.transfer (q:=t10_4) ![0,1,2,3,4,9,5,6,7,8] (by decide +kernel) (no10_4 h)
  · exact Family.transfer (q:=t10_20) ![0,2,3,4,1,9,5,6,7,8] (by decide +kernel) (no10_20 h)
  · exact Family.transfer (q:=t10_20) ![0,1,3,4,2,9,5,6,7,8] (by decide +kernel) (no10_20 h)
  · exact Family.transfer (q:=t10_20) ![0,1,2,4,3,9,5,6,7,8] (by decide +kernel) (no10_20 h)
  · exact Family.transfer (q:=t10_20) ![0,1,2,3,4,9,5,6,7,8] (by decide +kernel) (no10_20 h)
  · exact Family.transfer (q:=t10_9) ![0,1,2,3,4,7,8,5,6,9] (by decide +kernel) (no10_9 h)
  · exact Family.transfer (q:=t10_10) ![0,1,2,3,4,7,8,5,6,9] (by decide +kernel) (no10_10 h)
  · exact Family.transfer (q:=t10_9) ![0,1,2,3,4,5,6,7,8,9] (by decide +kernel) (no10_9 h)
  · exact Family.transfer (q:=t10_10) ![0,1,2,3,4,5,6,7,8,9] (by decide +kernel) (no10_10 h)

theorem no9_5 (h : pending) : Family.reject 9 Registry.t9_5 := by
  apply Family.step _ (by decide)
  intro a
  fin_cases a
  · exact Family.transfer (q:=t10_5) ![0,1,2,3,4,9,5,6,7,8] (by decide +kernel) (no10_5 h)
  · exact Family.transfer (q:=t10_21) ![0,2,3,4,1,9,5,6,7,8] (by decide +kernel) (no10_21 h)
  · exact Family.transfer (q:=t10_21) ![0,1,3,4,2,9,5,6,7,8] (by decide +kernel) (no10_21 h)
  · exact Family.transfer (q:=t10_21) ![0,1,2,4,3,9,5,6,7,8] (by decide +kernel) (no10_21 h)
  · exact Family.transfer (q:=t10_21) ![0,1,2,3,4,9,5,6,7,8] (by decide +kernel) (no10_21 h)
  · exact Family.transfer (q:=t10_11) ![0,1,2,3,4,5,6,7,8,9] (by decide +kernel) (no10_11 h)
  · exact Family.transfer (q:=t10_12) ![0,1,2,3,4,5,7,8,6,9] (by decide +kernel) (no10_12 h)
  · exact Family.transfer (q:=t10_12) ![0,1,2,3,4,5,6,8,7,9] (by decide +kernel) (no10_12 h)
  · exact Family.transfer (q:=t10_12) ![0,1,2,3,4,5,6,7,8,9] (by decide +kernel) (no10_12 h)

theorem no9_6 (h : pending) : Family.reject 9 Registry.t9_6 := by
  apply Family.step _ (by decide)
  intro a
  fin_cases a
  · exact Family.transfer (q:=t10_6) ![0,1,2,3,4,9,5,6,7,8] (by decide +kernel) (no10_6 h)
  · exact Family.transfer (q:=t10_22) ![0,2,3,4,1,9,5,6,7,8] (by decide +kernel) (no10_22 h)
  · exact Family.transfer (q:=t10_22) ![0,1,3,4,2,9,5,6,7,8] (by decide +kernel) (no10_22 h)
  · exact Family.transfer (q:=t10_22) ![0,1,2,4,3,9,5,6,7,8] (by decide +kernel) (no10_22 h)
  · exact Family.transfer (q:=t10_22) ![0,1,2,3,4,9,5,6,7,8] (by decide +kernel) (no10_22 h)
  · exact Family.transfer (q:=t10_12) ![0,1,2,3,4,5,6,9,7,8] (by decide +kernel) (no10_12 h)
  · exact Family.transfer (q:=t10_15) ![0,1,2,3,4,5,6,9,7,8] (by decide +kernel) (no10_15 h)
  · exact Family.transfer (q:=t10_13) ![0,1,2,3,4,5,6,7,8,9] (by decide +kernel) (no10_13 h)
  · exact Family.transfer (q:=t10_14) ![0,1,2,3,4,5,6,7,8,9] (by decide +kernel) (no10_14 h)

theorem no9_7 (h : pending) : Family.reject 9 Registry.t9_7 := by
  apply Family.step _ (by decide)
  intro a
  fin_cases a
  · exact Family.transfer (q:=t10_7) ![0,1,2,3,4,9,5,6,7,8] (by decide +kernel) (no10_7 h)
  · exact Family.transfer (q:=t10_23) ![0,2,3,4,1,9,5,6,7,8] (by decide +kernel) (no10_23 h)
  · exact Family.transfer (q:=t10_23) ![0,1,3,4,2,9,5,6,7,8] (by decide +kernel) (no10_23 h)
  · exact Family.transfer (q:=t10_23) ![0,1,2,4,3,9,5,6,7,8] (by decide +kernel) (no10_23 h)
  · exact Family.transfer (q:=t10_23) ![0,1,2,3,4,9,5,6,7,8] (by decide +kernel) (no10_23 h)
  · exact Family.transfer (q:=t10_13) ![0,1,2,3,4,5,9,6,7,8] (by decide +kernel) (no10_13 h)
  · exact Family.transfer (q:=t10_16) ![0,1,2,3,4,5,6,7,8,9] (by decide +kernel) (no10_16 h)
  · exact Family.transfer (q:=t10_17) ![0,1,2,3,4,5,6,8,7,9] (by decide +kernel) (no10_17 h)
  · exact Family.transfer (q:=t10_17) ![0,1,2,3,4,5,6,7,8,9] (by decide +kernel) (no10_17 h)

theorem no9_8 (h : pending) : Family.reject 9 Registry.t9_8 := by
  apply Family.step _ (by decide)
  intro a
  fin_cases a
  · exact Family.transfer (q:=t10_8) ![0,1,2,3,4,9,5,6,7,8] (by decide +kernel) (no10_8 h)
  · exact Family.transfer (q:=t10_24) ![0,2,3,4,1,9,5,6,7,8] (by decide +kernel) (no10_24 h)
  · exact Family.transfer (q:=t10_24) ![0,1,3,4,2,9,5,6,7,8] (by decide +kernel) (no10_24 h)
  · exact Family.transfer (q:=t10_24) ![0,1,2,4,3,9,5,6,7,8] (by decide +kernel) (no10_24 h)
  · exact Family.transfer (q:=t10_24) ![0,1,2,3,4,9,5,6,7,8] (by decide +kernel) (no10_24 h)
  · exact Family.transfer (q:=t10_14) ![0,1,2,3,4,5,9,6,7,8] (by decide +kernel) (no10_14 h)
  · exact Family.transfer (q:=t10_17) ![0,1,2,3,4,5,6,9,7,8] (by decide +kernel) (no10_17 h)
  · exact Family.transfer (q:=t10_18) ![0,1,2,3,4,5,6,7,8,9] (by decide +kernel) (no10_18 h)
  · exact Family.transfer (q:=t10_19) ![0,1,2,3,4,5,6,7,8,9] (by decide +kernel) (no10_19 h)

theorem no9_9 (h : pending) : Family.reject 9 Registry.t9_9 := by
  apply Family.step _ (by decide)
  intro a
  fin_cases a
  · exact Family.transfer (q:=t10_9) ![0,1,2,3,9,4,5,6,7,8] (by decide +kernel) (no10_9 h)
  · exact Family.transfer (q:=t10_48) ![0,2,3,1,9,4,5,6,7,8] (by decide +kernel) (no10_48 h)
  · exact Family.transfer (q:=t10_48) ![0,1,3,2,9,4,5,6,7,8] (by decide +kernel) (no10_48 h)
  · exact Family.transfer (q:=t10_48) ![0,1,2,3,9,4,5,6,7,8] (by decide +kernel) (no10_48 h)
  · exact Family.transfer (q:=t10_25) ![0,1,2,3,4,5,9,6,7,8] (by decide +kernel) (no10_25 h)
  · exact Family.transfer (q:=t10_26) ![0,1,2,3,6,7,8,4,5,9] (by decide +kernel) (no10_26 h)
  · exact Family.transfer (q:=t10_21) ![0,1,2,3,4,5,6,7,8,9] (by decide +kernel) (no10_21 h)
  · exact Family.transfer (q:=t10_22) ![0,1,2,3,4,5,6,8,7,9] (by decide +kernel) (no10_22 h)
  · exact Family.transfer (q:=t10_22) ![0,1,2,3,4,5,6,7,8,9] (by decide +kernel) (no10_22 h)

theorem no9_10 (h : pending) : Family.reject 9 Registry.t9_10 := by
  apply Family.step _ (by decide)
  intro a
  fin_cases a
  · exact Family.transfer (q:=t10_10) ![0,1,2,3,9,4,5,6,7,8] (by decide +kernel) (no10_10 h)
  · exact Family.transfer (q:=t10_49) ![0,2,3,1,9,4,5,6,7,8] (by decide +kernel) (no10_49 h)
  · exact Family.transfer (q:=t10_49) ![0,1,3,2,9,4,5,6,7,8] (by decide +kernel) (no10_49 h)
  · exact Family.transfer (q:=t10_49) ![0,1,2,3,9,4,5,6,7,8] (by decide +kernel) (no10_49 h)
  · exact Family.transfer (q:=t10_26) ![0,1,2,3,4,5,9,6,7,8] (by decide +kernel) (no10_26 h)
  · exact Family.transfer (q:=t10_36) ![0,1,2,3,4,5,9,6,7,8] (by decide +kernel) (no10_36 h)
  · exact Family.transfer (q:=t10_22) ![0,1,2,3,4,5,6,9,7,8] (by decide +kernel) (no10_22 h)
  · exact Family.transfer (q:=t10_23) ![0,1,2,3,4,5,6,7,8,9] (by decide +kernel) (no10_23 h)
  · exact Family.transfer (q:=t10_24) ![0,1,2,3,4,5,6,7,8,9] (by decide +kernel) (no10_24 h)

theorem no9_11 (h : pending) : Family.reject 9 Registry.t9_11 := by
  apply Family.step _ (by decide)
  intro a
  fin_cases a
  · exact Family.transfer (q:=t10_11) ![0,1,2,3,9,4,5,6,7,8] (by decide +kernel) (no10_11 h)
  · exact Family.transfer (q:=t10_50) ![0,2,3,1,9,4,5,6,7,8] (by decide +kernel) (no10_50 h)
  · exact Family.transfer (q:=t10_50) ![0,1,3,2,9,4,5,6,7,8] (by decide +kernel) (no10_50 h)
  · exact Family.transfer (q:=t10_50) ![0,1,2,3,9,4,5,6,7,8] (by decide +kernel) (no10_50 h)
  · exact Family.transfer (q:=t10_27) ![0,1,2,3,4,5,6,7,8,9] (by decide +kernel) (no10_27 h)
  · exact Family.transfer (q:=t10_28) ![0,1,2,3,4,6,7,8,5,9] (by decide +kernel) (no10_28 h)
  · exact Family.transfer (q:=t10_28) ![0,1,2,3,4,5,7,8,6,9] (by decide +kernel) (no10_28 h)
  · exact Family.transfer (q:=t10_28) ![0,1,2,3,4,5,6,8,7,9] (by decide +kernel) (no10_28 h)
  · exact Family.transfer (q:=t10_28) ![0,1,2,3,4,5,6,7,8,9] (by decide +kernel) (no10_28 h)

theorem no9_12 (h : pending) : Family.reject 9 Registry.t9_12 := by
  apply Family.step _ (by decide)
  intro a
  fin_cases a
  · exact Family.transfer (q:=t10_12) ![0,1,2,3,9,4,5,6,7,8] (by decide +kernel) (no10_12 h)
  · exact Family.transfer (q:=t10_51) ![0,2,3,1,9,4,5,6,7,8] (by decide +kernel) (no10_51 h)
  · exact Family.transfer (q:=t10_51) ![0,1,3,2,9,4,5,6,7,8] (by decide +kernel) (no10_51 h)
  · exact Family.transfer (q:=t10_51) ![0,1,2,3,9,4,5,6,7,8] (by decide +kernel) (no10_51 h)
  · exact Family.transfer (q:=t10_28) ![0,1,2,3,4,5,6,9,7,8] (by decide +kernel) (no10_28 h)
  · exact Family.transfer (q:=t10_31) ![0,1,2,3,4,6,5,9,7,8] (by decide +kernel) (no10_31 h)
  · exact Family.transfer (q:=t10_31) ![0,1,2,3,4,5,6,9,7,8] (by decide +kernel) (no10_31 h)
  · exact Family.transfer (q:=t10_29) ![0,1,2,3,4,5,6,7,8,9] (by decide +kernel) (no10_29 h)
  · exact Family.transfer (q:=t10_30) ![0,1,2,3,4,5,6,7,8,9] (by decide +kernel) (no10_30 h)

theorem no9_13 (h : pending) : Family.reject 9 Registry.t9_13 := by
  apply Family.step _ (by decide)
  intro a
  fin_cases a
  · exact Family.transfer (q:=t10_13) ![0,1,2,3,9,4,5,6,7,8] (by decide +kernel) (no10_13 h)
  · exact Family.transfer (q:=t10_52) ![0,2,3,1,9,4,5,6,7,8] (by decide +kernel) (no10_52 h)
  · exact Family.transfer (q:=t10_52) ![0,1,3,2,9,4,5,6,7,8] (by decide +kernel) (no10_52 h)
  · exact Family.transfer (q:=t10_52) ![0,1,2,3,9,4,5,6,7,8] (by decide +kernel) (no10_52 h)
  · exact Family.transfer (q:=t10_29) ![0,1,2,3,4,5,9,6,7,8] (by decide +kernel) (no10_29 h)
  · exact Family.transfer (q:=t10_37) ![0,1,2,3,4,5,9,6,7,8] (by decide +kernel) (no10_37 h)
  · exact Family.transfer (q:=t10_32) ![0,1,2,3,4,5,6,7,8,9] (by decide +kernel) (no10_32 h)
  · exact Family.transfer (q:=t10_33) ![0,1,2,3,4,5,6,8,7,9] (by decide +kernel) (no10_33 h)
  · exact Family.transfer (q:=t10_33) ![0,1,2,3,4,5,6,7,8,9] (by decide +kernel) (no10_33 h)

theorem no9_14 (h : pending) : Family.reject 9 Registry.t9_14 := by
  apply Family.step _ (by decide)
  intro a
  fin_cases a
  · exact Family.transfer (q:=t10_14) ![0,1,2,3,9,4,5,6,7,8] (by decide +kernel) (no10_14 h)
  · exact Family.transfer (q:=t10_53) ![0,2,3,1,9,4,5,6,7,8] (by decide +kernel) (no10_53 h)
  · exact Family.transfer (q:=t10_53) ![0,1,3,2,9,4,5,6,7,8] (by decide +kernel) (no10_53 h)
  · exact Family.transfer (q:=t10_53) ![0,1,2,3,9,4,5,6,7,8] (by decide +kernel) (no10_53 h)
  · exact Family.transfer (q:=t10_30) ![0,1,2,3,4,5,9,6,7,8] (by decide +kernel) (no10_30 h)
  · exact Family.transfer (q:=t10_38) ![0,1,2,3,4,5,9,6,7,8] (by decide +kernel) (no10_38 h)
  · exact Family.transfer (q:=t10_33) ![0,1,2,3,4,5,6,9,7,8] (by decide +kernel) (no10_33 h)
  · exact Family.transfer (q:=t10_34) ![0,1,2,3,4,5,6,7,8,9] (by decide +kernel) (no10_34 h)
  · exact Family.transfer (q:=t10_35) ![0,1,2,3,4,5,6,7,8,9] (by decide +kernel) (no10_35 h)

theorem no9_15 (h : pending) : Family.reject 9 Registry.t9_15 := by
  apply Family.step _ (by decide)
  intro a
  fin_cases a
  · exact Family.transfer (q:=t10_15) ![0,1,2,3,9,4,5,6,7,8] (by decide +kernel) (no10_15 h)
  · exact Family.transfer (q:=t10_54) ![0,2,3,1,9,4,5,6,7,8] (by decide +kernel) (no10_54 h)
  · exact Family.transfer (q:=t10_54) ![0,1,3,2,9,4,5,6,7,8] (by decide +kernel) (no10_54 h)
  · exact Family.transfer (q:=t10_54) ![0,1,2,3,9,4,5,6,7,8] (by decide +kernel) (no10_54 h)
  · exact Family.transfer (q:=t10_31) ![0,1,2,3,4,9,5,6,7,8] (by decide +kernel) (no10_31 h)
  · exact Family.transfer (q:=t10_37) ![0,1,2,3,4,7,8,5,6,9] (by decide +kernel) (no10_37 h)
  · exact Family.transfer (q:=t10_38) ![0,1,2,3,4,7,8,5,6,9] (by decide +kernel) (no10_38 h)
  · exact Family.transfer (q:=t10_37) ![0,1,2,3,4,5,6,7,8,9] (by decide +kernel) (no10_37 h)
  · exact Family.transfer (q:=t10_38) ![0,1,2,3,4,5,6,7,8,9] (by decide +kernel) (no10_38 h)

theorem no9_16 (h : pending) : Family.reject 9 Registry.t9_16 := by
  apply Family.step _ (by decide)
  intro a
  fin_cases a
  · exact Family.transfer (q:=t10_16) ![0,1,2,3,9,4,5,6,7,8] (by decide +kernel) (no10_16 h)
  · exact Family.transfer (q:=t10_55) ![0,2,3,1,9,4,5,6,7,8] (by decide +kernel) (no10_55 h)
  · exact Family.transfer (q:=t10_55) ![0,1,3,2,9,4,5,6,7,8] (by decide +kernel) (no10_55 h)
  · exact Family.transfer (q:=t10_55) ![0,1,2,3,9,4,5,6,7,8] (by decide +kernel) (no10_55 h)
  · exact Family.transfer (q:=t10_32) ![0,1,2,3,4,9,5,6,7,8] (by decide +kernel) (no10_32 h)
  · exact Family.transfer (q:=t10_39) ![0,1,2,3,4,5,6,7,8,9] (by decide +kernel) (no10_39 h)
  · exact Family.transfer (q:=t10_40) ![0,1,2,3,4,5,7,8,6,9] (by decide +kernel) (no10_40 h)
  · exact Family.transfer (q:=t10_40) ![0,1,2,3,4,5,6,8,7,9] (by decide +kernel) (no10_40 h)
  · exact Family.transfer (q:=t10_40) ![0,1,2,3,4,5,6,7,8,9] (by decide +kernel) (no10_40 h)

theorem no9_17 (h : pending) : Family.reject 9 Registry.t9_17 := by
  apply Family.step _ (by decide)
  intro a
  fin_cases a
  · exact Family.transfer (q:=t10_17) ![0,1,2,3,9,4,5,6,7,8] (by decide +kernel) (no10_17 h)
  · exact Family.transfer (q:=t10_56) ![0,2,3,1,9,4,5,6,7,8] (by decide +kernel) (no10_56 h)
  · exact Family.transfer (q:=t10_56) ![0,1,3,2,9,4,5,6,7,8] (by decide +kernel) (no10_56 h)
  · exact Family.transfer (q:=t10_56) ![0,1,2,3,9,4,5,6,7,8] (by decide +kernel) (no10_56 h)
  · exact Family.transfer (q:=t10_33) ![0,1,2,3,4,9,5,6,7,8] (by decide +kernel) (no10_33 h)
  · exact Family.transfer (q:=t10_40) ![0,1,2,3,4,5,6,9,7,8] (by decide +kernel) (no10_40 h)
  · exact Family.transfer (q:=t10_43) ![0,1,2,3,4,5,6,9,7,8] (by decide +kernel) (no10_43 h)
  · exact Family.transfer (q:=t10_41) ![0,1,2,3,4,5,6,7,8,9] (by decide +kernel) (no10_41 h)
  · exact Family.transfer (q:=t10_42) ![0,1,2,3,4,5,6,7,8,9] (by decide +kernel) (no10_42 h)

theorem no9_18 (h : pending) : Family.reject 9 Registry.t9_18 := by
  apply Family.step _ (by decide)
  intro a
  fin_cases a
  · exact Family.transfer (q:=t10_18) ![0,1,2,3,9,4,5,6,7,8] (by decide +kernel) (no10_18 h)
  · exact Family.transfer (q:=t10_57) ![0,2,3,1,9,4,5,6,7,8] (by decide +kernel) (no10_57 h)
  · exact Family.transfer (q:=t10_57) ![0,1,3,2,9,4,5,6,7,8] (by decide +kernel) (no10_57 h)
  · exact Family.transfer (q:=t10_57) ![0,1,2,3,9,4,5,6,7,8] (by decide +kernel) (no10_57 h)
  · exact Family.transfer (q:=t10_34) ![0,1,2,3,4,9,5,6,7,8] (by decide +kernel) (no10_34 h)
  · exact Family.transfer (q:=t10_41) ![0,1,2,3,4,5,9,6,7,8] (by decide +kernel) (no10_41 h)
  · exact Family.transfer (q:=t10_44) ![0,1,2,3,4,5,6,7,8,9] (by decide +kernel) (no10_44 h)
  · exact Family.transfer (q:=t10_45) ![0,1,2,3,4,5,6,8,7,9] (by decide +kernel) (no10_45 h)
  · exact Family.transfer (q:=t10_45) ![0,1,2,3,4,5,6,7,8,9] (by decide +kernel) (no10_45 h)

theorem no9_19 (h : pending) : Family.reject 9 Registry.t9_19 := by
  apply Family.step _ (by decide)
  intro a
  fin_cases a
  · exact Family.transfer (q:=t10_19) ![0,1,2,3,9,4,5,6,7,8] (by decide +kernel) (no10_19 h)
  · exact Family.transfer (q:=t10_58) ![0,2,3,1,9,4,5,6,7,8] (by decide +kernel) (no10_58 h)
  · exact Family.transfer (q:=t10_58) ![0,1,3,2,9,4,5,6,7,8] (by decide +kernel) (no10_58 h)
  · exact Family.transfer (q:=t10_58) ![0,1,2,3,9,4,5,6,7,8] (by decide +kernel) (no10_58 h)
  · exact Family.transfer (q:=t10_35) ![0,1,2,3,4,9,5,6,7,8] (by decide +kernel) (no10_35 h)
  · exact Family.transfer (q:=t10_42) ![0,1,2,3,4,5,9,6,7,8] (by decide +kernel) (no10_42 h)
  · exact Family.transfer (q:=t10_45) ![0,1,2,3,4,5,6,9,7,8] (by decide +kernel) (no10_45 h)
  · exact Family.transfer (q:=t10_46) ![0,1,2,3,4,5,6,7,8,9] (by decide +kernel) (no10_46 h)
  · exact Family.transfer (q:=t10_47) ![0,1,2,3,4,5,6,7,8,9] (by decide +kernel) (no10_47 h)

theorem no9_20 (h : pending) : Family.reject 9 Registry.t9_20 := by
  apply Family.step _ (by decide)
  intro a
  fin_cases a
  · exact Family.transfer (q:=t10_20) ![0,1,2,9,3,4,5,6,7,8] (by decide +kernel) (no10_20 h)
  · exact Family.transfer (q:=t10_115) ![0,2,1,9,3,4,5,6,7,8] (by decide +kernel) (no10_115 h)
  · exact Family.transfer (q:=t10_115) ![0,1,2,9,3,4,5,6,7,8] (by decide +kernel) (no10_115 h)
  · exact Family.transfer (q:=t10_48) ![0,1,2,5,6,7,8,3,4,9] (by decide +kernel) (no10_48 h)
  · exact Family.transfer (q:=t10_49) ![0,1,2,5,6,7,8,3,4,9] (by decide +kernel) (no10_49 h)
  · exact Family.transfer (q:=t10_48) ![0,1,2,3,4,7,8,5,6,9] (by decide +kernel) (no10_48 h)
  · exact Family.transfer (q:=t10_49) ![0,1,2,3,4,7,8,5,6,9] (by decide +kernel) (no10_49 h)
  · exact Family.transfer (q:=t10_48) ![0,1,2,3,4,5,6,7,8,9] (by decide +kernel) (no10_48 h)
  · exact Family.transfer (q:=t10_49) ![0,1,2,3,4,5,6,7,8,9] (by decide +kernel) (no10_49 h)

theorem no9_21 (h : pending) : Family.reject 9 Registry.t9_21 := by
  apply Family.step _ (by decide)
  intro a
  fin_cases a
  · exact Family.transfer (q:=t10_21) ![0,1,2,9,3,4,5,6,7,8] (by decide +kernel) (no10_21 h)
  · exact Family.transfer (q:=t10_116) ![0,2,1,9,3,4,5,6,7,8] (by decide +kernel) (no10_116 h)
  · exact Family.transfer (q:=t10_116) ![0,1,2,9,3,4,5,6,7,8] (by decide +kernel) (no10_116 h)
  · exact Family.transfer (q:=t10_59) ![0,1,2,3,4,9,5,6,7,8] (by decide +kernel) (no10_59 h)
  · exact Family.transfer (q:=t10_63) ![0,1,2,5,6,7,8,3,4,9] (by decide +kernel) (no10_63 h)
  · exact Family.transfer (q:=t10_50) ![0,1,2,3,4,5,6,7,8,9] (by decide +kernel) (no10_50 h)
  · exact Family.transfer (q:=t10_51) ![0,1,2,3,4,5,7,8,6,9] (by decide +kernel) (no10_51 h)
  · exact Family.transfer (q:=t10_51) ![0,1,2,3,4,5,6,8,7,9] (by decide +kernel) (no10_51 h)
  · exact Family.transfer (q:=t10_51) ![0,1,2,3,4,5,6,7,8,9] (by decide +kernel) (no10_51 h)

theorem no9_22 (h : pending) : Family.reject 9 Registry.t9_22 := by
  apply Family.step _ (by decide)
  intro a
  fin_cases a
  · exact Family.transfer (q:=t10_22) ![0,1,2,9,3,4,5,6,7,8] (by decide +kernel) (no10_22 h)
  · exact Family.transfer (q:=t10_117) ![0,2,1,9,3,4,5,6,7,8] (by decide +kernel) (no10_117 h)
  · exact Family.transfer (q:=t10_117) ![0,1,2,9,3,4,5,6,7,8] (by decide +kernel) (no10_117 h)
  · exact Family.transfer (q:=t10_60) ![0,1,2,3,4,9,5,6,7,8] (by decide +kernel) (no10_60 h)
  · exact Family.transfer (q:=t10_73) ![0,1,2,5,6,7,8,3,4,9] (by decide +kernel) (no10_73 h)
  · exact Family.transfer (q:=t10_51) ![0,1,2,3,4,5,6,9,7,8] (by decide +kernel) (no10_51 h)
  · exact Family.transfer (q:=t10_54) ![0,1,2,3,4,5,6,9,7,8] (by decide +kernel) (no10_54 h)
  · exact Family.transfer (q:=t10_52) ![0,1,2,3,4,5,6,7,8,9] (by decide +kernel) (no10_52 h)
  · exact Family.transfer (q:=t10_53) ![0,1,2,3,4,5,6,7,8,9] (by decide +kernel) (no10_53 h)

theorem no9_23 (h : pending) : Family.reject 9 Registry.t9_23 := by
  apply Family.step _ (by decide)
  intro a
  fin_cases a
  · exact Family.transfer (q:=t10_23) ![0,1,2,9,3,4,5,6,7,8] (by decide +kernel) (no10_23 h)
  · exact Family.transfer (q:=t10_118) ![0,2,1,9,3,4,5,6,7,8] (by decide +kernel) (no10_118 h)
  · exact Family.transfer (q:=t10_118) ![0,1,2,9,3,4,5,6,7,8] (by decide +kernel) (no10_118 h)
  · exact Family.transfer (q:=t10_61) ![0,1,2,3,4,9,5,6,7,8] (by decide +kernel) (no10_61 h)
  · exact Family.transfer (q:=t10_85) ![0,1,2,3,4,9,5,6,7,8] (by decide +kernel) (no10_85 h)
  · exact Family.transfer (q:=t10_52) ![0,1,2,3,4,5,9,6,7,8] (by decide +kernel) (no10_52 h)
  · exact Family.transfer (q:=t10_55) ![0,1,2,3,4,5,6,7,8,9] (by decide +kernel) (no10_55 h)
  · exact Family.transfer (q:=t10_56) ![0,1,2,3,4,5,6,8,7,9] (by decide +kernel) (no10_56 h)
  · exact Family.transfer (q:=t10_56) ![0,1,2,3,4,5,6,7,8,9] (by decide +kernel) (no10_56 h)

theorem no9_24 (h : pending) : Family.reject 9 Registry.t9_24 := by
  apply Family.step _ (by decide)
  intro a
  fin_cases a
  · exact Family.transfer (q:=t10_24) ![0,1,2,9,3,4,5,6,7,8] (by decide +kernel) (no10_24 h)
  · exact Family.transfer (q:=t10_119) ![0,2,1,9,3,4,5,6,7,8] (by decide +kernel) (no10_119 h)
  · exact Family.transfer (q:=t10_119) ![0,1,2,9,3,4,5,6,7,8] (by decide +kernel) (no10_119 h)
  · exact Family.transfer (q:=t10_62) ![0,1,2,3,4,9,5,6,7,8] (by decide +kernel) (no10_62 h)
  · exact Family.transfer (q:=t10_86) ![0,1,2,3,4,9,5,6,7,8] (by decide +kernel) (no10_86 h)
  · exact Family.transfer (q:=t10_53) ![0,1,2,3,4,5,9,6,7,8] (by decide +kernel) (no10_53 h)
  · exact Family.transfer (q:=t10_56) ![0,1,2,3,4,5,6,9,7,8] (by decide +kernel) (no10_56 h)
  · exact Family.transfer (q:=t10_57) ![0,1,2,3,4,5,6,7,8,9] (by decide +kernel) (no10_57 h)
  · exact Family.transfer (q:=t10_58) ![0,1,2,3,4,5,6,7,8,9] (by decide +kernel) (no10_58 h)

theorem no9_25 (h : pending) : Family.reject 9 Registry.t9_25 := by
  apply Family.step _ (by decide)
  intro a
  fin_cases a
  · exact Family.transfer (q:=t10_25) ![0,1,2,9,3,4,5,6,7,8] (by decide +kernel) (no10_25 h)
  · exact Family.transfer (q:=t10_120) ![0,2,1,9,3,4,5,6,7,8] (by decide +kernel) (no10_120 h)
  · exact Family.transfer (q:=t10_120) ![0,1,2,9,3,4,5,6,7,8] (by decide +kernel) (no10_120 h)
  · exact Family.transfer (q:=t10_59) ![0,1,2,6,7,8,3,4,5,9] (by decide +kernel) (no10_59 h)
  · exact Family.transfer (q:=t10_60) ![0,1,2,6,7,8,3,5,4,9] (by decide +kernel) (no10_60 h)
  · exact Family.transfer (q:=t10_60) ![0,1,2,6,7,8,3,4,5,9] (by decide +kernel) (no10_60 h)
  · exact Family.transfer (q:=t10_59) ![0,1,2,3,4,5,6,7,8,9] (by decide +kernel) (no10_59 h)
  · exact Family.transfer (q:=t10_60) ![0,1,2,3,4,5,6,8,7,9] (by decide +kernel) (no10_60 h)
  · exact Family.transfer (q:=t10_60) ![0,1,2,3,4,5,6,7,8,9] (by decide +kernel) (no10_60 h)

theorem no9_26 (h : pending) : Family.reject 9 Registry.t9_26 := by
  apply Family.step _ (by decide)
  intro a
  fin_cases a
  · exact Family.transfer (q:=t10_26) ![0,1,2,9,3,4,5,6,7,8] (by decide +kernel) (no10_26 h)
  · exact Family.transfer (q:=t10_121) ![0,2,1,9,3,4,5,6,7,8] (by decide +kernel) (no10_121 h)
  · exact Family.transfer (q:=t10_121) ![0,1,2,9,3,4,5,6,7,8] (by decide +kernel) (no10_121 h)
  · exact Family.transfer (q:=t10_63) ![0,1,2,3,4,5,9,6,7,8] (by decide +kernel) (no10_63 h)
  · exact Family.transfer (q:=t10_73) ![0,1,2,3,5,4,9,6,7,8] (by decide +kernel) (no10_73 h)
  · exact Family.transfer (q:=t10_73) ![0,1,2,3,4,5,9,6,7,8] (by decide +kernel) (no10_73 h)
  · exact Family.transfer (q:=t10_60) ![0,1,2,3,4,5,6,9,7,8] (by decide +kernel) (no10_60 h)
  · exact Family.transfer (q:=t10_61) ![0,1,2,3,4,5,6,7,8,9] (by decide +kernel) (no10_61 h)
  · exact Family.transfer (q:=t10_62) ![0,1,2,3,4,5,6,7,8,9] (by decide +kernel) (no10_62 h)

end V13.BranchTen
