import Attach6At0

namespace V13.BranchTen
open Registry (I Word)
set_option maxHeartbeats 2500000
set_option maxRecDepth 9000

theorem no5_0 (h : pending) : Family.reject 9 Registry.t5_0 := by
  apply Family.step _ (by decide)
  intro a
  fin_cases a
  · exact Family.transfer (q:=Registry.t6_0) ![0,1,2,3,4,5] (by decide +kernel) (no6_0 h)
  · exact Family.transfer (q:=Registry.t6_1) ![0,2,3,4,1,5] (by decide +kernel) (no6_1 h)
  · exact Family.transfer (q:=Registry.t6_1) ![0,1,3,4,2,5] (by decide +kernel) (no6_1 h)
  · exact Family.transfer (q:=Registry.t6_1) ![0,1,2,4,3,5] (by decide +kernel) (no6_1 h)
  · exact Family.transfer (q:=Registry.t6_1) ![0,1,2,3,4,5] (by decide +kernel) (no6_1 h)

theorem no5_1 (h : pending) : Family.reject 9 Registry.t5_1 := by
  apply Family.step _ (by decide)
  intro a
  fin_cases a
  · exact Family.transfer (q:=Registry.t6_1) ![0,1,2,5,3,4] (by decide +kernel) (no6_1 h)
  · exact Family.transfer (q:=Registry.t6_4) ![0,2,1,5,3,4] (by decide +kernel) (no6_4 h)
  · exact Family.transfer (q:=Registry.t6_4) ![0,1,2,5,3,4] (by decide +kernel) (no6_4 h)
  · exact Family.transfer (q:=Registry.t6_2) ![0,1,2,3,4,5] (by decide +kernel) (no6_2 h)
  · exact Family.transfer (q:=Registry.t6_3) ![0,1,2,3,4,5] (by decide +kernel) (no6_3 h)

theorem no5_2 (h : pending) : Family.reject 9 Registry.t5_2 := by
  apply Family.step _ (by decide)
  intro a
  fin_cases a
  · exact Family.transfer (q:=Registry.t6_2) ![0,1,5,2,3,4] (by decide +kernel) (no6_2 h)
  · exact Family.transfer (q:=Registry.t6_9) ![0,1,5,2,3,4] (by decide +kernel) (no6_9 h)
  · exact Family.transfer (q:=Registry.t6_5) ![0,1,2,3,4,5] (by decide +kernel) (no6_5 h)
  · exact Family.transfer (q:=Registry.t6_6) ![0,1,2,4,3,5] (by decide +kernel) (no6_6 h)
  · exact Family.transfer (q:=Registry.t6_6) ![0,1,2,3,4,5] (by decide +kernel) (no6_6 h)

theorem no5_3 (h : pending) : Family.reject 9 Registry.t5_3 := by
  apply Family.step _ (by decide)
  intro a
  fin_cases a
  · exact Family.transfer (q:=Registry.t6_3) ![0,1,5,2,3,4] (by decide +kernel) (no6_3 h)
  · exact Family.transfer (q:=Registry.t6_10) ![0,1,5,2,3,4] (by decide +kernel) (no6_10 h)
  · exact Family.transfer (q:=Registry.t6_6) ![0,1,2,5,3,4] (by decide +kernel) (no6_6 h)
  · exact Family.transfer (q:=Registry.t6_7) ![0,1,2,3,4,5] (by decide +kernel) (no6_7 h)
  · exact Family.transfer (q:=Registry.t6_8) ![0,1,2,3,4,5] (by decide +kernel) (no6_8 h)

theorem no5_4 (h : pending) : Family.reject 9 Registry.t5_4 := by
  apply Family.step _ (by decide)
  intro a
  fin_cases a
  · exact Family.transfer (q:=Registry.t6_4) ![0,5,1,2,3,4] (by decide +kernel) (no6_4 h)
  · exact Family.transfer (q:=Registry.t6_9) ![0,3,4,1,2,5] (by decide +kernel) (no6_9 h)
  · exact Family.transfer (q:=Registry.t6_10) ![0,3,4,1,2,5] (by decide +kernel) (no6_10 h)
  · exact Family.transfer (q:=Registry.t6_9) ![0,1,2,3,4,5] (by decide +kernel) (no6_9 h)
  · exact Family.transfer (q:=Registry.t6_10) ![0,1,2,3,4,5] (by decide +kernel) (no6_10 h)

theorem no5_5 (h : pending) : Family.reject 9 Registry.t5_5 := by
  apply Family.step _ (by decide)
  intro a
  fin_cases a
  · exact Family.transfer (q:=Registry.t6_5) ![0,5,1,2,3,4] (by decide +kernel) (no6_5 h)
  · exact Family.transfer (q:=Registry.t6_11) ![0,1,2,3,4,5] (by decide +kernel) (no6_11 h)
  · exact Family.transfer (q:=Registry.t6_12) ![0,1,3,4,2,5] (by decide +kernel) (no6_12 h)
  · exact Family.transfer (q:=Registry.t6_12) ![0,1,2,4,3,5] (by decide +kernel) (no6_12 h)
  · exact Family.transfer (q:=Registry.t6_12) ![0,1,2,3,4,5] (by decide +kernel) (no6_12 h)

theorem no5_6 (h : pending) : Family.reject 9 Registry.t5_6 := by
  apply Family.step _ (by decide)
  intro a
  fin_cases a
  · exact Family.transfer (q:=Registry.t6_6) ![0,5,1,2,3,4] (by decide +kernel) (no6_6 h)
  · exact Family.transfer (q:=Registry.t6_12) ![0,1,2,5,3,4] (by decide +kernel) (no6_12 h)
  · exact Family.transfer (q:=Registry.t6_15) ![0,1,2,5,3,4] (by decide +kernel) (no6_15 h)
  · exact Family.transfer (q:=Registry.t6_13) ![0,1,2,3,4,5] (by decide +kernel) (no6_13 h)
  · exact Family.transfer (q:=Registry.t6_14) ![0,1,2,3,4,5] (by decide +kernel) (no6_14 h)

theorem no5_7 (h : pending) : Family.reject 9 Registry.t5_7 := by
  apply Family.step _ (by decide)
  intro a
  fin_cases a
  · exact Family.transfer (q:=Registry.t6_7) ![0,5,1,2,3,4] (by decide +kernel) (no6_7 h)
  · exact Family.transfer (q:=Registry.t6_13) ![0,1,5,2,3,4] (by decide +kernel) (no6_13 h)
  · exact Family.transfer (q:=Registry.t6_16) ![0,1,2,3,4,5] (by decide +kernel) (no6_16 h)
  · exact Family.transfer (q:=Registry.t6_17) ![0,1,2,4,3,5] (by decide +kernel) (no6_17 h)
  · exact Family.transfer (q:=Registry.t6_17) ![0,1,2,3,4,5] (by decide +kernel) (no6_17 h)

theorem no5_8 (h : pending) : Family.reject 9 Registry.t5_8 := by
  apply Family.step _ (by decide)
  intro a
  fin_cases a
  · exact Family.transfer (q:=Registry.t6_8) ![0,5,1,2,3,4] (by decide +kernel) (no6_8 h)
  · exact Family.transfer (q:=Registry.t6_14) ![0,1,5,2,3,4] (by decide +kernel) (no6_14 h)
  · exact Family.transfer (q:=Registry.t6_17) ![0,1,2,5,3,4] (by decide +kernel) (no6_17 h)
  · exact Family.transfer (q:=Registry.t6_18) ![0,1,2,3,4,5] (by decide +kernel) (no6_18 h)
  · exact Family.transfer (q:=Registry.t6_19) ![0,1,2,3,4,5] (by decide +kernel) (no6_19 h)

end V13.BranchTen
