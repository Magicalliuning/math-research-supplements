import Attach5At0

namespace V13.BranchTen
open Registry (I Word)
set_option maxHeartbeats 2500000
set_option maxRecDepth 9000

theorem no4_0 (h : pending) : Family.reject 9 Registry.t4_0 := by
  apply Family.step _ (by decide)
  intro a
  fin_cases a
  · exact Family.transfer (q:=Registry.t5_0) ![0,1,2,3,4] (by decide +kernel) (no5_0 h)
  · exact Family.transfer (q:=Registry.t5_1) ![0,2,3,1,4] (by decide +kernel) (no5_1 h)
  · exact Family.transfer (q:=Registry.t5_1) ![0,1,3,2,4] (by decide +kernel) (no5_1 h)
  · exact Family.transfer (q:=Registry.t5_1) ![0,1,2,3,4] (by decide +kernel) (no5_1 h)

theorem no4_1 (h : pending) : Family.reject 9 Registry.t4_1 := by
  apply Family.step _ (by decide)
  intro a
  fin_cases a
  · exact Family.transfer (q:=Registry.t5_1) ![0,1,4,2,3] (by decide +kernel) (no5_1 h)
  · exact Family.transfer (q:=Registry.t5_4) ![0,1,4,2,3] (by decide +kernel) (no5_4 h)
  · exact Family.transfer (q:=Registry.t5_2) ![0,1,2,3,4] (by decide +kernel) (no5_2 h)
  · exact Family.transfer (q:=Registry.t5_3) ![0,1,2,3,4] (by decide +kernel) (no5_3 h)

theorem no4_2 (h : pending) : Family.reject 9 Registry.t4_2 := by
  apply Family.step _ (by decide)
  intro a
  fin_cases a
  · exact Family.transfer (q:=Registry.t5_2) ![0,4,1,2,3] (by decide +kernel) (no5_2 h)
  · exact Family.transfer (q:=Registry.t5_5) ![0,1,2,3,4] (by decide +kernel) (no5_5 h)
  · exact Family.transfer (q:=Registry.t5_6) ![0,1,3,2,4] (by decide +kernel) (no5_6 h)
  · exact Family.transfer (q:=Registry.t5_6) ![0,1,2,3,4] (by decide +kernel) (no5_6 h)

theorem no4_3 (h : pending) : Family.reject 9 Registry.t4_3 := by
  apply Family.step _ (by decide)
  intro a
  fin_cases a
  · exact Family.transfer (q:=Registry.t5_3) ![0,4,1,2,3] (by decide +kernel) (no5_3 h)
  · exact Family.transfer (q:=Registry.t5_6) ![0,1,4,2,3] (by decide +kernel) (no5_6 h)
  · exact Family.transfer (q:=Registry.t5_7) ![0,1,2,3,4] (by decide +kernel) (no5_7 h)
  · exact Family.transfer (q:=Registry.t5_8) ![0,1,2,3,4] (by decide +kernel) (no5_8 h)

end V13.BranchTen
