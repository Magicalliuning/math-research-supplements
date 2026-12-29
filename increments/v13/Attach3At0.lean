import Attach4At0

namespace V13.BranchTen
open Registry (I Word)
set_option maxHeartbeats 2500000
set_option maxRecDepth 9000

theorem no3_0 (h : pending) : Family.reject 9 Registry.t3_0 := by
  apply Family.step _ (by decide)
  intro a
  fin_cases a
  · exact Family.transfer (q:=Registry.t4_0) ![0,1,2,3] (by decide +kernel) (no4_0 h)
  · exact Family.transfer (q:=Registry.t4_1) ![0,2,1,3] (by decide +kernel) (no4_1 h)
  · exact Family.transfer (q:=Registry.t4_1) ![0,1,2,3] (by decide +kernel) (no4_1 h)

theorem no3_1 (h : pending) : Family.reject 9 Registry.t3_1 := by
  apply Family.step _ (by decide)
  intro a
  fin_cases a
  · exact Family.transfer (q:=Registry.t4_1) ![0,3,1,2] (by decide +kernel) (no4_1 h)
  · exact Family.transfer (q:=Registry.t4_2) ![0,1,2,3] (by decide +kernel) (no4_2 h)
  · exact Family.transfer (q:=Registry.t4_3) ![0,1,2,3] (by decide +kernel) (no4_3 h)

end V13.BranchTen
