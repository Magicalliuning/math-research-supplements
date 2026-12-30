import Attach2At0

namespace V13.BranchTen
open Registry (I Word)
set_option maxHeartbeats 2500000
set_option maxRecDepth 9000

theorem no1_0 (h : pending) : Family.reject 9 Registry.t1_0 := by
  apply Family.step _ (by decide)
  intro a
  fin_cases a
  · exact Family.transfer (q:=Registry.t2_0) ![0,1] (by decide +kernel) (no2_0 h)

end V13.BranchTen
