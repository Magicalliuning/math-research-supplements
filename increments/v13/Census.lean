import Nine
import Extensions1X0

namespace V13.Registry

set_option maxHeartbeats 2000000
set_option maxRecDepth 9000

theorem census (h : pending) : ¬attainable 9 :=
  finish (not1_0 h)

theorem lowerTen (h : pending) : 10 ≤ minimum := by
  have a := intervalNine.1
  have b : minimum ≠ 9 := fun e => census h (e ▸ (show attainable minimum from least.1))
  omega

end V13.Registry
