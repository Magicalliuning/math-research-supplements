import SOSData

namespace QuquintSOS

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 12288 in
theorem audited : lower (allTerms rows) = 10453352572172 := by decide +kernel

end QuquintSOS
