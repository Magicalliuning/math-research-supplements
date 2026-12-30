import Orbit0
import Orbit1
import Orbit2
import Orbit3
import Orbit4
import Orbit5
namespace V13.Tube
set_option maxRecDepth 9000
set_option maxHeartbeats 6000000
theorem kernel1 : verify sample 1 [] branch1 = true := by decide +kernel
theorem kernel2 : verify sample 2 [] branch2 = true := by decide +kernel
theorem kernel3 : verify sample 3 [] branch3 = true := by decide +kernel
theorem kernel4 : verify sample 4 [] branch4 = true := by decide +kernel
theorem kernel5 : verify sample 5 [] branch5 = true := by decide +kernel
end V13.Tube
#print axioms V13.Tube.kernel5
