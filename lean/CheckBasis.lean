import CoreBeams
namespace Wave.SOS
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem basis2 : checkBasis 2 = true := by decide +kernel
theorem basis4 : checkBasis 4 = true := by decide +kernel
#print axioms basis2
#print axioms basis4
end Wave.SOS
