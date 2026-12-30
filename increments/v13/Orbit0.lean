import Arm0Part0
import Arm0Part1
namespace V13.Tube
set_option maxHeartbeats 6000000
set_option maxRecDepth 9000

def branch0 : Node := .ask 6 ![b0_1,
  b0_2,
  b0_3,
  b0_4,
  b0_5,
  b0_14,
  .back 6 6 [],
  b0_15,
  b0_16,
  b0_28,
  b0_29,
  b0_30,
  b0_31]
theorem kernel0 : verify sample 0 [] branch0 = true := by
  rw [branch0,verify,Bool.and_eq_true,List.all_eq_true]
  refine ⟨by decide,?_⟩
  intro j _
  fin_cases j
  · exact check0p0
  · exact check0p1
  · exact check0p2
  · exact check0p3
  · exact check0p4
  · exact check0p5
  · decide +kernel
  · exact check0p7
  · exact check0p8
  · exact check0p9
  · exact check0p10
  · exact check0p11
  · exact check0p12

theorem reject0 : rejectedRoot sample 0 := reject 0 branch0 kernel0

end V13.Tube
#print axioms V13.Tube.reject0
