import Arm6Part0
import Arm6Part1
import Arm6Part2
import Arm6Part3
import Arm6Part4
namespace V13.Tube
set_option maxHeartbeats 6000000
set_option maxRecDepth 9000

def branch6 : Node := .ask 7 ![b6_1,
  b6_11,
  b6_17,
  b6_18,
  b6_19,
  b6_20,
  .close [(0,0,32231143),(8,8,1633148),(11,11,1170425),(7,6,64965284)],
  .back 7 7 [],
  b6_43,
  b6_44,
  b6_54,
  b6_63,
  b6_72]
theorem kernel6 : verify sample 6 [] branch6 = true := by
  rw [branch6,verify,Bool.and_eq_true,List.all_eq_true]
  refine ⟨by decide,?_⟩
  intro j _
  fin_cases j
  · exact check6p0
  · exact check6p1
  · exact check6p2
  · exact check6p3
  · exact check6p4
  · exact check6p5
  · decide +kernel
  · decide +kernel
  · exact check6p8
  · exact check6p9
  · exact check6p10
  · exact check6p11
  · exact check6p12

theorem reject6 : rejectedRoot sample 6 := reject 6 branch6 kernel6

end V13.Tube
#print axioms V13.Tube.reject6
