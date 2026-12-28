import Mathlib

namespace PauliLift

theorem pairAngle (c s : ℝ) (hc : c^2+s^2 = 1) :
  (c*c + (-s)*(-s) = 1) ∧ (c*s + (-s)*c = 0) ∧
    (c*(-s)+(-s)*c = -2*s*c) ∧
    (c*c + (-s)*s)^2+(2*s*c)^2 = 1 := by
  refine ⟨by nlinarith,by ring,by ring,?_⟩
  calc
    _ = (c^2+s^2)^2 := by ring
    _ = _ := by rw [hc]; norm_num

theorem flipContribution (c s : ℝ) (hc : c^2+s^2 = 1) :
   (2*c)^2 + (c^2+s^2) + 2*(2*c)*c = 8*c^2+1 := by
  nlinarith

theorem halfAngle (r : ℝ) (hr : r ≤ 1/50) :
   49520*6000*(1/2:ℝ)^2/(6000+49520*(1-(1/2:ℝ)^2)) -
      41500*(1-r) < -38000 := by
  linarith

theorem low (c s d : ℝ) (hc : c^2 ≤ 1)
    (hs : 5 < s) (hd' : d < 2) :
    2+2*d*((8*c^2+1)/16) < s := by nlinarith

#print axioms pairAngle
#print axioms flipContribution
#print axioms halfAngle
#print axioms low
end PauliLift
