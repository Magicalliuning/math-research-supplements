import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Data.Rat.Lemmas

namespace TwoDouble
variable {R : Type} [CommRing R]

theorem doubleIdentity (n : R) :
    72*(1-n)+36*n*(n-1)-12*n*(n-1)*(n-2)+
      n*(n-1)*(n-2)*(n-3)*(n-4)*(n-5) =
    (n-1)^2*(n-2)^2*(n-3)*(n-6) := by ring

theorem binaryOne (z u v w h : ℤ) (hz : z=0 ∨ z=1)
    (hu : u=0 ∨ u=2-3*z) (hv : v=0 ∨ v=3-6*z-4*u)
    (hw : w=0 ∨ w=4-10*z-10*u-5*v)
    (hh : h=0 ∨ h=5-15*z-20*u-15*v-6*w)
    (he : -60+30*z-10*u+5*v-3*w+2*h=0) :
    z=1 ∧ u= -1 ∧ v=0 ∧ w=0 ∧ h=10 := by
  omega

theorem binaryTwo (u v w h : ℤ)
    (hv : v=0 ∨ v= -3-4*u)
    (hw : w=0 ∨ w= -6-10*u-5*v)
    (hh : h=0 ∨ h= -10-20*u-15*v-6*w)
    (he : 30+20*u-5*v+2*w-h=0) :
    u= -1 ∧ v=0 ∧ w=0 ∧ h=10 := by
  omega

theorem symmetricPair (u v w h : ℤ)
    (hv : v=0 ∨ v=5-4*u ∨ v=5+4*u)
    (hw : w=0 ∨ w=9-5*v-10*u ∨ w= -9+5*v-10*u)
    (hh : h=0 ∨ h=14-15*v-20*u-6*w ∨ h=14-15*v+20*u+6*w) :
    -90+20*u-5*v+2*w-h ≠ 0 := by
  omega

theorem corrFour (n : R) :
    2*n*(n-1)*(n-2)*(n-3)-n*(n-1)*(n-2)*(n-3)*(n-4)*(n-5) =
      -n*(n-1)*(n-2)*(n-3)^2*(n-6) := by ring

theorem corrFive (n : R) :
    n*(n-1)*(n-2)*(n-3)*(n-4)-n*(n-1)*(n-2)*(n-3)*(n-4)*(n-5) =
      n*(n-1)*(n-2)*(n-3)*(n-4)*(6-n) := by ring

theorem triangular (x y z : R) :
    (x^4-4*x^3+6*x^2-4*x) + 1 = (x-1)^4 ∧
    (y^5-5*y^4+10*y^3-10*y^2+5*z*y) = y^2*(y^3-5*y^2+10*y-10)+5*z*y := by
  constructor <;> ring

theorem smallFactor (x y z w : R)
    (h1 : 6*w= -1) (h2 : z-2*w=0) (h3 : y-2*z+w=0)
    (h4 : 3*(x-2*y+z)= -1) :
    6*x = -6 := by
  linear_combination 2*h4+12*h3+18*h2+4*h1

theorem regroup (n x y : R) :
    (n-1)^2*(n-2)^2*(n-3)*(n-6)*10 -
      n*(n-1)*(n-2)*(n-3)^2*(n-6)*15*x +
      n*(n-1)*(n-2)*(n-3)*(n-4)*(6-n)*6*y =
    (n-1)*(n-2)*(n-3)*(n-6)*
      (10*(n-1)*(n-2)-15*n*(n-3)*x-6*n*(n-4)*y) := by ring

theorem lowerGap (a x y : ℚ) (h : x ≤ a) (k : 2*a < x+y) : a<y := by linarith
end TwoDouble

#print axioms TwoDouble.doubleIdentity
#print axioms TwoDouble.binaryOne
#print axioms TwoDouble.binaryTwo
#print axioms TwoDouble.symmetricPair
#print axioms TwoDouble.corrFour
#print axioms TwoDouble.corrFive
#print axioms TwoDouble.triangular
#print axioms TwoDouble.smallFactor
#print axioms TwoDouble.regroup
#print axioms TwoDouble.lowerGap
