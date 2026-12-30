import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Order.Field.Rat

namespace CAJoint

-- Choosing the derivative terms in two orders in (1).
theorem rowWeight (n h i : ℕ) (hi : i ≤ h) (hh : h ≤ n) :
    n.choose i * (n-i).choose (n-h) = n.choose h * h.choose i := by
  rw [Nat.choose_mul hi, ← Nat.choose_symm (show n-h ≤ n-i by omega)]
  congr 2
  omega

theorem adjacentWeight (d l : ℕ) (hl : 1 ≤ l) :
    d.choose l * l = d * (d-1).choose (l-1) := by
  simpa only [Nat.choose_one_right] using Nat.choose_mul (n:=d) hl

theorem splitTie (p A T mu : ℚ) (h : (p-1)*T=1+mu) :
    A+1+mu+T=A+p*T := by linear_combination -h

theorem laterGrid (p A T mu v l b : ℚ) (h : (p-1)*T=1+mu)
    (hT : b < T) (hl : 1 < l) (hv : A+1+mu-(l-1)*b ≤ v) :
    A+p*T < v + l*T := by
  have hpos := mul_pos (sub_pos.mpr hl) (sub_pos.mpr hT)
  linarith only [h,hv,hpos]

theorem strictOffGrid (p T k A v : ℚ) (hv : 2+A ≤ v)
    (ht : (p-k)*T < 2) : A+p*T < v+k*T := by linarith only [hv,ht]

theorem afterTop (r k t A v b : ℚ) (hv : A-b ≤ v)
    (hk : b < (k-r)*t) : A+r*t < v+k*t := by linarith only [hv,hk]

theorem commonDepth (D j : ℚ) :
    2*j*D+(2*j)=(2*j)*(D+1) := by ring

theorem upperTranslation (v l : ℤ) :
    -(2*v+2*(-1)-l^2+1)=1-2*v+l^2 := by ring

theorem lowerTranslation (v l : ℤ) :
    -((-1)-(1-2*v+l^2)+2*v+1-l^2+1) =
      -v-l^2 + 3*(l^2-v) := by ring

theorem endpointIdentity (W U V H : ℤ) :
    -(-H^2+2*W*H) - (U*V+U^2) =
    (H-W)^2-(W^2+U*V+U^2) := by ring

theorem ternarySquare (W U : ℤ) :
    W^2 + U*W + U^2 = (U-W)^2+3*W*U := by ring

theorem twoDirections {F : Type*} [Field F] (z w a : F)
    (h : (z-w)^2=a^2) : z-w=a ∨ z-w= -a := by
  have g : (z-w-a)*(z-w-(-a))=0 := by
    linear_combination h
  simpa only [mul_eq_zero,sub_eq_zero] using g

theorem quadraticOne (x y z : ℚ) :
    (-1/4)*(10*x^2)+(-1/42)*(-70*y)+(1/56)*(-280*z^2+560*y*z)
      = (5/3)*(y-(3/2)*x^2-3*z^2+6*y*z) := by ring

theorem quadraticTwo (x y z : ℚ) :
    (2/15)*(10*x^2)+(1/105)*(-70*y)+(-1/168)*(-280*z^2+560*y*z)
      = (-2/3)*(y-2*x^2-(5/2)*z^2+5*y*z) := by ring

theorem tailBound (c beta t v : ℚ) (h : t < (7-c)*beta)
    (hv : (9-c)*beta ≤ v) : 2*beta < v-t := by linarith

theorem firstMarkBound (b x y : ℚ) (hb : 0 < b)
    (hx : 2*b ≤ x) (hy : b ≤ y) : 2*b < x+y := by linarith

theorem strictHigh (c v b e h : ℚ) (hv : c*v ≤ c*(2*b))
    (hb : c*(2*b) ≤ e) (he : e < h) : c*v < h := by linarith

theorem lowUniqueness (b v : ℚ) (hb : 0 < b) (hv : v=b) (ht : 2*b ≤ v) :
    False := by linarith

theorem doubleZeros (X : ℚ) :
    72*(1-X + X*(X-1)/2 - X*(X-1)*(X-2)/6 +
      10*X*(X-1)*(X-2)*(X-3)*(X-4)*(X-5)/720)
      = (X-1)^2*(X-2)^2*(X-3)*(X-6) := by ring


end CAJoint

#print axioms CAJoint.rowWeight
#print axioms CAJoint.adjacentWeight
#print axioms CAJoint.splitTie
#print axioms CAJoint.laterGrid
#print axioms CAJoint.strictOffGrid
#print axioms CAJoint.afterTop
#print axioms CAJoint.commonDepth
#print axioms CAJoint.upperTranslation
#print axioms CAJoint.lowerTranslation
#print axioms CAJoint.endpointIdentity
#print axioms CAJoint.ternarySquare
#print axioms CAJoint.twoDirections
#print axioms CAJoint.quadraticOne
#print axioms CAJoint.quadraticTwo
#print axioms CAJoint.tailBound
#print axioms CAJoint.firstMarkBound
#print axioms CAJoint.strictHigh
#print axioms CAJoint.lowUniqueness
#print axioms CAJoint.doubleZeros
