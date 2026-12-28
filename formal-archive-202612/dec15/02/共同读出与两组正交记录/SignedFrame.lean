import Mathlib
namespace SignedFrame

theorem twist (x y a b t : ℝ) :
    (x-(1-t)*a)*(y-(1-t)*b) - (1-t)*(x-a)*(y-b) =
    t*(x*y-(1-t)*a*b) := by ring

theorem signed (s t n g r d z w S h : ℝ)
    (hs : s=1+t+2*d) (ht : s*t=2)
    (hw : w+z=n-(1-t^2)*g) (hh : h=r-(1-t)*(g-S)/4) :
    s*n-4*r-d*(2*g-S) = (d+1-t)*S+s*(w+z-2*t*h) := by
  linear_combination g*hs + (2*h-t*g)*ht - s*hw + 4*hh

theorem distortion (g a t y : ℝ) :
    (y-2*(1-t)*a+(1-t)^2*g)-(y-(1-t^2)*g)=2*(1-t)*(g-a) := by ring

theorem loss (s d t S v w b h e : ℝ) (hs : 0 < s)
    (ht : s*t=2)
    (he : w+v-2*t*b ≥ -e) :
    (d+1-t)*S-4*(h-b)-s*e ≤ (d+1-t)*S+s*(w+v-2*t*h) := by
  nlinarith only [mul_nonneg hs.le (sub_nonneg.mpr he),congrArg (· * h) ht,congrArg (· * b) ht]

theorem amplification (t : ℝ) (ht : t < 1) :
    4*(1+(1-t)/2)^2-4*(1-(1-t^2)/4) = 6*(1-t) ∧
    0 < 6*(1-t) := by
  constructor
  · ring
  · linarith

#print axioms twist
#print axioms signed
#print axioms distortion
#print axioms loss
#print axioms amplification
end SignedFrame
