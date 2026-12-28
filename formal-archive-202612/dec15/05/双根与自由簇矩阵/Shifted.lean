import Mathlib

namespace Shifted

theorem hessian (q h s t m d : ℝ) (hq : q + h = 1) :
    q*m + h*(s*t - d) = m - h*(m+d-s*t) := by
  linear_combination m*hq

theorem differences (q h wi wj x y a b l d : ℝ) (hi : wi = q+h*(2*x+a))
    (hj : wj = q+h*(2*y+b)) :
    2*(q*l - h*d + h*((x+a)*(y+b)-x*y)) =
      a*wj + b*wi - (q*(a+b-2*l)+2*h*d) := by
  rw [hi, hj]
  ring

theorem compensation (q h wi wj a b l d u v w : ℝ) (hq : q+h=1)
    (hu : u^2 = a*wj) (hv : v^2 = b*wi)
    (hw : 2*w = a*wj+b*wi-(q*(a+b-2*l)+2*h*d)) (hbound : w ≤ u*v) :
    (u-v)^2 ≤ q*(a+b-2*l-d)+(2-q)*d := by
  have hs : 2*(q+h)*d=2*d := by rw [hq]; ring
  nlinarith [hs]

theorem blend (q h a b s t x y l d : ℝ) :
    q*l - h*d + h*((x+s*a)*(y+s*b)-(x+t*a)*(y+t*b)) -
      h*(s-t)^2*a*b =
    q*l - h*d + h*(s-t)*(a*(y+t*b)+b*(x+t*a)) := by ring

#print axioms hessian
#print axioms differences
#print axioms compensation
#print axioms blend
end Shifted
