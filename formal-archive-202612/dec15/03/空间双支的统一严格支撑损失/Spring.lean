import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace Spring

theorem spectral (a b c d g : ℝ) (pos : 0 < g) (phi : g^2 = 1+g) :
    2*(a*b+b*c+c*d) ≤ g*(a^2+b^2+c^2+d^2) := by
  apply le_of_mul_le_mul_left _ pos
  linarith [sq_nonneg (g*a-b), sq_nonneg (g*d-c),
    mul_nonneg pos.le (sq_nonneg (b-c)), congrArg (fun z => z*(b^2+c^2)) phi]

theorem defect (p q u v : ℝ) :
 (p+u)*(q+v) - (q+v)^2 - (p*q-q^2) =
  (p-2*q)*v+q*u+u*v-v^2 := by ring

theorem monotone (a b x A : ℝ) :
 (a+x*b)*b - (b-x*a)*a = x*(a^2+b^2) ∧
 -a*(A-(a+x*b)) + b*(b-x*a) = a^2+b^2-a*A := by
 constructor <;> ring

theorem tangent (t r z : ℝ) (hz : 0 ≤ z) :
   2*t*r*z ≤ (t^2+r^2)*z := by
 linarith [mul_nonneg hz (sq_nonneg (t-r))]

theorem joint (u v X r m h d x : ℝ)
 (hn : 0 ≤ v) (hx : r*h ≤ d-m*x) (hr : r^2 = 1-m) :
 (1-m)*u - v*(d-m*x) - 2*r*X ≤ r*(r*u-v*h-2*X) := by
 linarith [mul_le_mul_of_nonneg_left hx hn, congrArg (fun z => z*u) hr]

#print axioms spectral
#print axioms defect
#print axioms monotone
#print axioms tangent
#print axioms joint
end Spring
