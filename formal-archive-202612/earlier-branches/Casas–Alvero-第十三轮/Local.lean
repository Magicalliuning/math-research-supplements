import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Tactic.Positivity

namespace CAOffdiag

theorem outsideBound (base lowered cost actual : ℤ)
    (h : base - lowered ≤ cost) (a : lowered ≤ actual) :
    base ≤ cost + actual := by linarith

theorem rolleCount (gain loss interior : ℤ)
    (g : loss + 1 ≤ gain) (h : gain - loss ≤ interior) :
    0 < interior := by linarith

theorem weightStep (first second total tail : ℚ) :
    (total-tail)*first+tail*second =
      total*first+tail*(second-first) := by ring

theorem strictGap (u v gap extra : ℚ)
    (g : 0 < gap) (h : 1 ≤ extra) (s : u < gap) (a : 0 ≤ v) :
    u < v + extra * gap := by
  nlinarith [mul_nonneg (sub_nonneg.mpr h) g.le]

theorem tailDegree (m c : ℤ) :
    2*(m+c) + (2*m*c+c*(c-1)) =
      2*m*(c+1)+(c+1)*c := by ring

theorem twoRows (u v w z a b : ℤ)
    (h : u*a+v*b=0) (k : w*a+z*b=0) (n : a ≠ 0) :
    u*z-v*w=0 := by
  have t : (u*z-v*w)*a=0 := by
    calc
      _ = z*(u*a+v*b)-v*(w*a+z*b) := by ring
      _ = 0 := by rw [h,k]; ring
  exact (mul_eq_zero.mp t).resolve_right n

theorem divideTail (x y a b c d : ℤ) (m : ℕ) :
    (x^m*(a+b*x))*(y^m*(c+d*y)) -
    (x^m*(c+d*x))*(y^m*(a+b*y)) =
    x^m*y^m*(y-x)*(a*d-b*c) := by ring

theorem localRows :
    (55*1 - 36*11 : ℤ) % 59 = 13 ∧
    (53*3^3*55 + 5*4^4*36 : ℤ) % 59 = 0 ∧
    (53*3^3*11 + 5*4^4 : ℤ) % 59 = 29 := by decide

theorem frozenColumn (u v w z a : ℤ) :
    u*(z+a*w)-w*(v+a*u)=u*z-w*v := by ring

theorem liftingMinor :
    (55*35-11*24 : ℤ) % 59 = 9 ∧
    (-351918468938399219 : ℤ) % (59^2) = 59*24 ∧
    (-351921083585827119 : ℤ) % (59^2) = 59*35 := by decide

#print axioms frozenColumn
#print axioms liftingMinor
#print axioms outsideBound
#print axioms rolleCount
#print axioms weightStep
#print axioms strictGap
#print axioms tailDegree
#print axioms twoRows
#print axioms divideTail
#print axioms localRows
end CAOffdiag
