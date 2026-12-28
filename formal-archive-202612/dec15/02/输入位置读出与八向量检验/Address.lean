import Mathlib

namespace AddressTest

noncomputable def bil (x y u v : ℝ) : ℝ :=
  (727/1000)*x*u + (2931/2000)*(x*v+y*u) - (3/4)*y*v

theorem mplus (x y : ℝ) :
  0 ≤ 1618/1000*x^2+1668/1000*y^2+bil x y x y := by
  unfold bil
  nlinarith only [sq_nonneg (4690*x+2931*y), sq_nonneg y]

theorem mminus (x y : ℝ) :
  0 ≤ 1618/1000*x^2+1668/1000*y^2-bil x y x y := by
  unfold bil
  nlinarith only [sq_nonneg (1782*x-2931*y), sq_nonneg y]

theorem core (x y u v : ℝ) :
  2*bil x y u v ≤ 1618/1000*(x^2+u^2)+1668/1000*(y^2+v^2) := by
  have p := mplus (x-u) (y-v)
  have m := mminus (x+u) (y+v)
  unfold bil at *
  linarith only [p,m]

theorem transverse (x y : ℝ) :
    x*y ≤ (1668/3000)*(x^2+y^2) := by
  nlinarith only [sq_nonneg (x-y),sq_nonneg x,sq_nonneg y]

theorem price (h e r m a u v w : ℝ)
    (bound : r + 954/1000*m ≤ 4*1668/3000 + (1618/1000-1668/3000)*h/2)
    (value : e ≤ r + 954/1000*(2+a-2*u)-v*w) :
    e ≤ 5194/1000 + 954/1000*(a-m-2*u) +
      (1618/1000-1668/3000)*(h-2)/2-v*w := by
  linarith only [bound,value]

#print axioms mplus
#print axioms mminus
#print axioms core
#print axioms transverse
#print axioms price
end AddressTest
