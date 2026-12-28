import Mathlib
namespace OneCharge

theorem transform (x y q : ℝ) :
    (x-q*y)^2-(y-q*x)^2=(1-q^2)*(x^2-y^2) := by ring

theorem lift (y r q : ℝ) :
    (1+q)*(y-r)=(y-q*r)-(r-q*y) := by ring

theorem complete (w z u v c : ℝ) :
    (w-z)^2 + 2*c*(u-v)*z =
      (z-w+c*(u-v))^2+2*c*(u-v)*(w-c*u)+c^2*(u^2-v^2) := by ring

theorem commute (x m : ℝ) (hp : x ≠ 0) (hm : m^2*x^2 ≤ x^2) :
    0 ≤ x*(1-m)*x := by
  have ht : 0 < x^2 := sq_pos_of_ne_zero hp
  have hk : m ≤ 1 := by
    by_contra! h
    nlinarith [mul_pos (show 0 < m^2-1 by nlinarith) ht]
  nlinarith [mul_nonneg (sub_nonneg.mpr hk) ht.le]

theorem separation (s t : ℝ) (hs : 5 < s) (hS : s ≤ 26/5)
    (ht : s*t=2) :
    (s-2)*(2/17)+2*(2/17)-2*(1-t)*(32/17*(1-208/289)) < -1/50 := by
  have hp : t ≤ 2/5 := by nlinarith
  linarith

theorem cancel (s t : ℝ) (ht : s*t=2) :
    (s-2)*t^2+2*(1-t)^2-2*(1-t)=0 := by linear_combination t*ht

theorem alignment :
    let x : ℝ := 16/17
    let w : ℝ := 2*x*208/289-x
    0 < w ∧ 2*x+2*w = 4*x*208/289 := by norm_num

#print axioms transform
#print axioms lift
#print axioms complete
#print axioms commute
#print axioms separation
#print axioms cancel
#print axioms alignment
end OneCharge
