import Mathlib

/-! Local lemmas for the arbitrary-phase calculation. -/
namespace A402459.PhaseSplit

theorem sharedOrders (l s t u v : ℕ)
    (hs : s+t = l) (hb : 2*(u+v) < l)
    (hc : s+u = t+v ∨ (l ≤ s+u ∧ l ≤ t+v)) :
    s+u = t+v ∧ s ≤ t+u+v ∧ t ≤ s+u+v := by omega

theorem extraShared {K : Type*} [Field K] (d e R A B : K)
    (hd : d ≠ 0) (hR : R ≠ 0) :
    2*A + B*R*(2*e/(R*d)) = 2*(A*d+B*e)/d := by
  field_simp

theorem strictCost (q g : ℝ) (hq : 0 < q) :
    q/3 ≤ (2*g^2+(q-g)^2)/(2*q) := by
  rw [le_div_iff₀ (by positivity : 0 < 2*q)]
  nlinarith [sq_nonneg (3*g-q)]

theorem conjugateDiff {K : Type*} [Field K] [CharZero K]
    (a b x y Q : K) (ha : a ≠ 0) (hb : b ≠ 0)
    (hx : 2*a*x = Q) (hy : 2*b*y = Q) :
    x - y = -(Q/(2*(a*b)))*(a-b) := by
  field_simp
  linear_combination b*hx - a*hy

theorem determinantDvd {K : Type*} [CommRing K]
    (a b x y X Y Q h k : K)
    (hx : a*x+b*y = Q*h) (hy : a*X+b*Y = Q*k) :
    a*(x*Y-X*y) = Q*(h*Y-k*y) := by
  linear_combination Y*hx - y*hy

theorem area {K : Type*} [CommRing K]
    (a b c x y z t : K) (ha : a*x = t) (hb : b*y = t) (hc : c*z = t) :
    (a*b*c)*((b-a)*(z-x)-(c-a)*(y-x)) =
      t*((b-a)*(c-a)*(c-b)) := by
  linear_combination b*c*(c-b)*ha - a*c*(c-a)*hb + a*b*(b-a)*hc

theorem twoFibres (g a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b)
    (he : 2*(g : ℤ)-2 = -(a : ℤ) - (b : ℤ)) :
    a = 1 ∧ b = 1 ∧ g = 0 := by omega

#print axioms sharedOrders
#print axioms extraShared
#print axioms strictCost
#print axioms conjugateDiff
#print axioms determinantDvd
#print axioms area
#print axioms twoFibres
end A402459.PhaseSplit
