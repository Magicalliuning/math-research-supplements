import Mathlib

/-! Local algebra behind the order proof and its seam certificate. -/
namespace A402459.RadicalOrder

theorem quadratic (B C u v : ℤ) :
    C * (B * u - v)^2 =
      (u^2 + C*v^2 - 2*B*C*u*v) + (B^2*C-1)*u^2 := by ring

theorem cubic (B C u v : ℤ) :
    C * (B * u - v)^2 * (v+2*B*u) =
      (C*v^3 - 3*u^2*v + 2*B*u^3) + (B^2*C-1)*(2*B*u^3-3*u^2*v) := by ring

theorem fifthGap (s a err : ℚ) (he : err < 1 / 40)
    (h0 : 2*a+s=1) (h1 : 4/5 ≤ (1+s)/2 + 1/5 + err)
    (h2 : s ≤ 2/5 + err) (h3 : 4/5 ≤ max a s + 3/10 + err) :
    False := by
  rcases max_choice a s with h | h <;> rw [h] at h3 <;> linarith

theorem seam (T w W H z e : ℚ)
    (h1 : T*w = W+1+z) (h2 : T*z = H+e) :
    T^2*w = (W+1)*T + H + e := by
  linear_combination T*h1 + h2

theorem shiftDiff (X W p q r : ℚ) :
    25*((X^2*W-r)-2*(X*W-q)+(W-p)) =
      25*(X-1)^2*W - 25*(r-2*q+p) := by ring

theorem columnStep (x y z i j k : ℚ) :
    25*((3*z-k)-2*(3*y-j)+(3*x-i)) =
      3*(25*(z-2*y+x)) - 25*(k-2*j+i) := by ring

theorem fourDifferences (w a b c d e p : ℚ)
    (h : e = 1/2 - w - 2*p) :
    5*a-3*w+2*p = 1/2 -
      (4*(25*(b-2*a+w))+3*(25*(c-2*b+a))+2*(25*(d-2*c+b))+
       25*(e-2*d+c))/25 := by
  rw [h]
  ring

theorem endpointSquare (N z c b : ℚ)
    (hc : c^2 = z) (hb : b^2 = z+1/2) :
    (2*N*c*b)^2 = 2*(N*z)*(2*(N*z)+N) := by
  rw [mul_pow, mul_pow, hc, hb]
  ring

theorem endpointBounds (N x u v : ℚ)
    (hN : 0 ≤ N) (hu : 0 ≤ u) (h1 : u ≤ x) (h2 : x ≤ v) :
    2*u*(2*u+N) ≤ 2*x*(2*x+N) ∧ 2*x*(2*x+N) ≤ 2*v*(2*v+N) := by
  have hx := hu.trans h1
  have hv := hx.trans h2
  constructor <;> gcongr

theorem orbitLift (m : ZMod 25) : -(m^2) = (7*m)^2 := by
  rw [mul_pow, show (7 : ZMod 25)^2 = -1 by decide, neg_one_mul]

theorem phaseUnits : ((3 : ZMod 25)^10 = -1) ∧ ((7 : ZMod 25)^2 = -1) := by
  decide

theorem scaleSlack : 81*25*4*3 < (3:ℕ)^10 ∧
    100 * 3^10 + 300 * 3^5 < (3:ℕ)^15 := by decide

#print axioms quadratic
#print axioms cubic
#print axioms fifthGap
#print axioms seam
#print axioms shiftDiff
#print axioms columnStep
#print axioms fourDifferences
#print axioms endpointSquare
#print axioms endpointBounds
#print axioms orbitLift
#print axioms phaseUnits
#print axioms scaleSlack
end A402459.RadicalOrder
