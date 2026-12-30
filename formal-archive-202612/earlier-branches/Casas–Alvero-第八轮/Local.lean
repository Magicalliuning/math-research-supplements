import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.LinearCombination
import Mathlib.Algebra.Order.Field.Rat

namespace CASmall

theorem commonDegree (s d D : ℤ) (h : d=s-1) : s+(D-d)=D+1 := by omega

theorem heightStep (n D h L : ℚ) (hh : 0≤h) (hn : 2*(D+1)≤n)
    (hM : (n-D-1)*h ≤ 2*L) : n*h ≤ 4*L := by
  nlinarith [mul_nonneg (show 0 ≤ n-2*(D+1) by linarith) hh]

theorem discriminantBalance (q h ε S a : ℚ) (h0 : 0 ≤ h)
    (h1 : -2*(q-1)*q*h ≤ S)
    (h2 : S ≤ q*q*(ε-a)+4*(q-1)*q*h)
    (hq : 0 < q) : a ≤ ε+6*h := by
  apply le_of_mul_le_mul_left _ (show 0 < q*q by positivity)
  linarith [mul_nonneg (le_of_lt hq) h0]

theorem fourierBudget (u v w r a ε : ℚ)
    (ha : 0 ≤ a) (hr : 1/2 ≤ r)
    (hu : u ≤ ε) (hv : v ≤ ε) (hw : w ≤ ε)
    (h : r*a ≤ u+v+w) : a ≤ 6*ε := by
  nlinarith [mul_nonneg (show 0 ≤ r-1/2 by linarith) ha]

theorem moment (m e ε a : ℚ) (hε : 128*e*m^2*ε=1)
    (ha : a ≤ 6*e*ε) : 16*m^2*a < 1 := by
  linarith [mul_le_mul_of_nonneg_left ha (sq_nonneg m)]

theorem cancellation (m u v : ℚ) (hu : 0 ≤ u)
    (h1 : 4*m*u ≤ 1) (h2 : 4*v ≤ 1) (h : 1 ≤ (m-1)*u+v) : False := by
  linarith

theorem smallDegree (b e Q h : ℚ)
    (h0 : 0≤h) (hb : 0≤b) (h1 : b≤e*Q)
    (lo : 1 < 32*b^2*h) (hi : 32*(e*Q)^2*h ≤ 1) : False := by
  have h2 : b^2≤(e*Q)^2 := by nlinarith
  linarith [mul_le_mul_of_nonneg_right h2 h0]

theorem latticeStep (e p b t : ℕ) (hp : p≤e) (ht : t≤b) :
    p*t≤e*b := Nat.mul_le_mul hp ht

theorem rankZeroDegree (l k D : ℤ) (h : l=1+D-k) :
    l+k-1=D := by omega

#print axioms commonDegree
#print axioms heightStep
#print axioms discriminantBalance
#print axioms fourierBudget
#print axioms moment
#print axioms cancellation
#print axioms smallDegree
#print axioms latticeStep
#print axioms rankZeroDegree
end CASmall
