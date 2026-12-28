import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
namespace Secant31

-- Twice the real part of the polarized cubic multiplier.
theorem multiplier (a b c d : ℝ) :
    2*(((a^2+b^2)*a-(c^2+d^2)*c)*(a-c)+((a^2+b^2)*b-(c^2+d^2)*d)*(b-d)) =
    (a^2+b^2+c^2+d^2)*((a-c)^2+(b-d)^2)+((a^2+b^2)-(c^2+d^2))^2 := by
  ring

-- m = q times the probability pairing, b = q times real overlap energy.
theorem combined (q m b l mu xi p j H : ℝ)
    (hm : 5/6 ≤ m) (hl : l ≤ m/40) (hp : p ≤ 2*q-1)
    (hmu : q-m+l-27/80 ≤ mu) (hx : m-2*b-l-27/80 ≤ xi)
    (hj : 16*xi ≤ j) (h : H = j/4+2*mu+xi-p) :
    19/40 - 2*b ≤ xi ∧ 43/40 - 10*b ≤ H := by constructor <;> linarith

theorem binary (q r n j H : ℝ)
    (h : H = j/4+2*(q-1)*n+(n-2*r)-(2*q-1)*n)
    (hJ : 16*(n-2*r) ≤ j) : H = j/4-2*r ∧ 4*n-10*r ≤ H := by
  constructor <;> linarith

theorem lower (C L X R D : ℝ) (hc : (99/100)^2 ≤ C)
    (hl : 0 ≤ L) (hu : L ≤ 13/50) (hx : X ≤ 1/25) (hr : 0 ≤ R)
    (hs : (19/40)*C-L^2/2 ≤ R^2) (hd : 4*R-10*X ≤ D) : 11/5 < D := by
  have hh : 13/20 < R := by
    by_contra! hn
    nlinarith [mul_nonneg (sub_nonneg.mpr hu) (show 0 ≤ 13/50+L by linarith),
        mul_nonneg (sub_nonneg.mpr hn) (show 0 ≤ 13/20+R by linarith)]
  linarith

theorem upper (B D E : ℝ) (hb : 0 ≤ B) (hb' : B ≤ 1/5)
    (he : E*(199/100) ≤ 12) (hd : D^2/2 ≤ 1/3+2*(27/80)+B^2+9/40*E) :
    D < 11/5 := by
  by_contra! hn
  nlinarith [mul_nonneg (sub_nonneg.mpr hb') (show 0 ≤ 1/5+B by linarith),
    mul_nonneg (sub_nonneg.mpr hn) (show 0 ≤ D+11/5 by linarith)]

theorem cone (D : ℝ)
    (hl : 2*(141/100)*(99/100) -
        (2*(17/12)+2*(6/5+4/3)^2/(1+99/100))/8 ≤ D)
    (hu : D ≤ 17/12*(1+1/8)) : False := by linarith

theorem radicand (q d X : ℝ) (hq : 2 ≤ q) (he : q*d^2=X^2)
    (hx : 0 ≤ X) (hu : X ≤ 2/5) : 21/25 ≤ 1-d^2-X^2/2 := by
  nlinarith [mul_nonneg (sub_nonneg.mpr hq) (sq_nonneg d),
    mul_nonneg (sub_nonneg.mpr hu) (show 0 ≤ 2/5+X by linarith)]

theorem small_dimensions :
    (1:ℝ)-(2/5)^2/2-(2/5)^2/2 = 21/25 ∧
    (1:ℝ)-(2/5)^2/2-(2/5)^2/2 < 22/25 ∧
    (1:ℝ)-(2/5)^2/3-(2/5)^2/2 < 22/25 ∧
    (21:ℝ)/25 ≤ 1-(2/5)^2/3-(2/5)^2/2 := by norm_num

theorem gap (q d X r : ℝ) (hq : 2 ≤ q) (he : q*d^2=X^2)
    (hx : 0 ≤ X) (hu : X ≤ 2/5) (hr : 0 ≤ r) (heq : r^2=1-d^2-X^2/2)
    (hf : 4*r ≤ 2/5*(2*(10/7)+8*(10/7)/(1+19/20))) : False := by
  have hs := radicand q d X hq he hx hu
  have h : r ≤ 9/10 := by linarith
  nlinarith [mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ 9/10+r by linarith)]

theorem radicals : (141/100:ℝ)^2 < 2 ∧ (2:ℝ) < (17/12)^2 ∧
    (2:ℝ) < (6/5)^4 ∧ (3:ℝ) < (4/3)^4 ∧
    (1:ℝ)/20 < (9/40)^2 ∧ (1:ℝ)/40 < (1/6)^2 ∧
    (12:ℝ)/(1+99/100)+19/6 < 10 ∧ (10:ℝ) < (19/6)^2 := by norm_num

#print axioms multiplier
#print axioms combined
#print axioms binary
#print axioms lower
#print axioms upper
#print axioms cone
#print axioms radicand
#print axioms small_dimensions
#print axioms gap
#print axioms radicals
end Secant31
