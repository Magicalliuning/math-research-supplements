import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
namespace Canopy

theorem kernelSecond :
    (2:ℝ)*(81/2-216/3+144/4) = 9 ∧ (2:ℝ)*(9/2-12/3)=1 := by norm_num

theorem width (z : ℝ) (h0 : 0 ≤ z) (h1 : z ≤ 1) :
    (1-2*z+2*z^2)/12 ≤ 1/12 := by nlinarith

theorem covariance (e k : ℝ) (h : e^2 ≤ (9+9-2*k)/12) :
    6*e^2 ≤ 9-k := by linarith

theorem separation (p q t s y : ℝ) :
    t*p+(1-t)*y-(s*q+1-s) =
    s*(p-q)-(1-t)*(1-y)-(t-s)*(1-p) := by ring

theorem jacobian (a r : ℝ) :
    (1+a)*1-(-r)*1=1+r+a := by ring

theorem tail (p q a y : ℝ) :
    (p-q)*(1+a) + (1-y) + a*(1-p) =
    p-q+1-y+a*(1-q) := by ring

theorem products (a b c d : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) :
    8*a*b*c*d ≤ (a*b+c*d)*(a+c)*(b+d) := by
  linarith [sq_nonneg (a*b-c*d), mul_nonneg (mul_nonneg hb hd) (sq_nonneg (a-c)),
    mul_nonneg (mul_nonneg ha hc) (sq_nonneg (b-d))]

theorem pair (p q z : ℝ) (hq : 0 ≤ q) (hp : p ≤ 1) (h : q ≤ p)
    (hz : 0 ≤ z) (ht : z ≤ 1) :
    8*(1-q)*(p-q+1-z)*p*(p-q+z) ≤
      ((1-q)*(p-q+1-z)+p*(p-q+z))*(1+(p-q))*(1+2*(p-q)) := by
  have aux := products (1-q) (p-q+1-z) p (p-q+z)
    (by linarith) (by linarith) (by linarith) (by linarith)
  linarith

theorem reject (b t : ℝ) (hb : 0 ≤ b) (hm : b ≤ 3/8)
    (ht : 2/3 ≤ t) :
    9*b^2*(1+1/2)^2 < (1+t/2)^2+b^2*(2*(1/2)*8) := by
  nlinarith [mul_nonneg (sub_nonneg.mpr hm) (show 0 ≤ 3/8+b by linarith)]

theorem square :
    (1:ℝ)-(9/5)/2+(4/5)/3 = 11/30 ∧
    (1:ℝ)/2-(9/5)/3+(4/5)/4 = 1/10 ∧
    (11:ℝ)/30-11/3*(1/10)=0 ∧
    (2:ℝ)-(4/5)/2=8/5 ∧
    (-22:ℝ)/3*(1/2-(4/5)/3)+(11/3)^2*(1/3-(4/5)/4)=11/135 ∧
    (11:ℝ)/135 > 0 := by norm_num

#print axioms kernelSecond
#print axioms width
#print axioms covariance
#print axioms separation
#print axioms jacobian
#print axioms tail
#print axioms products
#print axioms pair
#print axioms reject
#print axioms square
end Canopy
