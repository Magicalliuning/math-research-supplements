import Mathlib
namespace DoubleReadout

theorem split (x y t c : ℝ) :
    x^2+y^2-2*t*c*x*y =
      2*(1-t*c)*((x+y)/2)^2+2*(1+t*c)*((x-y)/2)^2 := by ring

theorem twoCharges (g u v : ℝ) :
    (g*u+v)^2 ≤ 4*g^2*u^2+4/3*v^2 := by
  nlinarith only [sq_nonneg (3*g*u-v)]

theorem ledger (a b g u v z x y : ℝ) (hb : 0 ≤ b) (hab : 4*b ≤ a)
    (hv : 0 ≤ v) (ht : u+v=1)
    (hg : 0 ≤ g)
    (hx : 2*x ≤ 1+u)
    (hy : 2*y ≤ 3+z+g+4*g*u+4*v) (hz : z ≤ 3/4+4*g) :
    a*x+b*y ≤ a+b/2*(15/4+9*g) := by
  have i : 0 ≤ a := by linarith
  have first := mul_le_mul_of_nonneg_left hx i
  have second := mul_le_mul_of_nonneg_left hy hb
  have third := mul_le_mul_of_nonneg_left hz hb
  have fourth := mul_le_mul_of_nonneg_right hab hv
  have fifth := mul_nonneg (mul_nonneg hb hg) (show 0 ≤ 1-u by linarith)
  have h1 : a*u+a*v=a := by rw [← mul_add,ht,mul_one]
  linarith only [first,second,third,fourth,fifth,h1]

theorem dominance (t c : ℝ) (ht : 0 ≤ t) (hc : 0 ≤ c) :
    4*(1-t*c) ≤ (2+c)^2*(1+t*c) := by
  have h := mul_nonneg ht hc
  nlinarith only [mul_nonneg (sq_nonneg (2+c)) h,h,hc,sq_nonneg c]

theorem envelope (t c : ℝ) (ht : 48/125 ≤ t) (hu : t ≤ 77/200)
    (hc : 0 ≤ c) (hd : c ≤ 1) :
    (459/1250)*(8*(2+c)^2*(1+t*c)+(51-36*c^2)*(1-t*c))
       ≤ 16*(99/100)*(2+c)*(1-t*c)*(1+t*c) := by
  have h2 : t^2 ≤ (77/200:ℝ)^2 := by nlinarith
  have hn : 0 ≤ c^3 := pow_nonneg hc 3
  have hi : c^3 ≤ c := by nlinarith [mul_nonneg hc (show 0 ≤ 1-c^2 by nlinarith)]
  have a : 67/10 ≤ 16*(99/100)-(459/1250)*(32-19*t) := by linarith
  have b : 1 ≤ -(32*(99/100)*t^2)-(459/1250)*(-28+32*t) := by linarith
  have k : -(86/10) ≤ -(16*(99/100)*t^2)-(459/1250)*(44*t) := by linarith
  have hj : c^3 ≤ c^2 := by nlinarith [mul_nonneg (sq_nonneg c) (sub_nonneg.mpr hd)]
  linarith only [mul_le_mul_of_nonneg_right a hc, mul_le_mul_of_nonneg_right b (sq_nonneg c),
    mul_le_mul_of_nonneg_right k hn, hi,hj,hd]

theorem phase (a b c d e g r : ℝ) (hc : c^2+g^2=1) (hr : r^2=3) :
    ((2+c)*a+g*d)^2 + ((2+c)*b-g*e)^2 + r^2*(d^2+e^2) =
    (2+c)*((2+c)*(a^2+b^2)+(2-c)*(d^2+e^2)+2*g*(a*d-b*e)) := by
  linear_combination (d^2+e^2)*hc + (d^2+e^2)*hr

#print axioms split
#print axioms twoCharges
#print axioms ledger
#print axioms dominance
#print axioms envelope
#print axioms phase
end DoubleReadout
