import Mathlib
namespace PairDefect

theorem expand (o b w z : ℝ) :
    w*z*o^2 = w*z*o*b - w*z*b^2/4 + w*z*(o-b/2)^2 := by ring

theorem mixed (a b c d : ℝ) :
    4*(a*b-c*d/2)-(2*a^2-c^2+2*b^2-d^2) =
    (c-d)^2-2*(a-b)^2 := by ring

theorem mismatch (a b : ℝ) :
    (a+b)^2 ≤ 2*a^2+2*b^2 := by nlinarith [sq_nonneg (a-b)]

theorem shift (a b : ℝ) :
    (a+b/2)^2 ≤ 3*a^2/2 + 3*b^2/4 := by nlinarith [sq_nonneg (a-b)]

theorem formula (s m g v d r f k y b : ℝ)
    (hm : 4*m-g=4*d+f-2*k-b)
    (hr : v=3*g/4+y-r) :
    s*(s+1)/4*(2-g)+(3*g/4-v)-s*(m-g/4) =
    s*(s+1)/4*(2-g)+r+s/4*(b+2*k)-s/4*f-s*d-y := by
  linear_combination -s/4*hm-hr

theorem criterion (s e h o p r : ℝ) (hs : 519/100 ≤ s) (hS : s ≤ 520/100)
    (he : 0 ≤ e) (hh : 0 ≤ h)
    (bound : h ≤ e/5) (co : o ≤ e) (hp : p ≤ e/2)
    (hr : 0 ≤ r) :
    0 ≤ s*(s+1)/4*e+r-s*(3*h+p)-3*o/2-3*(e-h)/4 := by
  have hl : 8 ≤ s*(s+1)/4 := by nlinarith
  have hs0 : 0 ≤ s := by linarith
  nlinarith [mul_nonneg (sub_nonneg.mpr hl) he,
    mul_nonneg (sub_nonneg.mpr hp) hs0,
    mul_nonneg (sub_nonneg.mpr hS) hh, mul_nonneg (sub_nonneg.mpr hS) he]

theorem lifted (s x : ℝ) (hs : 5 ≤ s) (hS : s ≤ 26/5)
    (hX : x ≤ 1/20) :
    2/5 < s*(s+1)/4*(15*x^2/4)+(4-3*x+5*x^2/8)
        -s*(3*(5*x^2/8)+3*x/2)-3/2*(2+5*x^2/8)-3/4*(15*x^2/4-5*x^2/8) := by
  have he : 30 ≤ s*(s+1) := by nlinarith
  nlinarith [mul_nonneg (sub_nonneg.mpr he) (sq_nonneg x),
    mul_nonneg (sub_nonneg.mpr hS) (sq_nonneg x)]

#print axioms expand
#print axioms mixed
#print axioms mismatch
#print axioms shift
#print axioms formula
#print axioms criterion
#print axioms lifted
end PairDefect
