import Mathlib
namespace VisibleTransition

theorem scalar (s z : ℝ) (hs : 2 < s) (hz : z ≤ 1) :
    1/(s-2*z) ≤ (s^2-3+2*s*z+4*z^2)/((s-2)*(s+1)^2) := by
  have hd : 0 < s-2*z := by linarith
  have h : 0 < s-2 := by linarith
  have hp : 0 < s+1 := by linarith
  rw [div_le_div_iff₀ hd (by positivity)]
  nlinarith [mul_nonneg (sub_nonneg.mpr hz) (sq_nonneg (2*z+1))]

theorem gate (s f w m mt v r p b : ℝ) (hs : 4 ≤ s)
    (hp : p ≤ r^2*f) (hm : 2*m ≤ r*f) (hj : v ≤ w + p - 2*mt)
    (hb : b ≤ 2*r*(f-w)) (ht : r*w-2*mt ≤ 2*(r*f-2*m)+2*b) :
    (s^2-3)*w+4*s*m+4*v ≤ (s^2+1)*w+(4*r^2+2*(s-2)*r)*f+20*r*(f-w) := by
  have h := mul_nonneg (sub_nonneg.mpr hs) (sub_nonneg.mpr hm)
  linarith

theorem gain (s w f r : ℝ) (hs : 4 ≤ s) (hf : f ≤ 2) (hw : w ≤ f)
    (hr : 0 ≤ r) (hR : r ≤ 1/2) (hw0 : 0 ≤ w) :
    (s^2+1)*w+(4*r^2+2*(s-2)*r)*f+20*r*(f-w) ≤ 2*s*(s+1) := by
  have hv : 0 ≤ f := hw0.trans hw
  have h : 4*r^2+2*(s-2)*r ≤ s-1 := by
    nlinarith [mul_nonneg (show 0 ≤ s-2 by linarith) (sub_nonneg.mpr hR)]
  have h1 : 0 ≤ s^2+1-20*r := by nlinarith
  linarith [mul_nonneg (sub_nonneg.mpr hw) h1, mul_le_mul_of_nonneg_right h hv,
    mul_nonneg (sub_nonneg.mpr hf) (show 0 ≤ s^2+s by nlinarith)]

theorem weighted (a b u v : ℝ) :
    (a*(b*v)-b*(a*u))^2 =
    a^2*(b*v)^2+b^2*(a*u)^2-2*a*b*(a*u)*(b*v) := by ring

theorem regression :
    let a := (1:ℝ)/2
    let m := a*a
    let mt := a*a*m
    2*m ≠ 2*mt ∧ 2*m = 2*m+2*m^2-2*mt := by
  norm_num

theorem deficit (x a : ℝ) (ha : 0 ≤ a) (hb : a ≤ 1) :
    ((1-a)*x)^2 ≤ x^2-(a*x)^2 := by
  nlinarith [mul_nonneg (mul_nonneg ha (sub_nonneg.mpr hb)) (sq_nonneg x)]

theorem coefficient (s d : ℝ) (h : 2*s*d=(s-2)*(s+1)) :
    d*(2*s*(s+1))=(s-2)*(s+1)^2 := by linear_combination (s+1)*h

theorem pair (p q a b : ℝ) :
    a^2*q^2+b^2*p^2-2*a*b*p*q = (a*q-b*p)^2 := by ring

theorem signed_scalar (s : ℝ) :
    (s^2-3+2*s+4)*(s-2) = (s-2)*(s+1)^2 ∧
    (s^2-3-2*s*(1/2)+4*(1/2)^2)*(s+1) = (s-2)*(s+1)^2 := by
  constructor <;> ring

#print axioms scalar
#print axioms gate
#print axioms weighted
#print axioms regression
#print axioms deficit
#print axioms gain
#print axioms coefficient
#print axioms pair
#print axioms signed_scalar
end VisibleTransition
