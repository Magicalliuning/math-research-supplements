import Mathlib

namespace ParallelRate

theorem triple (a b e t : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (he : 0 ≤ e) (ht : a*(b+e) ≤ t) :
    (1+a)*(1+b)+2*e ≤ (1+e)*(1+a+b+e+t) := by
  have ht0 : 0 ≤ t := le_trans (by positivity) ht
  nlinarith [mul_nonneg ha he, mul_nonneg hb he, mul_nonneg ht0 he]

theorem uniform (q u v w x y z r p : ℝ)
    (hq : 0 < q) (hx : 0 ≤ x) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hz : q^4 ≤ z) (hp : 0 ≤ p)
    (hr : x*y*r ≤ w) (h1 : u ≤ 4*q^2*x) (h2 : v ≤ 4*q^2*y)
    (h3 : q^4*w ≤ p) :
    q^4*r*u*v ≤ 16*p*z := by
  have hz0 : 0 ≤ z := le_trans (by positivity) hz
  by_cases h : 0 ≤ r
  · have k := mul_le_mul h1 h2 hv (by positivity)
    calc
      _ = q^4*r*(u*v) := by ring
      _ ≤ q^4*r*((4*q^2*x)*(4*q^2*y)) :=
        mul_le_mul_of_nonneg_left k (by positivity)
      _ = 16*(q^4*(x*y*r))*q^4 := by ring
      _ ≤ _ := by
        have hh : q^4*(x*y*r) ≤ p :=
          le_trans (mul_le_mul_of_nonneg_left hr (by positivity)) h3
        exact mul_le_mul (mul_le_mul_of_nonneg_left hh (by norm_num)) hz
          (by positivity) (by positivity)
  · exact le_trans (mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonneg_of_nonpos (by positivity) (le_of_not_ge h)) hu) hv)
      (by positivity)


theorem twoSide (q p s x y a b : ℝ) (hq : 0 < q)
    (hp : 0 ≤ p) (hs : 0 ≤ s) (hp1 : p ≤ 1) (hs1 : s ≤ 1)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hd : (1-q)*p*(a+x) ≤ x) :
    0 ≤ -(1-q)*p*s*a*b + a*y*p*(1-(1-q)*s)
      + x*b*s*(1-(1-q)*p) + x*y*(p+s-(2-q)*p*s) := by
  have h1 : 0 ≤ 1-(1-q)*s := by nlinarith
  have h2 : 0 ≤ p+s-(2-q)*p*s := by
    nlinarith [mul_nonneg hp (sub_nonneg.mpr hs1), mul_nonneg hs (sub_nonneg.mpr hp1),
      show 0 ≤ q*p*s by positivity]
  linarith only [mul_le_mul_of_nonneg_right hd (show 0 ≤ s*b by positivity),
    show 0 ≤ a*y*p*(1-(1-q)*s) by positivity,
    show 0 ≤ x*y*(p+s-(2-q)*p*s) by positivity]

#print axioms triple
#print axioms uniform
#print axioms twoSide
end ParallelRate
