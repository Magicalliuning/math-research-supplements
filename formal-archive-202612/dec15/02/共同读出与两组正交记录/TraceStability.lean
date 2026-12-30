import Mathlib
namespace TraceStability

theorem strong (s t d E D S F : ℝ) (hs : 519/100 ≤ s)
    (ht : 48/125 ≤ t) (hd : 19/10 ≤ d)
    (he : 0 ≤ D) (hE : D ≤ E) (hS : 0 ≤ S) (hF : 0 ≤ F)
    (hu : t ≤ 77/200) :
    3/20*E+1/10*S+3*D+12/5*S ≤
    (2*d-5*(1-t))*(E-D)+(d+1-t)*S+(s-2)*D+2*(1-t)*F := by
  have h1 : 3/20 ≤ 2*d-5*(1-t) := by linarith
  have h2 : 5/2 ≤ d+1-t := by linarith
  have h3 : 63/20 ≤ s-2 := by linarith
  linarith only [mul_le_mul_of_nonneg_right h1 (sub_nonneg.mpr hE),
    mul_le_mul_of_nonneg_right h2 hS, mul_le_mul_of_nonneg_right h3 he,
    mul_nonneg (show 0 ≤ 1-t by linarith) hF]

theorem weak (t d a b r : ℝ) (ht : 0 ≤ t) (hu : t ≤ 77/200)
    (hd : 19/10 ≤ d) (hD : d ≤ 191/100) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hr : 2*r ≤ a+b) :
    9/20*a ≤ 3*(a-r+b/4)+12/5*b-d*(t^2*a+2*t*r) := by
  have h1 : d*t^2 ≤ 29/100 := by
    have hh := mul_le_mul hD (show t^2 ≤ (77/200:ℝ)^2 by nlinarith)
      (sq_nonneg _) (by norm_num)
    linarith
  have h2 : d*t ≤ 74/100 := by nlinarith
  have h3 : 0 ≤ d*t := mul_nonneg (by linarith) ht
  have h4 := mul_le_mul_of_nonneg_right hr h3
  linarith only [hr,h4,ha,hb,mul_le_mul_of_nonneg_right h1 ha,
    mul_le_mul_of_nonneg_right h2 (add_nonneg ha hb)]

theorem remainder (s t E S U v z Q : ℝ) (hs : 5 ≤ s) (hu : s ≤ 26/5)
    (ht : 0 ≤ t) (hh : t ≤ 77/200)
    (he : 0 ≤ E) (hS : 0 ≤ S) (ha : 0 ≤ U) (hz : 0 ≤ z)
    (hv : v = E+t^2*U) (hb : z ≤ 2*S+2*t^2*U)
    (hq : 3/20*E+1/10*S+9/20*U ≤ s*Q) :
    (v+z)/1000 ≤ Q := by
  have h1 : 0 ≤ v := by rw [hv]; positivity
  have h2 : t^2*U ≤ U := by
    simpa using (mul_le_mul_of_nonneg_right (show t^2 ≤ 1 by nlinarith) ha)
  apply le_of_mul_le_mul_left _ (show 0 < s by linarith)
  linarith only [h2,hv,hb,hq,he,hS,ha,mul_le_mul_of_nonneg_right hu (add_nonneg h1 hz)]

theorem skew (n h y z Q : ℝ) (hh : h ≤ n) (hy : y ≤ n)
    (hz : z ≤ 2*n) (hq : n/250 ≤ Q) :
    (h+y+z)/1000 ≤ Q := by linarith

theorem mixed (a b c k t d s : ℝ) (ht : s*t=2) (hd : 2*d=s-1-t)
    (ha : a=2*c+(1+t^2)*k) (hb : b=c+t*k) :
    s*a-4*b-2*d*(2*c+k)=(1-t)*(k-2*c) := by
  rw [ha,hb]
  linear_combination (t*k)*ht - (2*c+k)*hd

#print axioms strong
#print axioms weak
#print axioms remainder
#print axioms skew
#print axioms mixed
end TraceStability
