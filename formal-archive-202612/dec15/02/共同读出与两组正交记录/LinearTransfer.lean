import Mathlib
namespace LinearTransfer

theorem signed (E D F u v x y r : ℝ)
    (hu : u ≤ E-(D+F)/2+9*r*x)
    (hv : -(E-D)/2-10*r*x ≤ v)
    (hy : y=u-v) :
    y ≤ 3*E/2-D-F/2+19*r*x := by linarith

theorem active (E D S a b l m x z u r q Q : ℝ)
    (hr : 0 ≤ r) (hxm : m ≤ x)
    (hb : b ≤ S+12*r*z)
    (hd : a-l+b/4 ≤ D+14*r*m+49*r^2)
    (hx : 9/20*a ≤ 3*(a-l+b/4)+12/5*b-u)
    (hy : 3/20*E+1/10*S+3*D+12/5*S-u-
      r*(48*x+2*q) ≤ Q) :
    3/20*E+1/10*S+9/20*a ≤ Q+r*(90*x+29*z+2*q)+147*r^2 + r*(-z/5) := by
  have ht := mul_le_mul_of_nonneg_left hxm hr
  linarith only [hb,hd,hx,hy,ht]

theorem absorb (x z q r : ℝ) :
    3/20*x^2+1/10*z^2+9/20*q^2-r*(90*x+29*z+2*q)-147*r^2 ≥
    (x^2+z^2+q^2)/20-25000*r^2 := by
  nlinarith only [sq_nonneg (x-450*r),sq_nonneg (z-290*r),
    sq_nonneg (2*q-5*r),sq_nonneg r]

theorem perturb (x z q r y : ℝ) :
    (x^2+z^2+q^2)/20-25000*r^2-48*r*y-16*y^2-
       (8*x+8*z+16*q)*y ≥
    (x^2+z^2+q^2)/40-25001*r^2-4500*y^2 := by
  nlinarith only [sq_nonneg (r-24*y),sq_nonneg (x-160*y),
    sq_nonneg (z-160*y),sq_nonneg (q-320*y),sq_nonneg y]

theorem finalBound (s h b x z q f r y Q : ℝ)
    (hl : 5 ≤ s) (hu : s ≤ 26/5)
    (hf : 0 ≤ f) (hb : 0 ≤ b) (hh : 0 ≤ h)
    (hr : r^2 ≤ 2*f+50*y^2)
    (he : h ≤ 2*(x^2+q^2)+4*y^2)
    (hz : b ≤ 4*z^2+4*q^2+8*y^2)
    (hq : (x^2+z^2+q^2)/40-25001*r^2-4500*y^2 ≤ s*Q) :
    (h+b)/1500-300000*(f+y^2) ≤ Q := by
  apply le_of_mul_le_mul_left _ (show 0 < s by linarith)
  linarith only [hr,he,hz,hq,hf,sq_nonneg y,sq_nonneg x,sq_nonneg q,sq_nonneg z,
    mul_le_mul_of_nonneg_right hu (add_nonneg hh hb),
    mul_le_mul_of_nonneg_right hl (add_nonneg hf (sq_nonneg y))]

#print axioms signed
#print axioms active
#print axioms absorb
#print axioms perturb
#print axioms finalBound
end LinearTransfer
