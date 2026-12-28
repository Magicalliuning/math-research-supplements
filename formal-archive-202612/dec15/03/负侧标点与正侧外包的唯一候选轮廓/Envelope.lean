import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

namespace Envelope
-- p = (-a,y), q = (-b,z), active respectively at slopes m < n.
theorem switch (a b y z m n : ℝ) (hm : m < n)
    (hp : y+a*m ≤ z+b*m) (hq : z+b*n ≤ y+a*n) : b ≤ a := by
  by_contra! bad
  linarith [mul_pos (sub_pos.mpr bad) (sub_pos.mpr hm)]

-- u and v denote the lower boundary of the outer polygon at a/3 and b/3.
theorem cutoff (a b y z m n u v : ℝ) (ha : 0 < a) (hb : 0 < b) (hm : m < n)
    (hp : y+a*m ≤ z+b*m)
    (hc : 4*a*v ≤ (a-b)*y+(3*a+b)*u)
    (pass : 3*u ≤ 3*y+4*a*m) : 3*v < 3*z+4*b*n := by
  have p : 3*v ≤ 3*y+(3*a+b)*m := by
    apply le_of_mul_le_mul_left _ (show 0 < 4*a by linarith)
    linarith [mul_le_mul_of_nonneg_left pass (show 0 ≤ 3*a+b by linarith)]
  linarith [mul_pos hb (sub_pos.mpr hm)]

theorem wedge (a r u d : ℝ) :
  -a*r^3/3 + d*r^4/4 - r^3*(3*u-a)/12 = r^3*(-a+r*d-u)/4 := by ring

-- If the first segment on a moving ray ends at height u, the full
-- segment with linear thickness has nonnegative signed moment.
theorem firstSegment (a u c r : ℝ) (hu : a ≤ 3*u) (hc : 0 ≤ c) (hr : 0 ≤ r) :
    0 ≤ c*r^3*(3*u-a)/12 :=
  div_nonneg (mul_nonneg (mul_nonneg hc (pow_nonneg hr 3)) (sub_nonneg.mpr hu))
    (by norm_num)

-- Perspective on the cut. No division by the ordinate of a marked point.
theorem extend (a x y z l s w : ℝ) (ha : 0 < a) (hx : 0 ≤ x)
    (h : (a*s+x*w)/(a+x) = y) :
    (1+x/a)*(z*y+l) = z*s+l+x*((z*w+l)/a) := by
  rw [← h]
  have hax : 0 < a+x := by linarith
  field_simp
  ring

#print axioms switch
#print axioms cutoff
#print axioms wedge
#print axioms firstSegment
#print axioms extend
end Envelope
