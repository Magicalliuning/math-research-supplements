import Sharp
open Matrix
open scoped ComplexOrder
namespace Wave.Equality
noncomputable section

/-- These three off-diagonal entries are signed. Dropping their negative
    parts earlier would lose the equalities needed to identify the projector. -/
structure Signed (k : ℝ) where
  a : ℝ
  b : ℝ
  c : ℝ
  d : ℝ
  e : ℝ
  f : ℝ
  ha : a ≤ 1
  hb : b ≤ 1
  hc : 0 ≤ c
  hd : d ≤ 1
  he : e ≤ 1
  hf : f ≤ 1
  total : a+b+c+d+e+f ≤ k

namespace Signed
variable {k : ℝ}
def val (w : Signed k) (x y z : ℝ) :=
  w.a*x^2+w.b*y^2+w.c*z^2+w.d*(x*y)+w.e*(x*z)+w.f*(y*z)

theorem four (w : Signed 5) {x y z : ℝ} (heq : x=y) (hz : 0<z) (hy : z<y)
    (h : w.val x y z=x^2+y^2+x*y+x*z+y*z) : 5 ≤ w.a+w.b+w.d+w.e+w.f := by
  subst x
  have hm : 0 ≤ y^2-y*z := by nlinarith only [hy,hz]
  have hc : 0 < y*z-z^2 := by nlinarith only [hy,hz]
  have h0 := mul_nonneg hm (show 0 ≤ 3-w.a-w.b-w.d by linarith only [w.ha,w.hb,w.hd])
  have ht := mul_nonneg (sq_nonneg z) (sub_nonneg.mpr w.total)
  apply le_of_mul_le_mul_left _ hc
  unfold val at h
  linarith only [ht,h0,h]

theorem five (w : Signed 4) {x y z : ℝ} (hz : 0<z) (hy : z<y) (hx : y<x)
    (h : w.val x y z=x^2+y^2+x*y+x*z) : 4 ≤ w.a+w.b+w.d+w.e := by
  let m := min (y^2-y*z) (x*z-y*z)
  have hp := hz.trans hy
  have hm : 0<m := lt_min (by nlinarith only [hp,hy]) (by nlinarith only [hz,hx])
  have h1 : m ≤ y^2-y*z := min_le_left _ _
  have h2 : m ≤ x*z-y*z := min_le_right _ _
  have a : m ≤ x^2-y*z := by
    linarith only [h1,(sq_le_sq₀ hp.le (hp.trans hx).le).mpr hx.le]
  have d : m ≤ x*y-y*z := by linarith only [h1,mul_lt_mul_of_pos_right hx hp]
  have ha := mul_nonneg (sub_nonneg.mpr a) (sub_nonneg.mpr w.ha)
  have hb := mul_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr w.hb)
  have hd := mul_nonneg (sub_nonneg.mpr d) (sub_nonneg.mpr w.hd)
  have he := mul_nonneg (sub_nonneg.mpr h2) (sub_nonneg.mpr w.he)
  have hc := mul_nonneg (show 0 ≤ y*z-z^2 by nlinarith only [hy,hz]) w.hc
  have ht := mul_nonneg (mul_nonneg hp.le hz.le) (sub_nonneg.mpr w.total)
  apply le_of_mul_le_mul_left _ hm
  unfold val at h
  linarith only [h,ha,hb,hd,he,hc,ht]

theorem six (w : Signed 3) {x y z : ℝ} (hx : 0<x) (heq : x=y) (hz : z=0)
    (h : w.val x y z=x^2+x*y+max (y^2) (x*z)) : 3 ≤ w.a+w.b+w.d := by
  subst y
  subst z
  rw [mul_zero,max_eq_left (sq_nonneg _)] at h
  apply le_of_mul_le_mul_left _ (show 0<x^2 by positivity)
  unfold val at h
  linarith only [h]
end Signed

end
end Wave.Equality
#print axioms Wave.Equality.Signed.four
#print axioms Wave.Equality.Signed.five
#print axioms Wave.Equality.Signed.six
