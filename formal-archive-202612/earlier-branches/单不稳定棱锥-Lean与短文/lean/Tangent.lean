import Grid
namespace Pyramid.Kernel
open Real
theorem lower_pos (r : Ray) : 0 < lower r := by
  unfold lower
  exact lt_of_lt_of_le (by decide : (0:ℤ)<333333333) (le_max_left _ _)

theorem lower_cos (r : Ray) (a d : ℝ) (h : Encloses r a)
    (hd : 0 ≤ d) (hda : d ≤ a) (ha : a ≤ π) (hc : 1/3 ≤ cos d) :
    (lower r:ℝ)/D ≤ cos d := by
  unfold lower
  rcases le_total (333333333:ℤ) r.lo with ht|ht
  · rw [max_eq_right ht]
    exact h.lo.trans (cos_le_cos_of_nonneg_of_le_pi hd ha hda)
  · rw [max_eq_left ht]
    exact le_trans (by norm_num [D] : ((333333333:ℤ):ℝ)/D ≤ 1/3) hc

theorem tangent_low (R : Ray) (a d : ℝ) (h : Encloses R a)
    (hd : 0 ≤ d) (hp : d ≤ π) (hc : 1/3 ≤ cos d)
    (hr : cos d ≤ (R.hi:ℝ)/D) :
    (R.tl:ℝ)/D ≤ sin d / cos d := by
  have ht := h.loTest.resolve_left (by
    intro h'
    have h'' : 3*(R.hi:ℝ) < D := by exact_mod_cast h'
    have := (le_div_iff₀ Dpos).mp hr
    nlinarith only [mul_le_mul_of_nonneg_right hc Dpos.le,this,h''])
  have hD := Dpos
  have ht0 : (0:ℝ) ≤ R.tl := by exact_mod_cast h.tl
  have hcos : 0 < cos d := by linarith
  have hn : 0 ≤ (R.hi:ℝ)/D := (hcos.le.trans hr)
  have e : ((R.tl:ℝ)/D*((R.hi:ℝ)/D))^2 + ((R.hi:ℝ)/D)^2 ≤ 1 := by
    unfold sq at ht
    have htr : ((R.tl:ℝ)*R.hi)*(R.tl*R.hi:ℝ) ≤
        ((D:ℝ)*D-(R.hi:ℝ)*R.hi)*(D*D:ℝ) := by exact_mod_cast ht
    field_simp
    linarith only [htr]
  have ht' : ((R.tl:ℝ)/D*cos d)^2 + (cos d)^2 ≤ 1 := by
    apply le_trans _ e
    gcongr
  apply (le_div_iff₀ hcos).mpr
  have hs := sin_nonneg_of_nonneg_of_le_pi hd hp
  nlinarith only [ht',sin_sq_add_cos_sq d,hs,sq_nonneg ((R.tl:ℝ)/D*cos d - sin d),
    mul_nonneg (by positivity : (0:ℝ) ≤ (R.tl:ℝ)/D*cos d) hs]

theorem tangent_high (L : Ray) (a d : ℝ) (h : Encloses L a)
    (hc : 1/3 ≤ cos d) (hr : (lower L:ℝ)/D ≤ cos d) :
    sin d / cos d ≤ (L.tu:ℝ)/D := by
  have ht := h.hiTest
  have hD := Dpos
  have ht0 : (0:ℝ) ≤ L.tu := by exact_mod_cast h.tu
  have hl : (0:ℝ) < lower L := by exact_mod_cast lower_pos L
  have hcos : 0 < cos d := by linarith
  have e : 1 ≤ ((L.tu:ℝ)/D*((lower L:ℝ)/D))^2 + ((lower L:ℝ)/D)^2 := by
    unfold sq at ht
    have htr : ((D:ℝ)*D-(lower L:ℝ)*lower L)*(D*D:ℝ) ≤
        ((L.tu:ℝ)*lower L)*(L.tu*lower L:ℝ) := by exact_mod_cast ht
    field_simp
    linarith only [htr]
  have ht' : 1 ≤ ((L.tu:ℝ)/D*cos d)^2 + (cos d)^2 := by
    apply e.trans
    gcongr
  apply (div_le_iff₀ hcos).mpr
  have hs : 0 ≤ (L.tu:ℝ)/D*cos d := by positivity
  nlinarith only [ht',sin_sq_add_cos_sq d,hs,sq_nonneg ((L.tu:ℝ)/D*cos d - sin d)]

#print axioms lower_pos
#print axioms lower_cos
#print axioms tangent_low
#print axioms tangent_high
end Pyramid.Kernel
