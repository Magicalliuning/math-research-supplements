import Mathlib

namespace MaskCapacity

theorem margins (p u g : ℝ) (hu : 0 < u) :
    (1-p)*g - p*g*(1-u)/u = g/u*(u-p) ∧
    p*(1-g) - p*g*(1-u)/u = p/u*(u-g) ∧
    (u-p) - g/u*(u-p) = (u-g)-p/u*(u-g) ∧
    (u-g)-p/u*(u-g) = (u-p)*(u-g)/u := by
  refine ⟨?_,?_,?_,?_⟩ <;> field_simp <;> ring

theorem joint_gap (q r : ℝ) (hq : 0 < q) (hr : q < r) (hr' : r ≤ 1) :
    40*(r-q)/((24+q)*(4+r)) < 24*(r-q)/((24+q)*r) := by
  have hp : 0 < r := hq.trans hr
  have h : 0 < r-q := sub_pos.mpr hr
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  have haux : 40*r < 24*(4+r) := by linarith
  have hmul := mul_lt_mul_of_pos_left haux
    (show 0 < (24+q)*(r-q) by positivity)
  linarith only [hmul]

theorem direct_loop (q z : ℝ) (hq : 0 < q) (hz : 0 < z) :
    (1-(1-q)*(z/(q+z))) = q*(1+z)/(q+z) ∧
    z/(1+z)*(1-z/(1+z)) > 0 := by
  constructor
  · field_simp
    ring
  · exact mul_pos (by positivity) (sub_pos.mpr
      ((div_lt_one (by positivity : 0 < 1+z)).mpr (by linarith)))

theorem tilt (h q B t : ℝ) (hh : h+q=1) :
    (1-h*B) - t*q*B = 1-(h+t*q)*B ∧
    (1-h*B) - q*B = 1-B := by
  constructor
  · ring
  · linear_combination -B * hh

theorem two_parallel (z v : ℝ) (hz : 0 < z) (hv : 0 < v) :
    (z*(1+v)/(z+v+z*v)-1)/v = -1/(z+v+z*v) := by
  field_simp
  ring

#print axioms margins
#print axioms joint_gap
#print axioms direct_loop
#print axioms tilt
#print axioms two_parallel
end MaskCapacity
