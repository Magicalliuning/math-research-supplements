import Mathlib

namespace WallOrbit

theorem affinity {a z F : ℝ} (hz : z ≤ 1) (hcs : a^2 ≤ z)
    (hm : F ≤ a) (hp : 2*a-1 ≤ F) :
    2*(1-a) ≤ 2*(1-F) ∧ 2*(1-F) ≤ 4*(1-a) ∧
    z + 1 - 2*a ≤ 2*(1-F) ∧ 1-z ≤ 2*(1-F) := by
  refine ⟨by linarith, by linarith, by linarith, ?_⟩
  nlinarith [sq_nonneg (a-1)]

theorem shared_up {u v : ℝ} (hu : 1 ≤ u) (hv : 1 ≤ v) :
    |(u-1)*(v-1)| ≤ |u*v-1| ∧ |v-1| ≤ |u*v-1| := by
  have h : 0 ≤ u*v-1 := by nlinarith
  rw [abs_of_nonneg (mul_nonneg (sub_nonneg.mpr hu) (sub_nonneg.mpr hv)),
      abs_of_nonneg h, abs_of_nonneg (sub_nonneg.mpr hv)]
  exact ⟨by nlinarith, by nlinarith⟩

theorem shared_down {u v : ℝ} (hu : u ≤ 1) (hv : v ≤ 1)
    (hu0 : 0 ≤ u) (hv0 : 0 ≤ v) :
    |(u-1)*(v-1)| ≤ |u*v-1| ∧ |v-1| ≤ |u*v-1| := by
  have h : u*v-1 ≤ 0 := by nlinarith
  rw [abs_of_nonneg (mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hu)
      (sub_nonpos.mpr hv)), abs_of_nonpos h, abs_of_nonpos (sub_nonpos.mpr hv)]
  exact ⟨by nlinarith, by nlinarith⟩

theorem cross_bound {x y z : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (h : z^2 ≤ x*y) : 2*z ≤ x+y := by
  by_contra! hf
  nlinarith [sq_nonneg (x-y)]

theorem edge_expansion (h x y : ℝ) :
    (1+h*x)^2 - (1+h*y)^2 = 2*h*(x-y)+h^2*(x^2-y^2) := by ring

theorem error_pair (a b c d t : ℝ) :
    (a+t*b)*(c+t*d)-a*c = t*(a*d+b*c)+t^2*b*d := by ring

#print axioms affinity
#print axioms shared_up
#print axioms shared_down
#print axioms cross_bound
#print axioms edge_expansion
#print axioms error_pair
end WallOrbit
