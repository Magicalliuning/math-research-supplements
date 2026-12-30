import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Local algebra and dual propagation for the two-path certificate.
The trigonometric coefficient enclosures and the integer enumeration are external. -/
namespace Paths
noncomputable section

/-- Fan averaging gives this support estimate independently in each direction. -/
theorem opposite {v u h : ℝ} (hu : u ≤ h) (hf : -u-v ≤ 2*h) :
    -v/3 ≤ h := by linarith

/-- The diamond with intercepts 1/3 and 1/9 contains the claimed disk. -/
theorem disk {x y : ℝ}
    (h : x^2 + y^2 ≤ (105/1000 : ℝ)^2) : 3*x+9*y ≤ 1 := by
  have hh : (3*x+9*y)^2 ≤ 90*(x^2+y^2) := by
    nlinarith only [sq_nonneg (9*x-3*y)]
  by_contra! hn
  nlinarith only [h,hh, mul_self_le_mul_self (by norm_num : (0:ℝ) ≤ 1) hn.le]

/-- Nodal correction on a nonuniform radial interval. A and B cover the
square of its length at the two nodes. -/
theorem radial {c a b t A B : ℝ} (ht : 0 ≤ t) (hu : t ≤ 1)
    (ha : (b-a)^2 ≤ A) (hb : (b-a)^2 ≤ B) :
    c*((1-t)*a+t*b)^2 ≤
      (1-t)*(c*a^2 + max 0 (-c)*A/4) + t*(c*b^2 + max 0 (-c)*B/4) := by
  have hv : 0 ≤ t*(1-t)*(b-a)^2 :=
    mul_nonneg (mul_nonneg ht (sub_nonneg.mpr hu)) (sq_nonneg _)
  have hw : 4*(t*(1-t)*(b-a)^2) ≤ (1-t)*A+t*B := by
    linarith only [mul_le_mul_of_nonneg_left ha (sub_nonneg.mpr hu),
      mul_le_mul_of_nonneg_left hb ht, sq_nonneg ((1-2*t)*(b-a))]
  have h0 : 0 ≤ max 0 (-c) := le_max_left _ _
  linarith only [mul_le_mul_of_nonneg_left hw h0,
    mul_le_mul_of_nonneg_right (le_max_right (0:ℝ) (-c)) hv]

/-- The cubic majorant for angular interpolation has the weighted
coefficient on the left. Moving it back to the nodal average loses at
most one third of the endpoint difference bound. -/
theorem cubic {p q t K : ℝ} (ht : 0 ≤ t) (hu : t ≤ 1)
    (hl : p-q ≤ K) (hr : q-p ≤ K) :
    ((2-t)*p+(1+t)*q)/3 ≤ (1-t)*max 0 p + t*max 0 q + K/3 := by
  linarith only [mul_le_mul_of_nonneg_left hl ht,
    mul_le_mul_of_nonneg_left hr (sub_nonneg.mpr hu),
    mul_le_mul_of_nonneg_left (le_max_right (0:ℝ) p) (sub_nonneg.mpr hu),
    mul_le_mul_of_nonneg_left (le_max_right (0:ℝ) q) ht]

/-- One cell, arbitrary finite set of corners with nonnegative weights.
The same multiplier must work at every corner. C includes the mark if used.
The first four scalar bounds are the interpolation interfaces. -/
theorem propagate {ι : Type} (s : Finset ι) (w V C G W : ι → ℝ)
    {subtotal cost slack budget m : ℝ} (hw : ∀ i ∈ s, 0 ≤ w i)
    (hp : subtotal ≤ ∑ i ∈ s, w i * V i)
    (hc : cost ≤ ∑ i ∈ s, w i * C i)
    (hg : slack ≤ ∑ i ∈ s, w i * G i)
    (hd : (∑ i ∈ s, w i * W i) ≤ budget)
    (hs : 0 ≤ slack) (hm : 0 ≤ m)
    (hrow : ∀ i ∈ s, V i + C i + m * G i ≤ W i) :
    subtotal + cost ≤ budget := by
  have he : (∑ i ∈ s, w i * V i) + (∑ i ∈ s, w i * C i) +
      m * (∑ i ∈ s, w i * G i) ≤ ∑ i ∈ s, w i * W i := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i hi => ?_
    linarith only [mul_le_mul_of_nonneg_left (hrow i hi) (hw i hi)]
  linarith only [hp,hc,he,hd,mul_nonneg hm (hs.trans hg)]

/-- Terminal interpolation on the surviving corners. -/
theorem terminal {ι : Type} (s : Finset ι) (w A B C : ι → ℝ)
    {x y z b : ℝ} (hw : ∀ i ∈ s, 0 ≤ w i) (hs : ∑ i ∈ s, w i = 1)
    (ha : x ≤ ∑ i ∈ s, w i * A i)
    (hb : y ≤ ∑ i ∈ s, w i * B i)
    (hc : z ≤ ∑ i ∈ s, w i * C i)
    (hn : ∀ i ∈ s, A i+B i+C i ≤ b) (hneg : b < 0) :
    x+y+z < 0 := by
  have he : (∑ i ∈ s, w i * A i) + (∑ i ∈ s, w i * B i) +
      (∑ i ∈ s, w i * C i) ≤ (∑ i ∈ s, w i)*b := by
    rw [Finset.sum_mul, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i hi => ?_
    linarith only [mul_le_mul_of_nonneg_left (hn i hi) (hw i hi)]
  rw [hs,one_mul] at he
  linarith only [ha,hb,hc,he,hneg]

/-- X is the projection of the marked support vertex. u is the scalar
projection of minus three times the area centroid. -/
theorem endpoints {X u Z T lo hi η : ℝ} (hT : 0 < T) (hZ : Z = -T*u)
    (a : lo ≤ X) (b : X ≤ hi)
    (hl : Z + lo*T + η*(X-lo) < 0)
    (hr : Z + hi*T + η*(X-hi) < 0) : X < u := by
  by_contra! h
  have hs := mul_le_mul_of_nonneg_left h hT.le
  rcases le_total T η with h₁ | h₁
  · linarith only [hs,hZ,hl,mul_nonneg (sub_nonneg.mpr h₁) (sub_nonneg.mpr a)]
  · linarith only [hs,hZ,hr,mul_nonneg (sub_nonneg.mpr h₁) (sub_nonneg.mpr b)]

end
end Paths

#print axioms Paths.opposite
#print axioms Paths.disk
#print axioms Paths.radial
#print axioms Paths.cubic
#print axioms Paths.propagate
#print axioms Paths.terminal
#print axioms Paths.endpoints
