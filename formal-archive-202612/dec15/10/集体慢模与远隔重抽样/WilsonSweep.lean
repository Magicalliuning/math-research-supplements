import Mathlib
namespace WilsonSweep
open scoped RealInnerProductSpace
/-- A localized projection and all remote updates commute. -/
theorem split {R : Type*} [Ring R] (d p q : R) (h : d*q = q*d) :
    d*(q*p) = q*d - d*((1-p)*q) + d*(q*p-p*q) := by
  rw [← h]
  noncomm_ring

/-- A repeated step with a geometrically damped first term. -/
theorem absorb {a b c N : ℝ} (ha : 0 < a)  (h : (1-a/2)*N ≤ (1-a)*N + c*b) :
    N ≤ 2*c*b/a := by
  rw [le_div_iff₀ ha]
  linarith

theorem pass_window {v z x y t : ℝ} (h1 : z ≤ x+y) (h2 : y^2 ≤ t*v) (ht : 0 ≤ t*v) :
    z ≤ x+Real.sqrt (t*v) := by
  have hy : y ≤ Real.sqrt (t*v) := by
    nlinarith [Real.sq_sqrt ht, Real.sqrt_nonneg (t*v)]
  linarith

theorem separated_filter {a b c d s : ℝ} (hs : 0 < s)
    (hc : 0 ≤ c) (hb : 0 ≤ b) (h : s^2 ≤ a + b*s + c*d)
    (hd : d ≤ s) (ha : 0 ≤ a) :
    s ≤ b+c+Real.sqrt a := by
  by_contra! hz
  have ht : Real.sqrt a < s := by linarith
  have hu := mul_lt_mul_of_pos_right hz hs
  nlinarith [mul_le_mul_of_nonneg_left hd hc, Real.sq_sqrt ha,
    mul_le_mul_of_nonneg_left ht.le (Real.sqrt_nonneg a)]

/-- A norm-squared bound for reassembling the sectors touching a marked location. -/
theorem overlap_sum {ι κ : Type*} (s : Finset ι) (t : Finset κ) (w : κ → ℝ)
    (a : ι → κ → ℝ) (M : ℝ) (hw : ∀ j ∈ t, 0 ≤ w j)
    (hm : ∀ j ∈ t, ∑ i ∈ s, a i j ≤ M) :
    ∑ i ∈ s, ∑ j ∈ t, a i j * w j ≤ M * ∑ j ∈ t, w j := by
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_le_sum fun j hj => ?_
  rw [← Finset.sum_mul]
  exact mul_le_mul_of_nonneg_right (hm j hj) (hw j hj)

#print axioms split
#print axioms absorb
#print axioms pass_window
#print axioms separated_filter
#print axioms overlap_sum
end WilsonSweep
