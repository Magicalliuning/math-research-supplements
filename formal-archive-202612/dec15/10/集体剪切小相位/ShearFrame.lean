import Mathlib

namespace ShearFrame
open Finset

/-- A common upper form B dominates the difference on v_i+v_j.
K is the mixed Gram entry. D i j is the value of the form on v_i
with shift j-i. Only row positivity after summation is required. -/
theorem frame_bound {ι : Type*} (s : Finset ι)
    (K D B : ι → ι → ℝ) (a : ι → ℝ) (c : ℝ)
    (hpair : ∀ i ∈ s, ∀ j ∈ s,
      D i j + 2 * K i j + D j i ≤ 2 * (B i j + B j i))
    (hrow : ∀ i ∈ s, 0 ≤ ∑ j ∈ s, D i j)
    (hbudget : ∀ i ∈ s, ∑ j ∈ s, B i j ≤ c * a i) :
    ∑ i ∈ s, ∑ j ∈ s, K i j ≤ (2 * c) * ∑ i ∈ s, a i := by
  have hh := sum_le_sum (s := s) (fun i hi =>
    sum_le_sum (s := s) (fun j hj => hpair i hi j hj))
  simp only [sum_add_distrib, ← mul_sum] at hh
  have hd := sum_nonneg hrow
  have hb := sum_le_sum hbudget
  rw [← mul_sum] at hb
  have hd' : ∑ i ∈ s, ∑ j ∈ s, D j i = ∑ i ∈ s, ∑ j ∈ s, D i j :=
    sum_comm
  have hb' : ∑ i ∈ s, ∑ j ∈ s, B j i = ∑ i ∈ s, ∑ j ∈ s, B i j :=
    sum_comm
  rw [hd', hb'] at hh
  linarith

/-- Iterating the two axis estimates loses one width per direction
in the squared norm. -/
theorem two_axes {ι κ : Type*} (s : Finset ι) (t : Finset κ)
    (a : ι → κ → ℝ) (v : ι → ℝ) (x b c : ℝ) (hb : 0 ≤ b)
    (h : x ≤ 2 * b * ∑ i ∈ s, v i)
    (g : ∀ i ∈ s, v i ≤ 2 * c * ∑ j ∈ t, a i j) :
    x ≤ 4 * b * c * ∑ i ∈ s, ∑ j ∈ t, a i j := by
  refine h.trans ?_
  have hg := sum_le_sum g
  rw [← mul_sum] at hg
  refine (mul_le_mul_of_nonneg_left hg (by positivity : 0 ≤ 2 * b)).trans ?_
  exact le_of_eq (by ring)

end ShearFrame
#print axioms ShearFrame.frame_bound
#print axioms ShearFrame.two_axes
