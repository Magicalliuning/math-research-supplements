import Mathlib
namespace YangMillsPlaquetteStar
open Finset
noncomputable section

/-- G is the projected star quadratic form, A the squared sum of its
oriented coefficients and N their squared Euclidean norm. The private
opposite edges give G >= N/6. -/
theorem star_floor (r G A N : ℝ) (hr : 0≤r) (conditioning : A/6 ≤ G)
    (privateEdges : N/6 ≤ G) :
    r/72*N ≤ r*(G/6-A/72) := by
  have h : N/72 ≤ G/6-A/72 := by linarith
  calc
    _ = r*(N/72) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h hr

/-- Count each square once at each of its four boundary links. No
uniformity in the coefficients or their signs is required. -/
theorem boundary_count {E P : Type*} [Fintype E] [Fintype P] [DecidableEq E]
    (edges : P → Finset E) (degree : ∀ p, (edges p).card=4) (a : P → ℝ) :
    (∑ e, ∑ p, if e∈edges p then a p ^ 2 else 0) = 4*(∑ p, a p^2) := by
  rw [Finset.sum_comm,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro p _
  simp [Finset.sum_ite_mem,degree]

/-- Only eigenvalues of the equal-time variance matrix larger than t
can evade a lower form bound measured against the coefficient norm. -/
theorem exceptional_count {I : Type*} [Fintype I] (s : Finset I)
    (v : I → ℝ) {t C : ℝ} (pos : ∀ i, 0≤v i)
    (traceBound : ∑ i, v i ≤ C) (large : ∀ i∈s, t≤v i) :
    (s.card:ℝ)*t ≤ C := by
  calc
    _ = ∑ _i∈s, t := by simp
    _ ≤ ∑ i∈s, v i := Finset.sum_le_sum large
    _ ≤ ∑ i, v i := Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.subset_univ _) (fun i _ _ => pos i)
    _ ≤ _ := traceBound

end
end YangMillsPlaquetteStar
