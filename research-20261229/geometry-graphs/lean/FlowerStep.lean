import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! The two-section inequality in an elementary proof of Gladkov's strong FKG
inequality for sunflowers (arXiv:2305.02653, Thm 2.1), with counting masses.
A section is encoded by its common core and all its disjoint petals. -/
noncomputable section
open Finset
open scoped Classical
namespace CubeFlower

variable {ι : Type*} [Fintype ι]

omit [Fintype ι] in
private lemma sq_sum_bound (s : Finset ι) (f : ι → ℚ)
    (h : ∀ i ∈ s, 0 ≤ f i) :
    ∑ i ∈ s, (f i)^2 ≤ (∑ i ∈ s, f i)^2 := by
  rw [sq, Finset.sum_mul]
  exact Finset.sum_le_sum fun i hi => by
    rw [sq]
    exact mul_le_mul_of_nonneg_left (Finset.single_le_sum h hi) (h i hi)

private lemma diff_bound (a b : ℚ) (x y : ι → ℚ)
    (h : ∀ s : Finset ι, a + ∑ i ∈ s, x i ≤ b + ∑ i ∈ s, y i) :
    ∑ i, (x i - y i)^2 ≤ (a-b)^2 + (a + ∑ i, x i - (b + ∑ i, y i))^2 := by
  let P := fun i => y i ≤ x i
  let s := univ.filter P
  let t := univ.filter fun i => ¬P i
  have h₁ : ∑ i ∈ s, (x i - y i)^2 ≤ (a - b)^2 := by
    have hpos : ∀ i ∈ s, 0 ≤ x i - y i :=
      fun i hi => sub_nonneg.mpr (show P i from (mem_filter.mp hi).2)
    apply le_trans (sq_sum_bound s (fun i => x i - y i) hpos)
    have hn := sum_nonneg hpos
    have hh : ∑ i ∈ s, (x i - y i) ≤ b-a := by
      rw [sum_sub_distrib]
      linarith [h s]
    nlinarith
  have h₂ : ∑ i ∈ t, (x i - y i)^2 ≤ (a + ∑ i, x i - (b + ∑ i, y i))^2 := by
    have hpos : ∀ i ∈ t, 0 ≤ y i - x i := fun i hi =>
      sub_nonneg.mpr (le_of_not_ge (show ¬P i from (mem_filter.mp hi).2))
    have hh : ∑ i ∈ t, (y i - x i) ≤ b + ∑ i, y i - (a + ∑ i, x i) := by
      have hx : ∑ i ∈ s, x i + ∑ i ∈ t, x i = ∑ i, x i :=
        sum_filter_add_sum_filter_not _ P _
      have hy : ∑ i ∈ s, y i + ∑ i ∈ t, y i = ∑ i, y i :=
        sum_filter_add_sum_filter_not _ P _
      rw [sum_sub_distrib]
      linarith [h s]
    have hn := sum_nonneg hpos
    have he : ∑ i ∈ t, (x i - y i)^2 = ∑ i ∈ t, (y i - x i)^2 :=
      sum_congr rfl fun i _ => by ring
    rw [he]
    apply le_trans (sq_sum_bound t (fun i => y i - x i) hpos)
    nlinarith
  rw [← sum_filter_add_sum_filter_not univ P (fun i => (x i - y i)^2)]
  exact add_le_add h₁ h₂

def Good (N a : ℚ) (x : ι → ℚ) : Prop :=
  (a + ∑ i, x i)^2 + a^2 ≤ 2*N*a + ∑ i, (x i)^2

theorem combine (N a b : ℚ) (x y : ι → ℚ)
    (hx : Good N a x) (hy : Good N b y)
    (h : ∀ s : Finset ι, a + ∑ i ∈ s, x i ≤ b + ∑ i ∈ s, y i) :
    Good (2*N) (a+b) (fun i => x i + y i) := by
  have d := diff_bound a b x y h
  have he : (∑ i, (x i + y i)^2) + (∑ i, (x i - y i)^2) =
      2 * (∑ i, x i ^ 2) + 2 * (∑ i, y i ^ 2) := by
    rw [← sum_add_distrib, mul_sum, mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun i _ => by ring
  unfold Good at *
  rw [sum_add_distrib]
  nlinarith

#print axioms combine
end CubeFlower
