import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
Weighted adjacency bounds for dependent choices in Erdős problem 66. `w` denotes
an arbitrary symmetric nonnegative matrix, allowing an indicator of dependence.
-/

open Finset

namespace Erdos66Packets

/-- A weighted bound on each neighborhood controls the total interaction. -/
theorem weighted_interaction {ι : Type*} (S : Finset ι) (w : ι → ι → ℝ) (q f : ι → ℝ)
    (M : ℝ) (hw : ∀ x y, 0 ≤ w x y) (hsym : ∀ x y, w x y = w y x)
    (hq : ∀ x, 0 ≤ q x) (hrow : ∀ x ∈ S, ∑ y ∈ S, w x y * q y ≤ M) :
    (∑ x ∈ S, ∑ y ∈ S, w x y * q x * q y * f x * f y) ≤
      M * ∑ x ∈ S, q x * (f x)^2 := by
  let g := fun x y ↦ w x y * q x * q y * (f x)^2
  have pair (x y : ι) : 2 * (w x y * q x * q y * f x * f y) ≤ g x y + g y x := by
    dsimp [g]
    rw [hsym y x]
    have hp : 0 ≤ (w x y * q x * q y) * (f x - f y)^2 :=
      mul_nonneg (mul_nonneg (mul_nonneg (hw x y) (hq x)) (hq y)) (sq_nonneg _)
    linarith only [hp]
  have perm : (∑ x ∈ S, ∑ y ∈ S, g y x) = ∑ x ∈ S, ∑ y ∈ S, g x y := Finset.sum_comm
  have one : (∑ x ∈ S, ∑ y ∈ S, g x y) ≤ M * ∑ x ∈ S, q x * (f x)^2 := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro x hx
    calc
      _ = (∑ y ∈ S, w x y * q y) * (q x * (f x)^2) := by
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro y _
        dsimp [g]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (hrow x hx) (mul_nonneg (hq x) (sq_nonneg _))
  have total : (∑ x ∈ S, ∑ y ∈ S, 2 * (w x y * q x * q y * f x * f y)) ≤
      ∑ x ∈ S, ∑ y ∈ S, (g x y + g y x) :=
    Finset.sum_le_sum (fun x _ ↦ Finset.sum_le_sum (fun y _ ↦ pair x y))
  simp only [← Finset.mul_sum, Finset.sum_add_distrib, perm] at total
  linarith

/-- One neighborhood also has small total count when its marginal mass and
its weighted second moment are controlled. -/
theorem neighborhood_sq {ι : Type*} (S B : Finset ι) (hB : B ⊆ S) (q f : ι → ℝ)
    (M : ℝ) (hq : ∀ i, 0 ≤ q i) (hM : ∑ i ∈ B, q i ≤ M) :
    (∑ i ∈ B, q i * f i)^2 ≤ M * ∑ i ∈ S, q i * (f i)^2 := by
  have hsq (i : ι) : 0 ≤ q i * (f i)^2 := mul_nonneg (hq i) (sq_nonneg _)
  have hb := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul B
    (r := fun i ↦ q i * f i) (f := q) (g := fun i ↦ q i * (f i)^2)
    (fun i _ ↦ hq i) (fun i _ ↦ hsq i) (fun i _ ↦ le_of_eq (by ring))
  have hsub := Finset.sum_le_sum_of_subset_of_nonneg hB (fun i _ _ ↦ hsq i)
  exact hb.trans (mul_le_mul hM hsub (Finset.sum_nonneg (fun i _ ↦ hsq i))
    ((Finset.sum_nonneg (fun i _ ↦ hq i)).trans hM))

/-- Deleting events with a large neighborhood loses at most the total interaction
mass divided by the chosen cutoff. -/
theorem heavy_mass {ι : Type*} (S : Finset ι) (v h : ι → ℝ) (η : ℝ)
    (hv : ∀ i, 0 ≤ v i) (hh : ∀ i, 0 ≤ h i) (hη : 0 < η) :
    ∑ i ∈ S.filter (fun i ↦ η ≤ h i), v i ≤ (∑ i ∈ S, v i * h i) / η := by
  classical
  apply (le_div_iff₀ hη).mpr
  rw [Finset.sum_mul]
  calc
    _ ≤ ∑ i ∈ S.filter (fun i ↦ η ≤ h i), v i * h i := by
      apply Finset.sum_le_sum
      intro i hi
      exact mul_le_mul_of_nonneg_left (Finset.mem_filter.mp hi).2 (hv i)
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun i _ _ ↦ mul_nonneg (hv i) (hh i))

/-- Comparing the sizes of two initial segments of the same ranked finite packet
compares their members. Ties can be broken in the original ranks. -/
theorem initial_subset_of_card_le {ι α : Type*} [LinearOrder α] (rank : ι → α)
    {B S T : Finset ι} (hS : S ⊆ B) (hT : T ⊆ B)
    (iS : ∀ x ∈ S, ∀ y ∈ B, rank y ≤ rank x → y ∈ S)
    (iT : ∀ x ∈ T, ∀ y ∈ B, rank y ≤ rank x → y ∈ T)
    (hcard : S.card ≤ T.card) : S ⊆ T := by
  classical
  intro x hx
  by_contra hxt
  have sub : T ⊆ S := by
    intro y hy
    rcases le_total (rank y) (rank x) with h | h
    · exact iS x hx y (hT hy) h
    · exact (hxt (iT y hy x (hS hx) h)).elim
  have heq : T = S := Finset.eq_of_subset_of_card_le sub hcard
  apply hxt
  simpa only [heq] using hx

end Erdos66Packets
