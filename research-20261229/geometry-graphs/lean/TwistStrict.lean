import TwistAnchors
import Mathlib.Tactic.Linarith

namespace OMA.S_half_connected_spanning_subgraphs.Twist
open Matrix

private lemma prod_pos (xs : List ℤ) (h : ∀ x ∈ xs, 1 ≤ x) : 1 ≤ xs.prod := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨hx,ht⟩ := List.forall_mem_cons.mp h
    exact one_le_mul_of_one_le_of_one_le hx (ih ht)

lemma chain_lower (u : ℤ) (xs : List ℤ) (hu : 1 ≤ u) (h : ∀ x ∈ xs, 1 ≤ x) :
    u * xs.prod - 1 ≤ chain u xs := by
  induction xs generalizing u with
  | nil => simp [chain]
  | cons x xs ih =>
    obtain ⟨hx,ht⟩ := List.forall_mem_cons.mp h
    have hu' := one_le_mul_of_one_le_of_one_le hu hx
    have hxs : (1:ℤ) ≤ xs.prod := prod_pos xs ht
    have h₀ : 0 ≤ chain 1 xs := by linarith [ih 1 le_rfl ht]
    rw [chain,List.prod_cons,← mul_assoc]
    exact (ih (u*x) hu' ht).trans (le_add_of_nonneg_right
      (mul_nonneg (sub_nonneg.mpr hu') h₀))

theorem circle_lower (u : ℤ) (xs : List ℤ) (hu : 1 ≤ u) (h : ∀ x ∈ xs, 1 ≤ x) :
    ((xs.length:ℤ)+1) * (u * xs.prod - 1) ≤ circle u xs := by
  induction xs generalizing u with
  | nil => simp [circle]
  | cons x xs ih =>
    obtain ⟨hx,ht⟩ := List.forall_mem_cons.mp h
    have hu' := one_le_mul_of_one_le_of_one_le hu hx
    have ht' : ∀ a ∈ xs ++ [u*x], 1 ≤ a := by
      simpa only [List.forall_mem_append,List.forall_mem_singleton] using And.intro ht hu'
    have q := chain_lower 1 (xs++[u*x]) le_rfl ht'
    rw [List.prod_append,List.prod_singleton,one_mul,mul_comm _ (u*x)] at q
    rw [circle,List.length_cons,List.prod_cons,← mul_assoc,Nat.cast_succ]
    linarith only [ih (u*x) hu' ht, q]

theorem double_strict (xs : List ℤ) (h : ∀ x ∈ xs, 1 ≤ x) (hu : 1 < xs.prod) :
    circle 1 xs ^ 2 < circle 1 (xs++xs) := by
  have hh := circle_lower 1 xs le_rfl h
  rw [one_mul] at hh
  have hz : 0 ≤ (xs.length:ℤ) * (xs.prod - 1) :=
    mul_nonneg (Int.natCast_nonneg _) (sub_nonneg.mpr hu.le)
  linarith [double_gain xs]

#print axioms circle_lower
#print axioms double_strict
end OMA.S_half_connected_spanning_subgraphs.Twist
