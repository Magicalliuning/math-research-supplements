import Mathlib

namespace Erdos564AffineReadout

open Finset

/-- Passing a higher coordinate in one input removes one unit of degree
from its difference. The numerical step in the Boolean weight induction. -/
theorem slice_weight (left right difference : Finset ℕ) (n e : ℕ)
    (small : left.card + right.card ≥ difference.card)
    (weight : 2 ^ (n - e) ≤ difference.card) :
    2 ^ ((n + 1) - (e + 1)) ≤ left.card + right.card := by
  simpa using le_trans weight small

/-- When a Boolean function ignores the last bit its two panels coincide. -/
theorem equal_slices_weight (w n e : ℕ) (degree : e ≤ n)
    (weight : 2 ^ (n-e) ≤ w) : 2 ^ (n+1-e) ≤ w+w := by
  have exp : n+1-e = n-e+1 := by omega
  rw [exp, pow_succ]
  omega

/-- Coefficient equations and forbidden spans leave a valid direction. -/
theorem direction_available {α : Type*} [DecidableEq α] (valid bad : Finset α)
    (bound : ℕ) (enough : bound ≤ valid.card) (few : bad.card < bound) :
    ∃ v ∈ valid, v ∉ bad := by
  by_contra! h
  have sub : valid ⊆ bad := fun _ hx => h _ hx
  have := card_le_card sub
  omega

/-- Readouts activated at a pivot ignore all subsequently chosen directions. -/
theorem readout_after_pivot {α : Type*} (read : ℕ → α) (pivot : ℕ)
    (stable : ∀ s, pivot ≤ s → read (s+1) = read s) :
    ∀ depth, pivot ≤ depth → read depth = read pivot := by
  intro depth hp
  induction depth, hp using Nat.le_induction with
  | base => rfl
  | succ t ht ih => exact (stable t ht).trans ih

/-- A rank-product cap cannot support one extra splitting coordinate. -/
theorem rank_forces_clique (red blue k depth : ℕ) (kmin : 2 ≤ k)
    (rank_bound : depth ≤ (red-1)*(blue-1))
    (many : (k-2)^2 < depth) : k ≤ red ∨ k ≤ blue := by
  by_contra! h
  have hr : red-1 ≤ k-2 := by omega
  have hb : blue-1 ≤ k-2 := by omega
  have hprod := Nat.mul_le_mul hr hb
  rw [pow_two] at many
  omega

#print axioms slice_weight
#print axioms equal_slices_weight
#print axioms direction_available
#print axioms readout_after_pivot
#print axioms rank_forces_clique

end Erdos564AffineReadout
