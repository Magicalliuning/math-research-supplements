import Mathlib.Tactic
namespace RichRoots
open Finset

/-- Use a fresh point in each unoccupied slot while avoiding forbidden
points. Slots are disjoint. A partial assignment is kept unchanged. -/
theorem fill_slots {I V : Type*} [DecidableEq I]
    (P : I → Finset V) (old : I → V) (R : Finset I) (B : Finset V)
    (large : ∀ i, B.card < (P i).card)
    (disj : ∀ i j, i ≠ j → Disjoint (P i) (P j))
    (kept : ∀ i ∈ R, old i ∈ P i) :
    ∃ f : I → V, Function.Injective f ∧ (∀ i, f i ∈ P i) ∧
      (∀ i ∈ R, f i = old i) ∧ (∀ i ∉ R, f i ∉ B) := by
  classical
  have h : ∀ i, ∃ v ∈ P i, v ∉ B := by
    intro i
    by_contra! bad
    have u : P i ⊆ B := fun _ hv => bad _ hv
    exact (large i).not_ge (card_le_card u)
  choose g hg out using h
  let f : I → V := fun i => if i ∈ R then old i else g i
  have good : ∀ i, f i ∈ P i := by
    intro i
    dsimp [f]
    split
    · exact kept i ‹_›
    · exact hg i
  refine ⟨f,?_,good,fun i hi => by simp [f,hi],fun i hi => by simp [f,hi,out]⟩
  intro i j eq
  by_contra neq
  have hj : f i ∈ P j := eq.symm ▸ good j
  exact disjoint_left.mp (disj i j neq) (good i) hj

/-- The tournament cap excludes repeated cells in a full transversal. -/
theorem repeated_cap (k a u v : ℕ) (hk : 6 ≤ k) (ha : k ≤ a)
    (cell : u < k/2) (rest : v ≤ (a-1)/2) :
    u+v < a-1 := by omega

/-- A mixed clique cannot use two points of each half. -/
theorem halves (k u v : ℕ) (hk : 4 ≤ k) (size : u+v=k)
    (rule : u ≤ 1 ∨ v ≤ 1) (left : u<k-1) (right : v<k-1) : False := by omega

/-- Each group contributes at most two representatives.
Keeping up to two per group preserves a fraction at least 2/t. -/
theorem groups {I : Type*} (S : Finset I) (n : I → ℕ) (t : ℕ)
    (ht : 2 ≤ t) (cap : ∀ i ∈ S, n i ≤ t) :
    2 * (∑ i ∈ S, n i) ≤ t * (∑ i ∈ S, min 2 (n i)) := by
  rw [mul_sum,mul_sum]
  apply sum_le_sum
  intro i hi
  rcases le_total 2 (n i) with y|y
  · rw [min_eq_left y]
    have := cap i hi
    omega
  · rw [min_eq_right y]
    exact Nat.mul_le_mul_right _ ht

/-- When the two halves have the indicated forbidden colours, the
opposite-colour maximum can be k-1 without producing a k-clique. -/
theorem sharp (k u v : ℕ) (hk : 4 ≤ k) (size : u+v=k)
    (allA : u<k-1) (allB : v<k) (mixed : u=0 ∨ v ≤ 1) :
    False := by omega

#print axioms fill_slots
#print axioms repeated_cap
#print axioms halves
#print axioms groups
#print axioms sharp
end RichRoots
