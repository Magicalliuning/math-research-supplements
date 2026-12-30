import Mathlib.Tactic
namespace Erdos564ListCover
open Finset

/-- The test can take a sublist which omits all discrepancies, even
    when their positions are allowed to depend on the tested pair. -/
theorem sublist {V : Type*} [DecidableEq V] (A S : Finset V) (r : ℕ)
    (few : (A \ S).card ≤ r) :
    ∃ Q : Finset V, Q ⊆ A ∧ Q ⊆ S ∧ Q.card = A.card - r := by
  have he : A ⊆ (A ∩ S) ∪ (A \ S) := by
    intro x h
    by_cases hx : x ∈ S
    · exact mem_union_left _ (mem_inter.mpr ⟨h,hx⟩)
    · exact mem_union_right _ (mem_sdiff.mpr ⟨h,hx⟩)
  have h₁ := card_le_card he
  have h₂ := card_union_le (A ∩ S) (A \ S)
  obtain ⟨Q,hQ,hq⟩ := exists_subset_card_eq
    (show A.card-r ≤ (A ∩ S).card by omega)
  exact ⟨Q, hQ.trans inter_subset_left, hQ.trans inter_subset_right, hq⟩

/-- Number of vertices at the next node. -/
theorem growth {V : Type*} [DecidableEq V] (A P Q : Finset V)
    (fresh : Disjoint A P) (sub : Q ⊆ P) :
    (A ∪ Q).card = A.card + Q.card :=
  card_union_of_disjoint (fresh.mono_right sub)

/-- Passing from a parent's test to a child's test. -/
theorem descend {V : Type*} [DecidableEq V] (A Q : Finset V)
    (tag : V → Bool) (c : Bool) (old : ∀ x ∈ A, tag x = c)
    (hit : ∀ x ∈ Q, tag x = c) :
    ∀ x ∈ A ∪ Q, tag x = c := by
  intro x hx
  exact (mem_union.mp hx).elim (old x) (hit x)

/-- Variable amounts of growth are paid for by the same potential. -/
theorem level {I K : Type*} (S : Finset I) (children : I → Finset K)
    (mass : I → ℝ) (nextMass : I → K → ℝ) (h : ℝ)
    (budget : ∀ i ∈ S, (∑ j ∈ children i, nextMass i j) ≤ h * mass i) :
    (∑ i ∈ S, ∑ j ∈ children i, nextMass i j) ≤ h * ∑ i ∈ S, mass i := by
  rw [mul_sum]
  exact sum_le_sum budget

/-- Keep an absolute bound on the registered errors after the common
    reservoir shrinks; no preservation of relative density is assumed. -/
theorem live_pairs {X I : Type*} [DecidableEq X] (W : Finset X)
    (T : Finset I) (bad : I → Finset X) (e : ℕ)
    (cost : ∀ i ∈ T, (bad i).card ≤ e)
    (room : 2*T.card*e ≤ W.card) :
    W.card ≤ 2*(W \ T.biUnion bad).card := by
  have h : (T.biUnion bad).card ≤ T.card*e := calc
    _ ≤ ∑ i ∈ T, (bad i).card := card_biUnion_le
    _ ≤ ∑ _i ∈ T, e := sum_le_sum cost
    _ = _ := by simp
  have hw : W ⊆ (W \ T.biUnion bad) ∪ T.biUnion bad := by
    intro x hx
    by_cases h' : x ∈ T.biUnion bad
    · exact mem_union_right _ h'
    · exact mem_union_left _ (mem_sdiff.mpr ⟨hx,h'⟩)
  have h₁ := card_le_card hw
  have h₂ := card_union_le (W \ T.biUnion bad) (T.biUnion bad)
  rw [mul_assoc] at room
  omega

#print axioms sublist
#print axioms growth
#print axioms descend
#print axioms level
#print axioms live_pairs
end Erdos564ListCover
