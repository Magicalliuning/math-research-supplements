import Mathlib.Tactic

namespace Erdos564ReverseSlots
open Finset

/-- A family of small sets cannot cover the sample space. -/
theorem outside {X I : Type*} [DecidableEq X]
    (S : Finset X) (A : Finset I) (bad : I → Finset X)
    (bound : ℕ) (size : ∀ i ∈ A, (bad i).card ≤ bound)
    (space : A.card * bound < S.card) :
    ∃ x ∈ S, ∀ i ∈ A, x ∉ bad i := by
  have h : (A.biUnion bad).card < S.card := calc
    _ ≤ ∑ i ∈ A, (bad i).card := card_biUnion_le
    _ ≤ ∑ _i ∈ A, bound := sum_le_sum size
    _ = A.card * bound := by simp
    _ < S.card := space
  by_contra! he
  have sub : S ⊆ A.biUnion bad := by
    intro x hx
    exact mem_biUnion.mpr (he x hx)
  exact (not_le.mpr h) (card_le_card sub)

/-- I indexes all possible tests, including their outcomes. None of
    the tested restrictions of the chosen full profile has small mass. -/
theorem profile {X I : Type*} [DecidableEq X]
    (S : Finset X) (A : Finset I) (event : I → Finset X)
    (bound : ℕ) (space : A.card * bound < S.card) :
    ∃ x ∈ S, ∀ i ∈ A, x ∈ event i → bound < (event i).card := by
  let bad := fun i => if (event i).card ≤ bound then event i else ∅
  have hs : ∀ i ∈ A, (bad i).card ≤ bound := by
    intro i _
    unfold bad
    split
    · assumption
    · simp
  obtain ⟨x,hx,h⟩ := outside S A bad bound hs space
  refine ⟨x,hx,?_⟩
  intro i hi hxi
  by_contra! h'
  exact h i hi (by simpa [bad,h'] using hxi)

/-- Bounds on separate slot collisions refer to the original law.
    No estimate under the law conditioned on the required pattern. -/
theorem avoid {X I : Type*} [DecidableEq X]
    (good : Finset X) (A : Finset I) (collision : I → Finset X)
    (T N : ℕ) (cost : ∀ i ∈ A, (collision i).card * T ≤ N)
    (room : A.card * N < good.card * T) :
    ∃ x ∈ good, ∀ i ∈ A, x ∉ collision i := by
  have h : (A.biUnion collision).card * T < good.card * T := calc
    _ ≤ (∑ i ∈ A, (collision i).card) * T := Nat.mul_le_mul_right _ card_biUnion_le
    _ = ∑ i ∈ A, (collision i).card * T := sum_mul _ _ _
    _ ≤ ∑ _i ∈ A, N := sum_le_sum cost
    _ = A.card * N := by simp
    _ < good.card * T := room
  by_contra! he
  have sub : good ⊆ A.biUnion collision := by
    intro x hx
    exact mem_biUnion.mpr (he x hx)
  exact (not_le.mpr h) (Nat.mul_le_mul_right T (card_le_card sub))

#print axioms outside
#print axioms profile
#print axioms avoid
end Erdos564ReverseSlots
