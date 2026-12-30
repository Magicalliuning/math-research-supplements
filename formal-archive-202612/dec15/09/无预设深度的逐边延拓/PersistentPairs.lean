import Mathlib.Tactic
namespace Erdos564PersistentPairs
open Finset

/-- A minimum rank in a triple is the only order comparison needed. -/
theorem earliest (i j k : ℕ) :
    (i ≤ j ∧ i ≤ k) ∨ (j ≤ i ∧ j ≤ k) ∨ (k ≤ i ∧ k ≤ j) := by omega

/-- Outside the list recorded by the first removed edge the opposite colour is forced. -/
theorem opposite (c f : Bool) (atDelete listed : Prop) (otherTwo : atDelete)
    (book : atDelete → f = c → listed) (clean : ¬listed) : f = !c := by
  have ne : f ≠ c := fun h => clean (book otherTwo h)
  cases f <;> cases c <;> simp_all

/-- A post-fixed set cannot lose its first edge. -/
theorem survives {Edge : Type*} (viable : Set Edge → Edge → Prop)
    (mono : ∀ A B, A ⊆ B → ∀ e, viable A e → viable B e)
    (S E : Set Edge) (inside : S ⊆ E) (self : ∀ e ∈ S, viable S e)
    (e : Edge) (failed : ¬viable E e) : S ⊆ E \ {e} := by
  intro x hx
  refine ⟨inside hx, ?_⟩
  intro h
  have he : x = e := h
  subst x
  exact failed (mono S E inside e (self e hx))

/-- Predicted number of points minus exceptional triples at the sampling density. -/
theorem alteration (n B p : ℝ)
    (density : p^2*B*n = 1) :
    p*n/2 ≤ p*n - p^3*B*n^2/2 := by
  have eq : p^3*B*n^2 = p*n := by
    calc
      _ = p*n*(p^2*B*n) := by ring
      _ = p*n := by rw [density, mul_one]
  rw [eq]
  linarith

/-- Reuse is limited by the total number of already consumed points. -/
theorem available {X : Type*} [DecidableEq X] (good used : Finset X) (B : ℕ)
    (branch : B ≤ good.card) (load : 2*used.card ≤ B) :
    B ≤ 2*(good \ used).card := by
  have h : good ⊆ (good \ used) ∪ used := by
    intro x hx
    by_cases h' : x ∈ used
    · exact mem_union_right _ h'
    · exact mem_union_left _ (mem_sdiff.mpr ⟨hx,h'⟩)
  have h1 := card_le_card h
  have h2 := card_union_le (good \ used) used
  omega

#print axioms earliest
#print axioms opposite
#print axioms survives
#print axioms alteration
#print axioms available
end Erdos564PersistentPairs
