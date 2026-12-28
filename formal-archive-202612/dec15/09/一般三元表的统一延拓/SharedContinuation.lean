import Mathlib.Tactic

namespace Erdos564SharedContinuation
open Finset

/-- An old list can be fixed before a deletion set and a target extension.
    The coverage hypothesis only requires one old list for each large U. -/
theorem fix_first {I V : Type*} [DecidableEq V]
    (A : Finset I) (W : Finset V) (s r : ℕ)
    (works : I → Finset V → Prop)
    (mono : ∀ i ∈ A, ∀ U U' : Finset V, U ⊆ U' → works i U → works i U')
    (cover : ∀ U : Finset V, U ⊆ W → r ≤ U.card → ∃ i ∈ A, works i U)
    (room : r + A.card*s ≤ W.card) :
    ∃ i ∈ A, ∀ D : Finset V, D.card ≤ s → works i (W \ D) := by
  classical
  by_contra! h
  have total : ∀ i, ∃ D : Finset V, D.card ≤ s ∧ (i ∈ A → ¬ works i (W \ D)) := by
    intro i
    by_cases hi : i ∈ A
    · obtain ⟨D,hs,hbad⟩ := h i hi
      exact ⟨D,hs,fun _ => hbad⟩
    · exact ⟨∅, by simp,fun x => (hi x).elim⟩
  choose D hd hb using total
  let E := A.biUnion D
  have small : E.card ≤ A.card*s := calc
    _ ≤ ∑ i ∈ A, (D i).card := card_biUnion_le
    _ ≤ ∑ _i ∈ A, s := sum_le_sum (fun i _ => hd i)
    _ = _ := by simp
  have sub : W ⊆ (W \ E) ∪ E := by
    intro x hx
    by_cases e : x ∈ E
    · exact mem_union_right _ e
    · exact mem_union_left _ (mem_sdiff.mpr ⟨hx,e⟩)
  have h₁ := card_le_card sub
  have h₂ := card_union_le (W \ E) E
  obtain ⟨i,hi,hw⟩ := cover (W \ E) sdiff_subset (by omega)
  apply hb i hi
  apply mono i hi (W \ E) _ _ hw
  intro x hx
  obtain ⟨a,b⟩ := mem_sdiff.mp hx
  exact mem_sdiff.mpr ⟨a, fun hx' => b (mem_biUnion.mpr ⟨i,hi,hx'⟩)⟩

/-- Any two alternatives contained in the good test set can be used
    against the same common neighborhood. -/
theorem both {V X : Type*} [DecidableEq V]
    (A B C : Finset V) (T : Finset X) (R : V → X → Prop)
    [DecidableRel' : ∀ v x, Decidable (R v x)]
    (a : A ⊆ C) (b : B ⊆ C) :
    (T.filter (fun x => ∀ v ∈ C, R v x)).card ≤
      (T.filter (fun x => ∀ v ∈ A ∪ B, R v x)).card := by
  apply card_le_card
  intro x hx
  obtain ⟨hT,h⟩ := mem_filter.mp hx
  exact mem_filter.mpr ⟨hT,fun v hv => h v (union_subset a b hv)⟩

/-- One good pair of batches contradicts failure at the time the later
    batch was added. A successful old list still works in a larger prefix. -/
theorem stop {I : Type*} (R : I → I → Prop)
    (f : ℕ → I) (n : ℕ)
    (bad : ∀ a b : ℕ, a < b → b < n → ¬ R (f a) (f b))
    (good : ∃ a b : ℕ, a < b ∧ b < n ∧ R (f a) (f b)) : False := by
  obtain ⟨a,b,h,l,k⟩ := good
  exact bad a b h l k

#print axioms fix_first
#print axioms both
#print axioms stop
end Erdos564SharedContinuation
