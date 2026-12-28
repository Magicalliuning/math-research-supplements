import Mathlib.Tactic

namespace Erdos564ThresholdChain
open Finset
variable {V : Type*} [DecidableEq V]

def Supports (F : V → V → V → Bool) (B : ℕ) (E : V → V → Prop) : Prop :=
  ∀ x y, E x y → ∀ c : Bool, ∃ S : Finset V, B ≤ S.card ∧
    ∀ z ∈ S, z ≠ x ∧ z ≠ y ∧ F x y z = c ∧ E x z ∧ E y z

omit [DecidableEq V] in
theorem nested (F : V → V → V → Bool) (E E' : V → V → Prop) {B b : ℕ}
    (le : b ≤ B) (strong : Supports F B E)
    (largest : ∀ A, Supports F b A → ∀ x y, A x y → E' x y) :
    ∀ x y, E x y → E' x y := by
  apply largest E
  intro x y edge c
  obtain ⟨S,hS,h⟩ := strong x y edge c
  exact ⟨S, le.trans hS, h⟩

theorem next_block (F : V → V → V → Bool) (E E' : V → V → Prop) {B t : ℕ}
    (strong : Supports F B E) (inc : ∀ x y, E x y → E' x y)
    (extract : ∀ S : Finset V, B ≤ 2 * S.card → ∃ T ⊆ S, t ≤ T.card ∧
      ∀ u ∈ T, ∀ v ∈ T, u ≠ v → E' u v)
    (x y : V) (root : E x y) (c : Bool) (D : Finset V)
    (budget : 2 * D.card ≤ B) :
    ∃ T : Finset V, t ≤ T.card ∧ Disjoint T D ∧ E' x y ∧
      (∀ z ∈ T, z ≠ x ∧ z ≠ y ∧ F x y z = c ∧ E' x z ∧ E' y z) ∧
      (∀ u ∈ T, ∀ v ∈ T, u ≠ v → E' u v) := by
  obtain ⟨S,hS,prop⟩ := strong x y root c
  have h : B ≤ 2 * (S \ D).card := by
    have h1 := Finset.le_card_sdiff D S
    omega
  obtain ⟨T,sub,size,cl⟩ := extract _ h
  refine ⟨T,size,disjoint_left.mpr ?_,inc x y root,?_,cl⟩
  · exact fun z hz => (mem_sdiff.mp (sub hz)).2
  · intro z hz
    obtain ⟨nx,ny,col,hx,hy⟩ := prop z (mem_sdiff.mp (sub hz)).1
    exact ⟨nx,ny,col,inc x z hx,inc y z hy⟩

#print axioms nested
#print axioms next_block
end Erdos564ThresholdChain
