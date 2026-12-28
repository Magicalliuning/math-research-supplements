import Mathlib.Tactic

namespace Erdos564PersistentBlocks
open Finset

def Mono {V : Type*} (G : V → V → Bool) (c : Bool) (A : Finset V) :=
  ∀ x ∈ A, ∀ y ∈ A, x ≠ y → G x y = c

theorem replaceBlock {V : Type*} [DecidableEq V] {G : V → V → Bool} {c : Bool}
    (B D A : Finset V) (symm : ∀ x y, G x y = G y x)
    (old : Mono G c B) (fresh : Mono G c A)
    (cross : ∀ x ∈ B \ D, ∀ y ∈ A, G x y = c) :
    Mono G c ((B \ D) ∪ A) := by
  intro x hx y hy hxy
  rcases mem_union.mp hx with h | h <;> rcases mem_union.mp hy with k | k
  · exact old x (mem_sdiff.mp h).1 y (mem_sdiff.mp k).1 hxy
  · exact cross x h y k
  · exact (symm x y).trans (cross y k x h)
  · exact fresh x h y k hxy

theorem gain {V : Type*} [DecidableEq V] (B D A : Finset V) (s : ℕ)
    (hD : D ⊆ B) (small : D.card ≤ s) (big : A.card = s+1)
    (apart : Disjoint B A) :
    B.card < ((B \ D) ∪ A).card := by
  rw [card_union_of_disjoint (apart.mono_left sdiff_subset), card_sdiff_of_subset hD]
  omega

theorem deletion_test {V : Type*} [DecidableEq V]
    (B : Finset V) (tag : V → Bool) (c : Bool) (s : ℕ) :
    (B.filter fun x => tag x ≠ c).card ≤ s ↔
     ∃ D : Finset V, D ⊆ B ∧ D.card ≤ s ∧ ∀ x ∈ B \ D, tag x = c := by
  constructor
  · intro h
    refine ⟨_, filter_subset _ _, h, ?_⟩
    intro x hx
    obtain ⟨hB,hD⟩ := mem_sdiff.mp hx
    by_contra hn
    exact hD (mem_filter.mpr ⟨hB,hn⟩)
  · rintro ⟨D,_,hD,h⟩
    refine le_trans (card_le_card ?_) hD
    intro x hx
    obtain ⟨hB,hn⟩ := mem_filter.mp hx
    by_contra ho
    exact hn (h x (mem_sdiff.mpr ⟨hB,ho⟩))

/-- One charge has the index of its block, the epoch of that block,
    the index of its deletion set, and the current position in the batch. -/
theorem charge {n M k a u : ℕ}
    (f : Fin n → Fin (2*M) × Fin k × Fin a × Fin u)
    (hf : Function.Injective f) : n ≤ 2*M*k*a*u := by
  have h := Fintype.card_le_of_injective f hf
  simpa [Fintype.card_prod, Nat.mul_assoc] using h

#print axioms replaceBlock
#print axioms gain
#print axioms deletion_test
#print axioms charge
end Erdos564PersistentBlocks
