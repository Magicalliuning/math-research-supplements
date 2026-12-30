import Mathlib.Tactic

namespace Erdos564TreeFill
open Finset

/-- Greedy piercing of rooted subtrees. The hypothesis says that of
    intersecting subtrees the deeper top belongs to both. -/
theorem piercing {X V : Type*} [DecidableEq X] [DecidableEq V]
    (top : X → V) (depth : X → ℕ) (has : X → V → Prop)
    [dec : ∀ x, DecidablePred (has x)]
    (own : ∀ x, has x (top x))
    (cross : ∀ x y, depth y ≤ depth x → ∀ v, has x v → has y v → has y (top x))
    (S : Finset X) :
    ∃ W : Finset V, ∃ P ⊆ S, W.card ≤ P.card ∧
      (∀ y ∈ S, ∃ v ∈ W, has y v) ∧
      (∀ x ∈ P, ∀ y ∈ P, x ≠ y → ∀ v, has x v → ¬ has y v) := by
  classical
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases nonempty : S.Nonempty
    · obtain ⟨x,hx,maxi⟩ := exists_max_image S depth nonempty
      let D := S.filter (fun y => ¬ has y (top x))
      have sub : D ⊆ S := filter_subset _ _
      have nx : x ∉ D := fun h => (mem_filter.mp h).2 (own x)
      have strict : D ⊂ S := ⟨sub,fun h => nx (h hx)⟩
      obtain ⟨W,P,p,cov,hit,apart⟩ := ih D strict
      have dis : ∀ y ∈ P, ∀ v, has x v → ¬ has y v := by
        intro y hy v xv yv
        exact (mem_filter.mp (p hy)).2 (cross x y (maxi y (sub (p hy))) v xv yv)
      refine ⟨insert (top x) W,insert x P,insert_subset hx (Subset.trans p sub),?_,?_,?_⟩
      · rw [card_insert_of_notMem (show x ∉ P from fun h => nx (p h))]
        exact (card_insert_le _ _).trans (Nat.add_le_add_right cov 1)
      · intro y hy
        by_cases h : has y (top x)
        · exact ⟨top x,mem_insert_self _ _,h⟩
        obtain ⟨v,hv,h'⟩ := hit y (mem_filter.mpr ⟨hy,h⟩)
        exact ⟨v,mem_insert_of_mem hv,h'⟩
      · intro a ha b hb ne v av bv
        rcases mem_insert.mp ha with eq | ain
        · subst a
          exact dis _ ((mem_insert.mp hb).resolve_left (Ne.symm ne)) v av bv
        rcases mem_insert.mp hb with eq | bin
        · subst b
          exact dis _ ain v bv av
        exact apart _ ain _ bin ne v av bv
    · rw [not_nonempty_iff_eq_empty.mp nonempty]
      exact ⟨∅,∅,Subset.rfl,by simp,by simp,by simp⟩

/-- The two single-edge triples from an induced matching cannot agree
    when the two edge bits agree. -/
theorem flip (a b c : Bool) (same : a = b) (first : a = c) (second : (!b) = c) :
    False := by
  cases a <;> cases b <;> cases c <;> simp_all

/-- The lower-bound grid for the two overlapping bags. -/
theorem grid {m n : ℕ} (f : Fin n → Fin m → Bool) :
    (∃ i, ∀ j, f i j = false) ∨
    (∃ g : Fin n → Fin m, ∀ i, f i (g i) = true) := by
  by_cases h : ∃ i, ∀ j, f i j = false
  · exact Or.inl h
  push Not at h
  choose g hg using h
  right
  refine ⟨g,fun i => ?_⟩
  have hi := hg i
  cases e : f i (g i) <;> simp_all

#print axioms piercing
#print axioms flip
#print axioms grid
end Erdos564TreeFill
