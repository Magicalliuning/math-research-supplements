import Mathlib.Tactic
namespace Erdos564ReuseClique

/-- If a whole test clique is present at each of its possible first deletions,
    the indicated blocking condition prevents any deletion. -/
theorem no_first {E : Type*} (C : Set E) (removed : E → Prop)
    (rank : E → ℕ) (present : E → E → Prop)
    (still_present : ∀ e ∈ C, removed e → ∀ f ∈ C,
      (removed f → rank e ≤ rank f) → present e f)
    (blocked : ∀ e ∈ C, removed e → ¬ (∀ f ∈ C, present e f)) :
    ∀ e ∈ C, ¬ removed e := by
  classical
  intro e he hr
  let P : ℕ → Prop := fun n => ∃ f ∈ C, removed f ∧ rank f = n
  have h : ∃ n, P n := ⟨rank e, e, he, hr, rfl⟩
  obtain ⟨f,hf,hfr,heq⟩ := Nat.find_spec h
  apply blocked f hf hfr
  intro g hg
  apply still_present f hf hfr g hg
  intro hgr
  rw [heq]
  exact Nat.find_min' h (show P (rank g) from ⟨g,hg,hgr,rfl⟩)

/-- A blocker that records an exceptional triangle cannot hit a clean witness. -/
theorem clean {V : Type*} (T D : Set V) (x y : V)
    (ex : V → Prop) (record : ∀ z ∈ D, ex z)
    (roots : x ∉ D ∧ y ∉ D)
    (avoid : ∀ z ∈ T, z ≠ x → z ≠ y → ¬ex z) : Disjoint T D := by
  apply Set.disjoint_left.mpr
  intro z hz hd
  apply avoid z hz _ _ (record z hd)
  · exact fun h => roots.1 (h ▸ hd)
  · exact fun h => roots.2 (h ▸ hd)

/-- An edge can be used again while previous non-root vertices fit in the budget. -/
theorem reuse {V : Type*} [DecidableEq V] (T used roots : Finset V)
    (avoid : Disjoint T (used \ roots)) :
    T ∩ used ⊆ roots := by
  intro z hz
  obtain ⟨ht,hu⟩ := Finset.mem_inter.mp hz
  by_contra hn
  exact Finset.disjoint_left.mp avoid ht (Finset.mem_sdiff.mpr ⟨hu,hn⟩)

#print axioms no_first
#print axioms clean
#print axioms reuse
end Erdos564ReuseClique
