import AllTrees
import Order

namespace Halin.Whole
variable {V : Type} {G : SimpleGraph V}

theorem present_iff {t : Tree} (e : V ≃ ((fan t).V ⊕ Unit))
    (adj : ∀ x y, G.Adj x y ↔ Graph t (e x) (e y)) (q : Nat) :
    Colourable G.Adj q ↔ Colourable (Graph t) q := by
  constructor
  · intro h
    apply restrict h e.symm e.symm.injective (graph_symm t)
    intro x y d
    rw [adj,Equiv.apply_symm_apply,Equiv.apply_symm_apply]
    exact d
  · exact fun h => restrict h e e.injective (fun _ _ d => d.symm)
      (fun x y => (adj x y).mp)

theorem present_index {t : Tree} (e : V ≃ ((fan t).V ⊕ Unit))
    (adj : ∀ x y, G.Adj x y ↔ Graph t (e x) (e y)) (q : Nat) :
    Index G.Adj q ↔ Index (Graph t) q := by
  simp only [Index,present_iff e adj]

/-- Complete star chromatic index classification of cubic Halin graphs,
invariant under the choice of marked leaf and all vertex names. -/
theorem cubic_halin_index [Fintype V] (h : CubicHalin G) :
    Index G.Adj (if Fintype.card V = 6 then 6 else 5) := by
  obtain ⟨t,ht,e,adj⟩ := h
  have c := (Fintype.card_congr e).trans (order t)
  have iff : Fintype.card V = 6 ↔ t.size = 3 := by omega
  rw [present_index e adj,if_congr iff rfl rfl]
  exact classification ht

theorem cubic_halin_five [Fintype V] (h : CubicHalin G) :
    Index G.Adj 5 ↔ Fintype.card V ≠ 6 := by
  have k := cubic_halin_index h
  split at k
  · exact ⟨fun a => (by decide : 5 ≠ 6) (index_unique a k) |>.elim,fun n => (n (by assumption)).elim⟩
  · exact ⟨fun _ => by assumption,fun _ => k⟩

theorem cubic_halin_six [Fintype V] (h : CubicHalin G) :
    Index G.Adj 6 ↔ Fintype.card V = 6 := by
  have k := cubic_halin_index h
  split at k
  · exact ⟨fun _ => by assumption,fun _ => k⟩
  · exact ⟨fun a => (by decide : 6 ≠ 5) (index_unique a k) |>.elim,fun n => (by contradiction)⟩

end Halin.Whole
#print axioms Halin.Whole.cubic_halin_index
#print axioms Halin.Whole.cubic_halin_five
#print axioms Halin.Whole.cubic_halin_six
