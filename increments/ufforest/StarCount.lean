import PivotCore

/-!
# The exit counts of a pinned terminal

Liuning Peng, developed with OpenAI Codex (GPT-6). A direct discrete
version of terminal response for labelled edges. Compare Section 9 of
I. O. Bado, Edge correlations and matrix stability in weighted random forests.
-/

namespace ForestStar
open SimpleGraph ForestRoots ForestPivot
variable {V : Type} [Fintype V] [DecidableEq V]
  {P B : Edges V} {a b : V}

lemma unmarkedZ (b : V) (hd : Disjoint P B) : (data P B).Z {b} = Z P B := by
  have t := forestCount P B ∅ hd (pool P B {b}) (by
    intro F hp hb
    rw [Set.empty_union]
    exact ⟨fun g => ⟨hp,hb,g,singleSep _ _⟩,fun g => g.2.2.1⟩)
    (fun _ g => ⟨g.1,g.2.1⟩)
  rw [Set.empty_union] at t
  exact congrArg Nat.cast t.symm

lemma markedZ (hd : Disjoint P B) (hab : a ≠ b) (he : s(a,b) ∉ P ∪ B) :
    (data P B).Z (insert a {b}) = Z (insert s(a,b) P) B := by
  have t := forestCount P B {s(a,b)} hd (pool P B (insert a {b})) (by
    intro F hp hb
    rw [Set.singleton_union,insert_iff _ _ _ hab (fun x => he (hb x)),
      poolInsert _ _ _ _ (by simp [hab])]
    change _ ↔ F ∈ pool P B {b} ∧ avoids F {b} a
    rw [avOne]
    exact ⟨fun g => ⟨⟨hp,hb,g.1,singleSep _ _⟩,fun r => g.2 r.symm⟩,
      fun g => ⟨g.1.2.2.1,fun r => g.2 r.symm⟩⟩)
    (fun _ g => ⟨g.1,g.2.1⟩)
  rw [Set.singleton_union] at t
  exact congrArg Nat.cast t.symm

lemma exitZ (hd : Disjoint P B) (hab : a ≠ b) (he : s(a,b) ∉ P ∪ B)
    {e : V × V} (hg : e ∈ ports P B a) :
    (data P B).A (insert a {b}) e.2 =
      Z (insert s(a,b) (insert s(e.1,e.2) P)) (B \ {s(e.1,e.2)}) := by
  let g := s(e.1,e.2)
  let C := B \ {g}
  have cb : C ⊆ B := Set.sdiff_subset
  have ha : (fromEdgeSet P).Reachable e.1 a := (portMem.mp hg).2.1.symm
  have gg : g ∉ P ∪ C := fun h => h.elim (portProps hg).2 (fun k => k.2 rfl)
  have em : s(a,b) ∉ P ∪ C := fun h => he (Set.union_subset_union_right _ cb h)
  have ne : g ≠ s(a,b) := fun h => he (Or.inr (h ▸ (show g ∈ B from (portMem.mp hg).1)))
  have t := forestCount P C {g,s(a,b)} (hd.mono_right cb) (free P B (insert a {b}) e.2) (by
    intro F hp hb
    have m : s(e.1,e.2) ∉ insert s(a,b) F := fun h =>
      gg (hb ((Set.mem_insert_iff.mp h).resolve_left ne))
    rw [Set.insert_union,Set.singleton_union,
        insert_iff _ e.1 e.2 (portProps hg).1 m,
        avoidsAfter _ _ _ _ _ (ha.mono (fromEdgeSet_mono hp)) hab,
        insert_iff _ a b hab (fun h => em (hb h))]
    rw [Finset.pair_comm b a]
    change _ ↔ F ∈ pool P B (insert a {b}) ∧ avoids F (insert a {b}) e.2
    rw [poolInsert _ _ _ _ (by simp [hab])]
    change _ ↔ (F ∈ pool P B {b} ∧ avoids F {b} a) ∧ _
    rw [avOne]
    exact ⟨fun h => ⟨⟨⟨hp,hb.trans (Set.union_subset_union_right _ cb),h.1.1,
      singleSep _ _⟩,fun r => h.1.2 r.symm⟩,h.2⟩,fun h =>
      ⟨⟨h.1.1.2.2.1,fun r => h.1.2 r.symm⟩,h.2⟩⟩)
    (by
      intro F h
      refine ⟨h.1.1,?_⟩
      intro k hk
      rcases h.1.2.1 hk with m|m
      · exact Or.inl m
      refine Or.inr ⟨m,?_⟩
      intro eq
      have eq' : k = g := eq
      subst k
      have adj : (fromEdgeSet F).Adj e.1 e.2 :=
        (fromEdgeSet_adj _).mpr ⟨hk,(portProps hg).1⟩
      exact h.2 a (by simp) (adj.reachable.symm.trans (ha.mono (fromEdgeSet_mono h.1.1))))
  rw [Set.insert_union,Set.singleton_union,Set.insert_comm] at t
  exact congrArg Nat.cast t.symm

end ForestStar
