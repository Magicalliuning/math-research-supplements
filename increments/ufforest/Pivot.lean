import RootApply

/-!
# A three-edge exchange in the unmarked graph

A forced set and the edge labels are kept throughout.
The proof uses graphic independence directly.
Liuning Peng, assisted by OpenAI Codex (GPT-6).
-/

namespace ForestPivot
open SimpleGraph ForestRoots

variable {V : Type}
def ok (F : Edges V) := (fromEdgeSet F).IsAcyclic

lemma down {E F : Edges V} (h : ok F) (hs : E ⊆ F) : ok E :=
  SimpleGraph.IsAcyclic.anti (fromEdgeSet_mono hs) h

/-- If e,f can both be added and g can be added, one of e,f can
still be added after g. -/
lemma exchange {G : SimpleGraph V} {F : Edges V} {e f g : Sym2 V}
    (he : e ∈ G.edgeSet) (hf : f ∈ G.edgeSet) (hg : g ∈ G.edgeSet)
    (hne : e ≠ f) (heg : e ≠ g) (hfg : f ≠ g)
    (em : e ∉ F) (fm : f ∉ F) (gm : g ∉ F)
    (pair : ok (insert e (insert f F))) (single : ok (insert g F)) :
    ok (insert e (insert g F)) ∨ ok (insert f (insert g F)) := by
  induction e using Sym2.ind with | _ a b =>
  induction f using Sym2.ind with | _ c d =>
  induction g using Sym2.ind with | _ x y =>
  have hab := (G.mem_edgeSet.mp he).ne
  have hcd := (G.mem_edgeSet.mp hf).ne
  have hxy := (G.mem_edgeSet.mp hg).ne
  have miss : s(a,b) ∉ insert s(c,d) F := by simp [hne,em]
  have sep := ((insert_iff F x y hxy gm).mp single).2
  have ep := (insert_iff _ a b hab miss).mp pair
  have ac : ok (insert s(a,b) F) := down pair
    (Set.insert_subset_insert (Set.subset_insert _ _))
  by_cases eg : ok (insert s(a,b) (insert s(x,y) F))
  · exact Or.inl eg
  rw [Set.insert_comm] at eg
  have r : (fromEdgeSet (insert s(a,b) F)).Reachable x y := by
    by_contra h
    exact eg ((insert_iff _ x y hxy (by simp [heg.symm,gm])).mpr ⟨ac,h⟩)
  right
  rw [Set.insert_comm]
  refine (insert_iff _ x y hxy (by simp [hfg.symm,gm])).mpr ⟨ep.1,?_⟩
  intro t
  have lift {u v : V} (p : (fromEdgeSet F).Reachable u v) :
      (fromEdgeSet (insert s(c,d) F)).Reachable u v :=
    p.mono (fromEdgeSet_mono (Set.subset_insert _ _))
  rcases (reachAdd _ _ _ _ _ hab).mp r with h|⟨h,k⟩|⟨h,k⟩
  · exact sep h
  · exact ep.2 ((lift h).symm.trans (t.trans (lift k).symm))
  · exact ep.2 ((lift k).trans (t.symm.trans (lift h)))

def choices (P B : Edges V) := {F : Edges V | F ⊆ B ∧ ok (P ∪ F)}
noncomputable def Z (P B : Edges V) : ℤ := (choices P B).ncard

variable [Fintype V] {G : SimpleGraph V} {P C : Edges V} {e f g : Sym2 V}

omit [Fintype V] in
lemma shrink {P Q C : Edges V} (hp : P ⊆ Q) :
    choices Q C ⊆ choices P C :=
  fun _ h => ⟨h.1,down h.2 (Set.union_subset_union_left _ hp)⟩

lemma switchCount (he : e ∈ G.edgeSet) (hf : f ∈ G.edgeSet) (hg : g ∈ G.edgeSet)
    (hne : e ≠ f) (heg : e ≠ g) (hfg : f ≠ g)
    (em : e ∉ P ∪ C) (fm : f ∉ P ∪ C) (gm : g ∉ P ∪ C) :
    Z (insert e (insert f P)) C + Z (insert e (insert f (insert g P))) C + Z (insert g P) C
    ≤ Z P C + Z (insert e (insert g P)) C + Z (insert f (insert g P)) C := by
  let A := choices (insert e (insert f P)) C
  let B := choices (insert g P) C
  let D := choices (insert e (insert g P)) C
  let E := choices (insert f (insert g P)) C
  let T := choices (insert e (insert f (insert g P))) C
  have u : A ∪ B ⊆ choices P C := Set.union_subset
    (shrink ((Set.subset_insert _ _).trans (Set.subset_insert _ _)))
    (shrink (Set.subset_insert _ _))
  have v : A ∩ B ⊆ D ∪ E := by
    intro F h
    have s : P ∪ F ⊆ P ∪ C := Set.union_subset_union_right _ h.1.1
    have ha := h.1.2
    have hb := h.2.2
    rw [Set.insert_union,Set.insert_union] at ha
    rw [Set.insert_union] at hb
    rcases exchange he hf hg hne heg hfg (fun t => em (s t))
        (fun t => fm (s t)) (fun t => gm (s t)) ha hb with k|k
    · exact Or.inl ⟨h.1.1, by rwa [Set.insert_union,Set.insert_union]⟩
    · exact Or.inr ⟨h.1.1, by rwa [Set.insert_union,Set.insert_union]⟩
  have w : T ⊆ D ∩ E := Set.subset_inter
    (shrink (Set.insert_subset_insert (Set.subset_insert _ _)))
    (shrink (Set.subset_insert _ _))
  change (A.ncard : ℤ) + T.ncard + B.ncard ≤ (choices P C).ncard + (D.ncard : ℤ) + E.ncard
  have ab := Set.ncard_union_add_ncard_inter A B
  have de := Set.ncard_union_add_ncard_inter D E
  have u' := Set.ncard_le_ncard u
  have v' := Set.ncard_le_ncard v
  have w' := Set.ncard_le_ncard w
  omega

lemma span {P C : Edges V} (hp : ok P) :
    ∃ F ∈ choices P C, ∀ x y : V, (fromEdgeSet (P ∪ C)).Reachable x y →
      (fromEdgeSet (P ∪ F)).Reachable x y := by
  have ne : (choices P C).Nonempty :=
    ⟨∅,Set.empty_subset _,by simpa using hp⟩
  obtain ⟨F,hF,hmax⟩ := (Set.toFinite _).exists_maximal ne
  refine ⟨F,hF,?_⟩
  intro x y r
  rw [reachable_iff_reflTransGen] at r
  induction r with
  | refl => exact .rfl
  | @tail u v _ h ih =>
    apply ih.trans
    obtain ⟨hg,hn⟩ := (fromEdgeSet_adj _).mp h
    by_cases hm : s(u,v) ∈ P ∪ F
    · exact Adj.reachable ((fromEdgeSet_adj _).mpr ⟨hm,hn⟩)
    by_contra hbad
    have hC : s(u,v) ∈ C := hg.resolve_left (fun z => hm (Or.inl z))
    have hx : insert s(u,v) F ∈ choices P C := by
      refine ⟨Set.insert_subset hC hF.1,?_⟩
      rw [show P ∪ insert s(u,v) F = insert s(u,v) (P ∪ F) by ext; simp]
      exact (insert_iff _ _ _ hn hm).mpr ⟨hF.2,hbad⟩
    exact hm (Or.inr (hmax hx (Set.subset_insert _ _) (Set.mem_insert _ _)))

end ForestPivot
