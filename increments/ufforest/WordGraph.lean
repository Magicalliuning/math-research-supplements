import WordEval
import RootCut

/-! Relating the word semantics to the actual edge-subset convention. -/

namespace ForestWords
open scoped Classical
open SimpleGraph ForestRoots

variable {V : Type} [Fintype V]

def lab (e : Edge V) : Sym2 V := s(e.1,e.2)
def edgeSet (l : List (Edge V)) : Set (Sym2 V) := {e | e ∈ l.map lab}
def live (P B : Set (Sym2 V)) :=
  {F : Set (Sym2 V) | F ⊆ B ∧ (fromEdgeSet (P ∪ F)).IsAcyclic}

lemma split (P B : Set (Sym2 V)) (e : Sym2 V) (hm : e ∉ B) :
    (live P (insert e B)).ncard = (live P B).ncard + (live (insert e P) B).ncard := by
  let Y := {F ∈ live P (insert e B) | e ∈ F}
  have de : live P (insert e B) = live P B ∪ Y := by
    ext F
    constructor
    · intro k
      by_cases h : e ∈ F
      · exact Or.inr ⟨k,h⟩
      exact Or.inl ⟨fun x hx => (Set.mem_insert_iff.mp (k.1 hx)).resolve_left
        (fun j => h (j ▸ hx)),k.2⟩
    rintro (k|k)
    · exact ⟨k.1.trans (Set.subset_insert _ _),k.2⟩
    exact k.1
  have dis : Disjoint (live P B) Y := Set.disjoint_left.mpr fun _ h k => hm (h.1 k.2)
  have card : (live (insert e P) B).ncard = Y.ncard := by
    apply Set.ncard_congr (fun F _ => insert e F)
    · rintro F ⟨hb,ac⟩
      exact ⟨⟨Set.insert_subset_insert hb,by simpa [Set.insert_union] using ac⟩, Set.mem_insert _ _⟩
    · intro F H hF hH eq
      ext x
      by_cases he : x = e
      · subst x
        exact iff_of_false (fun h => hm (hF.1 h)) (fun h => hm (hH.1 h))
      have hx : x ∈ insert e F ↔ x ∈ insert e H := by rw [eq]
      simpa [he] using hx
    · rintro F ⟨⟨hF,ac⟩,h⟩
      have back : insert e (F \ {e}) = F := by
        rw [Set.insert_sdiff_singleton,Set.insert_eq_of_mem h]
      refine ⟨F \ {e}, ⟨fun x hx => (Set.mem_insert_iff.mp (hF hx.1)).resolve_left hx.2,?_⟩,back⟩
      rwa [show insert e P ∪ (F \ {e}) = P ∪ F by
        calc
          _ = P ∪ insert e (F \ {e}) := by ext; simp; tauto
          _ = _ := by rw [back]]
  rw [de,Set.ncard_union_eq dis,card]

omit [Fintype V] in
theorem headEdge (e : Edge V) (l : List (Edge V)) :
    edgeSet (e :: l) = insert (lab e) (edgeSet l) := by
  ext x
  simp [edgeSet]

omit [Fintype V] in
lemma headReach (P : Set (Sym2 V)) (e : Edge V) (h : e.1 ≠ e.2) :
    (fromEdgeSet (insert (lab e) P)).Reachable = glue (fromEdgeSet P).Reachable e := by
  funext x y
  exact propext (reachAdd _ _ _ _ _ h)

omit [Fintype V] in
lemma noExt (P B : Set (Sym2 V)) (h : ¬(fromEdgeSet P).IsAcyclic) : live P B = ∅ :=
  Set.eq_empty_of_forall_notMem fun _ k => h (k.2.anti (fromEdgeSet_mono Set.subset_union_left))

omit [Fintype V] in
lemma forceOK (P : Set (Sym2 V)) (ac : (fromEdgeSet P).IsAcyclic)
    (w : List (Edge V)) (loop : ∀ e ∈ w, e.1 ≠ e.2)
    (dups : (w.map lab).Nodup) (fresh : Disjoint P (edgeSet w)) :
    force (fromEdgeSet P).Reachable w =
      (if (fromEdgeSet (P ∪ edgeSet w)).IsAcyclic then 1 else 0) := by
  classical
  induction w generalizing P with
  | nil => simp [force,edgeSet,ac]
  | cons e w ih =>
    have ne := loop e (by simp)
    rw [headEdge, Set.disjoint_insert_right] at fresh
    rw [List.map_cons,List.nodup_cons] at dups
    have eq : P ∪ edgeSet (e::w) = insert (lab e) P ∪ edgeSet w := by
      rw [headEdge]; ext; simp [or_assoc]
    rw [force,eq]
    split
    next hc =>
      have hh : ¬(fromEdgeSet (insert (lab e) P ∪ edgeSet w)).IsAcyclic := by
        intro h
        exact ((insert_iff P _ _ ne fresh.1).mp
          (h.anti (fromEdgeSet_mono Set.subset_union_left))).2 hc
      rw [if_neg hh]
    next hc =>
      have k := (insert_iff P _ _ ne fresh.1).mpr ⟨ac,hc⟩
      rw [← headReach P e ne]
      exact ih _ k (fun j hj => loop j (List.mem_cons_of_mem e hj)) dups.2
        (Set.disjoint_insert_left.mpr ⟨dups.1,fresh.2⟩)

lemma branchLive (P : Set (Sym2 V)) (ac : (fromEdgeSet P).IsAcyclic)
    (l : List (Edge V)) (loop : ∀ e ∈ l, e.1 ≠ e.2)
    (dups : (l.map lab).Nodup) (fresh : Disjoint P (edgeSet l)) :
    branch (fromEdgeSet P).Reachable (fun _ => 1) l = (live P (edgeSet l)).ncard := by
  classical
  induction l generalizing P with
  | nil =>
    have emp : live P (edgeSet []) = {∅} := by ext; simp [live,edgeSet]; rintro rfl; simpa using ac
    rw [branch,emp,Set.ncard_singleton]
  | cons e l ih =>
    have ne := loop e (by simp)
    rw [headEdge,Set.disjoint_insert_right] at fresh
    rw [List.map_cons,List.nodup_cons] at dups
    have smaller := fun j hj => loop j (List.mem_cons_of_mem e (l := l) hj)
    rw [branch,headEdge,split P _ _ dups.1,ih _ ac smaller dups.2 fresh.2]
    split
    next hc =>
      have hh : ¬(fromEdgeSet (insert (lab e) P)).IsAcyclic :=
        fun h => ((insert_iff P _ _ ne fresh.1).mp h).2 hc
      simp [noExt _ _ hh]
    next hc =>
      have k := (insert_iff P _ _ ne fresh.1).mpr ⟨ac,hc⟩
      rw [← headReach P e ne]
      exact congrArg ((live P (edgeSet l)).ncard + ·) (ih _ k smaller dups.2 (Set.disjoint_insert_left.mpr ⟨dups.1,fresh.2⟩))

end ForestWords
