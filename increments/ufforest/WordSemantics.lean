import WordGraph
import WordCompose
namespace ForestWords
open SimpleGraph ForestRoots

variable {V : Type} [Fintype V]

omit [Fintype V] in
lemma graphEqv (P : Set (Sym2 V)) : Equivalence (fromEdgeSet P).Reachable :=
  ⟨fun _ => .rfl,fun h => h.symm,fun h k => h.trans k⟩

theorem scoreLive (P : Set (Sym2 V)) (ac : (fromEdgeSet P).IsAcyclic)
    (l w : List (Edge V)) (loop : ∀ e ∈ w ++ l, e.1 ≠ e.2)
    (dups : ((w ++ l).map lab).Nodup) (fresh : Disjoint P (edgeSet (w ++ l))) :
    score (fromEdgeSet P).Reachable l w = (live (P ∪ edgeSet w) (edgeSet l)).ncard := by
  classical
  induction w generalizing P with
  | nil =>
    have emp : edgeSet ([] : List (Edge V)) = ∅ := by ext; simp [edgeSet]
    rw [emp,Set.union_empty]
    exact branchLive P ac l loop dups fresh
  | cons e w ih =>
    have ne := loop e (by simp)
    rw [List.cons_append,headEdge, Set.disjoint_insert_right] at fresh
    rw [List.cons_append,List.map_cons,List.nodup_cons] at dups
    have eq : P ∪ edgeSet (e::w) = insert (lab e) P ∪ edgeSet w := by
      rw [headEdge]; ext; simp [or_assoc]
    rw [force_first (graphEqv P),eq]
    split
    next hc =>
      have bad : ¬ (fromEdgeSet (insert (lab e) P ∪ edgeSet w)).IsAcyclic := by
        intro h
        exact ((insert_iff P _ _ ne fresh.1).mp
          (h.anti (fromEdgeSet_mono Set.subset_union_left))).2 hc
      rw [noExt _ _ bad,Set.ncard_empty]
    next hc =>
      have k := (insert_iff P _ _ ne fresh.1).mpr ⟨ac,hc⟩
      rw [← headReach P e ne]
      exact ih _ k (fun j hj => loop j (List.mem_cons_of_mem _ hj)) dups.2
        (Set.disjoint_insert_left.mpr ⟨dups.1,fresh.2⟩)

omit [Fintype V] in
lemma emptyReach : (fromEdgeSet (∅ : Set (Sym2 V))).Reachable = Eq := by
  funext x y
  apply propext
  constructor
  · intro h
    rw [reachable_iff_reflTransGen] at h
    induction h with
    | refl => rfl
    | tail _ h _ => exact ((fromEdgeSet_adj _).mp h).1.elim
  · rintro rfl
    exact .rfl

def clean (l : List (Edge V)) : Prop := (∀ e ∈ l, e.1 ≠ e.2) ∧ (l.map lab).Nodup

instance [DecidableEq V] (l : List (Edge V)) : Decidable (clean l) := by
  unfold clean
  infer_instance

theorem simpleScore (l w : List (Edge V)) (cl : clean (w ++ l)) :
    score Eq l w = (live (edgeSet w) (edgeSet l)).ncard := by
  have ac : (fromEdgeSet (∅ : Set (Sym2 V))).IsAcyclic := by simp
  have k := scoreLive ∅ ac l w cl.1 cl.2 (Set.empty_disjoint _)
  rwa [emptyReach, Set.empty_union] at k

end ForestWords
