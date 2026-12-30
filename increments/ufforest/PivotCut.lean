import Pivot

namespace ForestPivot
open SimpleGraph ForestRoots

variable {V : Type} [Fintype V] {G : SimpleGraph V} {P C : Edges V} {e f g : Sym2 V}

lemma zeroLoss {x y : V} (hne : x ≠ y) (hm : s(x,y) ∉ P ∪ C)
    (hn : 0 < Z P C) :
    Z (insert s(x,y) P) C = Z P C ↔ ¬ (fromEdgeSet (P ∪ C)).Reachable x y := by
  have sub := shrink (C := C) (Set.subset_insert s(x,y) P)
  constructor
  · intro eq r
    have same := Set.eq_of_subset_of_ncard_le sub (by
      unfold Z at eq
      exact (Nat.cast_inj.mp eq).symm.le)
    obtain ⟨T,hT⟩ := (Set.ncard_pos (Set.toFinite (choices P C))).mp (by
      unfold Z at hn
      exact_mod_cast hn)
    have hp : ok P := down hT.2 Set.subset_union_left
    obtain ⟨F,hF,hs⟩ := span (C := C) hp
    have h : F ∈ choices (insert s(x,y) P) C := same.symm ▸ hF
    have he := h.2
    rw [Set.insert_union] at he
    have miss : s(x,y) ∉ P ∪ F := fun k => hm (Set.union_subset_union_right P hF.1 k)
    exact ((insert_iff _ _ _ hne miss).mp he).2 (hs x y r)
  · intro nr
    have back : choices P C ⊆ choices (insert s(x,y) P) C := by
      intro F hF
      have t : P ∪ F ⊆ P ∪ C := Set.union_subset_union_right _ hF.1
      refine ⟨hF.1,?_⟩
      rw [Set.insert_union]
      exact (insert_iff _ _ _ hne (fun k => hm (t k))).mpr
        ⟨hF.2,fun r => nr (r.mono (fromEdgeSet_mono t))⟩
    unfold Z
    rw [Set.Subset.antisymm sub back]

/-- If g is freely insertable, losing any e-choices to g forces e
itself to be freely insertable when g is absent. -/
lemma transfer (he : e ∈ G.edgeSet) (hg : g ∈ G.edgeSet)
    (heg : e ≠ g) (em : e ∉ P ∪ C) (gm : g ∉ P ∪ C)
    (hr : 0 < Z (insert g P) C) (eq : Z (insert g P) C = Z P C)
    (loss : Z (insert e (insert g P)) C < Z (insert e P) C) :
    Z (insert e P) C = Z P C := by
  induction e using Sym2.ind with | _ a b =>
  induction g using Sym2.ind with | _ x y =>
  have ih := zeroLoss (G.mem_edgeSet.mp hg).ne gm (hr.trans_eq eq)
  have h := ih.mp eq
  apply (zeroLoss (G.mem_edgeSet.mp he).ne em (hr.trans_eq eq)).mpr
  intro r
  have sub := shrink (C := C)
    (Set.insert_subset_insert (a := s(a,b)) (Set.subset_insert s(x,y) P))
  have rev : choices (insert s(a,b) P) C ⊆ choices (insert s(a,b) (insert s(x,y) P)) C := by
    intro F hF
    have hc := hF.2
    rw [Set.insert_union] at hc
    have mono : P ∪ F ⊆ P ∪ C := Set.union_subset_union_right _ hF.1
    have extend {u v : V} (q : (fromEdgeSet (P ∪ F)).Reachable u v) :=
      q.mono (fromEdgeSet_mono mono)
    have cut : ¬ (fromEdgeSet (insert s(a,b) (P ∪ F))).Reachable x y := by
      intro q
      apply h
      rcases (reachAdd _ _ _ _ _ (G.mem_edgeSet.mp he).ne).mp q with k|⟨k,l⟩|⟨k,l⟩
      · exact extend k
      · exact (extend k).trans (r.trans (extend l))
      · exact (extend k).trans (r.symm.trans (extend l))
    have miss : s(x,y) ∉ insert s(a,b) (P ∪ F) := fun k =>
      gm (mono ((Set.mem_insert_iff.mp k).resolve_left heg.symm))
    refine ⟨hF.1,?_⟩
    rw [Set.insert_union,Set.insert_union,Set.insert_comm]
    exact (insert_iff _ _ _ (G.mem_edgeSet.mp hg).ne miss).mpr ⟨hc,cut⟩
  unfold Z at loss
  rw [Set.Subset.antisymm sub rev] at loss
  exact (lt_irrefl _ loss)

/-- When deletion of g disconnects each mark, the sign comes with
a product of two nonnegative losses as a lower bound. -/
lemma bridgeBound (he : e ∈ G.edgeSet) (hf : f ∈ G.edgeSet) (hg : g ∈ G.edgeSet)
    (hne : e ≠ f) (heg : e ≠ g) (hfg : f ≠ g)
    (em : e ∉ P ∪ C) (fm : f ∉ P ∪ C) (gm : g ∉ P ∪ C)
    (hr : 0 < Z (insert g P) C) (eq : Z (insert g P) C = Z P C)
    (lossE : Z (insert e (insert g P)) C < Z (insert e P) C)
    (lossF : Z (insert f (insert g P)) C < Z (insert f P) C) :
    let r := Z (insert g P) C
    let s := Z (insert e (insert g P)) C
    let t := Z (insert f (insert g P)) C
    let n := Z P C + r
    let a := Z (insert e P) C + s
    let b := Z (insert f P) C + t
    let u := Z (insert e (insert f P)) C + Z (insert e (insert f (insert g P))) C
    (r-s)*(r-t) ≤ a*b - n*u := by
  dsimp only
  rw [transfer he hg heg em gm hr eq lossE,transfer hf hg hfg fm gm hr eq lossF,← eq]
  have k := switchCount he hf hg hne heg hfg em fm gm
  rw [← eq] at k
  linarith only [mul_le_mul_of_nonneg_left k hr.le]

end ForestPivot
