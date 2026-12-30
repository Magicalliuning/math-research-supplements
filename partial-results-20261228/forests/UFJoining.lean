import UFResponse

namespace ForestStep
open SimpleGraph
noncomputable section
variable {V : Type}

theorem via_new_edge (H : SimpleGraph V) (a b c d : V) (hab : a ≠ b) :
    (H ⊔ edge a b).Reachable c d ↔ H.Reachable c d ∨
      H.Reachable c a ∧ H.Reachable b d ∨ H.Reachable c b ∧ H.Reachable a d := by
  constructor
  · intro hr
    rw [reachable_iff_reflTransGen] at hr
    induction hr with
    | refl => exact Or.inl .rfl
    | @tail i j _ hij ih =>
        rw [sup_adj] at hij
        rcases hij with h | h
        · rcases ih with v | ⟨v,w⟩ | ⟨v,w⟩
          · exact Or.inl (v.trans h.reachable)
          · exact Or.inr (Or.inl ⟨v,w.trans h.reachable⟩)
          · exact Or.inr (Or.inr ⟨v,w.trans h.reachable⟩)
        · rcases ((edge_adj _ _ _ _).mp h).1 with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
          · rcases ih with v | ⟨v,_⟩ | ⟨v,_⟩
            · exact Or.inr (Or.inl ⟨v,.rfl⟩)
            · exact Or.inr (Or.inl ⟨v,.rfl⟩)
            · exact Or.inl v
          · rcases ih with v | ⟨v,_⟩ | ⟨v,_⟩
            · exact Or.inr (Or.inr ⟨v,.rfl⟩)
            · exact Or.inl v
            · exact Or.inr (Or.inr ⟨v,.rfl⟩)
  · have he : (H ⊔ edge a b).Reachable a b :=
      Adj.reachable ((sup_adj _ _ _ _).mpr (Or.inr (by simp [edge_adj,hab])))
    rintro (v | ⟨v,w⟩ | ⟨v,w⟩)
    · exact v.mono le_sup_left
    · exact (v.mono le_sup_left).trans (he.trans (w.mono le_sup_left))
    · exact (v.mono le_sup_left).trans (he.symm.trans (w.mono le_sup_left))

def unmarked (G : SimpleGraph V) (e f : Sym2 V) := eligible G {e,f} ∅

def connected (T : Set (Sym2 V)) (x y : V) : Prop := (fromEdgeSet T).Reachable x y

def keep (W : Set (Set (Sym2 V))) (a b c d : V) :=
  {T ∈ W | ¬ connected T a b ∧ connected T c d}

def pass (W : Set (Set (Sym2 V))) (a b c d : V) :=
  {T ∈ W | ¬ connected T a b ∧ connected T c a ∧ connected T b d}

variable [Fintype V] (G : SimpleGraph V) (a b c d : V)

theorem split_connection (hab : a ≠ b) :
    let e := s(a,b)
    let f := s(c,d)
    let W := unmarked G e f
    reachCount G {e,f} {e} c d =
      (keep W a b c d).ncard + (pass W a b c d).ncard + (pass W b a c d).ncard := by
  classical
  let C := ({s(a,b),s(c,d)} : Set (Sym2 V))
  let W := unmarked G s(a,b) s(c,d)
  let R := {T ∈ eligible G C {s(a,b)} | (fromEdgeSet ({s(a,b)} ∪ T)).Reachable c d}
  have eq : R = (keep W a b c d ∪ pass W a b c d) ∪ pass W b a c d := by
    ext T
    by_cases hC : Disjoint T C
    · have hne : s(a,b) ∉ T := fun h ↦ Set.disjoint_left.mp hC h (by simp [C])
      have hT : ({s(a,b)} : Set (Sym2 V)) ∪ T = insert s(a,b) T := by ext; simp
      have hR : (fromEdgeSet ({s(a,b)} ∪ T)).Reachable c d ↔
          connected T c d ∨ connected T c a ∧ connected T b d ∨
          connected T c b ∧ connected T a d := by
        rw [fromEdgeSet_union,sup_comm]
        exact via_new_edge _ _ _ _ _ hab
      have hA : (fromEdgeSet ({s(a,b)} ∪ T)).IsAcyclic ↔
          (fromEdgeSet T).IsAcyclic ∧ ¬ connected T a b := by
        rw [hT]
        exact insert_iff _ _ _ hab hne
      have hswap : connected T b a ↔ connected T a b := reachable_comm
      change ((T ⊆ G.edgeSet ∧ Disjoint T C ∧ (fromEdgeSet ({s(a,b)} ∪ T)).IsAcyclic)
        ∧ (fromEdgeSet ({s(a,b)} ∪ T)).Reachable c d) ↔ _
      rw [hR,hA]
      simp only [keep,pass,Set.mem_union,Set.mem_ofPred_eq,hswap]
      change _ ↔ (( (T ⊆ G.edgeSet ∧ Disjoint T C ∧ (fromEdgeSet (∅ ∪ T)).IsAcyclic)
        ∧ ¬ connected T a b ∧ connected T c d) ∨
        ((T ⊆ G.edgeSet ∧ Disjoint T C ∧ (fromEdgeSet (∅ ∪ T)).IsAcyclic)
        ∧ ¬ connected T a b ∧ connected T c a ∧ connected T b d)) ∨
        ((T ⊆ G.edgeSet ∧ Disjoint T C ∧ (fromEdgeSet (∅ ∪ T)).IsAcyclic)
        ∧ ¬ connected T a b ∧ connected T c b ∧ connected T a d)
      rw [Set.empty_union]
      tauto
    · have h : T ∉ W := fun k ↦ hC k.2.1
      have h' : T ∉ R := fun k ↦ hC k.1.2.1
      simp [h,h',keep,pass]
  have hx : Disjoint (keep W a b c d) (pass W a b c d) := by
    refine Set.disjoint_left.mpr ?_
    rintro T ⟨_,h,k⟩ ⟨_,_,l,m⟩
    exact h (l.symm.trans (k.trans m.symm))
  have hy : Disjoint (keep W a b c d ∪ pass W a b c d) (pass W b a c d) := by
    refine Set.disjoint_left.mpr ?_
    rintro T (⟨_,h,k⟩ | ⟨_,h,l,_⟩) ⟨_,_,r,s⟩
    · exact h (s.trans (k.symm.trans r))
    · exact h (l.symm.trans r)
  change R.ncard = _
  rw [eq,Set.ncard_union_eq hy,Set.ncard_union_eq hx]

end
end ForestStep
