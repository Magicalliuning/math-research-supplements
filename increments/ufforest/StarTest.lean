import StarPair

namespace ForestStar
open SimpleGraph ForestRoots ForestPivot
variable {V : Type} [Fintype V] [DecidableEq V]

def strongPair (P B : Edges V) (a b c d : V) : Prop :=
  let L := ports P B a
  let T := gain P B a b c d
  ∃ e ∈ L, ∃ k ∈ L, e ≠ k ∧ ¬ (fromEdgeSet P).Reachable e.2 k.2 ∧
    0 < T e.2 k.2 ∧ -(T e.2 e.2 + T k.2 k.2) < (L.card - 1 : ℤ) * T e.2 k.2

/-- Each orientation of the first mark must supply a pair. -/
def side (P B : Edges V) (e f : Sym2 V) : Prop :=
  ∀ a b c d, e = s(a,b) → f = s(c,d) → strongPair P B a b c d

variable {G : SimpleGraph V} {P B : Edges V} {e f : Sym2 V}

theorem required (he : e ∈ G.edgeSet) (hf : f ∈ G.edgeSet) (hne : e ≠ f)
    (hd : Disjoint P B) (em : e ∉ P ∪ B) (fm : f ∉ P ∪ B)
    (sep : ¬ ∃ x ∈ e, ∃ y ∈ f, (fromEdgeSet P).Reachable x y)
    (hu : 0 < Z (insert e (insert f P)) B)
    (fail : Z (insert e P) B * Z (insert f P) B < Z P B * Z (insert e (insert f P)) B)
    (decr : ∀ g ∈ B, let C := B \ {g}
      Z (insert e P) B * Z (insert e (insert f (insert g P))) C <
      Z (insert e (insert g P)) C * Z (insert e (insert f P)) B) :
    side P B e f := by
  rintro a b c d rfl rfl
  have hab := (G.mem_edgeSet.mp he).ne
  have hcd := (G.mem_edgeSet.mp hf).ne
  have hac : ¬(fromEdgeSet P).Reachable a c := fun r =>
    sep ⟨a,Sym2.mem_mk_left _ _,c,Sym2.mem_mk_left _ _,r⟩
  have had : ¬(fromEdgeSet P).Reachable a d := fun r =>
    sep ⟨a,Sym2.mem_mk_left _ _,d,Sym2.mem_mk_right _ _,r⟩
  have ha : 0 < Z (insert s(a,b) P) B := positive _ _
    (down (pinOK _ _ hu) (Set.insert_subset_insert (Set.subset_insert _ _)))
  have pos : 0 < energy (ports P B a) (gain P B a b c d) := by
    rw [exactGain hd hab hcd em fm hne hac had ha hu]
    exact sub_pos.mpr fail
  have neg : ∀ p ∈ ports P B a, gain P B a b c d p.2 p.2 < 0 := by
    intro p hp
    rw [diagGain hd hab hcd em fm hne hac had hp]
    apply sub_neg.mpr
    rw [mul_comm (Z (insert s(a,b) (insert s(c,d) P)) B)]
    exact decr _ (portMem.mp hp).1
  obtain ⟨p,hp,k,hk,ne,gt,excess⟩ := largePair _ _ neg pos
  refine ⟨p,hp,k,hk,ne,?_,gt,excess⟩
  intro r
  have r' := r.mono (fromEdgeSet_mono (Set.subset_insert s(c,d) P))
  have eq : gain P B a b c d p.2 k.2 = gain P B a b c d p.2 p.2 := by
    unfold gain
    rw [linkCongr r B a b,linkCongr r' B a b]
  rw [eq] at gt
  exact (not_lt.mpr (neg p hp).le) gt

end ForestStar
