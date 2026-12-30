import PivotSign

namespace ForestPivot
open SimpleGraph ForestRoots

variable {V : Type} [Fintype V] {G : SimpleGraph V} {P C : Edges V} {e f g : Sym2 V}

lemma pinOK (P C : Edges V) (h : 0 < Z P C) : ok P := by
  obtain ⟨F,hF⟩ := (Set.ncard_pos (Set.toFinite (choices P C))).mp (by
    unfold Z at h
    exact_mod_cast h)
  exact down hF.2 Set.subset_union_left

lemma positive (P C : Edges V) (h : ok P) : 0 < Z P C := by
  have hp := (Set.ncard_pos (Set.toFinite (choices P C))).mpr
    ⟨∅,Set.empty_subset _,by simpa using h⟩
  unfold Z
  exact_mod_cast hp

omit [Fintype V] in
lemma interchangeable (he : e ∈ G.edgeSet) (hg : g ∈ G.edgeSet) (heg : e ≠ g)
    (em : e ∉ P) (gm : g ∉ P) (ho : ok (insert e P)) (hg0 : ok (insert g P))
    (no : ¬ok (insert e (insert g P))) (T : Edges V) (ht : P ⊆ T)
    (et : e ∉ T) (gt : g ∉ T) : ok (insert e T) ↔ ok (insert g T) := by
  induction e using Sym2.ind with | _ a b =>
  induction g using Sym2.ind with | _ x y =>
  have hn := (G.mem_edgeSet.mp he).ne
  have kn := (G.mem_edgeSet.mp hg).ne
  have r : (fromEdgeSet (insert s(x,y) P)).Reachable a b := by
    by_contra m
    exact no ((insert_iff _ _ _ hn (by simp [heg,em])).mpr ⟨hg0,m⟩)
  have linked := ((insert_iff _ _ _ hn em).mp ho).2
  unfold ok
  rw [insert_iff _ _ _ hn et,insert_iff _ _ _ kn gt]
  apply and_congr_right
  intro _
  apply not_congr
  rcases (reachAdd _ _ _ _ _ kn).mp r with k|⟨k,l⟩|⟨k,l⟩
  · exact (linked k).elim
  · have u := k.mono (fromEdgeSet_mono ht)
    have v := l.mono (fromEdgeSet_mono ht)
    exact ⟨fun z => u.symm.trans (z.trans v.symm),fun z => u.trans (z.trans v)⟩
  · have u := k.mono (fromEdgeSet_mono ht)
    have v := l.mono (fromEdgeSet_mono ht)
    exact ⟨fun z => v.trans (z.symm.trans u),fun z => u.trans (z.symm.trans v)⟩

lemma noParallel (he : e ∈ G.edgeSet) (hg : g ∈ G.edgeSet)
    (heg : e ≠ g) (hef : e ≠ f) (hgf : g ≠ f)
    (em : e ∉ P ∪ C) (gm : g ∉ P ∪ C)
    (hr : 0 < Z (insert g P) C)
    (hu : 0 < Z (insert e (insert f P)) C + Z (insert e (insert f (insert g P))) C)
    (fail :
      (Z (insert e P) C + Z (insert e (insert g P)) C) *
      (Z (insert f P) C + Z (insert f (insert g P)) C) <
      (Z P C + Z (insert g P) C) *
      (Z (insert e (insert f P)) C + Z (insert e (insert f (insert g P))) C))
    (hy : (Z P C + Z (insert g P) C) * Z (insert f (insert g P)) C <
      (Z (insert f P) C + Z (insert f (insert g P)) C) * Z (insert g P) C) :
    0 < Z (insert e (insert g P)) C := by
  by_contra! bad
  have no : ¬ ok (insert e (insert g P)) := fun k => (not_lt.mpr bad) (positive _ _ k)
  have empty : choices (insert e (insert g P)) C = ∅ :=
    Set.eq_empty_of_forall_notMem fun _ h => no (down h.2 Set.subset_union_left)
  have hs : Z (insert e (insert g P)) C = 0 := by simp [Z,empty]
  have ht : Z (insert e (insert f (insert g P))) C = 0 := by
    have h : choices (insert e (insert f (insert g P))) C ⊆ choices (insert e (insert g P)) C :=
      shrink (Set.insert_subset_insert (Set.subset_insert _ _))
    rw [empty] at h
    simp [Z,Set.subset_empty_iff.mp h]
  rw [ht,add_zero] at hu
  have ep : ok (insert e P) := down (pinOK _ _ hu)
    (Set.insert_subset_insert (Set.subset_insert _ _))
  have swap := interchangeable he hg heg (fun v => em (Or.inl v)) (fun v => gm (Or.inl v))
    ep (pinOK _ _ hr) no
  have changeMark (Q : Edges V) (h : P ⊆ Q) (eq : e ∉ Q ∪ C) (gq : g ∉ Q ∪ C) :
      Z (insert e Q) C = Z (insert g Q) C := by
    have k : choices (insert e Q) C = choices (insert g Q) C := by
      ext F
      change F ⊆ C ∧ ok (insert e Q ∪ F) ↔ F ⊆ C ∧ ok (insert g Q ∪ F)
      rw [Set.insert_union,Set.insert_union]
      refine and_congr_right fun hf => swap (Q ∪ F) (h.trans Set.subset_union_left) ?_ ?_
      · exact fun v => eq (Set.union_subset_union_right _ hf v)
      · exact fun v => gq (Set.union_subset_union_right _ hf v)
    unfold Z
    rw [k]
  have a := changeMark P (Set.Subset.rfl) em gm
  have b := changeMark (insert f P) (Set.subset_insert _ _)
    (by rw [Set.insert_union]; simp [hef,em]) (by rw [Set.insert_union]; simp [hgf,gm])
  rw [Set.insert_comm g f] at b
  rw [hs,ht,add_zero,add_zero,a,b] at fail
  linarith only [fail,hy]

end ForestPivot
