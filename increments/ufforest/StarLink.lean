import StarCount
namespace ForestStar
open SimpleGraph ForestRoots ForestPivot
variable {V : Type} [Fintype V] [DecidableEq V]
  {P B : Edges V} {a b x : V}

noncomputable def link (P B : Edges V) (a b x y : V) :=
  ({F ∈ free P B (insert a {b}) x | (fromEdgeSet F).Reachable y x}.ncard : ℤ)

lemma selfLink (P B : Edges V) (a b x : V) :
    link P B a b x x = (data P B).A (insert a {b}) x := by
  have eq : {F ∈ free P B (insert a {b}) x | (fromEdgeSet F).Reachable x x} =
      free P B (insert a {b}) x := by
    ext F
    exact ⟨fun h => h.1,fun h => ⟨h,.rfl⟩⟩
  unfold link
  rw [eq]
  rfl

omit [Fintype V] in
lemma pairTie (hab : a ≠ b) (hxb : x ≠ b) :
    tied P B (insert a {b}) a x = tied P B (insert x {b}) x a := by
  ext F
  simp only [tied,Set.mem_ofPred_eq,poolInsert P B _ _ (show a ∉ ({b} : Finset V) by simp [hab]),
    poolInsert P B _ _ (show x ∉ ({b} : Finset V) by simp [hxb]),free,avOne]
  constructor
  · rintro ⟨⟨h,k⟩,r⟩
    exact ⟨⟨h,fun l => k (l.trans r)⟩,r.symm⟩
  · rintro ⟨⟨h,k⟩,r⟩
    exact ⟨⟨h,fun l => k (l.trans r)⟩,r.symm⟩

lemma tieSum (hab : a ≠ b) (ha : ¬ (fromEdgeSet P).Reachable a x) :
    (data P B).M (insert a {b}) a x =
      ∑ e ∈ ports P B a, link P B a b x e.2 := by
  have hax : a ≠ x := fun h => ha (h ▸ Reachable.rfl)
  by_cases hx : (fromEdgeSet P).Reachable x b
  · have z : tied P B (insert a {b}) a x = ∅ := by
      refine Set.eq_empty_of_forall_notMem ?_
      intro F h
      exact hab (h.1.2.2.2 _ (by simp) _ (by simp)
        (h.2.symm.trans (hx.mono (fromEdgeSet_mono h.1.1))))
    have z' : free P B (insert a {b}) x = ∅ := by
      refine Set.eq_empty_of_forall_notMem ?_
      intro F h
      exact h.2 b (by simp) (hx.mono (fromEdgeSet_mono h.1.1))
    simp [link,data,z,z']
  have hxb : x ≠ b := fun h => hx (h ▸ Reachable.rfl)
  have hi : a ∉ insert x ({b} : Finset V) := by simp [hax,hab]
  have hj : x ∉ insert a ({b} : Finset V) := by simp [hax.symm,hxb]
  rw [show (data P B).M (insert a {b}) a x =
      ((tied P B (insert a {b}) a x).ncard : ℤ) by rfl,pairTie hab hxb]
  have eq : free P B (insert x {b}) a = free P B (insert a {b}) x := by
    rw [← poolInsert _ _ _ _ hi,← poolInsert _ _ _ _ hj,Finset.insert_comm]
  by_cases h : 0 < ((free P B (insert x {b}) a).ncard : ℤ)
  · rw [countExits (Finset.mem_insert_self x {b}) h]
    refine Finset.sum_congr rfl fun e _ => ?_
    unfold tied link
    rw [poolInsert _ _ _ _ hi,eq]
  · have emp : free P B (insert a {b}) x = ∅ := by
      rw [eq] at h
      apply (Set.ncard_eq_zero (Set.toFinite _)).mp
      omega
    have z : tied P B (insert x {b}) x a = ∅ := by
      apply Set.eq_empty_of_forall_notMem
      intro F hF
      have cut : ¬ (fromEdgeSet P).Reachable a b := by
        intro r
        exact hxb (hF.1.2.2.2 _ (by simp) _ (by simp)
          (hF.2.symm.trans (r.mono (fromEdgeSet_mono hF.1.1))))
      have p : P ∈ pool P B (insert a {b}) := by
        rw [poolInsert _ _ _ _ (by simp [hab])]
        exact ⟨⟨Set.Subset.rfl,Set.subset_union_left,hF.1.2.2.1.anti (fromEdgeSet_mono hF.1.1),
          singleSep _ _⟩,(avOne P b a).mpr (fun r => cut r.symm)⟩
      have k : P ∈ free P B (insert a {b}) x := by
        refine ⟨p,?_⟩
        intro y hy r
        rcases Finset.mem_insert.mp hy with rfl|hy'
        · exact ha r.symm
        · obtain rfl := Finset.mem_singleton.mp hy'
          exact hx r
      rw [emp] at k
      exact k
    simp [link,z,emp]

end ForestStar
