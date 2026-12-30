import CutRatio

/-! Strictness for simple edge sets. Keep one edge f and separate the
ends of another edge e maximally, then put e back. -/
noncomputable section
open SimpleGraph Finset BitEntropy FairCube
open scoped Classical
namespace OMA.S_half_connected_spanning_subgraphs.CutFlower
variable {n : ℕ} {F D : Edges n} {u v i j : Fin n} {f : Sym2 (Fin n)}

lemma singleton_paths (hne : i ≠ j) (h : (g {f}).Reachable i j) : s(i,j) = f := by
  have h' (i j : Fin n) (hne : i ≠ j) (h : (g {f}).Reachable i j) :
      f ∈ allcross {i} := by
    by_contra hmus
    have hs : stable {f} {i} := stable_of_away (by simpa using hmus)
    exact hne ((show j = i from (hs.reach h).mp rfl).symm)
  have hi := h' i j hne h
  have hj := h' j i hne.symm h.symm
  clear h h'
  revert hi hj
  refine Sym2.inductionOn f ?_
  intro a b ha hb
  simp only [cross_iff,Set.mem_singleton_iff] at ha hb
  rw [Sym2.eq_iff]
  grind

lemma strict_slice (hc : (g F).Connected) (hd : D ⊆ F)
    (he : s(i,j) ∈ D) (hne : i ≠ j) (hf : f ∈ D) (hneq : s(i,j) ≠ f) :
    ∃ X ∈ (F \ D).powerset, success (X ∪ D) ∧ ¬success (X ∪ {f}) := by
  obtain ⟨Y,hy,hyf,hs⟩ := extend_sep hc (singleton_subset_iff.mpr (hd hf))
    (fun h => hneq (singleton_paths hne h))
  refine ⟨Y \ D,mem_powerset.mpr (sdiff_subset_sdiff hyf Subset.rfl),?_,?_⟩
  · have hj : (g (insert s(i,j) Y)).Connected :=
      finish_touch (touches_mono (grow (subset_insert _ _)) hs.1)
        (adj_iff.mpr ⟨mem_insert_self _ _,hne⟩).reachable
    apply hj.mono
    apply grow
    apply insert_subset (mem_union_right _ he)
    intro a ha
    by_cases h : a ∈ D
    · exact mem_union_right _ h
    exact mem_union_left _ (mem_sdiff.mpr ⟨ha,h⟩)
  intro h
  have hY : (g Y).Connected := Connected.mono (grow (union_subset sdiff_subset hy)) h
  exact hs.2 (hY i j)

theorem separator_strict (hc : (g F).Connected) (hd : D ⊆ F)
    (hr : 2 ≤ D.card) (h : ¬(g (F \ D)).Reachable u v) :
    cnt F ∅ success < (2^D.card-1)*cnt F ∅ (sep u v) := by
  let S := side u (g (F \ D))
  have hne : u ≠ v := fun he => h (he ▸ Reachable.refl u)
  have hc' : s(u,v) ∈ allcross S :=
    cross_iff.mpr ⟨hne,fun he => h (he.mp (side_self _ _))⟩
  obtain ⟨e,he⟩ := some_cross hc' hc
  have heD : e ∈ D := by
    by_contra hh
    exact Finset.disjoint_left.mp (side_ok (F \ D) u).away
      (mem_sdiff.mpr ⟨(mem_inter.mp he).1,hh⟩) (mem_inter.mp he).2
  obtain ⟨f,hf,hne'⟩ := exists_mem_notMem_of_card_lt_card
    (show ({e} : Edges n).card < D.card by rw [card_singleton]; omega)
  have he' : e ≠ f := fun h => hne' (h ▸ mem_singleton_self e)
  have hw : ∃ X ∈ (F \ D).powerset, success (X ∪ D) ∧ ¬success (X ∪ {f}) := by
    have hx := (mem_inter.mp he).2
    clear he hne'
    revert heD he' hx
    refine Sym2.inductionOn e ?_
    exact fun _ _ heD he' hx => strict_slice hc hd heD (cross_iff.mp hx).1 hf he'
  obtain ⟨X,hX,hcX,hfail⟩ := hw
  rw [split_D hd,split_D hd (sep u v),mul_sum]
  apply sum_lt_sum (fun _ hx => ratio_fibre D (fun r => h (r.mono (grow (mem_powerset.mp hx)))))
  exact ⟨X,hX,ratio_fibre_lt (fun r => h (r.mono (grow (mem_powerset.mp hX))))
    hcX (singleton_subset_iff.mpr hf) (singleton_nonempty f) hfail⟩

#print axioms separator_strict
end OMA.S_half_connected_spanning_subgraphs.CutFlower
