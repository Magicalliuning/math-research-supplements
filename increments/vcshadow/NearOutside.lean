import NearSupportGeneral

/-!
# No joint point lies outside the near-complete exchange support

One extra exchange face forces the exchange family itself to be
complete. The two faces obtained by adding either endpoint cannot
both be private. The other member supplied by this fact cannot carry
both endpoints, and a crossed trace excludes the one-endpoint case.
-/
namespace VCShadow.FieldProof
open Finset Sections
variable {α : Type*} [DecidableEq α] {F : Finset (Finset α)}
    {k r : ℕ} {A B S W : Finset α} {x y z w : α}

theorem tail_face (h : StableFrame k F) (hne : x ≠ y)
    (ha : A ∈ F) (hx : x ∈ A) (hy : y ∈ A)
    (hz : z ∈ A) (hzx : z ≠ x) (hzy : z ≠ y)
    (hw : w ∈ A) (hwx : w ≠ x) (hwy : w ≠ y) :
    ∃ U ∈ twins x y (shadow (k+1) F), U ⊆ A ∧ z ∈ U ∧ w ∈ U ∧ U.card = k := by
  have hsub : ({z,w} : Finset α) ⊆ (A.erase x).erase y :=
    insert_subset_iff.mpr ⟨mem_erase.mpr ⟨hzy,mem_erase.mpr ⟨hzx,hz⟩⟩,
      singleton_subset_iff.mpr (mem_erase.mpr ⟨hwy,mem_erase.mpr ⟨hwx,hw⟩⟩)⟩
  have hc : k ≤ ((A.erase x).erase y).card := by
    rw [card_erase_of_mem (mem_erase.mpr ⟨hne.symm,hy⟩),card_erase_of_mem hx]
    have := h.large _ ha
    omega
  obtain ⟨U,hs,hu,hc'⟩ := exists_subsuperset_card_eq hsub (card_le_two.trans h.two) hc
  obtain ⟨hux,hny⟩ := subset_erase.mp hu
  obtain ⟨hua,hnx⟩ := subset_erase.mp hux
  exact ⟨U,shadow_twins_inside hne ha hx hy hua hc' hnx hny,hua,
    hs (mem_insert_self _ _),hs (mem_insert_of_mem (mem_singleton_self _)),hc'⟩

theorem outside_cross (h : StableFrame k F) (hs : k < r) (hw : W.card = r+k)
    (hd : W.powersetCard r ⊆ twins x y F)
    (ha : A ∈ F) (hb : B ∈ F) (hy : y ∈ A) (hny : y ∉ B) (hx : x ∈ B)
    (hz : z ∈ B) (hzx : z ≠ x) (hzw : z ∉ W)
    (hab : W ∩ A ⊆ B) : False := by
  have hc := swap_cover h.ac h.vc hs hw hd ha hb hy hny
  obtain ⟨T,ht,htc⟩ := exists_subset_card_eq hc
  have htw := ht.trans inter_subset_left
  have htb : T ⊆ B := by
    intro i hi
    obtain ⟨hiw,hi'⟩ := mem_inter.mp (ht hi)
    exact (mem_union.mp hi').elim (fun hia => hab (mem_inter.mpr ⟨hiw,hia⟩)) id
  have hmem := hd (mem_powersetCard.mpr ⟨htw,htc⟩)
  have hX := (twins_lift h.ac hmem).2.2.1
  have he := h.ac _ hX _ hb (insert_subset_iff.mpr ⟨hx,htb⟩)
  exact hzw (htw ((mem_insert.mp (he.symm.subset hz)).resolve_left hzx))

theorem StableFrame.support [Fintype α] (h : StableFrame k F) (hxy : x ≠ y)
    (ha : A ∈ F) (hx : x ∈ A) (hy : y ∈ A)
    (hz : z ∈ A) (hzx : z ≠ x) (hzy : z ≠ y) :
    z ∈ usedPoints (twins x y F) := by
  let D := twins x y F
  let K := twins x y (shadow (k+1) F)
  have hk := h.two
  have hD : D.Nonempty := by
    have := h.two_swaps (mem_nbr.mpr ⟨hxy.symm,A,ha,hx,hy⟩)
    have := h.swaps x y
    unfold D
    exact card_pos.mp (by omega)
  have hvc := double_vc (project_vc h.vc x) y
  have hlow := (h.sep.exchange h.ac x y).safe univ
  have hd := hlow.classify (by omega) hD (twins_ac h.ac x y) hvc
    (twins_rank h.ac h.large x y)
  have hle : D.card ≤ (shadow k D).card := hd.1
  have hsub : shadow k D ⊆ K := shadow_twins h.ac x y
  have hgap : K.card ≤ D.card+1 := h.swaps x y
  have hcnt := card_sdiff_add_card_eq_card hsub
  have hsmall : (K \ shadow k D).card ≤ 1 := by omega
  by_contra hn
  have bad (T : Finset α) (ht : T ∈ K) (hzt : z ∈ T) : T ∈ K \ shadow k D := by
    refine mem_sdiff.mpr ⟨ht,?_⟩
    intro hh
    obtain ⟨_,C,hc,hct⟩ := mem_shadow.mp hh
    exact hn (in_used hc (hct hzt))
  obtain ⟨T,ht,hta,hzt,_,htc⟩ := tail_face h hxy ha hx hy hz hzx hzy hz hzx hzy
  have hbad := bad T ht hzt
  have hp := card_pos.mpr (show (K \ shadow k D).Nonempty from ⟨T,hbad⟩)
  have he : D.card = (shadow k D).card := by omega
  obtain ⟨s,Q,hs,hq,hf⟩ := hd.2.mp he
  have hw : z ∉ Q := by
    rw [hf,layer_points hs hq] at hn
    exact hn
  have hjoint (C : Finset α) (hc : C ∈ F) (hxc : x ∈ C) (hyc : y ∈ C)
      (hzc : z ∈ C) (i : α) (hi : i ∈ C) (hix : i ≠ x) (hiy : i ≠ y) :
      i ∈ T := by
    obtain ⟨V,hv,_,hzv,hiv,_⟩ := tail_face h hxy hc hxc hyc hzc hzx hzy hi hix hiy
    exact (card_le_one.mp hsmall _ (bad V hv hzv) _ hbad).subset hiv
  obtain ⟨hnx,hny,_,_⟩ := twins_lift (shadow_ac _ _) ht
  have hdiff : insert x T ≠ insert y T := fun hh =>
    hxy ((mem_insert.mp (hh.subset (mem_insert_self _ _))).resolve_right hnx)
  obtain ⟨B,hb,hba,hcases⟩ := h.other ha
    (insert_subset_iff.mpr ⟨hx,hta⟩) (insert_subset_iff.mpr ⟨hy,hta⟩)
    (by rw [card_insert_of_notMem hnx,htc]) (by rw [card_insert_of_notMem hny,htc]) hdiff
  have htb : T ⊆ B := hcases.elim (fun hh => (subset_insert _ _).trans hh)
    (fun hh => (subset_insert _ _).trans hh)
  have hzb := htb hzt
  obtain ⟨hxQ,hyQ⟩ := swap_endpoints_outside h.ac hs hq hf.symm.subset
  have hQA : Q ∩ A ⊆ B := by
    intro i hi
    obtain ⟨hiq,hia⟩ := mem_inter.mp hi
    exact htb (hjoint A ha hx hy hz i hia (fun e => hxQ (e ▸ hiq)) (fun e => hyQ (e ▸ hiq)))
  have hnBoth (hxB : x ∈ B) (hyB : y ∈ B) : False := by
    apply hba (h.ac B hb A ha ?_)
    intro i hi
    by_cases hix : i = x
    · exact hix.symm ▸ hx
    by_cases hiy : i = y
    · exact hiy.symm ▸ hy
    exact hta (hjoint B hb hxB hyB hzb i hi hix hiy)
  rcases hcases with hcase | hcase
  · have hxB := hcase (mem_insert_self _ _)
    exact outside_cross h hs hq hf.symm.subset ha hb hy (hnBoth hxB) hxB hzb hzx hw hQA
  have hyB := hcase (mem_insert_self _ _)
  have hrev : Q.powersetCard s ⊆ twins y x F := by rw [exchange_symm h.ac y x,hf]
  exact outside_cross h hs hq hrev ha hb hx (fun hxB => hnBoth hxB hyB) hyB hzb hzy hw hQA

end VCShadow.FieldProof
#print axioms VCShadow.FieldProof.StableFrame.support
