import DenseTraces

/-! A pair shadow within one of a VC-two antichain is complete
on its used points whenever there are at most six. -/
namespace VCShadow.Sections
open Finset
variable {α : Type*} [DecidableEq α] {F : Finset (Finset α)} {u v : α} {E : Finset α}

theorem nonedge_pair_count (hne : u ≠ v) (hn : v ∉ nbr u F) :
    (nbr u F).card + (nbr v F).card + (shadow 2 (cut u v F)).card = (shadow 2 F).card := by
  have h : nbr v (project u F) = nbr v F := by
    ext i
    rw [nbr_project]
    exact ⟨And.left,fun h => ⟨h,hne.symm,fun e => hn (nbr_symm.mp (e ▸ h))⟩⟩
  have h1 := pair_count u F
  have h2 := pair_count v (project u F)
  rw [h] at h2
  unfold cut
  omega

theorem nonedge_section (hne : u ≠ v) (hn : v ∉ nbr u F) :
    F.memberSubfamily u ⊆ cut u v F := by
  intro A ha
  obtain ⟨hf,hu⟩ := mem_memberSubfamily.mp ha
  have hnv : v ∉ A := fun hh => hn (mem_nbr.mpr
    ⟨hne.symm,_,hf,mem_insert_self _ _,mem_insert_of_mem hh⟩)
  exact mem_project.mpr ⟨hnv,Or.inl (mem_project.mpr ⟨hu,Or.inr hf⟩)⟩

theorem cut_floor (hne : u ≠ v) (hn : v ∉ nbr u F) (hl : Large 2 F)
    (hu : 3 ≤ (nbr u F).card) : 2 ≤ (shadow 2 (cut u v F)).card := by
  let L := F.memberSubfamily u
  let H := shadow 2 (cut u v F)
  by_contra! h
  have h1 : H.card ≤ 1 := by unfold H;omega
  have hm (i : α) (hi : i ∈ nbr u F) : ∃ S ∈ H, i ∈ S := by
    rw [← link_support] at hi
    obtain ⟨A,ha,hiA⟩ := mem_used.mp hi
    obtain ⟨S,hS,hsa,hc⟩ := exists_subsuperset_card_eq (n := 2)
      (singleton_subset_iff.mpr hiA) (by simp) (link_min hl u _ ha)
    exact ⟨S,mem_shadow.mpr ⟨hc,A,nonedge_section hne hn ha,hsa⟩,singleton_subset_iff.mp hS⟩
  obtain ⟨i,hi⟩ := card_pos.mp (show 0 < (nbr u F).card by omega)
  obtain ⟨S,hS,_⟩ := hm i hi
  have hs : nbr u F ⊆ S := by
    intro j hj
    obtain ⟨T,hT,hjt⟩ := hm j hj
    exact (card_le_one.mp h1 _ hT _ hS) ▸ hjt
  exact (show ¬ 3 ≤ (2:ℕ) by decide) (hu.trans ((card_le_card hs).trans (mem_shadow.mp hS).1.le))

theorem no_common_trace (hv : F.vcDim ≤ 2) (hc : E.card = 2)
    (h1 : (F.memberSubfamily u).Shatters E) (h2 : (F.nonMemberSubfamily u).Shatters E) :
    False := by
  obtain ⟨A,ha,hA⟩ := h1.exists_superset
  have hu : u ∉ E := fun h => (mem_memberSubfamily.mp ha).2 (hA h)
  have hsh : F.Shatters (insert u E) := by
    intro P hp
    by_cases h : u ∈ P
    · obtain ⟨B,hb,he⟩ := h1 (subset_insert_iff.mp hp)
      exact ⟨_,(mem_memberSubfamily.mp hb).1,by rw [← insert_inter_distrib,he,insert_erase h]⟩
    · obtain ⟨B,hb,he⟩ := h2 (subset_insert_iff.mp hp)
      obtain ⟨hb',hnb⟩ := mem_nonMemberSubfamily.mp hb
      exact ⟨_,hb',by rw [insert_inter_of_notMem hnb,he,erase_eq_self.mpr h]⟩
  have := hsh.card_le_vcDim.trans hv
  rw [card_insert_of_notMem hu,hc] at this
  omega

variable [Fintype α]

theorem six_link_le (hac : IsAC F) (hv : F.vcDim ≤ 2) (hl : Large 2 F)
    (hgap : (shadow 2 F).card ≤ F.card+1) (hu : u ∈ usedPoints F) (hv' : v ∈ usedPoints F)
    (hne : u ≠ v) (hn : v ∉ nbr u F) (hsize : (usedPoints F).card ≤ 6) :
    (F.memberSubfamily u).card ≤ (nbr u F).card := by
  by_contra! hh
  let Q := ((usedPoints F).erase u).erase v
  let H := shadow 2 (cut u v F)
  let L := F.memberSubfamily u
  let G := F.nonMemberSubfamily u
  have hq : Q.card ≤ 4 := by
    have := card_erase_add_one hu
    have := card_erase_add_one (mem_erase.mpr ⟨hne.symm,hv'⟩)
    unfold Q
    omega
  have hsub := nonedge_sub hn
  have hs : usedPoints L ⊆ Q := by unfold L;rw [link_support];exact hsub
  obtain ⟨he,hp⟩ := dense_four (link_ac hac u) (link_min hl u) ((card_le_card hs).trans hq)
    (by rw [link_support];exact hh)
  have heq := eq_of_subset_of_card_le hs (hq.trans he.ge)
  rw [heq] at he hp
  have h4 : (nbr u F).card = 4 := (congrArg card
    ((link_support F u).symm.trans heq)).trans he
  have h5 : 5 ≤ L.card := by unfold L;omega
  have h3 : 3 ≤ (nbr v F).card := by
    obtain ⟨A,ha,hua⟩ := mem_used.mp hu
    exact near_degree hac hv hl hgap hv' ⟨A,mem_nonMemberSubfamily.mpr
      ⟨ha,fun h => hn (mem_nbr.mpr ⟨hne.symm,A,ha,hua,h⟩)⟩⟩
  have hLH : L ⊆ H := fun A ha => mem_shadow.mpr
    ⟨(mem_powersetCard.mp (hp ha)).2,A,nonedge_section hne hn ha,Subset.rfl⟩
  have hc : L.card + G.card = F.card := card_memberSubfamily_add_card_nonMemberSubfamily _ _
  have hb : (nbr u F).card + (nbr v F).card + H.card = (shadow 2 F).card :=
    nonedge_pair_count hne hn
  have h6 : 6 ≤ G.card := by have := card_le_card hLH;omega
  have hG : usedPoints (project v G) ⊆ Q := by
    rw [project_support]
    exact erase_subset_erase _ (omit_used F u)
  have hbound := project_pair_budget (hac.subfamily (omit_sub F u))
    (subfamily_vc hv (omit_sub F u)) hG he h6
  have hP : shatteredPairs (project v G) ⊆ H := by
    intro E hE
    obtain ⟨hsh,hc'⟩ := mem_filter.mp hE
    obtain ⟨A,ha,hA⟩ := (mem_shatterer.mp hsh).exists_superset
    obtain ⟨B,hB,rfl⟩ := mem_image.mp ha
    exact mem_shadow.mpr ⟨hc',_,mem_image_of_mem _ (omit_project F u hB),hA⟩
  have hd := dense_penalty hp he h5 hLH hP (fun E hE hsh =>
    no_common_trace hv (mem_filter.mp hE).2 hsh
      (project_shat (mem_shatterer.mp (mem_filter.mp hE).1)).2)
  change G.card ≤ 4 + (shatteredPairs (project v G)).card at hbound
  change (shatteredPairs (project v G)).card + 2*L.card ≤ H.card + 6 at hd
  omega

theorem six_complete (hac : IsAC F) (hv : F.vcDim ≤ 2) (hl : Large 2 F)
    (hgap : (shadow 2 F).card ≤ F.card+1) (hsize : (usedPoints F).card ≤ 6) :
    Complete F (usedPoints F) := by
  intro u hu v hv' hne
  by_contra hn
  have h1 := six_link_le hac hv hl hgap hu hv' hne.symm hn hsize
  have hn' : u ∉ nbr v F := fun h => hn (nbr_symm.mp h)
  have h2 := six_link_le hac hv hl hgap hv' hu hne hn' hsize
  let G := F.nonMemberSubfamily u
  let C := G.nonMemberSubfamily v
  have h3 : 3 ≤ (nbr u F).card := by
    obtain ⟨A,ha,hva⟩ := mem_used.mp hv'
    exact near_degree hac hv hl hgap hu ⟨A,mem_nonMemberSubfamily.mpr
      ⟨ha,fun h => hn (mem_nbr.mpr ⟨hne,A,ha,h,hva⟩)⟩⟩
  have h4 := cut_floor hne.symm hn hl h3
  have h5 := nonedge_pair_count hne.symm hn
  have h6 : (F.memberSubfamily u).card + G.card = F.card :=
    card_memberSubfamily_add_card_nonMemberSubfamily _ _
  have h7 : (G.memberSubfamily v).card + C.card = G.card :=
    card_memberSubfamily_add_card_nonMemberSubfamily _ _
  have h8 : (G.memberSubfamily v).card ≤ (nbr v F).card := by
    refine le_trans (card_le_card ?_) h2
    intro A ha
    obtain ⟨hb,hnv⟩ := mem_memberSubfamily.mp ha
    exact mem_memberSubfamily.mpr ⟨omit_sub _ _ hb,hnv⟩
  have h9 : (usedPoints C).card ≤ 4 := by
    have hs := (omit_used G v).trans (erase_subset_erase v (omit_used F u))
    have := card_erase_add_one hu
    have := card_erase_add_one (mem_erase.mpr ⟨hne,hv'⟩)
    exact (card_le_card hs).trans (by omega)
  have hs : C ⊆ F := (omit_sub G v).trans (omit_sub F u)
  have hg : (shadow 2 C).card ≤ C.card + 1 := near_delete (near_delete hgap h1)
    (by rw [nbr_omit hn' hne];exact h8)
  exact hg.not_gt (four_gap (hac.subfamily hs) (hl.subfamily hs) (card_pos.mp (by omega)) h9)

end VCShadow.Sections
#print axioms VCShadow.Sections.six_complete
