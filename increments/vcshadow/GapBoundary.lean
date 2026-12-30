import MarkedSaturation

/-!
# A vertex deletion forced by a deficient edge

For a VC-two antichain with minimum size three and pair-shadow
gap at most one, an edge whose exchange count falls short of its
common neighborhood forces a deletable vertex whenever one endpoint
is not universal. All neighborhoods refer to the actual pair shadow.
-/
namespace VCShadow.Sections
open Finset
variable {α : Type*} [DecidableEq α] {F G : Finset (Finset α)}
    {U : Finset α} {x y z : α}

structure NearTwo (F : Finset (Finset α)) : Prop where
  ac : IsAC F
  vc : F.vcDim ≤ 2
  large : Large 2 F
  gap : (shadow 2 F).card ≤ F.card+1

theorem NearTwo.projection_eq (h : NearTwo F) (hy : y ∈ nbr x F)
    (hdef : (twins x y F).card < (common x y F).card) :
    (cut x y F).card = 1 + (edgeBudget x y F).card + (shadow 2 (cut x y F)).card := by
  have := cut_identity h.ac x y
  have := cut_count hy
  have := h.gap
  have := marked_bound (cut_marked h.ac h.large x y) (project_vc (project_vc h.vc x) y)
  omega

theorem two_missed_link (hzx : z ≠ x) (hzy : z ≠ y)
    (hnx : x ∉ nbr z F) (hny : y ∉ nbr z F) :
    (cut x y F).memberSubfamily z = F.memberSubfamily z := by
  rw [member_cut hny hzx hzy]
  have no {A : Finset α} (ha : A ∈ F.memberSubfamily z) : x ∉ A := by
    intro hx
    exact hnx (mem_nbr.mpr ⟨hzx.symm,_,(mem_memberSubfamily.mp ha).1,mem_insert_self _ _,
      mem_insert_of_mem hx⟩)
  ext T
  rw [mem_project]
  exact ⟨fun hh => hh.2.resolve_right (fun ht => no ht (mem_insert_self _ _)),
    fun ht => ⟨no ht,Or.inl ht⟩⟩

theorem NearTwo.unmarked_extremal (h : NearTwo F) (hy : y ∈ nbr x F)
    (hdef : (twins x y F).card < (common x y F).card)
    (hdom : usedPoints (cut x y F) ⊆ edgeBudget x y F) :
    (cut x y F).card = (cut x y F).shatterer.card := by
  have hv := project_vc (project_vc h.vc x) y
  have hp := marked_is_paid (cut_marked h.ac h.large x y) hv (h.projection_eq hy hdef)
  have h0 : pointMarks (cut x y F) (edgeBudget x y F) = ∅ := by
    rw [pointMarks,sdiff_eq_empty_iff_subset.mpr hdom,image_empty]
  have hsub : (cut x y F).shatterer ⊆ lowFaces 2 (cut x y F) := by
    intro T ht
    have hsh := mem_shatterer.mp ht
    exact low_iff.mpr ⟨hsh.card_le_vcDim.trans hv,hsh.exists_superset⟩
  have he := hp.eq
  rw [h0,card_empty] at he
  exact le_antisymm (card_le_card_shatterer _) ((card_le_card hsub).trans he.ge)

variable [Fintype α]

theorem NearTwo.strict (h : NearTwo F) (hs : G ⊂ F) (hne : G.Nonempty) :
    G.card < (shadow 2 G).card := by
  obtain ⟨hle,hiff⟩ := dimension_two_shadow hne (h.ac.subfamily hs.1)
    (subfamily_vc h.vc hs.1) (h.large.subfamily hs.1)
  refine lt_of_le_of_ne hle ?_
  intro he
  obtain ⟨r,Q,hr,hq,hg⟩ := hiff.mp he
  exact hs.2 ((eq_of_layer_subset h.ac h.vc hr hq (hg ▸ hs.1)).trans hg.symm).subset

theorem NearTwo.crossing (h : NearTwo F) (hs : G ⊂ F) (hne : G.Nonempty) :
    ∃ T ∈ shadow 2 G, T ∈ shadow 2 (F \ G) := by
  have hsum := card_sdiff_add_card_eq_card hs.1
  have := card_lt_card hs
  have := card_pos.mpr hne
  have hm : F \ G ⊂ F := ⟨sdiff_subset,fun hh =>
    (show (F \ G).card < F.card by omega).not_ge (card_le_card hh)⟩
  have := h.strict hs hne
  have := h.strict hm (card_pos.mp (by omega))
  have := card_le_card (union_subset (shadow_mono (d := 2) hs.1)
    (shadow_mono (G := F) (show F \ G ⊆ F from sdiff_subset)))
  have := card_union_add_card_inter (shadow 2 G) (shadow 2 (F \ G))
  have := h.gap
  obtain ⟨T,ht⟩ := card_pos.mp (show 0 < (shadow 2 G ∩ shadow 2 (F \ G)).card by omega)
  exact ⟨T,mem_inter.mp ht⟩

theorem NearTwo.boundary (h : NearTwo F) (hu : ∃ A ∈ F, A ⊆ U)
    (hmiss : ¬ usedPoints F ⊆ U) :
    ∃ z ∈ usedPoints F, z ∉ U ∧ (U ∩ nbr z F).Nonempty := by
  let G := F.filter (· ⊆ U)
  obtain ⟨A,ha,haU⟩ := hu
  have hs : G ⊂ F := by
    refine ⟨filter_subset _ _,fun he => hmiss ?_⟩
    intro i hi
    obtain ⟨B,hb,hib⟩ := mem_used.mp hi
    exact (mem_filter.mp (he hb)).2 hib
  obtain ⟨T,ht,hT⟩ := h.crossing hs ⟨A,mem_filter.mpr ⟨ha,haU⟩⟩
  obtain ⟨hc,B,hb,htb⟩ := mem_shadow.mp ht
  obtain ⟨_,C,hC,htC⟩ := mem_shadow.mp hT
  obtain ⟨hcF,hn⟩ := mem_sdiff.mp hC
  obtain ⟨z,hz⟩ := sdiff_nonempty.mpr (show ¬ C ⊆ U from fun h => hn (mem_filter.mpr ⟨hcF,h⟩))
  obtain ⟨hzc,hzu⟩ := mem_sdiff.mp hz
  obtain ⟨i,hi⟩ := card_pos.mp (show 0 < T.card by omega)
  have hiu := (mem_filter.mp hb).2 (htb hi)
  exact ⟨z,in_used hcF hzc,hzu,i,mem_inter.mpr ⟨hiu,mem_nbr.mpr
    ⟨fun e => hzu (e ▸ hiu),C,hcF,hzc,htC hi⟩⟩⟩

theorem NearTwo.outer_degree (h : NearTwo F) (hy : y ∈ nbr x F)
    (hdef : (twins x y F).card < (common x y F).card)
    (hmiss : ¬ usedPoints (cut x y F) ⊆ edgeBudget x y F) :
    ∃ z ∈ usedPoints F, y ∉ nbr z F ∧ z ≠ y ∧
      (F.memberSubfamily z).card ≤ (nbr z F).card := by
  let U := edgeBudget x y F
  let V := insert x (insert y U)
  obtain ⟨hyx,A,ha,hxA,hyA⟩ := mem_nbr.mp hy
  have hAV : A ⊆ V := by
    intro i hi
    by_cases hix : i = x
    · exact mem_insert.mpr (Or.inl hix)
    by_cases hiy : i = y
    · exact mem_insert_of_mem (mem_insert.mpr (Or.inl hiy))
    exact mem_insert_of_mem (mem_insert_of_mem (mem_union_left _ (mem_erase.mpr
      ⟨hiy,mem_nbr.mpr ⟨hix,A,ha,hxA,hi⟩⟩)))
  have hV : ¬ usedPoints F ⊆ V := by
    intro hs
    apply hmiss
    rw [cut,project_support,project_support]
    intro i hi
    obtain ⟨hiy,hi⟩ := mem_erase.mp hi
    obtain ⟨hix,hi⟩ := mem_erase.mp hi
    exact (mem_insert.mp ((mem_insert.mp (hs hi)).resolve_left hix)).resolve_left hiy
  obtain ⟨z,hz,hn,hne⟩ := h.boundary ⟨A,ha,hAV⟩ hV
  simp only [V,mem_insert,not_or] at hn
  obtain ⟨hzx,hzy,hzu⟩ := hn
  have hnx : x ∉ nbr z F := fun hh =>
    hzu (mem_union_left _ (mem_erase.mpr ⟨hzy,nbr_symm.mp hh⟩))
  have hny : y ∉ nbr z F := fun hh =>
    hzu (mem_union_right _ (mem_erase.mpr ⟨hzx,nbr_symm.mp hh⟩))
  have hsec := two_missed_link hzx hzy hnx hny
  have hnb : nbr z (cut x y F) = nbr z F := by rw [← link_support,hsec,link_support]
  have hi : (U ∩ nbr z (cut x y F)).Nonempty := by
    rw [hnb]
    obtain ⟨i,hi⟩ := hne
    obtain ⟨hiV,hin⟩ := mem_inter.mp hi
    exact ⟨i,mem_inter.mpr ⟨(mem_insert.mp ((mem_insert.mp hiV).resolve_left
      (fun e => hnx (e ▸ hin)))).resolve_left (fun e => hny (e ▸ hin)),hin⟩⟩
  have hh := (marked_saturation (cut_marked h.ac h.large x y)
    (project_vc (project_vc h.vc x) y) (h.projection_eq hy hdef) hzu hi
    (by rw [hsec];exact link_ac h.ac z) (by rw [hsec];exact link_min h.large z)).2
  rw [hsec,hnb] at hh
  exact ⟨z,hz,hny,hzy,hh⟩

theorem NearTwo.deficit_deletion (h : NearTwo F) (hy : y ∈ nbr x F)
    (hdef : (twins x y F).card < (common x y F).card) (hny : ¬ Universal F y) :
    ∃ z ∈ usedPoints F, y ∉ nbr z F ∧ z ≠ y ∧
      (F.memberSubfamily z).card ≤ (nbr z F).card := by
  by_cases hd : usedPoints (cut x y F) ⊆ edgeBudget x y F
  · unfold Universal at hny
    push Not at hny
    obtain ⟨z,hz,hzy,hzy'⟩ := hny
    have hzx : z ≠ x := fun e => hzy' (e.symm ▸ nbr_symm.mp hy)
    have hmiss : y ∉ nbr z F := fun hh => hzy' (nbr_symm.mp hh)
    have hzP : z ∈ usedPoints (cut x y F) := by
      rw [cut,project_support,project_support]
      exact mem_erase.mpr ⟨hzy,mem_erase.mpr ⟨hzx,hz⟩⟩
    have hzx' := (mem_erase.mp ((mem_union.mp (hd hzP)).resolve_right
      (fun hh => hzy' (mem_erase.mp hh).2))).2
    have he := member_extremal (h.unmarked_extremal hy hdef hd) z
    rw [member_cut hmiss hzx hzy] at he
    have hvc := cube_chain he (no_long_chain (link_ac h.ac z) x)
    have hle := singleton_bound hvc
    rw [ac_project (link_ac h.ac z),project_support,link_support] at hle
    have := card_erase_add_one (nbr_symm.mp hzx')
    exact ⟨z,hz,hmiss,hzy,by omega⟩
  exact h.outer_degree hy hdef hd

end VCShadow.Sections
#print axioms VCShadow.Sections.NearTwo.outer_degree
#print axioms VCShadow.Sections.NearTwo.deficit_deletion
