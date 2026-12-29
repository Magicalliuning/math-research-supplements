import StarReduction

/-!
# Simultaneous extensions of a d-face on arbitrary support

The extension rows adjoined to the bottom rank may come from different
members. All but one must have the common d-face as a realized trace.
-/
namespace VCShadow
open Finset
variable {α : Type*} [DecidableEq α] [Fintype α]
  {F : Finset (Finset α)} {d : ℕ} {W I S : Finset α} {x : α}

theorem extension_bound (hac : IsAC F) (hv : F.vcDim ≤ d)
    (hw : W.card = d) (hi : ∀ i ∈ I, i ∉ W) (hx : x ∈ I)
    (hup : ∀ i ∈ I, ∃ B ∈ larger d F, insert i W ⊆ B)
    (hsep : ∀ i ∈ I, i ≠ x → ∃ A ∈ F, W ⊆ A ∧ i ∉ A) :
    (bottom d F).card + I.card ≤ (shadow d F).card := by
  let L := bottom d F
  let V := I.image (fun i => insert i W)
  let J := L ∪ V
  have hs : L ⊆ F := filter_subset _ _
  have he (i : α) (h : i ∈ I) : (insert i W).card = d+1 := by
    rw [card_insert_of_notMem (hi i h),hw]
  have hinj : Set.InjOn (fun i => insert i W) I := by
    intro i h j _ heq
    change insert i W = insert j W at heq
    have hm : i ∈ insert j W := heq ▸ mem_insert_self i W
    exact (mem_insert.mp hm).resolve_right (hi i h)
  have hdis : Disjoint L V := by
    refine disjoint_left.mpr ?_
    intro Y hy hy'
    obtain ⟨i,h,rfl⟩ := mem_image.mp hy'
    obtain ⟨B,hb,hsub⟩ := hup i h
    obtain ⟨hbf,hbl⟩ := mem_filter.mp hb
    have hc := he i h
    rw [hac _ (hs hy) _ hbf hsub] at hc
    omega
  have hr (R : Finset α) (hr' : R ∈ J) : R.card = d+1 := by
    rcases mem_union.mp hr' with hl | hl
    · exact (mem_filter.mp hl).2
    obtain ⟨i,h,rfl⟩ := mem_image.mp hl
    exact he i h
  have hsub : shadow d J ⊆ shadow d F := by
    intro T ht
    obtain ⟨hc,R,hR,htr⟩ := mem_shadow.mp ht
    rcases mem_union.mp hR with hh | hh
    · exact mem_shadow.mpr ⟨hc,R,hs hh,htr⟩
    obtain ⟨i,h,rfl⟩ := mem_image.mp hh
    obtain ⟨B,hb,hsub⟩ := hup i h
    exact mem_shadow.mpr ⟨hc,B,(mem_filter.mp hb).1,htr.trans hsub⟩
  have hrec {i : α} (h : i ∈ I) (hn : i ≠ x) (R : Finset α) (hR : R ∈ J) :
      Recorded F (insert i W) R := by
    rcases mem_union.mp hR with hl | hl
    · exact ⟨R,hs hl,rfl⟩
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hl
    by_cases heq : i = j
    · subst j
      obtain ⟨B,hb,hsub⟩ := hup i h
      exact ⟨B,(mem_filter.mp hb).1,(inter_eq_left.mpr hsub).trans (inter_self _).symm⟩
    obtain ⟨A,ha,hwa,hia⟩ := hsep i h hn
    refine ⟨A,ha,?_⟩
    ext k
    have hiw := hi i h
    have hk : k ∈ W → k ∈ A := fun hk => hwa hk
    by_cases hki : k = i
    · subst k; simp [hia,hiw,heq]
    · simp only [mem_inter,mem_insert]; tauto
  have hind : Function.Injective (incidence d J) := by
    by_contra hn
    obtain ⟨G,hg,h⟩ := active_subset hn
    have hgr (R : Finset α) (hR : R ∈ G) := hr R (hg hR)
    have htrim : G ⊆ insert (insert x W) L := by
      intro R hR
      rcases mem_union.mp (hg hR) with hm | hm
      · exact mem_insert_of_mem hm
      obtain ⟨i,hI,rfl⟩ := mem_image.mp hm
      by_cases hix : i = x
      · subst i; exact mem_insert_self _ _
      have hsh : F.Shatters (insert i W) := by
        intro P hp
        obtain ⟨Z,hZ,heq⟩ := h.all_traces hgr hR hp
        obtain ⟨A,ha,hA⟩ := hrec hI hix Z (hg hZ)
        exact ⟨A,ha,hA.trans heq⟩
      have hle := hsh.card_le_vcDim.trans hv
      rw [he i hI] at hle
      omega
    obtain ⟨B,hb,hxb⟩ := hup x hx
    exact h.contradicts htrim (adjoin_one hv (he x hx) hxb (mem_filter.mp hb).1
      (fun _ hR => (mem_filter.mp hR).2) (fun R hR => ⟨R,hs hR,rfl⟩)
      (bottom_independent hac hv))
  have hle := (card_le_shadow_of_injective hind).trans (card_le_card hsub)
  unfold J V at hle
  rwa [card_union_of_disjoint hdis,card_image_of_injOn hinj] at hle

theorem star_strict (hac : IsAC F) (hv : F.vcDim ≤ d) (hl : Large d F)
    (hst : IsStar (larger d F) S) (hk : 2 ≤ (larger d F).card) :
    F.card < (shadow d F).card := by
  classical
  let L := larger d F
  have hchoice (B : L) : ∃ i ∉ S, B.val = insert i S := by
    obtain ⟨hs,hc⟩ := hst B.val B.property
    obtain ⟨i,hi⟩ := card_eq_one.mp hc
    have hin := (mem_sdiff.mp (show i ∈ B.val \ S by rw [hi]; simp)).2
    exact ⟨i,hin,by rw [← union_sdiff_of_subset hs,hi]; simp⟩
  choose f hf he using hchoice
  have inj : Function.Injective f := by
    intro B C h
    exact Subtype.ext ((he B).trans (by rw [h,← he C]))
  have hL : L.Nonempty := card_pos.mp (by unfold L; omega)
  obtain ⟨D,hD⟩ := hL
  let b : L := ⟨D,hD⟩
  have hsc : d+1 ≤ S.card := by
    have hc : d+1 < b.val.card := (mem_filter.mp b.property).2
    rw [he b,card_insert_of_notMem (hf b)] at hc
    omega
  obtain ⟨W,_,hw,hc⟩ := exists_subsuperset_card_eq (empty_subset S) (n := d) (by simp) (by omega)
  obtain ⟨x,hx⟩ := sdiff_nonempty.mpr (show ¬ S ⊆ W from fun h => by
    have := card_le_card h; omega)
  obtain ⟨hxs,hxw⟩ := mem_sdiff.mp hx
  let I := insert x (univ.image f)
  have hnx : x ∉ univ.image f := by
    intro h
    obtain ⟨B,_,heq⟩ := mem_image.mp h
    exact hf B (heq.symm ▸ hxs)
  have hi (i : α) (h : i ∈ I) : i ∉ W := by
    rcases mem_insert.mp h with rfl | hi'
    · exact hxw
    obtain ⟨B,_,rfl⟩ := mem_image.mp hi'
    exact fun h' => hf B (hw h')
  have hup (i : α) (h : i ∈ I) : ∃ B ∈ larger d F, insert i W ⊆ B := by
    rcases mem_insert.mp h with rfl | hi'
    · exact ⟨D,hD,(insert_subset_iff.mpr ⟨hxs,hw⟩).trans (hst D hD).1⟩
    obtain ⟨B,_,rfl⟩ := mem_image.mp hi'
    exact ⟨B.val,B.property,by rw [he B]; exact insert_subset_insert _ hw⟩
  have hsep (i : α) (h : i ∈ I) (hn : i ≠ x) : ∃ A ∈ F, W ⊆ A ∧ i ∉ A := by
    obtain ⟨B,_,rfl⟩ := mem_image.mp ((mem_insert.mp h).resolve_left hn)
    obtain ⟨C,hC⟩ := card_pos.mp (show 0 < (L.erase B.val).card by
      have h1 := card_erase_add_one B.property
      change 2 ≤ L.card at hk
      omega)
    obtain ⟨hne,hcl⟩ := mem_erase.mp hC
    let c : L := ⟨C,hcl⟩
    refine ⟨C,(mem_filter.mp hcl).1,hw.trans (hst C hcl).1,?_⟩
    change f B ∉ c.val
    rw [he c]
    exact fun h' => hne (congrArg Subtype.val (inj ((mem_insert.mp h').resolve_right
      (hf B))).symm)
  have hle := extension_bound hac hv hc hi (show x ∈ I from mem_insert_self _ _) hup hsep
  have hcount : I.card = (larger d F).card+1 := by
    unfold I
    rw [card_insert_of_notMem hnx,card_image_of_injective _ inj,card_univ,Fintype.card_coe]
  rw [hcount,← Nat.add_assoc,split_count hl] at hle
  exact hle

end VCShadow
#print axioms VCShadow.extension_bound
#print axioms VCShadow.star_strict
