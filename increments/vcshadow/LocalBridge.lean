import LocalWindow

/-!
# An opposite pair of lifts cannot miss too much of an exchange support

The estimates use the actual support. In particular, the avoidance
lemma applies to any test set, even one meeting the support in fewer
than three points.
-/
namespace VCShadow.FieldProof
open Finset Sections
variable {α : Type*} [DecidableEq α] {F : Finset (Finset α)}
    {k s : ℕ} {W R A B : Finset α} {x y : α}

theorem NearComplete.miss_two (h : NearComplete k F) (hk : 2 ≤ k) (hr : 3 ≤ R.card) :
    ∃ U ∈ F, 2 ≤ (R \ U).card := by
  obtain ⟨s,hs,hw,_,hg⟩ := h
  let V := usedPoints F
  change V.card = s+k at hw
  change (V.powersetCard s \ F).card ≤ 1 at hg
  obtain ⟨U,hu,_⟩ := near_extends (empty_subset V) (by rw [card_empty];omega) (by omega) hg
  by_cases hlarge : 2 ≤ (R \ U).card
  · exact ⟨U,hu,hlarge⟩
  have := card_sdiff_add_card_inter R U
  obtain ⟨i,hi⟩ := card_pos.mp (show 0 < (R ∩ U).card by omega)
  obtain ⟨hir,hiu⟩ := mem_inter.mp hi
  obtain ⟨j,hj,l,hl,hjl⟩ := one_lt_card.mp (show 1 < (R.erase i).card by
    rw [card_erase_of_mem hir];omega)
  obtain ⟨hji,hjr⟩ := mem_erase.mp hj
  obtain ⟨hli,hlr⟩ := mem_erase.mp hl
  have room (u v : α) : s ≤ ((V.erase u).erase v).card := by
    rw [card_erase_eq_ite,card_erase_eq_ite]
    split_ifs <;> omega
  have hiv : i ∈ (V.erase j).erase l := mem_erase.mpr ⟨hli.symm,
    mem_erase.mpr ⟨hji.symm,in_used hu hiu⟩⟩
  obtain ⟨P,hp,hpv,hpc⟩ := exists_subsuperset_card_eq (singleton_subset_iff.mpr hiv)
    (by rw [card_singleton];omega) (room j l)
  obtain ⟨Q,hqv,hqc⟩ := exists_subset_card_eq (room i l)
  obtain ⟨hpj,hpl⟩ := subset_erase.mp hpv
  obtain ⟨hpw,hnj⟩ := subset_erase.mp hpj
  obtain ⟨hqi,hql⟩ := subset_erase.mp hqv
  obtain ⟨hqw,hni⟩ := subset_erase.mp hqi
  by_cases hf : P ∈ F
  · exact ⟨P,hf,one_lt_card.mpr ⟨j,mem_sdiff.mpr ⟨hjr,hnj⟩,l,
      mem_sdiff.mpr ⟨hlr,hpl⟩,hjl⟩⟩
  have hQ : Q ∈ F := by
    by_contra hn
    have heq := card_le_one.mp hg P (mem_sdiff.mpr ⟨mem_powersetCard.mpr ⟨hpw,hpc⟩,hf⟩)
      Q (mem_sdiff.mpr ⟨mem_powersetCard.mpr ⟨hqw,hqc⟩,hn⟩)
    exact hni (heq.subset (singleton_subset_iff.mp hp))
  exact ⟨Q,hQ,one_lt_card.mpr ⟨i,mem_sdiff.mpr ⟨hir,hni⟩,l,
    mem_sdiff.mpr ⟨hlr,hql⟩,hli.symm⟩⟩

theorem NearComplete.miss_many (h : NearComplete k F) (hk : 2 ≤ k)
    (hw : k+3 ≤ W.card) (hm : k ≤ (W \ usedPoints F).card) :
    ∃ U ∈ F, k+2 ≤ (W \ U).card := by
  obtain ⟨P,hp,hpc⟩ := exists_subset_card_eq hm
  have hpw := hp.trans sdiff_subset
  obtain ⟨U,hu,hc⟩ := h.miss_two hk (show 3 ≤ (W \ P).card by
    rw [card_sdiff_of_subset hpw];omega)
  have hsub : P ⊆ W \ U := fun _ hi => mem_sdiff.mpr ⟨hpw hi,
    fun hh => (mem_sdiff.mp (hp hi)).2 (in_used hu hh)⟩
  have hle : (W \ P) \ U ⊆ (W \ U) \ P := by
    intro i hi
    obtain ⟨hi',hin⟩ := mem_sdiff.mp hi
    exact mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨(mem_sdiff.mp hi').1,hin⟩,(mem_sdiff.mp hi').2⟩
  have hh := hc.trans (card_le_card hle)
  rw [card_sdiff_of_subset hsub] at hh
  exact ⟨U,hu,by omega⟩


theorem near_swap_cover (hac : IsAC F) (hv : F.vcDim ≤ k+1) (hk : 2 ≤ k)
    (hd : NearComplete k (twins x y F))
    (ha : A ∈ F) (hb : B ∈ F) (hya : y ∈ A) (hyb : y ∉ B) :
    (usedPoints (twins x y F) \ (A ∪ B)).card < k+2 := by
  by_contra! hlt
  obtain ⟨T,ht,htc,hfill⟩ := hd.window hk sdiff_subset hlt
  have htU := ht.trans sdiff_subset
  have hx : x ∉ usedPoints (twins x y F) := by
    intro hh
    obtain ⟨U,hu,hh'⟩ := mem_used.mp hh
    exact (twins_lift hac hu).1 hh'
  have hy : y ∉ usedPoints (twins x y F) := by
    intro hh
    obtain ⟨U,hu,hh'⟩ := mem_used.mp hh
    exact (twins_lift hac hu).2.1 hh'
  have hyt : y ∉ T := fun hh => hy (htU hh)
  have hxt : x ∉ T := fun hh => hx (htU hh)
  have hsh : F.Shatters (insert y T) := by
    intro S hS
    have hsmall := subset_insert_iff.mp hS
    rcases (S.erase y).eq_empty_or_nonempty with he | hne
    · have hdis : T ∩ (A ∪ B) = ∅ := disjoint_iff_inter_eq_empty.mp
        (disjoint_left.mpr fun _ h1 h2 => (mem_sdiff.mp (ht h1)).2 h2)
      have hA : T ∩ A = ∅ := subset_empty.mp (hdis ▸ inter_subset_inter
        (Subset.rfl : T ⊆ T) (subset_union_left (s₁ := A) (s₂ := B)))
      have hB : T ∩ B = ∅ := subset_empty.mp (hdis ▸ inter_subset_inter
        (Subset.rfl : T ⊆ T) (subset_union_right (s₁ := A) (s₂ := B)))
      by_cases hyS : y ∈ S
      · exact ⟨A,ha,by rw [insert_inter_of_mem hya,hA,← he,insert_erase hyS]⟩
      exact ⟨B,hb,by rw [insert_inter_of_notMem hyb,hB,← he,erase_eq_self.mpr hyS]⟩
    obtain ⟨R,hr,he⟩ := hfill _ hsmall hne
    obtain ⟨_,hny,hX,hY,hxy⟩ := (twins_iff hac).mp hr
    by_cases hyS : y ∈ S
    · exact ⟨_,hY,by rw [← insert_inter_distrib,he,insert_erase hyS]⟩
    exact ⟨_,hX,by rw [insert_inter_of_notMem (show y ∉ insert x R by simp [hxy.symm,hny]),
      inter_insert_of_notMem hxt,he,erase_eq_self.mpr hyS]⟩
  have hh := hsh.card_le_vcDim.trans hv
  rw [card_insert_of_notMem hyt,htc] at hh
  omega

end VCShadow.FieldProof
#print axioms VCShadow.FieldProof.NearComplete.miss_many
#print axioms VCShadow.FieldProof.near_swap_cover
