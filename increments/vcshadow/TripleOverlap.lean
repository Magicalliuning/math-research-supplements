import MixedPoint

/-! Local overlap across a vertex cut in dimension three. -/
namespace VCShadow.Sections
open Finset
variable {α : Type*} [DecidableEq α] {F : Finset (Finset α)} {x y : α}

theorem crossing_triples (ht : Tight 3 F) (hac : IsAC F)
    (hv : F.vcDim ≤ 3) (hl : Large 3 F) (hx : x ∈ usedPoints F) (y : α)
    (hn : (F.nonMemberSubfamily x).Nonempty) :
    (shadow 2 ((F.memberSubfamily x).memberSubfamily y)).card ≤
    (shadow 3 (F.memberSubfamily x) ∩ shadow 3 (F.nonMemberSubfamily x)).card := by
  have h1 := point_surplus hac hv hl ht.equal.ge x y
  have hs : F.nonMemberSubfamily x ⊂ F := by
    obtain ⟨A,ha,hxA⟩ := mem_used.mp hx
    exact ⟨omit_sub _ _,fun h => (mem_nonMemberSubfamily.mp (h ha)).2 hxA⟩
  have := ht.strict _ hs hn
  have := card_sdiff_add_card_inter (shadow 3 (F.nonMemberSubfamily x))
    (shadow 3 (F.memberSubfamily x))
  rw [inter_comm]
  omega

theorem member_surplus (hac : IsAC F) (hv : F.vcDim ≤ 3) (hl : Large 3 F)
    (hbad : (shadow 3 F).card ≤ F.card)
    {B : Finset α} (hb : B ∈ F) (hx : x ∈ B) (hy : y ∈ B) (hne : x ≠ y) :
    (B.card-2).choose 2 ≤ (F.nonMemberSubfamily x).card + 1 := by
  have hy' : y ∈ B.erase x := mem_erase.mpr ⟨hne.symm,hy⟩
  let T := (B.erase x).erase y
  have hm : T ∈ (F.memberSubfamily x).memberSubfamily y :=
    mem_memberSubfamily.mpr ⟨by
      rw [insert_erase hy']
      exact mem_memberSubfamily.mpr ⟨by rwa [insert_erase hx],notMem_erase _ _⟩,notMem_erase _ _⟩
  have hs : T.powersetCard 2 ⊆ shadow 2 ((F.memberSubfamily x).memberSubfamily y) :=
    fun _ he => mem_shadow.mpr ⟨(mem_powersetCard.mp he).2,T,hm,(mem_powersetCard.mp he).1⟩
  have hle := card_le_card hs
  have he : T.card = B.card-2 := by
    have := card_erase_add_one hx
    have := card_erase_add_one hy'
    unfold T
    omega
  rw [card_powersetCard,he] at hle
  exact hle.trans ((Nat.le_add_right _ _).trans (point_surplus hac hv hl hbad x y))

variable [Fintype α]

theorem Failure3.no_common_point (h : Failure3 F) (x : α) : (F.nonMemberSubfamily x).Nonempty := by
  by_contra! he
  have hall (B : Finset α) (hb : B ∈ F) : x ∈ B := by
    by_contra hnx
    exact notMem_empty _ (he ▸ mem_nonMemberSubfamily.mpr ⟨hb,hnx⟩)
  obtain ⟨A,ha,B,hb,_,hAB,_⟩ := counter_two_middle (Q := usedPoints F)
    (fun _ hh => in_used hh) (by decide) h.nonempty h.ac h.vc h.large h.bad h.not_layer
  have hB := hall B hb
  have := h.large A ha
  obtain ⟨y,hy⟩ := card_pos.mp (show 0 < (B.erase x).card by
    have := card_erase_add_one hB;omega)
  have h1 := member_surplus h.ac h.vc h.large h.bad hb hB (mem_of_mem_erase hy)
    (mem_erase.mp hy).1.symm
  have h2 := Nat.choose_le_choose 2 (show 3 ≤ B.card-2 by omega)
  rw [he,card_empty] at h1
  exact (show ¬ Nat.choose 3 2 ≤ 0+1 by decide) (h2.trans h1)

theorem point_cone_shadow (hne : F.Nonempty) (hac : IsAC F) (hv : F.vcDim ≤ 3)
    (hl : Large 3 F) (hx : ∀ A ∈ F, x ∈ A) : F.card < (shadow 3 F).card := by
  by_contra! hbad
  have he : ¬ Layer 3 F := by
    rintro ⟨r,Q,hr,hq,hF⟩
    obtain ⟨A,hA⟩ := hne
    have hxQ := (mem_powersetCard.mp (hF ▸ hA : A ∈ Q.powersetCard r)).1 (hx _ hA)
    obtain ⟨R,hR,hc⟩ := exists_subset_card_eq (show r ≤ (Q.erase x).card by
      have := card_erase_add_one hxQ;omega)
    have hmem : R ∈ F := by rw [hF];exact mem_powersetCard.mpr ⟨hR.trans (erase_subset _ _),hc⟩
    exact notMem_erase _ _ (hR (hx R hmem))
  obtain ⟨R,hR⟩ := Failure3.no_common_point ⟨hne,hac,hv,hl,hbad,he⟩ x
  exact (mem_nonMemberSubfamily.mp hR).2 (hx R (mem_nonMemberSubfamily.mp hR).1)

theorem tight_failure_codegrees (ht : Tight 3 F) (h : Failure3 F) (hx : x ∈ usedPoints F) :
    (6 ≤ (nbr x F).card) ∧
    (∀ y ∈ nbr x F, 4 ≤ (thirds F x y).card ∧ (thirds F x y).card+4 ≤ (usedPoints F).card) ∧
    (∃ i j, j ∈ thirds F x i ∧ 5 ≤ (thirds F x i).card ∧ 5 ≤ (thirds F x j).card) := by
  obtain ⟨B,hB⟩ := h.no_common_point x
  refine ⟨?_,?_,tight_two_dense_pairs ht h.ac h.large hx ⟨B,hB⟩⟩
  · by_contra! hh
    exact (point_loss ht ⟨B,hB⟩ hx).not_ge (five_pairs (link_ac h.ac x)
      (fun A ha => le_trans (by decide : 2 ≤ 3) (link_rank h.large x A ha))
      (by rw [link_support];omega))
  intro y hy
  obtain ⟨hb,hn⟩ := mem_nonMemberSubfamily.mp hB
  refine ⟨tight_thirds_min ht h.ac h.large ⟨B,hb,Or.inl hn⟩ hy,?_⟩
  have hy' := (mem_filter.mp hy).1
  have hn' := (mem_nbr.mp hy).1.symm
  have := thirds_card hx hy' hn'
  have := tight_all_pairs_miss_two ht h hx hy' hn'
  omega

end VCShadow.Sections
#print axioms VCShadow.Sections.crossing_triples
#print axioms VCShadow.Sections.member_surplus
#print axioms VCShadow.Sections.point_cone_shadow
#print axioms VCShadow.Sections.tight_failure_codegrees
