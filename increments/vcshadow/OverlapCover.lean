import DistinctFaces

/-!
# A vertex cover for pairs sharing a (d+1)-face

The discarded members still count on the left. A private block of d+2
points supplies d+2 independent rows in place of one retained member.
-/
namespace VCShadow
open Finset
variable {α : Type*} [DecidableEq α] {d : ℕ} {F G H : Finset (Finset α)}
    {U B : Finset α}

def SparseOverlap (d : ℕ) (F : Finset (Finset α)) : Prop :=
  ∃ G ⊆ F, (F \ G).card ≤ d ∧ ThinAt (d+1) G

theorem SparseOverlap.subfamily (h : SparseOverlap d F) (hf : H ⊆ F) :
    SparseOverlap d H := by
  obtain ⟨G,_,hk,ht⟩ := h
  refine ⟨H ∩ G,inter_subset_left,?_,?_⟩
  · refine (card_le_card (show H \ (H ∩ G) ⊆ F \ G from ?_)).trans hk
    intro A ha
    obtain ⟨haH,hn⟩ := mem_sdiff.mp ha
    exact mem_sdiff.mpr ⟨hf haH,fun hh => hn (mem_inter.mpr ⟨haH,hh⟩)⟩
  · exact fun _ ha _ hb => ht _ (mem_inter.mp ha).2 _ (mem_inter.mp hb).2

theorem private_against_cover (hac : IsAC F) (hgf : G ⊆ F)
    (hthin : ThinAt (d+1) G) (hk : (F \ G).card ≤ d+2)
    (hb : B ∈ G) (hbig : d+1 < B.card) :
    ∃ U ⊆ B, U.card = d+2 ∧ ∀ A ∈ F, U ⊆ A → A = B := by
  let K := insert B (F \ G)
  have hs : K ⊆ F := insert_subset_iff.mpr ⟨hgf hb,sdiff_subset⟩
  have hb' : B ∈ larger d K := mem_filter.mpr ⟨mem_insert_self _ _,hbig⟩
  have hn : B ∉ F \ G := fun h => (mem_sdiff.mp h).2 hb
  have hsize : (larger d K).card ≤ d+3 := by
    refine (card_le_card (filter_subset _ _)).trans ?_
    unfold K
    rw [card_insert_of_notMem hn]
    omega
  obtain ⟨U,hu,hc,hp⟩ := exists_private (hac.subfamily hs) hb' hsize
  refine ⟨U,hu,hc,?_⟩
  intro A ha hsub
  by_cases hA : A ∈ G
  · by_contra hne
    have hlt := hthin A hA B hb hne
    have := card_le_card (subset_inter hsub hu)
    omega
  · exact hp _ (mem_insert_of_mem (mem_sdiff.mpr ⟨ha,hA⟩)) hsub

variable [Fintype α]

theorem Tight.cover_cost (ht : Tight d F) (hd : 1 ≤ d) (hac : IsAC F)
    (hv : F.vcDim ≤ d) (hl : Large d F) (hgf : G ⊆ F)
    (hthin : ThinAt (d+1) G) (hb : B ∈ G) (hbig : d+1 < B.card) :
    d+1 ≤ (F \ G).card := by
  by_contra! hk
  obtain ⟨U,hu,hc,hp⟩ := private_against_cover hac hgf hthin (by omega) hb hbig
  obtain ⟨J,hcnt,hr,hproj,hind⟩ :=
    hthin.background (subfamily_vc hv hgf) (Nat.le_succ d) (Nat.succ_pos d)
      (hl.subfamily hgf) hb
  have hj (R : Finset α) (hR : R ∈ J) : Recorded F U R := by
    obtain ⟨A,ha,_,_,he⟩ := hproj R hR
    exact Recorded.restrict (F := F) (U := B) (X := R) ⟨A,hgf ha,he⟩ hu
  have hi := adjoin_facets hv hc hu (hgf hb) (ht.free_face hd hl (hgf hb) hu hp) hr hj hind
  have hdis : Disjoint J (U.powersetCard (d+1)) := by
    refine disjoint_left.mpr ?_
    intro R hR hRU
    obtain ⟨A,ha,hn,hs,_⟩ := hproj R hR
    exact hn (hthin.unique ha hb (hr R hR) hs ((mem_powersetCard.mp hRU).1.trans hu))
  have hsub : shadow d (J ∪ U.powersetCard (d+1)) ⊆ shadow d F := by
    intro P hP
    obtain ⟨hpc,R,hR,hpr⟩ := mem_shadow.mp hP
    rcases mem_union.mp hR with hh | hh
    · obtain ⟨A,ha,_,hs,_⟩ := hproj R hh
      exact mem_shadow.mpr ⟨hpc,A,hgf ha,hpr.trans hs⟩
    · exact mem_shadow.mpr ⟨hpc,B,hgf hb,hpr.trans ((mem_powersetCard.mp hh).1.trans hu)⟩
  have hle := (card_le_shadow_of_injective hi).trans (card_le_card hsub)
  rw [card_union_of_disjoint hdis,facets_size hc,← ht.equal] at hle
  have := card_sdiff_add_card_eq_card hgf
  omega

theorem Tight.cover_layer (ht : Tight d F) (hd : 1 ≤ d) (hac : IsAC F)
    (hv : F.vcDim ≤ d) (hl : Large d F) (hs : SparseOverlap d F) : Layer d F := by
  obtain ⟨G,hgf,hk,hthin⟩ := hs
  have hsub : larger d F ⊆ F \ G := by
    intro B hb
    obtain ⟨hbf,hbig⟩ := mem_filter.mp hb
    refine mem_sdiff.mpr ⟨hbf,fun hbg => ?_⟩
    have := ht.cover_cost hd hac hv hl hgf hthin hbg hbig
    omega
  have hle := (card_le_card hsub).trans hk
  exact ht.few_large_layer hd hac hv hl (by omega)

theorem overlap_cover_shadow (hd : 1 ≤ d) (hne : F.Nonempty) (hac : IsAC F)
    (hv : F.vcDim ≤ d) (hl : Large d F) (hs : SparseOverlap d F) :
    F.card ≤ (shadow d F).card ∧ (F.card = (shadow d F).card ↔ Layer d F) := by
  by_cases hh : F.card < (shadow d F).card
  · exact ⟨hh.le,fun he => (hh.ne he).elim,layer_eq_card⟩
  obtain ⟨G,hg,ht⟩ := exists_tight hd hne hl (le_of_not_gt hh)
  obtain ⟨r,V,hdr,hvc,he⟩ := ht.cover_layer hd (hac.subfamily hg)
    (subfamily_vc hv hg) (hl.subfamily hg) (hs.subfamily hg)
  have lay : Layer d F := ⟨r,V,hdr,hvc,eq_of_layer_subset hac hv hdr hvc (he ▸ hg)⟩
  exact ⟨(layer_eq_card lay).le,fun _ => lay,layer_eq_card⟩

end VCShadow
#print axioms VCShadow.Tight.cover_cost
#print axioms VCShadow.overlap_cover_shadow
