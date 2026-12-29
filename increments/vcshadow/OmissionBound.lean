import ManyOmissions

/-!
# A quantitative inequality on an arbitrary set of private omissions
-/
namespace VCShadow
open Finset
variable {α : Type*} [DecidableEq α] {F : Finset (Finset α)} {d : ℕ}
  {Q : Finset α}

theorem keep_count :
    Q.card.choose (d+1) ≤ (keepRows d F Q).card + (unmapped d F).card.choose 2 := by
  let J := Q.powersetCard (d+1)
  let M := pairUnions (unmapped d F)
  have hs : J ⊆ keepRows d F Q ∪ M := by
    intro X hx
    by_cases hm : X ∈ M
    · exact mem_union_right _ hm
    exact mem_union_left _ (mem_sdiff.mpr ⟨hx,hm⟩)
  have h1 := (card_le_card hs).trans (card_union_le _ _)
  have h2 : M.card ≤ (unmapped d F).card.choose 2 := by
    unfold M pairUnions
    exact card_image_le.trans (card_powersetCard _ _).le
  unfold J at h1
  rw [card_powersetCard] at h1
  omega

variable [Fintype α]

theorem FrameOn.row_bound (h : FrameOn (larger d F) Q) (hq : d+1 < Q.card)
    (hac : IsAC F) (hv : F.vcDim ≤ d) :
    (bottom d F).card + (keepRows d F Q).card ≤ (shadow d F).card := by
  let L := bottom d F
  let J := keepRows d F Q
  have hs : L ⊆ F := filter_subset _ _
  have hr (X : Finset α) (hx : X ∈ J) : X ⊆ Q ∧ X.card = d+1 :=
    mem_powersetCard.mp (mem_sdiff.mp hx).1
  have hd : Disjoint L J := disjoint_left.mpr fun _ hx hy =>
    h.bottom_out hq hac hx (hr _ hy).1
  have hsub : shadow d (L ∪ J) ⊆ shadow d F := by
    intro P hp
    obtain ⟨hpc,R,hR,hpr⟩ := mem_shadow.mp hp
    rcases mem_union.mp hR with hh | hh
    · exact mem_shadow.mpr ⟨hpc,R,hs hh,hpr⟩
    obtain ⟨B,hb,hs'⟩ := h.inside (hr _ hh).1 ((hr _ hh).2.trans_lt hq)
    exact mem_shadow.mpr ⟨hpc,B,(mem_filter.mp hb).1,hpr.trans hs'⟩
  have hi : Function.Injective (incidence d (L ∪ J)) := by
    by_contra hn
    obtain ⟨G,hg,ha⟩ := active_subset hn
    have hg' (R : Finset α) (hR : R ∈ G) : R.card = d+1 :=
      (mem_union.mp (hg hR)).elim (fun hh => (mem_filter.mp hh).2) (fun hh => (hr _ hh).2)
    have hgl : G ⊆ L := by
      intro R hR
      rcases mem_union.mp (hg hR) with hL | hJ
      · exact hL
      have hrec (Y : Finset α) (hy : Y ∈ G) : Recorded F R Y := by
        rcases mem_union.mp (hg hy) with hl | hj
        · exact ⟨Y,hs hl,rfl⟩
        · exact h.keep_recorded hq hac hJ hj
      exact (ha.no_pivot (Nat.le_succ d) hg' hv hrec hR Subset.rfl
        (fun Y hy hh => (eq_of_subset_of_card_le hh (by rw [hg' Y hy,hg' R hR])).symm)).elim
    exact ha.contradicts hgl (bottom_independent hac hv)
  have hle := (card_le_shadow_of_injective hi).trans (card_le_card hsub)
  rwa [card_union_of_disjoint hd] at hle

theorem FrameOn.shadow_defect (h : FrameOn (larger d F) Q) (hq : d+1 < Q.card)
    (hac : IsAC F) (hv : F.vcDim ≤ d) :
    (bottom d F).card + Q.card.choose (d+1) ≤
      (shadow d F).card + (unmapped d F).card.choose 2 := by
  have := h.row_bound hq hac hv
  have := keep_count (F := F) (Q := Q) (d := d)
  omega

end VCShadow
#print axioms VCShadow.FrameOn.shadow_defect
