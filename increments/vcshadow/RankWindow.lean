import WitnessedRows

/-!
# A quantitative restriction on the ranks of a possible failure

With k members above d+1, any q-set inside a larger member gives
choose(q,d+1) ≤ (q-d+1)k whenever the actual shadow is no larger
than the family. In particular a quadratic range forces two adjacent ranks.
-/
namespace VCShadow
open Finset
variable {α : Type*} [DecidableEq α] [Fintype α] {F : Finset (Finset α)}
  {d q : ℕ} {Q B : Finset α}

theorem local_defect (hac : IsAC F) (hv : F.vcDim ≤ d)
    (hout : ∀ A ∈ bottom d F, ¬ A ⊆ Q) :
    (bottom d F).card + (ExtendsInside d F Q).card ≤
      (shadow d F).card + ((unmapped d F) ∩ Q.powersetCard d).card * (Q.card-d) := by
  have := witnessed_bound hout hac hv
  have := lost_rows Q d F
  omega

theorem bad_unmapped (hac : IsAC F) (hv : F.vcDim ≤ d) (hl : Large d F)
    (hbad : (shadow d F).card ≤ F.card) :
    (unmapped d F).card ≤ (larger d F).card := by
  have hle := card_le_shadow_of_injective (bottom_independent hac hv)
  have hs : bottom d F ⊆ F := filter_subset _ _
  have he := card_sdiff_add_card_eq_card (shadow_mono (d := d) hs)
  have := split_count hl
  unfold unmapped
  omega

theorem bad_rank_window (hac : IsAC F) (hv : F.vcDim ≤ d) (hl : Large d F)
    (hbad : (shadow d F).card ≤ F.card)
    (hb : B ∈ larger d F) (hq : q ≤ B.card) :
    q.choose (d+1) ≤ (larger d F).card * (q-d+1) := by
  obtain ⟨Q,_,hs,hc⟩ := exists_subsuperset_card_eq (empty_subset B) (by simp) hq
  obtain ⟨hbf,hbig⟩ := mem_filter.mp hb
  have hout (A : Finset α) (ha : A ∈ bottom d F) : ¬ A ⊆ Q := by
    intro haQ
    obtain ⟨haf,har⟩ := mem_filter.mp ha
    rw [hac _ haf _ hbf (haQ.trans hs)] at har
    omega
  have he : ExtendsInside d F Q = Q.powersetCard (d+1) := by
    refine inter_eq_left.mpr ?_
    intro R hr
    obtain ⟨hrq,hrc⟩ := mem_powersetCard.mp hr
    exact mem_shadow.mpr ⟨hrc,B,hbf,hrq.trans hs⟩
  have h0 := local_defect hac hv hout
  rw [he,card_powersetCard,hc] at h0
  have h1 := Nat.mul_le_mul_right (q-d) ((card_le_card
    (show unmapped d F ∩ Q.powersetCard d ⊆ unmapped d F from inter_subset_left)).trans
    (bad_unmapped hac hv hl hbad))
  have h2 := split_count hl
  rw [Nat.mul_add,Nat.mul_one]
  omega

theorem bad_forces_adjacent (hac : IsAC F) (hv : F.vcDim ≤ d) (hl : Large d F)
    (hbad : (shadow d F).card ≤ F.card)
    (hk : 4 * (larger d F).card < (d+3).choose 2) :
    ∀ B ∈ F, B.card = d+1 ∨ B.card = d+2 := by
  intro B hb
  have := hl B hb
  by_contra! hn
  have hle := bad_rank_window (q := d+3) hac hv hl hbad
    (mem_filter.mpr ⟨hb,by omega⟩) (by omega)
  have he := Nat.choose_symm (show 2 ≤ d+3 by omega)
  rw [show d+3-2 = d+1 by omega] at he
  rw [he,show d+3-d+1 = 4 by omega] at hle
  omega

theorem rank_window_strict (hac : IsAC F) (hv : F.vcDim ≤ d) (hl : Large d F)
    (hb : B ∈ larger d F) (hq : q ≤ B.card)
    (hk : (larger d F).card * (q-d+1) < q.choose (d+1)) :
    F.card < (shadow d F).card :=
  lt_of_not_ge fun h => hk.not_ge (bad_rank_window hac hv hl h hb hq)

end VCShadow
#print axioms VCShadow.local_defect
#print axioms VCShadow.bad_rank_window
#print axioms VCShadow.bad_forces_adjacent
#print axioms VCShadow.rank_window_strict
