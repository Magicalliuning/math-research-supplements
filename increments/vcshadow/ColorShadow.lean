import ColorRanks

/-!
# Any number of ranks with rank-specific points off one exceptional rank

The exceptional rank may be arbitrary. The other members do not have
to use common points, or points private to a single member.
-/
namespace VCShadow.FieldProof
open Finset Sections
variable {α : Type*} [DecidableEq α] {F : Finset (Finset α)}
    {d b : ℕ} {Q A : Finset α}

def MixedPoint (F : Finset (Finset α)) (i : α) : Prop :=
  ∃ A ∈ F, ∃ B ∈ F, i ∈ A ∧ i ∈ B ∧ A.card ≠ B.card

def MixedOnly (F : Finset (Finset α)) (A : Finset α) : Prop :=
  ∀ i ∈ A, MixedPoint F i

variable [Fintype α]

theorem RankCut.classify (h : RankCut F Q) (hd : 1 ≤ d) (hne : F.Nonempty)
    (hac : IsAC F) (hv : F.vcDim ≤ d) (hl : Large d F) :
    F.card ≤ (shadow d F).card ∧ (F.card = (shadow d F).card ↔ Layer d F) := by
  induction d, hd using Nat.le_induction generalizing F Q with
  | base =>
    refine noGap_shadow (by decide) hne hac hv hl ?_
    intro S μ hgap
    have := card_pos.mpr hgap.1
    have := hgap.2.1
    omega
  | succ k hk ih =>
    by_cases hlt : F.card < (shadow (k+1) F).card
    · exact ⟨hlt.le,fun he => (hlt.ne he).elim,layer_eq_card⟩
    have hh : ∃ R, RankCut F R ∧ ∃ B ∈ F, B ⊆ R := by
      by_cases hi : ∃ B ∈ F, B ⊆ Q
      · exact ⟨Q,h,hi⟩
      obtain ⟨B,hB⟩ := hne
      exact ⟨_,h.expand hi ⟨B,hB⟩,B,hB,subset_union_right⟩
    obtain ⟨R,hR,B,hB,hb⟩ := hh
    have hc : ConnectedOn B (ExactSwap k F) := by
      intro C hC hn
      obtain ⟨x,hx⟩ := hn
      obtain ⟨y,hy⟩ := sdiff_nonempty.mpr hC.2
      have hxr := hb (hC.1 hx)
      have hyr := hb (mem_sdiff.mp hy).1
      have hyx : y ∈ nbr x F := mem_nbr.mpr
        ⟨fun he => (mem_sdiff.mp hy).2 (he.symm ▸ hx),B,hB,hC.1 hx,(mem_sdiff.mp hy).1⟩
      exact ⟨x,hx,y,hy,exact_of_local hk hac hl (le_of_not_gt hlt) hyx
        (hR.good hv hl hxr hyr) (fun hD => ih (hR.lower hac hxr y) hD
          (twins_ac hac x y) (double_vc (project_vc hv x) y) (twins_rank hac hl x y))⟩
    exact connected_shadow hc hk hac hv hl hB

omit [DecidableEq α] in
theorem rank_cut_of_one (h : ∀ A ∈ F, MixedOnly F A → A.card = b) :
    ∃ Q, RankCut F Q := by
  classical
  let R := univ.filter (MixedPoint F)
  have he (A : F) (ha : A.val ⊆ R) := h A.val A.property
    (fun i hi => (mem_filter.mp (ha hi)).2)
  refine ⟨R,fun A B ha hb => (he A ha).trans (he B hb).symm,?_⟩
  intro i hi A B ha hb
  by_contra hn
  exact hi (mem_filter.mpr ⟨mem_univ _,A.val,A.property,B.val,B.property,ha,hb,hn⟩)

theorem many_ranks_shadow (hd : 1 ≤ d) (hne : F.Nonempty)
    (hac : IsAC F) (hv : F.vcDim ≤ d) (hl : Large d F)
    (h : ∀ A ∈ F, MixedOnly F A → A.card = b) :
    F.card ≤ (shadow d F).card ∧ (F.card = (shadow d F).card ↔ Layer d F) := by
  obtain ⟨_,hQ⟩ := rank_cut_of_one h
  exact hQ.classify hd hne hac hv hl

theorem mixed_rows_of_failure (hd : 1 ≤ d) (hne : F.Nonempty)
    (hac : IsAC F) (hv : F.vcDim ≤ d) (hl : Large d F)
    (hbad : (shadow d F).card ≤ F.card) (hn : ¬ Layer d F) :
    ∃ A ∈ F, ∃ B ∈ F, A.card < B.card ∧ MixedOnly F A ∧ MixedOnly F B := by
  by_contra! hh
  obtain ⟨D,hD⟩ := hne
  have he : ∃ b, ∀ A ∈ F, MixedOnly F A → A.card = b := by
    by_cases hpos : ∃ A ∈ F, MixedOnly F A
    · obtain ⟨A,ha,hm⟩ := hpos
      refine ⟨A.card,?_⟩
      intro B hb hB
      rcases lt_trichotomy B.card A.card with hlt | he | hgt
      · exact (hh B hb A ha hlt hB hm).elim
      · exact he
      exact (hh A ha B hb hgt hm hB).elim
    exact ⟨D.card,fun A ha hm => (hpos ⟨A,ha,hm⟩).elim⟩
  obtain ⟨b,h⟩ := he
  have hs := many_ranks_shadow hd ⟨D,hD⟩ hac hv hl h
  exact hn (hs.2.mp (le_antisymm hs.1 hbad))

end VCShadow.FieldProof
#print axioms VCShadow.FieldProof.RankCut.classify
#print axioms VCShadow.FieldProof.many_ranks_shadow
#print axioms VCShadow.FieldProof.mixed_rows_of_failure
