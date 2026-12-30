import NearGlobal

/-!
# Complete classification of one-unit gaps at full separation

For every d ≥ 2, when the smaller member has at least d points
outside any strictly larger member, a gap at most one forces a
complete layer with at most one omission, on the actual support.
-/
namespace VCShadow.FieldProof
open Finset Sections
variable {α : Type*} [DecidableEq α] [Fintype α]
    {F : Finset (Finset α)} {d k : ℕ}

theorem StableFrame.classify (h : StableFrame k F) (hs : NearStatement α k) :
    NearComplete (k+1) F := by
  have hp : NearPairs k F := ⟨h,fun _ _ hy => h.near hs hy⟩
  obtain ⟨s,hk,hq,hr,he⟩ := hp.shape
  have hsub : F ⊆ (usedPoints F).powersetCard (s+1) := fun _ ha =>
    mem_powersetCard.mpr ⟨in_used ha,hr _ ha⟩
  have hcnt := card_sdiff_add_card_eq_card hsub
  have hgap := h.gap
  have hq' : (usedPoints F).card = s+1+(k+1) := by omega
  have heq : ((usedPoints F).powersetCard (s+1)).card = (shadow (k+1) F).card := by
    rw [he,card_powersetCard,card_powersetCard,hq']
    exact Nat.choose_symm_add
  exact ⟨s+1,by omega,hq',hsub,by omega⟩

theorem near_statement (α : Type*) [DecidableEq α] [Fintype α] (d : ℕ) (hd : 2 ≤ d) :
    NearStatement α d := by
  induction d, hd using Nat.le_induction with
  | base => exact near_statement_two
  | succ k hk ih =>
    intro G hne hac hv hl hr hg
    exact (StableFrame.of_gap hk hne hac hv hl hr hg).classify ih

theorem gap_one_full_distance (hd : 2 ≤ d) (hne : F.Nonempty)
    (hac : IsAC F) (hv : F.vcDim ≤ d) (hl : Large d F)
    (hr : ∀ A ∈ F, ∀ B ∈ F, A.card < B.card → d ≤ (A \ B).card)
    (hg : (shadow d F).card ≤ F.card+1) :
    ∃ r : ℕ, d < r ∧ (usedPoints F).card = r+d ∧
      F ⊆ (usedPoints F).powersetCard r ∧ ((usedPoints F).powersetCard r \ F).card ≤ 1 :=
  near_statement α d hd F hne hac hv hl hr hg

theorem uniform_gap_one (hd : 2 ≤ d) (hne : F.Nonempty)
    (hac : IsAC F) (hv : F.vcDim ≤ d) (hl : Large d F)
    {r : ℕ} (h : ∀ A ∈ F, A.card = r)
    (hg : (shadow d F).card ≤ F.card+1) :
    (usedPoints F).card = r+d ∧ F ⊆ (usedPoints F).powersetCard r ∧
      ((usedPoints F).powersetCard r \ F).card ≤ 1 := by
  have he : CrossDistance d F := by
    intro A ha B hb hlt
    rw [h _ ha,h _ hb] at hlt
    omega
  obtain ⟨s,_,hq,hs,hc⟩ := near_statement α d hd F hne hac hv hl he hg
  obtain ⟨A,ha⟩ := hne
  have hsr := (mem_powersetCard.mp (hs ha)).2.symm.trans (h _ ha)
  subst s
  exact ⟨hq,hs,hc⟩

end VCShadow.FieldProof
#print axioms VCShadow.FieldProof.near_statement
#print axioms VCShadow.FieldProof.gap_one_full_distance
#print axioms VCShadow.FieldProof.uniform_gap_one
