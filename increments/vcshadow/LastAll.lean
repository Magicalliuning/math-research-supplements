import GapOneInduction

/-!
# Zhao–Ge 4.1 under separation d-1 in every positive dimension

Apply the exchange classification with the single unit supplied
by the projection estimate instead of a global gap.
-/
namespace VCShadow.FieldProof
open Finset Sections
variable {α : Type*} [DecidableEq α] [Fintype α]
    {F : Finset (Finset α)} {d k : ℕ}

theorem last_tight_layer (hk : 2 ≤ k) (ht : Tight (k+1) F)
    (hac : IsAC F) (hv : F.vcDim ≤ k+1) (hl : Large (k+1) F) (hr : CrossDistance k F) :
    Layer (k+1) F := by
  have hh := StableFrame.of_tight hk ht hac hv hl hr
  have hp : NearPairs k F := ⟨hh,fun _ _ hy => hh.near (near_statement α k hk) hy⟩
  obtain ⟨s,_,_,hr',_⟩ := hp.shape
  exact (uniform_shadow (by omega) ht.nonempty hac hv hl hr').2.mp ht.equal

theorem last_distance_shadow (hd : 1 ≤ d) (hne : F.Nonempty) (hac : IsAC F)
    (hv : F.vcDim ≤ d) (hl : Large d F)
    (hr : ∀ A ∈ F, ∀ B ∈ F, A.card < B.card → d-1 ≤ (A \ B).card) :
    F.card ≤ (shadow d F).card ∧ (F.card = (shadow d F).card ↔ Layer d F) := by
  cases d with
  | zero => omega
  | succ k =>
    by_cases hk : 2 ≤ k
    · by_cases hlt : F.card < (shadow (k+1) F).card
      · exact ⟨hlt.le,fun he => (hlt.ne he).elim,layer_eq_card⟩
      obtain ⟨G,hg,ht⟩ := exists_tight hd hne hl (le_of_not_gt hlt)
      have hD : CrossDistance k G :=
        fun A ha B hb => hr A (hg ha) B (hg hb)
      obtain ⟨s,Q,hs,hq,hG⟩ := last_tight_layer hk ht (hac.subfamily hg)
        (subfamily_vc hv hg) (hl.subfamily hg) hD
      have hLayer : Layer (k+1) F :=
        ⟨s,Q,hs,hq,eq_of_layer_subset hac hv hs hq (hG ▸ hg)⟩
      exact ⟨(layer_eq_card hLayer).le,fun _ => hLayer,layer_eq_card⟩
    have he : k = 0 ∨ k = 1 := by omega
    rcases he with rfl | rfl
    · refine noGap_shadow hd hne hac hv hl ?_
      intro S μ hgap
      have := card_pos.mpr hgap.1
      have := hgap.2.1
      omega
    exact dimension_two_shadow hne hac hv hl

theorem close_pair_necessary (hd : 1 ≤ d) (hne : F.Nonempty) (hac : IsAC F)
    (hv : F.vcDim ≤ d) (hl : Large d F)
    (hbad : (shadow d F).card ≤ F.card) (hn : ¬ Layer d F) :
    ∃ A ∈ F, ∃ B ∈ F, A.card < B.card ∧ 1 ≤ (A \ B).card ∧ (A \ B).card ≤ d-2 := by
  by_contra! hh
  have hdist : CrossDistance (d-1) F := by
    intro A ha B hb hlt
    have hp : 0 < (A \ B).card := card_pos.mpr (sdiff_nonempty.mpr fun hs =>
      hlt.ne (congrArg card (hac A ha B hb hs)))
    have := hh A ha B hb hlt hp
    omega
  have he := last_distance_shadow hd hne hac hv hl hdist
  exact hn (he.2.mp (le_antisymm he.1 hbad))

end VCShadow.FieldProof
#print axioms VCShadow.FieldProof.last_tight_layer
#print axioms VCShadow.FieldProof.last_distance_shadow
#print axioms VCShadow.FieldProof.close_pair_necessary
