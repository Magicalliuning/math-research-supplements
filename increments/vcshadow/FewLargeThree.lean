import FrameExclusion
import ShadowObstruction

/-! Both clauses on arbitrary support through d+3 larger members. -/
namespace VCShadow
open Finset
variable {α : Type*} [DecidableEq α] [Fintype α] {d : ℕ} {F : Finset (Finset α)}

theorem Tight.no_three (ht : Tight d F) (hd : 2 ≤ d)
    (hac : IsAC F) (hv : F.vcDim ≤ d) (hl : Large d F) (hk : (larger d F).card = d+3) :
    False := by
  have hfixed := ht.fixed_differences (by omega) hac hv hl hk.le
  have hpts (A : Finset α) (ha : A ∈ larger d F) : ∃ i, CoPoint (larger d F) A i := by
    rcases hfixed.star_or_point (hac.subfamily (filter_subset _ _)) (by omega) ha with hs | h
    · obtain ⟨S,hS⟩ := hs
      exact ((star_strict hac hv hl hS (by omega)).ne ht.equal).elim
    · exact h
  obtain ⟨Q,hq,h⟩ := make_frame hpts
  exact ht.no_frame hd hac hv hl hk (hq.trans hk) h

theorem few_large_three_shadow (hd : 1 ≤ d) (hne : F.Nonempty) (hac : IsAC F)
    (hv : F.vcDim ≤ d) (hl : Large d F) (hk : (larger d F).card ≤ d+3) :
    F.card ≤ (shadow d F).card ∧ (F.card = (shadow d F).card ↔ Layer d F) := by
  by_cases hd' : d = 1
  · refine noGap_shadow hd hne hac hv hl ?_
    intro S μ h
    have := card_pos.mpr h.1
    have := h.2.1
    omega
  by_cases hs : F.card < (shadow d F).card
  · exact ⟨hs.le,fun he => (hs.ne he).elim,layer_eq_card⟩
  obtain ⟨G,hg,ht⟩ := exists_tight hd hne hl (le_of_not_gt hs)
  have ha := hac.subfamily hg
  have hv' := subfamily_vc hv hg
  have hl' := hl.subfamily hg
  have hle := (card_le_card (larger_mono hg)).trans hk
  have hsmall : (larger d G).card ≤ d+2 := by
    by_contra hn
    exact ht.no_three (by omega) ha hv' hl' (by omega)
  obtain ⟨r,V,hdr,hvc,he⟩ := ht.few_large_layer hd ha hv' hl' hsmall
  have lay : Layer d F := ⟨r,V,hdr,hvc,eq_of_layer_subset hac hv hdr hvc (he ▸ hg)⟩
  exact ⟨(layer_eq_card lay).le,fun _ => lay,layer_eq_card⟩

end VCShadow
#print axioms VCShadow.Tight.fixed_differences
#print axioms VCShadow.Tight.no_three
#print axioms VCShadow.few_large_three_shadow
