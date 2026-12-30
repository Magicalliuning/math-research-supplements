import Anchor
import ProjectionReduction

/-!
# It is enough to control the projections at one used point

The condition below is necessary and sufficient for the full conjecture.
Only minimal tight families and dimensions at least three are tested.
-/
namespace VCShadow.Sections
open Finset
variable {α : Type*} [DecidableEq α] {F : Finset (Finset α)}
    {d k : ℕ} {x : α}

def StarBound (d : ℕ) (F : Finset (Finset α)) : Prop :=
  ∃ x ∈ usedPoints F, ∀ y ∈ nbr x F,
    (cut x y F).card ≤ (cut x y (shadow d F)).card

def OnePointProjection : Prop :=
  ∀ (n d : ℕ), 3 ≤ d → ∀ F : Finset (Finset (Fin n)),
    IsAC F → F.vcDim ≤ d → Large d F → Tight d F → StarBound d F

theorem StarBound.layer (h : StarBound (k+1) F) (hk : 1 ≤ k) (hs : SolvesAt α k)
    (hac : IsAC F) (hv : F.vcDim ≤ k+1) (hl : Large (k+1) F) (ht : Tight (k+1) F) :
    Layer (k+1) F := by
  obtain ⟨x,hx,hcut⟩ := h
  have he : ExactAt k F x :=
    fun y hy => exactSwap_of_cut hk hs hac hv hl ht hy (hcut y hy)
  exact he.layer hk hx hac hv hl

theorem solve_star (h : OnePointProjection) (n d : ℕ) (hd : 1 ≤ d) :
    SolvesAt (Fin n) d := by
  induction d, hd using Nat.le_induction with
  | base =>
    intro G hg ha hv hl
    refine noGap_shadow (by decide) hg ha hv hl ?_
    intro S μ hgap
    have := card_pos.mpr hgap.1
    have := hgap.2.1
    omega
  | succ k hk ih =>
    intro G hg ha hv hl
    by_cases hh : k = 1
    · subst k
      exact dimension_two_shadow hg ha hv hl
    by_cases hs : G.card < (shadow (k+1) G).card
    · exact ⟨hs.le,fun he => (hs.ne he).elim,layer_eq_card⟩
    obtain ⟨H,hH,ht⟩ := exists_tight (by omega : 1 ≤ k+1) hg hl (le_of_not_gt hs)
    have ha' := ha.subfamily hH
    have hv' := subfamily_vc hv hH
    have hl' := hl.subfamily hH
    have hp := h n (k+1) (by omega) H ha' hv' hl' ht
    obtain ⟨r,Q,hr,hq,he⟩ := hp.layer hk ih ha' hv' hl' ht
    have lay : Layer (k+1) G :=
      ⟨r,Q,hr,hq,eq_of_layer_subset ha hv hr hq (he ▸ hH)⟩
    exact ⟨(layer_eq_card lay).le,fun _ => lay,layer_eq_card⟩

theorem conjecture_iff_one_point : Conjecture ↔ OnePointProjection := by
  constructor
  · intro h n d hd G ha hv hl ht
    have hL := (h n d (by omega) G ht.nonempty ha hv hl).2.mp ht.equal
    obtain ⟨A,hA⟩ := ht.nonempty
    obtain ⟨x,hx⟩ := card_pos.mp (show 0 < A.card by have := hl A hA;omega)
    exact ⟨x,in_used hA hx,fun y _ => layer_cut_le hL x y⟩
  exact fun h n d hd => solve_star h n d hd

end VCShadow.Sections
#print axioms VCShadow.Sections.conjecture_iff_one_point
