import WidthLift

/-!
# The width of each one-point projection is strictly too small

The entire projected family may have comparable members. Test every
antichain inside it, even those with members of size precisely d.
-/
namespace VCShadow.Descent
open Finset Sections
variable {α : Type*} [DecidableEq α] {F C : Finset (Finset α)}
    {x : α} {d : ℕ}

theorem Least.width_strict [Fintype α] (h : Least d F) (hx : x ∈ usedPoints F)
    (hc : C ⊆ project x F) (ha : IsAC C) :
    C.card < (shadow d (project x F)).card := by
  by_contra! hn
  have he := h.saturated_floor hx hc ha hn
  have hh := complete_floor_link h.ac h.large (he.symm.subset.trans hc)
  cases d with
  | zero => have := h.toResidualFamily.dimension;omega
  | succ k => exact h.floor_impossible hh

def WidthAnchor (d : ℕ) (F : Finset (Finset α)) : Prop :=
  ∃ x ∈ usedPoints F, ∃ C ⊆ project x F, IsAC C ∧ (shadow d (project x F)).card ≤ C.card

theorem layer_anchor (hd : 1 ≤ d) (h : Layer d F) : WidthAnchor d F := by
  obtain ⟨r,Q,hr,hq,rfl⟩ := h
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < Q.card by omega)
  let W := Q.erase x
  have hw : W.card = r-1+d := by unfold W;rw [card_erase_of_mem hx,hq];omega
  refine ⟨x,by rw [layer_points hr hq];exact hx,W.powersetCard (r-1),?_,?_,?_⟩
  · intro U hu
    obtain ⟨hs,hc⟩ := mem_powersetCard.mp hu
    obtain ⟨hsq,hxU⟩ := subset_erase.mp hs
    exact mem_project.mpr ⟨hxU,Or.inr (mem_powersetCard.mpr
      ⟨insert_subset_iff.mpr ⟨hx,hsq⟩,by rw [card_insert_of_notMem hxU,hc];omega⟩)⟩
  · intro A ha B hb hsub
    exact eq_of_subset_of_card_le hsub (by
      rw [(mem_powersetCard.mp ha).2,(mem_powersetCard.mp hb).2])
  have hs : shadow d (project x (Q.powersetCard r)) ⊆ W.powersetCard d := by
    intro T ht
    obtain ⟨hc,B,hb,htb⟩ := mem_shadow.mp ht
    obtain ⟨A,ha,rfl⟩ := mem_image.mp hb
    exact mem_powersetCard.mpr
      ⟨htb.trans (erase_subset_erase x (mem_powersetCard.mp ha).1),hc⟩
  have he : (W.powersetCard (r-1)).card = (W.powersetCard d).card := by
    rw [card_powersetCard,card_powersetCard,hw]
    exact Nat.choose_symm_add
  exact (card_le_card hs).trans he.ge

def WidthTest : Prop :=
  ∀ n d : ℕ, 3 ≤ d → ∀ F : Finset (Finset (Fin n)), IsAC F → F.vcDim ≤ d →
    Large d F → Tight d F → WidthAnchor d F

theorem sufficient_width [Fintype α]
    (h : ∀ d : ℕ, 3 ≤ d → ∀ G : Finset (Finset α), IsAC G → G.vcDim ≤ d →
      Large d G → Tight d G → WidthAnchor d G) (d : ℕ) (hd : 1 ≤ d) : SolvesAt α d := by
  induction d using Nat.strong_induction_on with
  | h d ih =>
    intro G hn ha hv hl
    by_cases hlt : G.card < (shadow d G).card
    · exact ⟨hlt.le,fun he => (hlt.ne he).elim,layer_eq_card⟩
    have hL : Layer d G := by
      by_contra hno
      obtain ⟨K,_,hk⟩ := residual_below hd hn ha hv hl (le_of_not_gt hlt) hno
      obtain ⟨H,hH⟩ := least_at_dimension hk (fun j hj hlt' => ih j hlt' hj)
      obtain ⟨i,hi,B,hb,hb',hc⟩ :=
        h d hk.three_le H hH.ac hH.vc hH.large hH.tight
      exact (hH.width_strict hi hb hb').not_ge hc
    exact ⟨(layer_eq_card hL).le,fun _ => hL,layer_eq_card⟩

theorem conjecture_iff_width : Conjecture ↔ WidthTest := by
  constructor
  · intro h n d hd G ha hv hl ht
    exact layer_anchor (by omega) ((h n d (by omega) G ht.nonempty ha hv hl).2.mp ht.equal)
  exact fun h n d hd => sufficient_width (h n) d hd

end VCShadow.Descent
#print axioms VCShadow.Descent.Least.width_strict
#print axioms VCShadow.Descent.conjecture_iff_width
