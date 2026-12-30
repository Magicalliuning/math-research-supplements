import LocalGlobal

/-!
# The ordinary supports force small complements

Any member below the predicted rank could lose just one ordinary
point against a larger lift, contradicting the hitting condition.
-/
namespace VCShadow.FieldProof
open Finset Sections
variable {α : Type*} [DecidableEq α] [Fintype α] {F : Finset (Finset α)}
    {k : ℕ} {Z A : Finset α}

theorem LocalFrame.lower (h : LocalFrame k F Z) (ha : A ∈ F) :
    (usedPoints F).card ≤ A.card + (k+1) := by
  have hk := h.two
  have ho := h.sep.outside A ha
  obtain ⟨x,hx,y,hy,hxy⟩ := one_lt_card.mp (hk.trans ho)
  obtain ⟨hxa,hxz⟩ := mem_sdiff.mp hx
  obtain ⟨hya,hyz⟩ := mem_sdiff.mp hy
  have p := h.available hxz hyz (mem_nbr.mpr ⟨hxy.symm,A,ha,hxa,hya⟩)
  obtain ⟨s,hs,hq,hfill⟩ := h.rank_at p
  rw [h.global p] at hq hfill
  by_contra! hn
  have hh := erase_subset_erase y (erase_subset_erase x (in_used ha))
  have hc : ((A.erase x).erase y).card < s := by
    rw [card_erase_of_mem (mem_erase.mpr ⟨hxy.symm,hya⟩),card_erase_of_mem hxa]
    omega
  obtain ⟨U,hu,huc,hu'⟩ := hfill _ hh hc
  obtain ⟨hxU,_,hU,_⟩ := twins_lift h.ac hu
  have hsmall : A \ insert x U ⊆ {y} := by
    intro i hi
    obtain ⟨hia,hin⟩ := mem_sdiff.mp hi
    apply mem_singleton.mpr
    by_contra hiy
    have hix : i ≠ x := fun e => hin (mem_insert.mpr (Or.inl e))
    exact hin (mem_insert_of_mem (hu' (mem_erase.mpr ⟨hiy,mem_erase.mpr ⟨hix,hia⟩⟩)))
  obtain ⟨i,hi,hiz⟩ := h.sep.hit A ha _ hU
    (by rw [card_insert_of_notMem hxU,huc];omega)
    ((card_le_card hsmall).trans_lt (by rw [card_singleton];omega))
  exact hyz ((mem_singleton.mp (hsmall hi)) ▸ hiz)

theorem Retained.step (h : Retained k F Z) (hk : 2 ≤ k) (hne : F.Nonempty)
    (hac : IsAC F) (hv : F.vcDim ≤ k+1) (hl : Large (k+1) F)
    (hp : ProtectedNear α k) :
    F.card ≤ (shadow (k+1) F).card ∧ (F.card = (shadow (k+1) F).card ↔ Layer (k+1) F) := by
  by_cases hlt : F.card < (shadow (k+1) F).card
  · exact ⟨hlt.le,fun he => (hlt.ne he).elim,layer_eq_card⟩
  obtain ⟨G,hg,ht⟩ := exists_tight (by omega) hne hl (le_of_not_gt hlt)
  have hac' := hac.subfamily hg
  have hv' := subfamily_vc hv hg
  have hl' := hl.subfamily hg
  have hh := LocalFrame.of_tight hk ht hac' hv' hl' (h.sub hg) hp
  have he := one_middle_shadow (Q := usedPoints G) (fun _ ha => in_used ha)
    (fun _ _ B hb _ => by rw [card_sdiff_of_subset (in_used hb)];have := hh.lower hb;omega)
    (by omega) ht.nonempty hac' hv' hl'
  obtain ⟨s,Q,hs,hq,hG⟩ := he.2.mp ht.equal
  have hLayer : Layer (k+1) F :=
    ⟨s,Q,hs,hq,eq_of_layer_subset hac hv hs hq (hG ▸ hg)⟩
  exact ⟨(layer_eq_card hLayer).le,fun _ => hLayer,layer_eq_card⟩

theorem singleton_hit_three (hne : F.Nonempty) (hac : IsAC F) (hv : F.vcDim ≤ 3)
    (hl : Large 3 F) (hout : ∀ A ∈ F, 2 ≤ (A \ Z).card)
    (hhit : ∀ A ∈ F, ∀ B ∈ F, A.card < B.card → ∀ x, A \ B = {x} → x ∈ Z) :
    F.card ≤ (shadow 3 F).card ∧ (F.card = (shadow 3 F).card ↔ Layer 3 F) := by
  have hr : Retained 2 F Z := by
    refine ⟨hout,?_⟩
    intro A ha B hb hlt hc
    have hp := card_pos.mpr (sdiff_nonempty.mpr (show ¬ A ⊆ B from
      fun hs => hlt.ne (congrArg card (hac A ha B hb hs))))
    obtain ⟨x,hx⟩ := card_eq_one.mp (show (A \ B).card = 1 by omega)
    exact ⟨x,hx.symm ▸ mem_singleton_self _,hhit A ha B hb hlt x hx⟩
  exact hr.step (by decide) hne hac hv hl (protected_near_two α)

end VCShadow.FieldProof
#print axioms VCShadow.FieldProof.LocalFrame.lower
#print axioms VCShadow.FieldProof.Retained.step
#print axioms VCShadow.FieldProof.singleton_hit_three
