import NearLayerGeneral

/-!
# Shared hypotheses for two induction steps

The one unit may come from the original cardinality gap or from
projection. At a co-occurring pair it can leave at most one unused
exchange face.
-/
namespace VCShadow.FieldProof
open Finset Sections
variable {α : Type*} [DecidableEq α] {F G : Finset (Finset α)}
    {k : ℕ} {A B W : Finset α} {x y z : α}

structure StableFrame (k : ℕ) (F : Finset (Finset α)) : Prop where
  two : 2 ≤ k
  ac : IsAC F
  vc : F.vcDim ≤ k+1
  large : Large (k+1) F
  nonempty : F.Nonempty
  sep : CrossDistance k F
  strict : ∀ G ⊂ F, G.Nonempty → G.card < (shadow (k+1) G).card
  gap : (shadow (k+1) F).card ≤ F.card+1
  swaps : ∀ x y, (twins x y (shadow (k+1) F)).card ≤ (twins x y F).card+1

theorem StableFrame.of_tight [Fintype α] (hk : 2 ≤ k) (ht : Tight (k+1) F)
    (hac : IsAC F) (hv : F.vcDim ≤ k+1) (hl : Large (k+1) F) (hr : CrossDistance k F) :
    StableFrame k F := by
  have he := ht.equal
  refine ⟨hk,hac,hv,hl,ht.nonempty,hr,ht.strict,by omega,?_⟩
  intro x y
  have := cut_one hr hv hl x y
  have := cut_identity hac x y
  have := cut_identity (shadow_ac (k+1) F) x y
  omega

theorem StableFrame.of_gap [Fintype α] (hk : 2 ≤ k) (hne : F.Nonempty)
    (hac : IsAC F) (hv : F.vcDim ≤ k+1) (hl : Large (k+1) F)
    (hr : CrossDistance (k+1) F) (hg : (shadow (k+1) F).card ≤ F.card+1) :
    StableFrame k F := by
  refine ⟨hk,hac,hv,hl,hne,hr.smaller (Nat.le_succ _),?_,hg,?_⟩
  · intro G hs hn
    have hh := (hr.sub hs.1).safe univ
    have he := hh.classify (by omega) hn (hac.subfamily hs.1)
      (subfamily_vc hv hs.1) (hl.subfamily hs.1)
    refine lt_of_le_of_ne he.1 ?_
    intro heq
    obtain ⟨s,Q,hr',hq,hG⟩ := he.2.mp heq
    exact hs.2 ((eq_of_layer_subset hac hv hr' hq (hG ▸ hs.1)).trans hG.symm).subset
  intro x y
  have hcut : (cut x y F).card ≤ (cut x y (shadow (k+1) F)).card :=
    (hr.safe (restOf x y)).good hv hl
  have := cut_identity hac x y
  have := cut_identity (shadow_ac (k+1) F) x y
  omega

theorem StableFrame.erase (h : StableFrame k F) (ha : A ∈ F) :
    (shadow (k+1) F \ shadow (k+1) (F.erase A)).card ≤ 1 := by
  have hk := h.two
  have hw (S : Finset α) (hs : S ∈ A.powersetCard (k+1)) :
      S ∈ shadow (k+1) F := mem_shadow.mpr
    ⟨(mem_powersetCard.mp hs).2,A,ha,(mem_powersetCard.mp hs).1⟩
  have hcount := card_le_card hw
  rw [card_powersetCard] at hcount
  have hge := choose_floor (by omega : 1 ≤ k+1) (by have := h.large A ha;omega : 1+(k+1) ≤ A.card)
  rw [Nat.choose_one_right] at hge
  have hgap := h.gap
  have hm := h.large A ha
  have he := card_erase_add_one ha
  have hstrict := h.strict _ (erase_ssubset ha) (card_pos.mp (by omega))
  have hsub : shadow (k+1) (F.erase A) ⊆ shadow (k+1) F := shadow_mono (erase_subset _ _)
  have := card_sdiff_add_card_eq_card hsub
  omega

theorem StableFrame.cross (h : StableFrame k F) (hs : G ⊂ F) (hn : G.Nonempty) :
    ∃ T ∈ shadow (k+1) G, T ∈ shadow (k+1) (F \ G) := by
  have hsum := card_sdiff_add_card_eq_card hs.1
  have hlt := card_lt_card hs
  have hp := card_pos.mpr hn
  have hst : F \ G ⊂ F := ⟨sdiff_subset,fun hh =>
    (show (F \ G).card < F.card by omega).not_ge (card_le_card hh)⟩
  have h1 := h.strict _ hs hn
  have h2 := h.strict _ hst (card_pos.mp (by omega))
  have hsub := union_subset (shadow_mono (d := k+1) hs.1)
    (shadow_mono (G := F) (show F \ G ⊆ F from sdiff_subset))
  have := card_le_card hsub
  have := card_union_add_card_inter (shadow (k+1) G) (shadow (k+1) (F \ G))
  have := h.gap
  obtain ⟨T,ht⟩ := card_pos.mp (show 0 <
    (shadow (k+1) G ∩ shadow (k+1) (F \ G)).card by omega)
  exact ⟨T,mem_inter.mp ht⟩

end VCShadow.FieldProof
#print axioms VCShadow.FieldProof.StableFrame.of_gap
#print axioms VCShadow.FieldProof.StableFrame.erase
#print axioms VCShadow.FieldProof.StableFrame.cross
