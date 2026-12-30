import TopExpansion
import GapOneInduction

/-!
# A rank gap for antichains whose members have small complements

There is no VC assumption. On a support of size at most r+d the
r-shadow has VC dimension at most d for free.
-/
namespace VCShadow.Lubell
open Finset Sections FieldProof
variable {α : Type*} [DecidableEq α] {F : Finset (Finset α)}
    {r d : ℕ} {A T : Finset α}

theorem complement_vc (h : ∀ A ∈ F, (usedPoints F).card ≤ A.card+d) :
    F.vcDim ≤ d := by
  apply vc_iff.mpr
  intro E he
  obtain ⟨A,ha,hea⟩ := he.exists_superset
  obtain ⟨B,hb,hd⟩ := he (empty_subset E)
  have hs : E ⊆ usedPoints F \ B :=
    subset_sdiff.mpr ⟨hea.trans (in_used ha),disjoint_iff_inter_eq_empty.mpr hd⟩
  have := card_le_card hs
  rw [card_sdiff_of_subset (in_used hb)] at this
  have := h _ hb
  omega

theorem top_shadow_vc (hs : (usedPoints F).card ≤ r+d) : (shadow r F).vcDim ≤ d := by
  have ht : usedPoints (shadow r F) ⊆ usedPoints F := by
    intro i hi
    obtain ⟨T,ht,hit⟩ := mem_used.mp hi
    obtain ⟨_,A,ha,hTA⟩ := mem_shadow.mp ht
    exact in_used ha (hTA hit)
  apply complement_vc
  intro T ht'
  rw [(mem_shadow.mp ht').1]
  exact (card_le_card ht).trans hs

theorem top_expansion [Fintype α] (hd : 1 ≤ d) (hr : d < r)
    (hac : IsAC F) (hs : (usedPoints F).card ≤ r+d)
    (hl : ∀ A ∈ F, r ≤ A.card) (hn : ∃ A ∈ F, r < A.card) :
    F.card + (r+1) ≤ (shadow d F).card + d := by
  have he := upper_gain hac hl hn hs hr
  obtain ⟨A,ha,hh⟩ := hn
  obtain ⟨S,hS,hc⟩ := exists_subset_card_eq hh.le
  have hne : (shadow r F).Nonempty := ⟨S,mem_shadow.mpr ⟨hc,A,ha,hS⟩⟩
  have hle := (uniform_shadow hd hne (shadow_ac _ _) (top_shadow_vc hs)
    (fun _ h => by rw [(mem_shadow.mp h).1];omega) (r := r) (fun _ h => (mem_shadow.mp h).1)).1
  have hsub : shadow d (shadow r F) ⊆ shadow d F := by
    intro T ht
    obtain ⟨htc,U,hu,htu⟩ := mem_shadow.mp ht
    obtain ⟨_,B,hb,hub⟩ := mem_shadow.mp hu
    exact mem_shadow.mpr ⟨htc,B,hb,htu.trans hub⟩
  have := hle.trans (card_le_card hsub)
  omega

theorem small_complement_gap_one [Fintype α] (hd : 2 ≤ d)
    (hne : F.Nonempty) (hac : IsAC F) (hl : Large d F)
    (hs : ∀ A ∈ F, (usedPoints F).card ≤ A.card+d)
    (hg : (shadow d F).card ≤ F.card+1) : NearComplete d F := by
  obtain ⟨A,ha,hmin⟩ := F.exists_min_image card hne
  have hr := hl _ ha
  have heq (B : Finset α) (hb : B ∈ F) : B.card = A.card := by
    apply le_antisymm _ (hmin B hb)
    by_contra! hlt
    have := top_expansion (by omega : 1 ≤ d) hr hac (hs _ ha) hmin ⟨B,hb,hlt⟩
    omega
  exact ⟨A.card,hr,uniform_gap_one hd hne hac (complement_vc hs) hl heq hg⟩

end VCShadow.Lubell
#print axioms VCShadow.Lubell.top_expansion
#print axioms VCShadow.Lubell.small_complement_gap_one
