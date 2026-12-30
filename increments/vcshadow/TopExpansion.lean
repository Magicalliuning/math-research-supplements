import TopRatio

/-!
# Additive expansion from an upper bound on link widths

Use the width estimate only for members strictly larger than the
specified rank. The members at that rank are disjoint from this
part of the shadow by incomparability.
-/
namespace VCShadow.Lubell
open Finset
variable {α : Type*} [DecidableEq α] {F : Finset (Finset α)}
    {m w r d : ℕ} {A T : Finset α}

theorem shadow_expansion (hac : IsAC F) (hne : F.Nonempty) (hm : 1 ≤ m)
    (hl : ∀ A ∈ F, r+m ≤ A.card)
    (hn : ∀ T ∈ shadow r F, width F T ≤ w) (hw : w ≤ r+m) :
    F.card + (r+m).choose m ≤ (shadow r F).card + w.choose m := by
  obtain ⟨A,ha⟩ := hne
  have hs : A.powersetCard r ⊆ shadow r F := by
    intro U hu
    exact mem_shadow.mpr ⟨(mem_powersetCard.mp hu).2,A,ha,(mem_powersetCard.mp hu).1⟩
  have hh := card_le_card hs
  rw [card_powersetCard] at hh
  have hlow := (Nat.choose_le_choose r (hl A ha)).trans hh
  rw [Nat.choose_symm_add] at hlow
  have hhigh := Nat.choose_le_choose m hw
  have hmul := shadow_ratio hac hm hl hn hw
  have hprod := Nat.mul_le_mul_left ((r+m).choose m - w.choose m) hlow
  apply Nat.le_of_mul_le_mul_right _ (Nat.choose_pos (show m ≤ r+m by omega))
  have he := Nat.sub_add_cancel hhigh
  have h1 := congrArg (fun c : ℕ => c * (r+m).choose m) he
  have h2 := congrArg (fun c : ℕ => c * (shadow r F).card) he
  nlinarith only [hmul,hprod,h1,h2]

theorem upper_expansion (hac : IsAC F) (hm : 1 ≤ m)
    (hl : ∀ A ∈ F, A.card = r ∨ r+m ≤ A.card)
    (hne : ∃ A ∈ F, r < A.card)
    (hn : ∀ T ∈ shadow r F, width F T ≤ w) (hw : w ≤ r+m) :
    F.card + (r+m).choose m ≤ (shadow r F).card + w.choose m := by
  let G := F.filter (fun A => r < A.card)
  have hg : G ⊆ F := filter_subset _ _
  obtain ⟨A,ha,hh⟩ := hne
  have hnG : G.Nonempty := ⟨A,mem_filter.mpr ⟨ha,hh⟩⟩
  have hlG (B : Finset α) (hb : B ∈ G) : r+m ≤ B.card :=
    (hl B (hg hb)).resolve_left (mem_filter.mp hb).2.ne'
  have hwG (T : Finset α) (ht : T ∈ shadow r G) : width G T ≤ w :=
    (width_mono hg T).trans (hn T (shadow_mono hg ht))
  have he := shadow_expansion (hac.subfamily hg) hnG hm hlG hwG hw
  have hb (B : Finset α) (hb : B ∈ F \ G) : B.card = r := by
    obtain ⟨hf,hn'⟩ := mem_sdiff.mp hb
    have hs : ¬ r < B.card := fun h => hn' (mem_filter.mpr ⟨hf,h⟩)
    exact (hl B hf).resolve_right (by omega)
  have hsub : F \ G ⊆ shadow r F \ shadow r G := by
    intro B hB
    obtain ⟨hf,hno⟩ := mem_sdiff.mp hB
    refine mem_sdiff.mpr ⟨mem_shadow.mpr ⟨hb B hB,B,hf,Subset.rfl⟩,?_⟩
    intro h
    obtain ⟨_,C,hc,hbc⟩ := mem_shadow.mp h
    exact hno ((hac _ hf _ (hg hc) hbc).symm ▸ hc)
  have := card_le_card hsub
  have := card_sdiff_add_card_eq_card hg
  have := card_sdiff_add_card_eq_card (shadow_mono (d := r) hg)
  omega

theorem upper_gain (hac : IsAC F) (hl : ∀ A ∈ F, r ≤ A.card)
    (hne : ∃ A ∈ F, r < A.card) (hs : (usedPoints F).card ≤ r+d) (hd : d < r) :
    F.card + (r+1) ≤ (shadow r F).card + d := by
  have he := upper_expansion hac (by decide : 1 ≤ 1)
    (fun A ha => (hl A ha).eq_or_lt.imp Eq.symm (fun hh => hh)) hne
    (w := d) (fun T ht => by have := width_count ht;omega) (by omega)
  rwa [Nat.choose_one_right,Nat.choose_one_right] at he

end VCShadow.Lubell
#print axioms VCShadow.Lubell.upper_expansion
#print axioms VCShadow.Lubell.upper_gain
