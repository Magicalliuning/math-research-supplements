import ShadowBase
import Mathlib.Data.Finset.Max

/-!
# Reduction to minimal families attaining equality

All reductions in this file apply to arbitrary support and mixed sizes.
The equivalence at the end isolates the remaining mathematical problem.
-/

namespace VCShadow

open Finset

variable {α : Type*} [DecidableEq α]
variable {F G : Finset (Finset α)} {d : ℕ}

structure Tight (d : ℕ) (F : Finset (Finset α)) : Prop where
  nonempty : F.Nonempty
  equal : F.card = (shadow d F).card
  strict : ∀ G : Finset (Finset α), G ⊂ F → G.Nonempty → G.card < (shadow d G).card

omit [DecidableEq α] in
theorem IsAC.subfamily (h : IsAC F) (hsub : G ⊆ F) : IsAC G :=
  fun A ha B hb => h A (hsub ha) B (hsub hb)

omit [DecidableEq α] in
theorem Large.subfamily (h : Large d F) (hsub : G ⊆ F) : Large d G :=
  fun A ha => h A (hsub ha)

theorem subfamily_vc (h : F.vcDim ≤ d) (hsub : G ⊆ F) : G.vcDim ≤ d :=
  vc_iff.mpr fun _ ht => (ht.mono_left hsub).card_le_vcDim.trans h

theorem shadow_ge_two (hd : 1 ≤ d) (hne : F.Nonempty) (hsize : Large d F) :
    2 ≤ (shadow d F).card := by
  obtain ⟨A, ha⟩ := hne
  have hc := hsize _ ha
  obtain ⟨T, _, hta, ht⟩ := exists_subsuperset_card_eq
    (empty_subset A) (n := d) (by simp) (by omega)
  have ht' := mem_shadow.mpr ⟨ht, A, ha, hta⟩
  obtain ⟨i, hi⟩ := card_pos.mp (show 0 < T.card by omega)
  obtain ⟨U, _, hua, hu⟩ := exists_subsuperset_card_eq
    (empty_subset (A.erase i)) (n := d) (by simp) (by
      rw [card_erase_of_mem (hta hi)]
      omega)
  have hu' := mem_shadow.mpr ⟨hu, A, ha, hua.trans (erase_subset i A)⟩
  by_contra h
  have he := card_le_one.mp (show (shadow d F).card ≤ 1 by omega) _ ht' _ hu'
  exact notMem_erase i A (hua (he ▸ hi))

theorem exists_tight (hd : 1 ≤ d) (hne : F.Nonempty) (hsize : Large d F)
    (hbad : (shadow d F).card ≤ F.card) :
    ∃ G ⊆ F, Tight d G := by
  classical
  let C := F.powerset.filter (fun G => G.Nonempty ∧ (shadow d G).card ≤ G.card)
  have hf : F ∈ C := mem_filter.mpr ⟨mem_powerset.mpr Subset.rfl, hne, hbad⟩
  obtain ⟨G, hg, hmin⟩ := C.exists_min_image card ⟨F, hf⟩
  obtain ⟨hgf', hne', hle⟩ := mem_filter.mp hg
  have hgf := mem_powerset.mp hgf'
  have hstrict : ∀ H : Finset (Finset α), H ⊂ G → H.Nonempty →
      H.card < (shadow d H).card := by
    intro H hh hn
    by_contra! ho
    have hc : H ∈ C :=
      mem_filter.mpr ⟨mem_powerset.mpr (hh.1.trans hgf), hn, ho⟩
    exact (card_lt_card hh).not_ge (hmin H hc)
  have htwo := shadow_ge_two hd hne' (hsize.subfamily hgf)
  obtain ⟨A, ha⟩ := hne'
  have her := card_erase_add_one ha
  have hlt := hstrict _ (erase_ssubset ha) (card_pos.mp (by omega))
  have hmono := card_le_card (shadow_mono (d := d) (erase_subset A G))
  exact ⟨G, hgf, ⟨A, ha⟩, by omega, hstrict⟩

/-- Deleting any single member preserves the entire d-shadow. -/
theorem Tight.erase_shadow (h : Tight d F) (hd : 1 ≤ d) (hsize : Large d F)
    {A : Finset α} (ha : A ∈ F) : shadow d (F.erase A) = shadow d F := by
  have heq := h.equal
  have htwo := shadow_ge_two hd h.nonempty hsize
  have her := card_erase_add_one ha
  have hlt := h.strict _ (erase_ssubset ha) (card_pos.mp (by omega))
  exact eq_of_subset_of_card_le (shadow_mono (erase_subset A F)) (by omega)

/-- Every nontrivial cut between members has a d-face crossing it. -/
theorem Tight.crossing (h : Tight d F) (hg : G ⊂ F) (hne : G.Nonempty) :
    ∃ T ∈ shadow d G, T ∈ shadow d (F \ G) := by
  have hsum := card_sdiff_add_card_eq_card hg.1
  have hlt := card_lt_card hg
  have hp := card_pos.mpr hne
  have hst : F \ G ⊂ F := by
    refine ⟨sdiff_subset, ?_⟩
    intro h'
    exact (show (F \ G).card < F.card by omega).not_ge (card_le_card h')
  have h1 := h.strict G hg hne
  have h2 := h.strict _ hst (card_pos.mp (by omega))
  have hs : shadow d G ∪ shadow d (F \ G) ⊆ shadow d F :=
    union_subset (shadow_mono hg.1) (shadow_mono sdiff_subset)
  have hm := card_le_card hs
  have he := h.equal
  have hc := card_union_add_card_inter (shadow d G) (shadow d (F \ G))
  obtain ⟨T, ht⟩ := card_pos.mp
    (show 0 < (shadow d G ∩ shadow d (F \ G)).card by omega)
  exact ⟨T, (mem_inter.mp ht).1, (mem_inter.mp ht).2⟩

def TightClassification : Prop :=
  ∀ (n d : ℕ), 1 ≤ d → ∀ (F : Finset (Finset (Fin n))),
    IsAC F → F.vcDim ≤ d → Large d F → Tight d F → Layer d F

theorem conjecture_iff_tight : Conjecture ↔ TightClassification := by
  constructor
  · intro hc n d hd F hac hvc hsize ht
    exact (hc n d hd F ht.nonempty hac hvc hsize).2.mp ht.equal
  · intro hc n d hd F hne hac hvc hsize
    by_cases hlt : F.card < (shadow d F).card
    · exact ⟨hlt.le, fun he => (hlt.ne he).elim, layer_eq_card⟩
    obtain ⟨G, hgf, ht⟩ := exists_tight hd hne hsize (le_of_not_gt hlt)
    obtain ⟨r, Q, hr, hq, hg⟩ := hc n d hd G (hac.subfamily hgf)
      (subfamily_vc hvc hgf) (hsize.subfamily hgf) ht
    have hf : Layer d F :=
      ⟨r, Q, hr, hq, eq_of_layer_subset hac hvc hr hq (hg ▸ hgf)⟩
    exact ⟨(layer_eq_card hf).le, fun _ => hf, layer_eq_card⟩

end VCShadow
