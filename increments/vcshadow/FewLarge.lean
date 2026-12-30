import ExtensionRows

/-! The threshold d+2 for the number of members strictly larger than d+1. -/
namespace VCShadow
open Finset
variable {α : Type*} [DecidableEq α] [Fintype α] {d : ℕ}
  {F : Finset (Finset α)}

theorem Tight.few_large_layer (ht : Tight d F) (hd : 1 ≤ d) (hac : IsAC F)
    (hv : F.vcDim ≤ d) (hl : Large d F) (hk : (larger d F).card ≤ d+2) :
    Layer d F := by
  rcases hk.eq_or_lt with he | hlt
  · rcases (bottom d F).eq_empty_or_nonempty with h0 | h1
    · have hu (A : Finset α) (ha : A ∈ F) : A ∈ larger d F := by
        refine mem_filter.mpr ⟨ha,?_⟩
        rcases (hl _ ha).eq_or_lt with hh | hh
        · have : A ∈ bottom d F := mem_filter.mpr ⟨ha,hh.symm⟩
          rw [h0] at this
          exact (notMem_empty _ this).elim
        · exact hh
      obtain ⟨B,hB⟩ := ht.nonempty
      have hr (A : Finset α) (ha : A ∈ F) : A.card = B.card := by
        by_cases hn : A = B
        · rw [hn]
        have h2 := card_sdiff_add_card_inter A B
        have h3 := card_sdiff_add_card_inter B A
        rw [ht.clique hd hac hv hl he.le (hu A ha) (hu B hB) hn] at h2
        rw [ht.clique hd hac hv hl he.le (hu B hB) (hu A ha) (Ne.symm hn),inter_comm] at h3
        omega
      exact (uniform_shadow hd ht.nonempty hac hv hl hr).2.mp ht.equal
    · obtain ⟨S,hs⟩ := ht.star hd hac hv hl he h1
      exact ((star_strict hac hv hl hs (by omega)).ne ht.equal).elim
  · exact (few_large_shadow hd ht.nonempty hac hv hl (by omega)).2.mp ht.equal

/-- Both parts of Zhao–Ge 4.1, on arbitrary support, allowing at most d+2
members of size greater than d+1 and any number of (d+1)-members. -/
theorem few_large_two_shadow (hd : 1 ≤ d) (hne : F.Nonempty) (hac : IsAC F)
    (hv : F.vcDim ≤ d) (hl : Large d F) (hk : (larger d F).card ≤ d+2) :
    F.card ≤ (shadow d F).card ∧ (F.card = (shadow d F).card ↔ Layer d F) := by
  by_cases hs : F.card < (shadow d F).card
  · exact ⟨hs.le,fun he => (hs.ne he).elim,layer_eq_card⟩
  obtain ⟨G,hg,ht⟩ := exists_tight hd hne hl (le_of_not_gt hs)
  obtain ⟨r,V,hdr,hvc,he⟩ := ht.few_large_layer hd (hac.subfamily hg)
    (subfamily_vc hv hg) (hl.subfamily hg) ((card_le_card (larger_mono hg)).trans hk)
  have lay : Layer d F := ⟨r,V,hdr,hvc,eq_of_layer_subset hac hv hdr hvc (he ▸ hg)⟩
  exact ⟨(layer_eq_card lay).le,fun _ => lay,layer_eq_card⟩

end VCShadow
#print axioms VCShadow.Tight.few_large_layer
#print axioms VCShadow.few_large_two_shadow
