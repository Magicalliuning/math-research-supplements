import LocalOmissions

/-! The first possible support size in dimension three. -/
namespace VCShadow.Lubell
open Finset Sections
variable {α : Type*} [DecidableEq α] [Fintype α] {F : Finset (Finset α)}

theorem three_min_gap (h : Failure3 F) (S : Finset α)
    (hs : S ⊆ usedPoints F) (hc : S.card+1 = 3) : 1 ≤ (gaps 3 F S).card := by
  obtain ⟨x,y,hxy,rfl⟩ := card_eq_two.mp (show S.card = 2 by omega)
  obtain ⟨hx,hy⟩ := insert_subset_iff.mp hs
  obtain ⟨z,hz,hzx,hzy,hh⟩ := all_pairs_miss h.nonempty h.ac h.vc h.large h.bad h.not_layer
    x hx y (singleton_subset_iff.mp hy) hxy
  apply card_pos.mpr
  refine ⟨z,mem_filter.mpr ⟨hz,by simp [hzx,hzy],?_⟩⟩
  rw [insert_comm z x,pair_comm z y]
  exact (hole_iff hxy hzx hzy).mp hh

theorem nine_obstruction (h : Failure3 F) (hq : (usedPoints F).card ≤ 9) :
    (usedPoints F).card = 9 ∧
    ∃ A ∈ F, A.card = 4 ∧ mass 3 F A < 1 ∧ ∃ T ∈ A.powersetCard 3,
      ∃ z ∈ usedPoints F, z ∉ A ∧
      (∀ S ⊆ T, S.card = 2 → gaps 3 F S = {z}) ∧
      (∀ i ∈ usedPoints F, i ∉ T → i ≠ z → ∃ B ∈ F, insert i T ⊆ B) := by
  obtain ⟨he,A,ha,hc,hm,T,ht,_,hb,hg⟩ := common_gap_boundary (by decide : 1 ≤ 3)
    h.nonempty h.ac h.vc h.large h.bad h.not_layer (three_min_gap h) hq
  obtain ⟨z,hz⟩ := card_eq_one.mp hb
  obtain ⟨hzu,hzn⟩ := mem_sdiff.mp (show z ∈ blocked F T by rw [hz];simp)
  have hta := (mem_powersetCard.mp ht).1
  have hza : z ∉ A := by
    intro hza
    by_cases hzt : z ∈ T
    · exact hzn (mem_union_left _ hzt)
    · exact hzn (mem_union_right _ (extension_iff.mpr ⟨hzt,A,ha,hta,hza⟩))
  refine ⟨he,A,ha,hc,hm,T,ht,z,hzu,hza,fun S hs hsc => (hg S hs (by omega)).trans hz,?_⟩
  intro i hi hn hne
  have hen : i ∈ usedPoints (link F T) := by
    by_contra hno
    have hmem : i ∈ blocked F T :=
      mem_sdiff.mpr ⟨hi,fun hh => (mem_union.mp hh).elim hn hno⟩
    exact hne (mem_singleton.mp (hz ▸ hmem))
  obtain ⟨_,B,hB,hTB,hib⟩ := extension_iff.mp hen
  exact ⟨B,hB,insert_subset_iff.mpr ⟨hib,hTB⟩⟩

end VCShadow.Lubell
#print axioms VCShadow.Lubell.nine_obstruction
