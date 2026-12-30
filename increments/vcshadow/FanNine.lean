import FanObstruction

/-!
# A five-petal obstruction on nine points
All five four-sets are actual family members, with no upper extensions.
-/
namespace VCShadow.Lubell
open Finset Sections
variable {α : Type*} [DecidableEq α] [Fintype α] {F : Finset (Finset α)}
    {d m : ℕ}

theorem narrow_support_forces_fan (hd : 1 ≤ d) (hne : F.Nonempty)
    (hac : IsAC F) (hv : F.vcDim ≤ d) (hl : Large d F)
    (hbad : (shadow d F).card ≤ F.card) (hn : ¬ Layer d F)
    (hm : ∀ S ⊆ usedPoints F, S.card+1 = d → m ≤ (gaps d F S).card)
    (hq : (usedPoints F).card ≤ 2*d+2+m) :
    ∃ T ∈ shadow d F, ∃ Z ⊆ usedPoints F, Z.card = m ∧ Disjoint T Z ∧
      (∀ S ⊆ T, S.card+1 = d → gaps d F S = Z) ∧
      (∀ i ∈ usedPoints F, i ∉ T → i ∉ Z → insert i T ∈ F) := by
  have hb (T : Finset α) (ht : T ∈ shadow d F) : m ≤ (blocked F T).card := by
    obtain ⟨hc,A,ha,hs⟩ := mem_shadow.mp ht
    obtain ⟨x,hx⟩ := card_pos.mp (show 0 < T.card by omega)
    have hsize := (card_erase_add_one hx).trans hc
    exact (hm _ ((erase_subset _ _).trans (hs.trans (in_used ha))) hsize).trans
      (card_le_card (gaps_subset ht (erase_subset _ _) hsize))
  have hw (T : Finset α) (ht : T ∈ shadow d F) : width F T ≤ d+2 := by
    have := width_count ht
    have := hb T ht
    omega
  obtain ⟨T,ht,hwidth,he⟩ := fan_obstruction hd hne hac hv hl hbad hn hw
  have hc := width_count ht
  have hle := hb T ht
  have hz : (blocked F T).card = m := by omega
  refine ⟨T,ht,blocked F T,sdiff_subset,hz,?_,?_,?_⟩
  · exact disjoint_left.mpr fun _ hi hj => (mem_sdiff.mp hj).2 (mem_union_left _ hi)
  · intro S hs hsc
    obtain ⟨_,A,ha,hta⟩ := mem_shadow.mp ht
    exact eq_of_subset_of_card_le (gaps_subset ht hs hsc)
      (hz.le.trans (hm S (hs.trans (hta.trans (in_used ha))) hsc))
  · intro i hi hn' hz'
    apply he
    by_contra h'
    exact hz' (mem_sdiff.mpr ⟨hi,fun hh => (mem_union.mp hh).elim hn' h'⟩)

theorem five_petals (h : Failure3 F) (hq : (usedPoints F).card ≤ 9) :
    (usedPoints F).card = 9 ∧
    ∃ T ∈ shadow 3 F, ∃ z ∈ usedPoints F, z ∉ T ∧
      (∀ S ⊆ T, S.card = 2 → gaps 3 F S = {z}) ∧
      (∀ i ∈ usedPoints F, i ∉ T → i ≠ z → insert i T ∈ F) := by
  obtain ⟨T,ht,Z,hz,hzc,hd,hg,hm⟩ := narrow_support_forces_fan
    (by decide : 1 ≤ 3) h.nonempty h.ac h.vc h.large h.bad h.not_layer (three_min_gap h) hq
  obtain ⟨z,rfl⟩ := card_eq_one.mp hzc
  exact ⟨(nine_obstruction h hq).1,T,ht,z,singleton_subset_iff.mp hz,
    fun hz' => disjoint_left.mp hd hz' (mem_singleton_self _),
    fun S hs hc => hg S hs (by omega),fun i hi hn hne =>
      hm i hi hn (fun hmem => hne (mem_singleton.mp hmem))⟩

end VCShadow.Lubell
#print axioms VCShadow.Lubell.narrow_support_forces_fan
#print axioms VCShadow.Lubell.five_petals
