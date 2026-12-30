import TriplePool
import DoubleOmission

/-!
# Two isolated points can be removed before counting projected triples

The residual projection only has to pay its nonempty faces of
sizes one and two. The triple budget uses the original projection.
-/
namespace VCShadow.Sections
open Finset
variable {α : Type*} [DecidableEq α] {F P L : Finset (Finset α)} {z w x y : α} {U : Finset α}

theorem triple_budget (hv : P.vcDim ≤ 3) (hU : usedPoints P ⊆ U)
    (h1 : ∀ i ∈ U, ({i} : Finset α) ∈ L)
    (h2 : U.powersetCard 2 ⊆ L) :
    P.card ≤ 1 + (L.filter (fun T => T.card < 3)).card + (shadow 3 P).card := by
  have hs : lowFaces 3 P ⊆ insert ∅ (L.filter (fun T => T.card < 3)) ∪ shadow 3 P := by
    intro T ht
    obtain ⟨hc,A,ha,hta⟩ := low_iff.mp ht
    rcases hc.eq_or_lt with he | hl
    · exact mem_union_right _ (mem_shadow.mpr ⟨he,A,ha,hta⟩)
    apply mem_union_left
    rcases T.eq_empty_or_nonempty with rfl | hn
    · exact mem_insert_self _ _
    have htu := hta.trans ((in_used ha).trans hU)
    apply mem_insert_of_mem
    refine mem_filter.mpr ⟨?_,hl⟩
    by_cases hh : T.card = 1
    · obtain ⟨i,rfl⟩ := card_eq_one.mp hh
      exact h1 i (singleton_subset_iff.mp htu)
    have := card_pos.mpr hn
    exact h2 (mem_powersetCard.mpr ⟨htu,by omega⟩)
  have := ((low_pajor hv).trans (card_le_card hs)).trans (card_union_le _ _)
  have := card_insert_le (∅ : Finset α) (L.filter fun T => T.card < 3)
  omega

theorem triple_budget_after_two [Fintype α] (hne : z ≠ w) (hv : P.vcDim ≤ 3)
    (haz : IsAC (P.memberSubfamily z)) (hlz : Large 2 (P.memberSubfamily z))
    (haw : IsAC (P.memberSubfamily w)) (hlw : Large 2 (P.memberSubfamily w))
    (hU : usedPoints (cut z w P) ⊆ U)
    (h1 : ∀ i ∈ U, ({i} : Finset α) ∈ L)
    (h2 : U.powersetCard 2 ⊆ L) (h3 : shadow 3 P ⊆ L) : P.card ≤ L.card+1 := by
  have hdrop := two_omissions hne hv haz hlz haw hlw
  have hcount := triple_budget (P := cut z w P) (project_vc (project_vc hv z) w) hU h1 h2
  have hd : Disjoint (L.filter fun T => T.card < 3) (shadow 3 P) :=
    disjoint_left.mpr fun _ h h' => (mem_filter.mp h).2.ne (mem_shadow.mp h').1
  have hle := card_le_card (union_subset (show (L.filter fun T => T.card < 3) ⊆ L
    from filter_subset _ _) h3)
  rw [card_union_of_disjoint hd] at hle
  omega

theorem third_in_projection (hne : x ≠ y) (hz : z ∈ thirds F x y) :
    ({z} : Finset α) ∈ cut x y (shadow 3 F) := by
  obtain ⟨hzx,hzy,A,ha,hx,hy,hzA⟩ := mem_thirds.mp hz
  have hnx : x ∉ ({y,z} : Finset α) := by simp [hne,hzx.symm]
  refine in_cut.mpr ⟨{x,y,z},mem_shadow.mpr ⟨?_,A,ha,insert_subset_iff.mpr
    ⟨hx,insert_subset_iff.mpr ⟨hy,singleton_subset_iff.mpr hzA⟩⟩⟩,?_⟩
  · rw [card_insert_of_notMem hnx,card_pair hzy.symm]
  · rw [erase_insert hnx,erase_insert (show y ∉ ({z} : Finset α) by simp [hzy.symm])]

theorem exchange_in_projection (hac : IsAC F) :
    twins x y F ⊆ cut x y F := by
  intro T ht
  obtain ⟨hx,hy,hh,_⟩ := twins_lift hac ht
  exact mem_project.mpr ⟨hy,Or.inl (mem_project.mpr ⟨hx,Or.inr hh⟩)⟩

end VCShadow.Sections
#print axioms VCShadow.Sections.triple_budget_after_two
