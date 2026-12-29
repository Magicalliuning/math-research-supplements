import NearGraph

/-!
# A structural obstruction to a one-unit gap in dimension two

At a universal vertex, either some other vertex is universal or some
neighbor has a clique neighborhood away from the universal vertex.
-/
namespace VCShadow.Sections
open Finset
variable {α : Type*} [DecidableEq α] [Fintype α] {F : Finset (Finset α)}
  {x y z w a : α}

theorem near_extremal_cut (hac : IsAC F) (hv : F.vcDim ≤ 2) (hl : Large 2 F)
    (hgap : (shadow 2 F).card ≤ F.card+1) (hz : Universal F z)
    (hw : w ∈ nbr z F) (hn : ¬ Complete F (common z w F)) :
    (cut z w F).card = (cut z w F).shatterer.card := by
  have hlt := common_short hac hv hl hw hn
  have hc := cut_identity hac z w
  have he := cut_count hw
  have hu : edgeBudget z w F = usedPoints (cut z w F) := by
    unfold edgeBudget cut
    rw [project_support,project_support]
    ext i
    constructor
    · intro hi
      rcases mem_union.mp hi with ha | ha
      · obtain ⟨hiw,hi'⟩ := mem_erase.mp ha
        exact mem_erase.mpr ⟨hiw,mem_erase.mpr ⟨(mem_nbr.mp hi').1,(mem_filter.mp hi').1⟩⟩
      · obtain ⟨hiz,hi'⟩ := mem_erase.mp ha
        exact mem_erase.mpr ⟨(mem_nbr.mp hi').1,mem_erase.mpr ⟨hiz,(mem_filter.mp hi').1⟩⟩
    · intro hi
      obtain ⟨hiw,hi'⟩ := mem_erase.mp hi
      obtain ⟨hiz,hu⟩ := mem_erase.mp hi'
      exact mem_union_left _ (mem_erase.mpr ⟨hiw,hz i hu hiz⟩)
  rw [hu] at he
  let P := cut z w F
  let D := (usedPoints P).image fun i => ({i} : Finset α)
  have hs : P.shatterer ⊆ insert ∅ D ∪ shadow 2 P := by
    intro S hS
    have h := mem_shatterer.mp hS
    have hc' := h.card_le_vcDim.trans (project_vc (project_vc hv z) w)
    obtain ⟨A,ha,hA⟩ := h.exists_superset
    rcases hc'.eq_or_lt with he' | he'
    · exact mem_union_right _ (mem_shadow.mpr ⟨he',A,ha,hA⟩)
    apply mem_union_left
    rcases S.eq_empty_or_nonempty with rfl | hne
    · exact mem_insert_self _ _
    have := card_pos.mpr hne
    obtain ⟨i,rfl⟩ := card_eq_one.mp (show S.card = 1 by omega)
    exact mem_insert_of_mem (mem_image.mpr
      ⟨i,mem_used.mpr ⟨A,ha,singleton_subset_iff.mp hA⟩,rfl⟩)
  have h1 := (card_le_card hs).trans (card_union_le _ _)
  have h2 : D.card ≤ (usedPoints P).card := card_image_le
  have h3 := card_insert_le (∅ : Finset α) D
  apply le_antisymm (card_le_card_shatterer _)
  unfold P at *
  omega

theorem degree_constraint (hac : IsAC F) (hv : F.vcDim ≤ 2) (hl : Large 2 F)
    (hgap : (shadow 2 F).card ≤ F.card+1) (hz : Universal F z)
    (hw : w ∈ nbr z F) (hn : ¬ Complete F (common z w F))
    (ha : a ∈ nbr z F) (haw : a ≠ w) (hne : w ∉ nbr a F) :
    (F.memberSubfamily a).card ≤ (nbr a F).card := by
  have he := member_extremal (near_extremal_cut hac hv hl hgap hz hw hn) a
  rw [member_cut hne (mem_nbr.mp ha).1 haw] at he
  have hvc := cube_chain he (no_long_chain (link_ac hac a) z)
  have hle := singleton_bound hvc
  rw [ac_project (link_ac hac a),project_support,link_support] at hle
  have hz' := card_erase_add_one (nbr_symm.mp ha)
  omega

theorem near_graph_obstruction (hac : IsAC F) (hv : F.vcDim ≤ 2) (hl : Large 2 F)
    (hgap : (shadow 2 F).card ≤ F.card+1) (hz : Universal F z)
    (hcount : 3 ≤ (nbr z F).card) :
    ∃ a ∈ nbr z F, ∀ w ∈ nbr z F, a ≠ w → w ∉ nbr a F → Complete F (common z w F) := by
  obtain ⟨a,ha,haz,hgt⟩ := high_degree hl hgap hcount
  have ha' := hz a ha haz
  refine ⟨a,ha',?_⟩
  intro w hw haw hne
  by_contra hn
  exact hgt.not_ge (degree_constraint hac hv hl hgap hz hw hn ha' haw hne)

end VCShadow.Sections
#print axioms VCShadow.Sections.near_graph_obstruction
