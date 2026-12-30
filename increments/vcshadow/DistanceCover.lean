import LinearTripleShadow

/-!
# Distance two in the complement of a near-extremal pair graph

A dominating edge with noncomplete common neighborhood bounds
the number of original members incident to any one-sided neighbor.
-/
namespace VCShadow.Sections
open Finset
variable {α : Type*} [DecidableEq α] {F : Finset (Finset α)} {U : Finset α}
  {a b z w : α} {m : ℕ}

section
variable [Fintype α]

theorem dominating_cut (hac : IsAC F) (hv : F.vcDim ≤ 2) (hl : Large 2 F)
    (hgap : (shadow 2 F).card ≤ F.card+1) (hz : ∀ i ∈ usedPoints F, i ≠ z → i ≠ w → i ∈ nbr z F ∨ i ∈ nbr w F)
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
      rcases hz i hu hiz hiw with h | h
      · exact mem_union_left _ (mem_erase.mpr ⟨hiw,h⟩)
      · exact mem_union_right _ (mem_erase.mpr ⟨hiz,h⟩)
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

theorem dominating_degree (hac : IsAC F) (hv : F.vcDim ≤ 2) (hl : Large 2 F)
    (hgap : (shadow 2 F).card ≤ F.card+1) (hz : ∀ i ∈ usedPoints F, i ≠ z → i ≠ w → i ∈ nbr z F ∨ i ∈ nbr w F)
    (hw : w ∈ nbr z F) (hn : ¬ Complete F (common z w F))
    (ha : a ∈ nbr z F) (haw : a ≠ w) (hne : w ∉ nbr a F) :
    (F.memberSubfamily a).card ≤ (nbr a F).card := by
  have he := member_extremal (dominating_cut hac hv hl hgap hz hw hn) a
  rw [member_cut hne (mem_nbr.mp ha).1 haw] at he
  have hvc := cube_chain he (no_long_chain (link_ac hac a) z)
  have hle := singleton_bound hvc
  rw [ac_project (link_ac hac a),project_support,link_support] at hle
  have hz' := card_erase_add_one (nbr_symm.mp ha)
  omega

end

/-- Nonneighbors, excluding the point itself. -/
def misses (F : Finset (Finset α)) (U : Finset α) (a : α) :=
  U \ insert a (nbr a F)

theorem mem_misses : b ∈ misses F U a ↔ b ∈ U ∧ b ≠ a ∧ b ∉ nbr a F := by
  simp [misses]

theorem misses_rev (ha : a ∈ U) (hb : b ∈ misses F U a) : a ∈ misses F U b := by
  obtain ⟨_,hn,hh⟩ := mem_misses.mp hb
  exact mem_misses.mpr ⟨ha,hn.symm,fun h => hh (nbr_symm.mp h)⟩

def ball (F : Finset (Finset α)) (U : Finset α) (a : α) :=
  insert a ((misses F U a).biUnion fun b => insert b ((misses F U b).erase a))

theorem ball_hit (hb : b ∈ misses F U a) : b ∈ ball F U a :=
  mem_insert_of_mem (mem_biUnion.mpr ⟨b,hb,mem_insert_self _ _⟩)

theorem ball_two (hb : b ∈ misses F U a) (hc : z ∈ misses F U b) : z ∈ ball F U a := by
  by_cases h : z = a
  · exact mem_insert.mpr (Or.inl h)
  · exact mem_insert_of_mem
      (mem_biUnion.mpr ⟨b,hb,mem_insert_of_mem (mem_erase.mpr ⟨h,hc⟩)⟩)

theorem ball_size (hm : ∀ i ∈ U, (misses F U i).card ≤ m) (ha : a ∈ U) :
    (ball F U a).card ≤ m*m+1 := by
  apply (card_insert_le _ _).trans
  apply Nat.add_le_add_right
  refine card_biUnion_le.trans ?_
  have hh (b : α) (hb : b ∈ misses F U a) : (insert b ((misses F U b).erase a)).card ≤ m :=
    (card_insert_le _ _).trans ((card_erase_add_one (misses_rev ha hb)).le.trans
      (hm b (mem_misses.mp hb).1))
  have hs := sum_le_sum hh
  rw [sum_const,smul_eq_mul] at hs
  exact hs.trans (Nat.mul_le_mul_right _ (hm _ ha))

theorem ball_dominates (hz : z ∈ U) (hn : z ∉ ball F U w)
    (i : α) (hi : i ∈ U) (hiz : i ≠ z) (hiw : i ≠ w) :
    i ∈ nbr z F ∨ i ∈ nbr w F := by
  by_cases hin : i ∈ nbr w F
  · exact Or.inr hin
  left
  by_contra h
  exact hn (ball_two (mem_misses.mpr ⟨hi,hiw,hin⟩)
    (mem_misses.mpr ⟨hz,hiz.symm,fun h' => h (nbr_symm.mp h')⟩))

theorem covered_by_two
    (hmiss : ∀ i ∈ U, i ≠ z → (misses F U i).Nonempty)
    (hc : Complete F (common b w F)) :
    U ⊆ insert z (ball F U b ∪ ball F U w) := by
  intro i hi
  by_cases hiz : i = z
  · exact mem_insert.mpr (Or.inl hiz)
  apply mem_insert_of_mem
  by_cases hn : i ∈ ball F U b ∪ ball F U w
  · exact hn
  exfalso
  have hi' (x : α) (hx : i ∉ ball F U x) : i ∈ nbr x F := by
    by_contra h
    have hne : i ≠ x := fun e => hx (mem_insert.mpr (Or.inl e))
    exact hx (ball_hit (mem_misses.mpr ⟨hi,hne,h⟩))
  have hib := hi' b (fun h => hn (mem_union_left _ h))
  have hiw := hi' w (fun h => hn (mem_union_right _ h))
  obtain ⟨j,hj⟩ := hmiss i hi hiz
  obtain ⟨hju,hji,hjne⟩ := mem_misses.mp hj
  have hj' (x : α) (hix : i ∈ nbr x F) (hni : i ∉ ball F U x) : j ∈ nbr x F := by
    by_contra h
    have hne : j ≠ x := fun e => hjne (e.symm ▸ nbr_symm.mp hix)
    exact hni (ball_two (mem_misses.mpr ⟨hju,hne,h⟩) (misses_rev hi hj))
  exact hjne (hc _ (mem_inter.mpr ⟨hib,hiw⟩) _
    (mem_inter.mpr ⟨hj' b hib (fun h => hn (mem_union_left _ h)),
      hj' w hiw (fun h => hn (mem_union_right _ h))⟩) hji)

end VCShadow.Sections
