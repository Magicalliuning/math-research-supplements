import PairClassification

/-!
# A degree obstruction for a VC-two family one below its shadow

Fix an edge zw. If its common neighborhood is not a clique, the one
available unit is spent on the double section. When z is universal on the
support, this makes the projection extremal and constrains every nonneighbor
of w. This module uses no finite search.
-/
namespace VCShadow.Sections
open Finset
variable {α : Type*} [DecidableEq α] {F : Finset (Finset α)}
  {x y z w a : α} {T : Finset α}

theorem member_extremal (h : F.card = F.shatterer.card) (x : α) :
    (F.memberSubfamily x).card = (F.memberSubfamily x).shatterer.card := by
  let U := (F.memberSubfamily x).shatterer
  let V := (F.nonMemberSubfamily x).shatterer
  have hn (S : Finset α) (hs : S ∈ U ∪ V) : x ∉ S := by
    rcases mem_union.mp hs with hu | hv
    · obtain ⟨A,ha,hsa⟩ := (mem_shatterer.mp hu).exists_superset
      exact fun hi => (mem_memberSubfamily.mp ha).2 (hsa hi)
    · obtain ⟨A,ha,hsa⟩ := (mem_shatterer.mp hv).exists_superset
      exact fun hi => (mem_nonMemberSubfamily.mp ha).2 (hsa hi)
  let W := (U ∩ V).image (insert x)
  have hW : W.card = (U ∩ V).card := by
    apply card_image_of_injOn
    intro A ha B hb he
    have hxA := hn A (mem_union_left _ (mem_inter.mp ha).1)
    have hxB := hn B (mem_union_left _ (mem_inter.mp hb).1)
    simpa [erase_insert hxA,erase_insert hxB] using congrArg (fun R => R.erase x) he
  have hdis : Disjoint (U ∪ V) W := by
    refine disjoint_left.mpr ?_
    intro S hs hw
    obtain ⟨A,_,rfl⟩ := mem_image.mp hw
    exact hn _ hs (mem_insert_self _ _)
  have hsub : (U ∪ V) ∪ W ⊆ F.shatterer := by
    intro S hs
    apply mem_shatterer.mpr
    rcases mem_union.mp hs with hu | hw
    · have hnx := hn S hu
      rcases mem_union.mp hu with h1 | h2
      · intro P hp
        obtain ⟨B,hb,he⟩ := mem_shatterer.mp h1 hp
        exact ⟨_,(mem_memberSubfamily.mp hb).1,(inter_insert_of_notMem hnx).trans he⟩
      · exact (mem_shatterer.mp h2).mono_left (fun _ hh => (mem_nonMemberSubfamily.mp hh).1)
    · obtain ⟨R,hr,rfl⟩ := mem_image.mp hw
      obtain ⟨hr1,hr2⟩ := mem_inter.mp hr
      intro P hp
      by_cases hx : x ∈ P
      · obtain ⟨B,hb,he⟩ := mem_shatterer.mp hr1 (subset_insert_iff.mp hp)
        exact ⟨_,(mem_memberSubfamily.mp hb).1,by rw [← insert_inter_distrib,he,insert_erase hx]⟩
      · obtain ⟨B,hb,he⟩ := mem_shatterer.mp hr2 (subset_insert_iff.mp hp)
        obtain ⟨hB,hxB⟩ := mem_nonMemberSubfamily.mp hb
        exact ⟨_,hB,by rw [insert_inter_of_notMem hxB,he,erase_eq_self.mpr hx]⟩
  have hle := card_le_card hsub
  rw [card_union_of_disjoint hdis,hW,card_union_add_card_inter] at hle
  have h1 : (F.memberSubfamily x).card ≤ U.card := card_le_card_shatterer _
  have h2 : (F.nonMemberSubfamily x).card ≤ V.card := card_le_card_shatterer _
  have := card_memberSubfamily_add_card_nonMemberSubfamily x F
  change _ = U.card
  omega

theorem cube_chain (h : F.card = F.shatterer.card)
    (hc : ∀ A ∈ F, ∀ B ∈ F, ∀ C ∈ F, A ⊂ B → B ⊂ C → False) :
    F.vcDim ≤ 1 := by
  apply vc_iff.mpr
  intro S hs
  by_contra! hn
  obtain ⟨T,_,ht,htc⟩ := exists_subsuperset_card_eq (empty_subset S) (by simp) hn
  obtain ⟨A,hdis,ha⟩ := extremal_strong h (hs.mono_right ht)
  obtain ⟨i,j,hne,rfl⟩ := card_eq_two.mp htc
  have hi : i ∉ A := fun h => disjoint_left.mp hdis h (mem_insert_self _ _)
  have hj : j ∉ A := fun h => disjoint_left.mp hdis h (mem_insert_of_mem (mem_singleton_self _))
  have hA := ha ∅ (empty_subset _)
  rw [union_empty] at hA
  have hB := ha {i} (singleton_subset_iff.mpr (mem_insert_self _ _))
  refine hc A hA _ hB _ (ha _ Subset.rfl) ⟨subset_union_left,?_⟩
    ⟨union_subset_union Subset.rfl (singleton_subset_iff.mpr (mem_insert_self _ _)),?_⟩
  · exact fun hh => hi (hh (mem_union_right _ (mem_singleton_self _)))
  · intro hh
    have hmem := hh (mem_union_right _ (mem_insert_of_mem (mem_singleton_self _)))
    simp [hj,hne.symm] at hmem

theorem no_long_chain (hac : IsAC F) (z : α) :
    ∀ A ∈ project z F, ∀ B ∈ project z F, ∀ C ∈ project z F, A ⊂ B → B ⊂ C → False := by
  intro A ha B hb C hc h1 h2
  have help (U V : Finset α) (hu : U ∈ F) (hv : V ∈ project z F) (hs : U ⊂ V) : False := by
    rcases (mem_project.mp hv).2 with h | h
    · exact hs.2 ((hac U hu _ h hs.1) ▸ Subset.rfl)
    have he := hac U hu _ h (hs.1.trans (subset_insert _ _))
    exact hs.2 (he.symm ▸ subset_insert _ _)
  have hA := (mem_project.mp ha).2.resolve_left (fun h => help _ _ h hb h1)
  have hB := (mem_project.mp hb).2.resolve_left (fun h => help _ _ h hc h2)
  have he := hac _ hA _ hB (insert_subset_insert _ h1.1)
  have he' : A = B := by
    simpa [erase_insert (mem_project.mp ha).1,erase_insert (mem_project.mp hb).1] using
      congrArg (fun U => U.erase z) he
  exact h1.2 (he' ▸ Subset.rfl)

theorem member_cut (hn : w ∉ nbr a F) (haz : a ≠ z) (haw : a ≠ w) :
    (cut z w F).memberSubfamily a = project z (F.memberSubfamily a) := by
  ext T
  rw [mem_memberSubfamily,cut,mem_project,mem_project]
  simp only [mem_memberSubfamily,mem_project,mem_insert]
  have hno {A : Finset α} (ha : a ∈ A) (hw : w ∈ A) : A ∉ F :=
    fun hh => hn (mem_nbr.mpr ⟨haw.symm,A,hh,ha,hw⟩)
  have h1 : insert w (insert a T) ∉ F :=
    hno (mem_insert_of_mem (mem_insert_self _ _)) (mem_insert_self _ _)
  have h2 : insert z (insert w (insert a T)) ∉ F :=
    hno (mem_insert_of_mem (mem_insert_of_mem (mem_insert_self _ _))) (mem_insert_of_mem (mem_insert_self _ _))
  have h3 : T ∈ F.memberSubfamily a → w ∉ T := by
    intro ht hw
    exact hno (mem_insert_self _ _) (mem_insert_of_mem hw) (mem_memberSubfamily.mp ht).1
  have h4 : insert z T ∈ F.memberSubfamily a → w ∉ T := by
    intro ht hw
    exact hno (mem_insert_self _ _) (mem_insert_of_mem (mem_insert_of_mem hw))
      (mem_memberSubfamily.mp ht).1
  rw [mem_memberSubfamily] at h3 h4
  rw [insert_comm z a T]
  simp only [mem_insert] at h4
  grind

end VCShadow.Sections
