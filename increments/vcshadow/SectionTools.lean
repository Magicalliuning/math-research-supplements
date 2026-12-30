import Residual

/-!
# Sections for the low dimensions in Zhao and Ge, Appendix A

This file uses the Mathlib sections and Pajor inequality. The projected
double section loses one unit of VC dimension at every rank.
-/
namespace VCShadow.Sections
open Finset
variable {α : Type*} [DecidableEq α] {F : Finset (Finset α)}
  {S R : Finset α} {d : ℕ} {x y : α}

def project (x : α) (F : Finset (Finset α)) := F.image fun A => A.erase x
def double (x : α) (F : Finset (Finset α)) :=
  F.memberSubfamily x ∩ F.nonMemberSubfamily x

theorem mem_project : S ∈ project x F ↔ x ∉ S ∧ (S ∈ F ∨ insert x S ∈ F) := by
  rw [project,← memberSubfamily_union_nonMemberSubfamily,mem_union,mem_memberSubfamily,
    mem_nonMemberSubfamily]
  tauto

theorem mem_double : S ∈ double x F ↔ x ∉ S ∧ S ∈ F ∧ insert x S ∈ F := by
  rw [double,mem_inter,mem_memberSubfamily,mem_nonMemberSubfamily]
  tauto

theorem section_count (x : α) (F : Finset (Finset α)) :
    (project x F).card + (double x F).card = F.card := by
  rw [project,double,← memberSubfamily_union_nonMemberSubfamily,card_union_add_card_inter,
    card_memberSubfamily_add_card_nonMemberSubfamily]

theorem ac_project (hac : IsAC F) (x : α) : (project x F).card = F.card := by
  have hd : double x F = ∅ := by
    refine eq_empty_of_forall_notMem ?_
    intro A ha
    obtain ⟨hn,ha',hb⟩ := mem_double.mp ha
    exact hn ((hac _ ha' _ hb (subset_insert _ _)).symm ▸ mem_insert_self _ _)
  simpa [hd] using section_count x F

theorem project_vc (hv : F.vcDim ≤ d) (x : α) : (project x F).vcDim ≤ d := by
  apply vc_iff.mpr
  intro S hsh
  obtain ⟨B,hb,hs⟩ := hsh.exists_superset
  have hn : x ∉ S := fun h => (mem_project.mp hb).1 (hs h)
  apply vc_iff.mp hv
  intro T ht
  obtain ⟨A,hA,he⟩ := hsh ht
  rcases (mem_project.mp hA).2 with h | h
  · exact ⟨A,h,he⟩
  · exact ⟨insert x A,h,(inter_insert_of_notMem hn).trans he⟩

theorem double_vc (hv : F.vcDim ≤ d+1) (x : α) : (double x F).vcDim ≤ d := by
  apply vc_iff.mpr
  intro S hsh
  obtain ⟨B,hb,hs⟩ := hsh.exists_superset
  have hn : x ∉ S := fun h => (mem_double.mp hb).1 (hs h)
  have H : F.Shatters (insert x S) := by
    intro T ht
    obtain ⟨A,hA,he⟩ := hsh (subset_insert_iff.mp ht)
    obtain ⟨hxa,haf,hif⟩ := mem_double.mp hA
    by_cases hx : x ∈ T
    · exact ⟨insert x A,hif,by rw [← insert_inter_distrib,he,insert_erase hx]⟩
    · exact ⟨A,haf,by rw [insert_inter_of_notMem hxa,he,erase_eq_self.mpr hx]⟩
  have hle := H.card_le_vcDim.trans hv
  rw [card_insert_of_notMem hn] at hle
  omega

theorem mem_used : x ∈ usedPoints F ↔ ∃ A ∈ F, x ∈ A := by
  simp [usedPoints]

theorem project_support (x : α) (F : Finset (Finset α)) :
    usedPoints (project x F) = (usedPoints F).erase x := by
  ext i
  simp only [mem_used,project,exists_mem_image,mem_erase]
  grind

theorem singleton_bound (hv : F.vcDim ≤ 1) :
    F.card ≤ 1 + (usedPoints F).card := by
  let D := (usedPoints F).image fun i => ({i} : Finset α)
  have hs : F.shatterer ⊆ insert ∅ D := by
    intro S hs
    have h := mem_shatterer.mp hs
    have hc := h.card_le_vcDim.trans hv
    rcases S.eq_empty_or_nonempty with rfl | hne
    · exact mem_insert_self _ _
    have := card_pos.mpr hne
    obtain ⟨i,rfl⟩ := card_eq_one.mp (show S.card = 1 by omega)
    obtain ⟨A,ha,hA⟩ := h.exists_superset
    exact mem_insert_of_mem (mem_image.mpr
      ⟨i,mem_used.mpr ⟨A,ha,singleton_subset_iff.mp hA⟩,rfl⟩)
  have h1 := (card_le_card_shatterer F).trans (card_le_card hs)
  have h2 : D.card ≤ (usedPoints F).card := card_image_le
  have h3 := card_insert_le (∅ : Finset α) D
  omega

theorem one_bound (hac : IsAC F) (hv : F.vcDim ≤ 1) (hl : ∀ A ∈ F, A.Nonempty) :
    F.card ≤ (usedPoints F).card := by
  rcases F.eq_empty_or_nonempty with rfl | ⟨A,ha⟩
  · simp
  obtain ⟨x,hx⟩ := hl _ ha
  have h := singleton_bound (project_vc hv x)
  rw [ac_project hac,project_support] at h
  have := card_erase_add_one (mem_used.mpr ⟨A,ha,hx⟩)
  omega

theorem pair_pajor (hv : F.vcDim ≤ 2) :
    F.card ≤ 1 + (usedPoints F).card + (shadow 2 F).card := by
  let D := (usedPoints F).image fun i => ({i} : Finset α)
  have hs : F.shatterer ⊆ insert ∅ D ∪ shadow 2 F := by
    intro S hs
    have h := mem_shatterer.mp hs
    have hc := h.card_le_vcDim.trans hv
    obtain ⟨A,ha,hA⟩ := h.exists_superset
    rcases hc.eq_or_lt with he | he
    · exact mem_union_right _ (mem_shadow.mpr ⟨he,A,ha,hA⟩)
    apply mem_union_left
    rcases S.eq_empty_or_nonempty with rfl | hne
    · exact mem_insert_self _ _
    have := card_pos.mpr hne
    obtain ⟨i,rfl⟩ := card_eq_one.mp (show S.card = 1 by omega)
    exact mem_insert_of_mem (mem_image.mpr
      ⟨i,mem_used.mpr ⟨A,ha,singleton_subset_iff.mp hA⟩,rfl⟩)
  have h1 := ((card_le_card_shatterer F).trans (card_le_card hs)).trans (card_union_le _ _)
  have h2 : D.card ≤ (usedPoints F).card := card_image_le
  have h3 := card_insert_le (∅ : Finset α) D
  omega

end VCShadow.Sections
