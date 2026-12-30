import MarkedFaces

/-!
# Counting the shattered sets above a specified order

We keep the high-order terms in the section argument of Appendix A
of Zhao and Ge, arXiv:2611.24505. Projected terms use no deleted
coordinate, and terms from the double section use that coordinate.
-/
namespace VCShadow.High
open Finset Sections
variable {α : Type*} [DecidableEq α] {F G : Finset (Finset α)}
    {S T : Finset α} {d : ℕ} {x : α}

def high (d : ℕ) (F : Finset (Finset α)) :=
  F.shatterer.filter fun S => d < S.card

theorem mem_high : S ∈ high d F ↔ F.Shatters S ∧ d < S.card := by
  rw [high,mem_filter,mem_shatterer]

theorem high_avoids (hs : S ∈ high d (project x F)) :
    S ∈ high d F ∧ x ∉ S := by
  obtain ⟨hsh,hc⟩ := mem_high.mp hs
  obtain ⟨A,ha,hsa⟩ := hsh.exists_superset
  have hn : x ∉ S := fun h => (mem_project.mp ha).1 (hsa h)
  refine ⟨mem_high.mpr ⟨?_,hc⟩,hn⟩
  intro T ht
  obtain ⟨U,hu,he⟩ := hsh ht
  rcases (mem_project.mp hu).2 with h | h
  · exact ⟨U,h,he⟩
  exact ⟨insert x U,h,(inter_insert_of_notMem hn).trans he⟩

theorem high_sub (x : α) (d : ℕ) (F : Finset (Finset α)) :
    high d (project x F) ⊆ (high d F).nonMemberSubfamily x :=
  fun _ hs => mem_nonMemberSubfamily.mpr (high_avoids hs)

theorem high_mono (hs : F ⊆ G) : high d F ⊆ high d G := by
  intro S h
  obtain ⟨hh,hc⟩ := mem_high.mp h
  refine mem_high.mpr ⟨?_,hc⟩
  intro T ht
  obtain ⟨A,ha,he⟩ := hh ht
  exact ⟨A,hs ha,he⟩

theorem high_lift (x : α) (d : ℕ) (F : Finset (Finset α)) :
    high d (double x F) ⊆ (high (d+1) F).memberSubfamily x := by
  intro S hs
  obtain ⟨hsh,hc⟩ := mem_high.mp hs
  obtain ⟨B,hb,hsB⟩ := hsh.exists_superset
  have hn : x ∉ S := fun h => (mem_double.mp hb).1 (hsB h)
  refine mem_memberSubfamily.mpr ⟨mem_high.mpr ⟨?_,by rw [card_insert_of_notMem hn];omega⟩,hn⟩
  intro T ht
  obtain ⟨A,ha,he⟩ := hsh (subset_insert_iff.mp ht)
  obtain ⟨hxa,haf,hif⟩ := mem_double.mp ha
  by_cases hx : x ∈ T
  · exact ⟨insert x A,hif,by rw [← insert_inter_distrib,he,insert_erase hx]⟩
  exact ⟨A,haf,by rw [insert_inter_of_notMem hxa,he,erase_eq_self.mpr hx]⟩

theorem high_split (x : α) (d : ℕ) (F : Finset (Finset α)) :
    (high (d+1) (project x F)).card + (high d (double x F)).card ≤ (high (d+1) F).card := by
  have := card_memberSubfamily_add_card_nonMemberSubfamily x (high (d+1) F)
  have := card_le_card (high_sub x (d+1) F)
  have := card_le_card (high_lift x d F)
  omega

theorem split_pajor (d : ℕ) (F : Finset (Finset α)) :
    F.card ≤ (lowFaces d F).card + (high d F).card := by
  have hs : F.shatterer ⊆ lowFaces d F ∪ high d F := by
    intro T ht
    have he := mem_shatterer.mp ht
    rcases le_or_gt T.card d with h | h
    · exact mem_union_left _ (low_iff.mpr ⟨h,he.exists_superset⟩)
    exact mem_union_right _ (mem_high.mpr ⟨he,h⟩)
  exact (card_le_card_shatterer F).trans ((card_le_card hs).trans (card_union_le _ _))

theorem zero_pajor (F : Finset (Finset α)) :
    F.card ≤ 1 + (high 0 F).card := by
  have h : lowFaces 0 F ⊆ {∅} := fun _ ht =>
    mem_singleton.mpr (card_eq_zero.mp (Nat.eq_zero_of_le_zero (low_iff.mp ht).1))
  have := split_pajor 0 F
  have hle := card_le_card h
  rw [card_singleton] at hle
  omega

theorem one_pajor (F : Finset (Finset α)) :
    F.card ≤ 1 + (usedPoints F).card + (high 1 F).card := by
  have h : lowFaces 1 F ⊆ insert ∅ (shadow 1 F) := by
    intro S ht
    obtain ⟨hc,hh⟩ := low_iff.mp ht
    rcases S.eq_empty_or_nonempty with rfl | hn
    · exact mem_insert_self _ _
    have := card_pos.mpr hn
    exact mem_insert_of_mem (mem_shadow.mpr ⟨by omega,hh⟩)
  have hh := (card_le_card h).trans (card_insert_le _ _)
  rw [singletons] at hh
  have := split_pajor 1 F
  omega

theorem two_pajor (F : Finset (Finset α)) :
    F.card ≤ 1 + (usedPoints F).card + (shadow 2 F).card + (high 2 F).card := by
  have h : lowFaces 2 F ⊆ insert ∅ (shadow 1 F ∪ shadow 2 F) := by
    intro S ht
    obtain ⟨hc,hh⟩ := low_iff.mp ht
    rcases S.eq_empty_or_nonempty with rfl | hn
    · exact mem_insert_self _ _
    apply mem_insert_of_mem
    have := card_pos.mpr hn
    by_cases h1 : S.card = 1
    · exact mem_union_left _ (mem_shadow.mpr ⟨h1,hh⟩)
    exact mem_union_right _ (mem_shadow.mpr ⟨by omega,hh⟩)
  have hh := (card_le_card h).trans (card_insert_le _ _)
  have he := card_union_le (shadow 1 F) (shadow 2 F)
  rw [singletons] at he
  have := split_pajor 2 F
  omega

end VCShadow.High
#print axioms VCShadow.High.high_split
#print axioms VCShadow.High.two_pajor
