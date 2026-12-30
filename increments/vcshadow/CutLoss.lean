import CutCorrection

/-!
# Reindexing lost faces by their full incidence sets

A face T avoiding x is lost exactly when each member covering T
is removed from that cut. Containment in just one removed row
does not suffice.
-/
namespace VCShadow.Descent
open Finset Sections
variable {α : Type*} [DecidableEq α] {F G : Finset (Finset α)}
    {x : α} {T A B : Finset α} {d : ℕ}

noncomputable def rejected (G : Finset (Finset α)) (B : Finset α) :=
  if B ∈ G then arrivals G B else B ∪ arrivals G B

open Classical in
noncomputable def lostAt (F G : Finset (Finset α)) (T : Finset α) :=
  ((usedPoints F) \ T).filter fun x => ∀ B ∈ F, T ⊆ B → x ∈ rejected G B

theorem reject_pos (hx : x ∈ A) : x ∈ rejected G A ↔ A ∉ G := by
  have hn : x ∉ arrivals G A := by
    intro hh
    obtain ⟨B,_,he⟩ := in_arrivals.mp hh
    exact (mem_sdiff.mp (he.symm.subset (mem_singleton_self _))).2 hx
  unfold rejected
  split <;> simp_all

theorem reject_neg (hx : x ∉ A) : x ∈ rejected G A ↔ x ∈ arrivals G A := by
  unfold rejected
  split <;> simp [hx]

theorem cover_iff (hg : G ⊆ F) (hn : x ∉ T) :
    (∃ U ∈ kept F x (G.memberSubfamily x), T ⊆ U) ↔
      ∃ A ∈ F, T ⊆ A ∧ x ∉ rejected G A := by
  rw [kept,arrival_neighbors]
  constructor
  · rintro ⟨U,hu,ht⟩
    rcases mem_union.mp hu with h | h
    · obtain ⟨hi,_⟩ := mem_memberSubfamily.mp h
      exact ⟨_,hg hi,ht.trans (subset_insert _ _),
        fun he => (reject_pos (mem_insert_self _ _)).mp he hi⟩
    obtain ⟨hU,hno⟩ := mem_sdiff.mp h
    obtain ⟨hf,hx⟩ := mem_nonMemberSubfamily.mp hU
    exact ⟨U,hf,ht,fun hh => hno (mem_filter.mpr ⟨hf,(reject_neg hx).mp hh⟩)⟩
  rintro ⟨U,hu,ht,hh⟩
  by_cases hx : x ∈ U
  · have hf : U ∈ G := by_contradiction fun h => hh ((reject_pos hx).mpr h)
    exact ⟨U.erase x,mem_union_left _ (mem_memberSubfamily.mpr
      ⟨by rwa [insert_erase hx],notMem_erase _ _⟩),subset_erase.mpr ⟨ht,hn⟩⟩
  exact ⟨U,mem_union_right _ (mem_sdiff.mpr ⟨mem_nonMemberSubfamily.mpr ⟨hu,hx⟩,
    fun h => hh ((reject_neg hx).mpr (mem_filter.mp h).2)⟩),ht⟩

theorem lost_iff (hg : G ⊆ F) (hx : x ∈ usedPoints F) :
    T ∈ uncovered d F x (G.memberSubfamily x) ↔
      T ∈ shadow d F ∧ x ∈ lostAt F G T := by
  classical
  rw [uncovered,shadow_after_project,mem_sdiff,mem_nonMemberSubfamily,
    lostAt,mem_filter,mem_sdiff]
  constructor
  · rintro ⟨⟨ht,hn⟩,hno⟩
    refine ⟨ht,⟨hx,hn⟩,?_⟩
    intro B hb htb
    by_contra h
    exact hno (mem_shadow.mpr ⟨(mem_shadow.mp ht).1,
      (cover_iff hg hn).mpr ⟨B,hb,htb,h⟩⟩)
  rintro ⟨ht,⟨_,hn⟩,hh⟩
  refine ⟨⟨ht,hn⟩,?_⟩
  intro hc
  obtain ⟨B,hb,htb,hno⟩ := (cover_iff hg hn).mp (mem_shadow.mp hc).2
  exact hno (hh B hb htb)

theorem lost_sum (d : ℕ) (hg : G ⊆ F) :
    (∑ x ∈ usedPoints F, (uncovered d F x (G.memberSubfamily x)).card) =
      ∑ T ∈ shadow d F, (lostAt F G T).card := by
  classical
  have he (x : α) (hx : x ∈ usedPoints F) :
      uncovered d F x (G.memberSubfamily x) =
        (shadow d F).filter fun T => x ∈ lostAt F G T := by
    ext T
    rw [lost_iff hg hx,mem_filter]
  rw [sum_congr rfl (fun x hx => congrArg card (he x hx))]
  simp_rw [card_filter]
  rw [sum_comm]
  refine sum_congr rfl ?_
  intro T _
  rw [← card_filter]
  apply congrArg card
  ext x
  rw [mem_filter]
  exact and_iff_right_of_imp fun hx => (mem_sdiff.mp (mem_filter.mp hx).1).1

end VCShadow.Descent
#print axioms VCShadow.Descent.lost_iff
#print axioms VCShadow.Descent.lost_sum
