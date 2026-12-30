import LocalPairLoad

/-! Forced variation and minimum codegrees in tight families. -/
namespace VCShadow.Sections
open Finset
variable {α : Type*} [DecidableEq α] {F G : Finset (Finset α)} {x y : α}
    {U : Finset α}

theorem link_rank {d : ℕ} (hl : Large (d+1) F) (x : α) : Large d (F.memberSubfamily x) := by
  intro A ha
  have := hl _ (mem_memberSubfamily.mp ha).1
  rw [card_insert_of_notMem (mem_memberSubfamily.mp ha).2] at this
  omega

theorem degree_four (hac : IsAC F) (hl : Large 1 F)
    (h : (usedPoints F).card < F.card) : 4 ≤ (usedPoints F).card := by
  by_contra! hlt
  exact h.not_ge (small_link hac hl (by omega)).1

theorem third_link (hne : x ≠ y) :
    usedPoints ((F.memberSubfamily x).memberSubfamily y) = thirds F x y := by
  ext i
  rw [mem_used,mem_thirds]
  constructor
  · rintro ⟨A,ha,hi⟩
    obtain ⟨hh,hy⟩ := mem_memberSubfamily.mp ha
    obtain ⟨hf,hx⟩ := mem_memberSubfamily.mp hh
    exact ⟨fun e => hx (mem_insert_of_mem (e ▸ hi)),fun e => hy (e ▸ hi),
      _,hf,mem_insert_self _ _,mem_insert_of_mem (mem_insert_self _ _),
      mem_insert_of_mem (mem_insert_of_mem hi)⟩
  rintro ⟨hix,hiy,A,ha,hx,hy,hi⟩
  exact ⟨(A.erase x).erase y,mem_memberSubfamily.mpr ⟨by
    rw [insert_erase (mem_erase.mpr ⟨hne.symm,hy⟩)]
    exact mem_memberSubfamily.mpr ⟨by rwa [insert_erase hx],notMem_erase _ _⟩,notMem_erase _ _⟩,
    mem_erase.mpr ⟨hiy,mem_erase.mpr ⟨hix,hi⟩⟩⟩

theorem tight_thirds_min (ht : Tight 3 F) (hac : IsAC F) (hl : Large 3 F)
    (hn : ∃ B ∈ F, x ∉ B ∨ y ∉ B) (hy : y ∈ nbr x F) :
    4 ≤ (thirds F x y).card := by
  have hbad := two_point_loss ht hn hy
  rw [← third_link (mem_nbr.mp hy).1.symm]
  exact degree_four (link_ac (link_ac hac x) y) (link_min (link_rank hl x) y)
    hbad

theorem tight_narrow_point (ht : Tight 3 F) (hac : IsAC F) (hl : Large 3 F)
    (hx : x ∈ usedPoints F) (hn : (F.nonMemberSubfamily x).Nonempty)
    (hU : nbr x F ⊆ U) (hu : U.card ≤ 6) :
    U.card = 6 ∧ varying (F.memberSubfamily x) = U := by
  let L := F.memberSubfamily x
  have ha : IsAC L := link_ac hac x
  have hr : Large 2 L := link_rank hl x
  have hs : usedPoints L ⊆ U := by unfold L;rw [link_support];exact hU
  have hbad : (shadow 2 L).card < L.card := point_loss ht hn hx
  have hc : 6 ≤ (usedPoints L).card := by
    by_contra! hh
    exact hbad.not_ge (five_pairs ha (fun A h => le_trans (by decide) (hr A h)) (by omega))
  have he := eq_of_subset_of_card_le hs (hu.trans hc)
  refine ⟨by have := card_le_card hs;omega,Subset.antisymm ((filter_subset _ _).trans hs) ?_⟩
  intro i hi
  have hiL : i ∈ usedPoints L := he.symm ▸ hi
  refine varying_iff.mpr ⟨mem_used.mp hiL,?_⟩
  by_contra! hall
  have hzero : L.nonMemberSubfamily i = ∅ := eq_empty_iff_forall_notMem.mpr fun A h =>
    (mem_nonMemberSubfamily.mp h).2 (hall A (mem_nonMemberSubfamily.mp h).1)
  have hcard := card_memberSubfamily_add_card_nonMemberSubfamily i L
  rw [hzero,card_empty] at hcard
  have hsize : (usedPoints (L.memberSubfamily i)).card ≤ 5 := by
    rw [link_support]
    have hs' : nbr i L ⊆ U.erase i := fun _ h =>
      mem_erase.mpr ⟨(mem_nbr.mp h).1,hs (mem_filter.mp h).1⟩
    have := card_erase_add_one hi
    exact (card_le_card hs').trans (by omega)
  have hle := five_pairs (link_ac ha i) (link_min hr i) hsize
  have hp : L.memberSubfamily i ⊆ project i L := fun _ h =>
    mem_project.mpr ⟨(mem_memberSubfamily.mp h).2,Or.inr (mem_memberSubfamily.mp h).1⟩
  have := hle.trans (card_le_card (shadow_mono hp))
  have := pair_count i L
  omega

theorem tight_two_dense_pairs (ht : Tight 3 F) (hac : IsAC F) (hl : Large 3 F)
    (hx : x ∈ usedPoints F) (hn : (F.nonMemberSubfamily x).Nonempty) :
    ∃ i j, j ∈ thirds F x i ∧ 5 ≤ (thirds F x i).card ∧ 5 ≤ (thirds F x j).card := by
  let L := F.memberSubfamily x
  have he (i : α) (hi : i ∈ usedPoints L) : nbr i L = thirds F x i := by
    have hix : i ≠ x := by
      obtain ⟨A,ha,hiA⟩ := mem_used.mp hi
      exact fun e => (mem_memberSubfamily.mp ha).2 (e ▸ hiA)
    rw [← link_support]
    exact third_link hix.symm
  by_contra h
  apply (point_loss ht hn hx).not_ge
  apply link_pairs_bound (link_ac hac x) (fun A ha => le_trans (by decide : 2 ≤ 3)
    (link_rank hl x A ha))
  intro i j hj
  have hiL := (mem_filter.mp (nbr_symm.mp hj)).1
  have hjL := (mem_filter.mp hj).1
  change j ∈ nbr i L at hj
  change (nbr i L).card ≤ 4 ∨ (nbr j L).card ≤ 4
  rw [he _ hiL,he _ hjL]
  by_contra! hh
  exact h ⟨i,j,he _ hiL ▸ hj,hh.1,hh.2⟩

end VCShadow.Sections
#print axioms VCShadow.Sections.tight_two_dense_pairs
#print axioms VCShadow.Sections.tight_thirds_min
#print axioms VCShadow.Sections.tight_narrow_point
