import HighMarked

/-!
# Shadow plus shattered sets, with a freely chosen excluded point

For orders 0, 1 and 2 no upper VC assumption is needed. The correction
term can discard every high shattered set containing a specified point.
-/
namespace VCShadow.High
open Finset Sections
variable {α : Type*} [DecidableEq α] {F : Finset (Finset α)}
    {x y : α} {r : ℕ}

theorem pair_edge (hac : IsAC F) (hl : Large 2 F) (hy : y ∈ nbr x F) :
    F.card ≤ (shadow 2 F).card + (high 2 (project x F)).card := by
  have h0 := section_count y (project x F)
  rw [ac_project hac] at h0
  have h1 := high_marked (cut_marked hac hl x y)
  have h2 := one_with_high (twins_ac hac x y) (fun _ ha =>
    card_pos.mp (lt_of_lt_of_le (by decide : 0 < 1+1) (twins_large hac hl x y _ ha)))
  have h3 := card_le_card (twins_support hac x y)
  have h4 := high_split y 1 (project x F)
  rw [show 1+1 = 2 by rfl] at h4
  rw [cut_count hy]
  unfold cut twins at *
  omega

theorem pair_avoiding (hac : IsAC F) (hl : Large 2 F) (hx : x ∈ usedPoints F) :
    F.card ≤ (shadow 2 F).card + (high 2 (project x F)).card := by
  obtain ⟨A,ha,hxa⟩ := mem_used.mp hx
  obtain ⟨y,hy⟩ := card_pos.mp (show 0 < (A.erase x).card by
    rw [card_erase_of_mem hxa];have := hl _ ha;omega)
  exact pair_edge hac hl (mem_nbr.mpr ⟨(mem_erase.mp hy).1,A,ha,hxa,(mem_erase.mp hy).2⟩)

theorem avoid_point (hr : r ≤ 2) (hac : IsAC F) (hl : Large r F) (hx : x ∈ usedPoints F) :
    F.card ≤ (shadow r F).card + (high r (project x F)).card := by
  have hc : r = 0 ∨ r = 1 ∨ r = 2 := by omega
  rcases hc with rfl | rfl | rfl
  · obtain ⟨A,ha,_⟩ := mem_used.mp hx
    have hh := zero_pajor (project x F)
    rw [ac_project hac] at hh
    have hp := card_pos.mpr (show (shadow 0 F).Nonempty from
      ⟨∅,mem_shadow.mpr ⟨card_empty,A,ha,empty_subset _⟩⟩)
    omega
  · rw [singletons]
    exact one_avoiding hac hx
  exact pair_avoiding hac hl hx

theorem avoid_subfamily (hr : r ≤ 2) (hac : IsAC F) (hl : Large r F) (hx : x ∈ usedPoints F) :
    F.card ≤ (shadow r F).card + ((high r F).nonMemberSubfamily x).card :=
  (avoid_point hr hac hl hx).trans (Nat.add_le_add_left (card_le_card (high_sub _ _ _)) _)

theorem corrected (hr : r ≤ 2) (hac : IsAC F) (hl : Large r F) :
    F.card ≤ (shadow r F).card + (high r F).card := by
  rcases F.eq_empty_or_nonempty with rfl | ⟨A,ha⟩
  · simp
  obtain ⟨i,hi⟩ := card_pos.mp (show 0 < A.card by have := hl _ ha;omega)
  have := avoid_subfamily hr hac hl (in_used ha hi)
  have := card_memberSubfamily_add_card_nonMemberSubfamily i (high r F)
  omega

theorem strict_high (hr : r ≤ 2) (hac : IsAC F) (hl : Large r F)
    (hn : (high r F).Nonempty) : F.card < (shadow r F).card + (high r F).card := by
  obtain ⟨S,hs⟩ := hn
  obtain ⟨hsh,hc⟩ := mem_high.mp hs
  obtain ⟨i,hi⟩ := card_pos.mp (show 0 < S.card by omega)
  obtain ⟨A,ha,hA⟩ := hsh.exists_superset
  have h1 := avoid_subfamily hr hac hl (in_used ha (hA hi))
  have h2 := card_memberSubfamily_add_card_nonMemberSubfamily i (high r F)
  have h3 := card_pos.mpr (show ((high r F).memberSubfamily i).Nonempty from
    ⟨S.erase i,mem_memberSubfamily.mpr ⟨by rwa [insert_erase hi],notMem_erase _ _⟩⟩)
  omega

theorem charge_avoiding (hr : r ≤ 2) (hac : IsAC F) (hl : Large r F)
    (hex : (shadow r F).card < F.card) (x : α) :
    ∃ S, F.Shatters S ∧ r < S.card ∧ x ∉ S := by
  have hn : (high r F).Nonempty := card_pos.mp (by have := corrected hr hac hl;omega)
  by_cases hx : x ∈ usedPoints F
  · have hle := avoid_subfamily hr hac hl hx
    obtain ⟨S,hs⟩ := card_pos.mp
      (show 0 < ((high r F).nonMemberSubfamily x).card by omega)
    obtain ⟨hm,hx'⟩ := mem_nonMemberSubfamily.mp hs
    exact ⟨S,(mem_high.mp hm).1,(mem_high.mp hm).2,hx'⟩
  obtain ⟨S,hs⟩ := hn
  obtain ⟨hh,hc⟩ := mem_high.mp hs
  obtain ⟨A,ha,hsA⟩ := hh.exists_superset
  exact ⟨S,hh,hc,fun hi => hx (in_used ha (hsA hi))⟩

end VCShadow.High
#print axioms VCShadow.High.avoid_point
#print axioms VCShadow.High.corrected
#print axioms VCShadow.High.strict_high
#print axioms VCShadow.High.charge_avoiding
