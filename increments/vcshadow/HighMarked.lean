import HighSets

/-!
# Pair marks with a charge for higher shattered sets

The proof follows the projection and double-section argument of
Zhao and Ge, Appendix A, with separate high terms on the two sides.
-/
namespace VCShadow.High
open Finset Sections
variable {α : Type*} [DecidableEq α] {F : Finset (Finset α)}
    {x : α} {U : Finset α}

theorem one_avoiding (hac : IsAC F) (hx : x ∈ usedPoints F) :
    F.card ≤ (usedPoints F).card + (high 1 (project x F)).card := by
  have he := one_pajor (project x F)
  rw [ac_project hac,project_support] at he
  have := card_erase_add_one hx
  omega

theorem one_with_high (hac : IsAC F) (hl : ∀ A ∈ F, A.Nonempty) :
    F.card ≤ (usedPoints F).card + (high 1 F).card := by
  rcases F.eq_empty_or_nonempty with rfl | ⟨A,ha⟩
  · simp
  obtain ⟨x,hx⟩ := hl _ ha
  have h1 := one_avoiding hac (in_used ha hx)
  have hs := high_split x 0 F
  rw [show 0+1 = 1 by rfl] at hs
  omega

theorem high_double (h : Marked F U) (hx : x ∉ U) :
    (double x F).card ≤ (U ∩ nbr x F).card + (high 1 (double x F)).card := by
  have hac : IsAC (double x F) := by
    intro A ha B hb hs
    obtain ⟨hxa,_,ha'⟩ := mem_double.mp ha
    obtain ⟨hxb,_,hb'⟩ := mem_double.mp hb
    have he := (h x hx).2 _ ha' (mem_insert_self _ _) _ hb' (mem_insert_self _ _)
      (insert_subset_insert x hs)
    simpa [erase_insert hxa,erase_insert hxb] using congrArg (fun V => V.erase x) he
  have hne (A : Finset α) (ha : A ∈ double x F) : A.Nonempty := by
    obtain ⟨hn,_,hi⟩ := mem_double.mp ha
    have hle := (h x hx).1 _ hi (mem_insert_self _ _)
    rw [card_insert_of_notMem hn] at hle
    exact card_pos.mp (by omega)
  refine (one_with_high hac hne).trans (Nat.add_le_add_right (card_le_card ?_) _)
  intro y hy
  obtain ⟨A,hA,hya⟩ := mem_used.mp hy
  obtain ⟨hxa,ha,hi⟩ := mem_double.mp hA
  refine mem_inter.mpr ⟨?_,mem_nbr.mpr ⟨fun he => hxa (he ▸ hya),insert x A,hi,
    mem_insert_self _ _,mem_insert_of_mem hya⟩⟩
  by_contra hn
  have he := (h y hn).2 _ ha hya _ hi (mem_insert_of_mem hya) (subset_insert _ _)
  exact hxa (he.symm ▸ mem_insert_self _ _)

theorem high_marked (h : Marked F U) :
    F.card ≤ 1 + U.card + (shadow 2 F).card + (high 2 F).card := by
  generalize hn : (usedPoints F).card = n
  induction n using Nat.strong_induction_on generalizing F U with
  | h n ih =>
    by_cases hs : usedPoints F ⊆ U
    · have := two_pajor F
      have := card_le_card hs
      omega
    obtain ⟨x,hx⟩ := sdiff_nonempty.mpr hs
    obtain ⟨hxF,hxu⟩ := mem_sdiff.mp hx
    have hlt : (usedPoints (project x F)).card < n := by
      rw [project_support]
      have := card_erase_add_one hxF
      omega
    have h1 := ih _ hlt (h.project x) rfl
    have h2 := high_double h hxu
    have hh := high_split x 1 F
    rw [show 1+1 = 2 by rfl] at hh
    have h3 := card_union_add_card_inter U (nbr x F)
    have h4 := Sections.pair_count x F
    have h5 := section_count x F
    omega

end VCShadow.High
#print axioms VCShadow.High.one_with_high
#print axioms VCShadow.High.high_marked
