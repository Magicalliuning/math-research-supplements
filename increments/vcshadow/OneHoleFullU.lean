import FanNine

/-!
# A full-minus-one double section at a single-hole pair cannot cover the rest of the support

In dimension three, let `F` be a `Failure3` family and let `x, y` miss only the
single third point `z` (`missingLink F x y = {z}`). Let `U = (rest x y F).erase z`.
If `|U| ≥ 6` (i.e., `|usedPoints F| ≥ 9`) and `twins x y F` contains
`U.powersetCard (U.card - 2) \ {X}` for some `X` (in particular, if `twins x y F`
equals `U.powersetCard (U.card - 2)` or `U.powersetCard (U.card - 2) \ {X}`),
then every pair `{u1, u2} ⊆ U` already forms a triple in `shadow 3 F` with every
point of `{x, y} ∪ (U \ {u1, u2})`. Hence any member containing `z` meets `U` in
at most one point (by `all_pairs_miss`), forcing `|A| ≤ 3 < 4`, a contradiction.

For `d = 3, n = 10` (`|U| = 7`), this immediately kills the `|usedPoints (twins x y F)| = 7`
case for any 1-hole pair once `seven_gap_one_classify` is established.
-/
namespace VCShadow.Sections
open Finset
variable {α : Type*} [DecidableEq α] [Fintype α] {F : Finset (Finset α)}
  {x y z : α} {X : Finset α}

theorem one_hole_no_full_rest (h : Failure3 F)
    (hx : x ∈ usedPoints F) (hy : y ∈ usedPoints F) (hxy : x ≠ y)
    (hu : missingLink F x y = {z})
    (hge : 6 ≤ ((rest x y F).erase z).card)
    (hsub : ((rest x y F).erase z).powersetCard (((rest x y F).erase z).card - 2) \ {X} ⊆
      twins x y F) : False := by
  let U := (rest x y F).erase z
  let r := U.card - 2
  have hU_ge6 : 6 ≤ U.card := hge
  have hr4 : 4 ≤ r := by omega
  have hUeq : U.card = r + 2 := by omega
  have hz_mem := in_missing.mp (hu ▸ mem_singleton_self z)
  obtain ⟨hzQ, hzx, hzy, hhole⟩ := hz_mem
  obtain ⟨A, hAF, hzA⟩ := mem_used.mp hzQ
  have hall := all_pairs_miss h.nonempty h.ac h.vc h.large h.bad h.not_layer
  -- A contains at most one of x, y (since Hole F x y z).
  have hAxy : ¬ (x ∈ A ∧ y ∈ A) := fun ⟨hxA, hyA⟩ => hhole ⟨A, hAF, hxA, hyA, hzA⟩
  -- Since |A| ≥ 4, |A ∩ U| ≥ 2.
  have hA_sub : A ⊆ insert x (insert y (insert z U)) := fun i hiA => by
    have hiQ := in_used hAF hiA
    by_cases hix : i = x
    · exact hix ▸ mem_insert_self _ _
    by_cases hiy : i = y
    · exact mem_insert_of_mem (hiy ▸ mem_insert_self _ _)
    by_cases hiz : i = z
    · exact mem_insert_of_mem (mem_insert_of_mem (hiz ▸ mem_insert_self _ _))
    exact mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem
      (mem_erase.mpr ⟨hiz, pair_rest_iff.mpr ⟨hiQ, hix, hiy⟩⟩)))
  have hAU_ge2 : 2 ≤ (A ∩ U).card := by
    have hsplit : A ⊆ (A ∩ {x, y}) ∪ insert z (A ∩ U) := fun i hiA => by
      have hm := hA_sub hiA
      simp only [mem_insert] at hm
      rcases hm with rfl | rfl | rfl | hiU
      · exact mem_union_left _ (mem_inter.mpr ⟨hiA, mem_insert_self _ _⟩)
      · exact mem_union_left _ (mem_inter.mpr ⟨hiA, mem_insert_of_mem (mem_singleton_self _)⟩)
      · exact mem_union_right _ (mem_insert_self _ _)
      · exact mem_union_right _ (mem_insert_of_mem (mem_inter.mpr ⟨hiA, hiU⟩))
    have hle1 : (A ∩ ({x, y} : Finset α)).card ≤ 1 := by
      refine card_le_one.mpr fun p hp q hq => ?_
      have hp' := mem_inter.mp hp; have hq' := mem_inter.mp hq
      simp only [mem_insert, mem_singleton] at hp' hq'
      rcases hp'.2 with rfl | rfl <;> rcases hq'.2 with rfl | rfl
      · rfl
      · exact (hAxy ⟨hp'.1, hq'.1⟩).elim
      · exact (hAxy ⟨hq'.1, hp'.1⟩).elim
      · rfl
    have hc := (card_le_card hsplit).trans ((card_union_le _ _).trans
      (Nat.add_le_add hle1 (card_insert_le _ _)))
    have hA4 := h.large A hAF
    omega
  obtain ⟨u1, hu1, u2, hu2, hne⟩ := one_lt_card.mp (show 1 < (A ∩ U).card by omega)
  have hu1A : u1 ∈ A := (mem_inter.mp hu1).1
  have hu2A : u2 ∈ A := (mem_inter.mp hu2).1
  have hu1U : u1 ∈ U := (mem_inter.mp hu1).2
  have hu2U : u2 ∈ U := (mem_inter.mp hu2).2
  have hu1Q : u1 ∈ usedPoints F := (pair_rest_iff.mp (mem_of_mem_erase hu1U)).1
  have hu2Q : u2 ∈ usedPoints F := (pair_rest_iff.mp (mem_of_mem_erase hu2U)).1
  -- Apply all_pairs_miss to {u1, u2}.
  obtain ⟨w, hwQ, hwu1, hwu2, hwhole⟩ := hall u1 hu1Q u2 hu2Q hne
  have hpair_sub : ({u1, u2} : Finset α) ⊆ U :=
    insert_subset_iff.mpr ⟨hu1U, singleton_subset_iff.mpr hu2U⟩
  -- Helper: given a target set S ⊆ U with |S| ∈ {2, 3} and |U \ S| = U.card - S.card,
  -- find R ⊆ U \ S of size r - S.card such that S ∪ R ≠ X.
  have exists_in_D (S : Finset α) (hSU : S ⊆ U) (hS2 : 2 ≤ S.card) (hS3 : S.card ≤ 3) :
      ∃ B ∈ twins x y F, S ⊆ B := by
    have hUS : (U \ S).card = U.card - S.card := card_sdiff_of_subset hSU
    have hcard : 2 ≤ ((U \ S).powersetCard (r - S.card)).card := by
      rw [card_powersetCard, hUS]
      have hsym : (U.card - S.card).choose (r - S.card) = (U.card - S.card).choose 2 := by
        rw [← Nat.choose_symm (by omega : r - S.card ≤ U.card - S.card)]
        congr 1; omega
      rw [hsym]
      calc 2 ≤ (3 : ℕ).choose 2 := by decide
        _ ≤ (U.card - S.card).choose 2 := Nat.choose_le_choose 2 (by omega)
    have h1lt : 1 < ((U \ S).powersetCard (r - S.card)).card := by omega
    obtain ⟨R1, hR1, R2, hR2, hneR⟩ := one_lt_card.mp h1lt
    have hmk (R : Finset α) (hR : R ∈ (U \ S).powersetCard (r - S.card)) :
        S ∪ R ∈ U.powersetCard r ∧ S ⊆ S ∪ R := by
      obtain ⟨hRU, hRc⟩ := mem_powersetCard.mp hR
      have hdisj : Disjoint S R := disjoint_left.mpr fun i hiS hiR =>
        (mem_sdiff.mp (hRU hiR)).2 hiS
      exact ⟨mem_powersetCard.mpr ⟨union_subset hSU (hRU.trans sdiff_subset), by
        rw [card_union_of_disjoint hdisj, hRc]; omega⟩, subset_union_left⟩
    have hmk_ne (h1X : S ∪ R1 = X) (h2X : S ∪ R2 = X) : False := hneR (by
      have h1' := (mem_powersetCard.mp hR1).1
      have h2' := (mem_powersetCard.mp hR2).1
      ext i
      have hi := Finset.ext_iff.mp (h1X.trans h2X.symm) i
      simp only [mem_union] at hi
      constructor
      · intro hr1
        exact (hi.mp (Or.inr hr1)).resolve_left fun hiS => (mem_sdiff.mp (h1' hr1)).2 hiS
      · intro hr2
        exact (hi.mpr (Or.inr hr2)).resolve_left fun hiS => (mem_sdiff.mp (h2' hr2)).2 hiS)
    by_cases h1X : S ∪ R1 = X
    · exact ⟨S ∪ R2, hsub (mem_sdiff.mpr ⟨(hmk R2 hR2).1, fun h => hmk_ne h1X (mem_singleton.mp h)⟩),
        (hmk R2 hR2).2⟩
    · exact ⟨S ∪ R1, hsub (mem_sdiff.mpr ⟨(hmk R1 hR1).1, fun h => h1X (mem_singleton.mp h)⟩),
        (hmk R1 hR1).2⟩
  -- Check all 4 cases for w: w = x, w = y, w = z, w ∈ U.
  by_cases hwx : w = x
  · subst hwx
    obtain ⟨B, hB, hpB⟩ := exists_in_D {u1, u2} hpair_sub (by rw [card_pair hne]) (by rw [card_pair hne]; decide)
    exact hwhole ⟨insert w B, (twins_lift h.ac hB).2.2.1,
      mem_insert_of_mem (hpB (mem_insert_self _ _)),
      mem_insert_of_mem (hpB (mem_insert_of_mem (mem_singleton_self _))),
      mem_insert_self _ _⟩
  by_cases hwy : w = y
  · subst hwy
    obtain ⟨B, hB, hpB⟩ := exists_in_D {u1, u2} hpair_sub (by rw [card_pair hne]) (by rw [card_pair hne]; decide)
    exact hwhole ⟨insert w B, (twins_lift h.ac hB).2.2.2,
      mem_insert_of_mem (hpB (mem_insert_self _ _)),
      mem_insert_of_mem (hpB (mem_insert_of_mem (mem_singleton_self _))),
      mem_insert_self _ _⟩
  by_cases hwz : w = z
  · subst hwz
    exact hwhole ⟨A, hAF, hu1A, hu2A, hzA⟩
  have hwU : w ∈ U := mem_erase.mpr ⟨hwz, pair_rest_iff.mpr ⟨hwQ, hwx, hwy⟩⟩
  have htri_sub : ({w, u1, u2} : Finset α) ⊆ U :=
    insert_subset_iff.mpr ⟨hwU, hpair_sub⟩
  have htri_card : ({w, u1, u2} : Finset α).card = 3 := by
    rw [card_insert_of_notMem (by simp [hwu1, hwu2]), card_pair hne]
  obtain ⟨B, hB, htB⟩ := exists_in_D {w, u1, u2} htri_sub (by omega) (by omega)
  exact hwhole ⟨insert x B, (twins_lift h.ac hB).2.2.1,
    mem_insert_of_mem (htB (mem_insert_of_mem (mem_insert_self _ _))),
    mem_insert_of_mem (htB (mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _)))),
    mem_insert_of_mem (htB (mem_insert_self _ _))⟩

end VCShadow.Sections
#print axioms VCShadow.Sections.one_hole_no_full_rest
