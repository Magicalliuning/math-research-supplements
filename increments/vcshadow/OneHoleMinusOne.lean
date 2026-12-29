import OneHoleFullU
import FiniteThree

/-!
# A single-omission complete layer cannot be a double section at a 1-hole pair

For any `Failure3` family `F` with `missingLink F x y = {z}`, the double section
`twins x y F` cannot equal `U.powersetCard r \ {X}` for any `r ≥ 3`,
`U ⊆ (rest x y F).erase z` of size `r + 2`, and `X ∈ U.powersetCard r`.

- If `U = (rest x y F).erase z`, then `|U| ≥ 6` (since any `Failure3` uses at least
  9 points) and `OneHoleFullU.one_hole_no_full_rest` gives a contradiction.
- If `U ⊊ (rest x y F).erase z`, pick `w ∈ (rest x y F).erase z \ U`. Since `w` is not
  missing from `{x, y}`, some `A ∈ F` contains `{x, y, w}`; since `|A| ≥ 4`, `A` has a
  fourth point `u`, placing `{u, w} ∈ twins x y (shadow 3 F) \ U.powersetCard 2`.
  Since `shadow 2 (U.powersetCard r \ {X}) = U.powersetCard 2` has size
  `|twins x y F| + 1`, this gives `|twins x y (shadow 3 F)| ≥ |twins x y F| + 2`,
  contradicting `strict_allowance` and `single_allowance`.
-/
namespace VCShadow.Sections
open Finset
variable {α : Type*} [DecidableEq α] [Fintype α] {F : Finset (Finset α)}
  {x y z : α} {U X : Finset α} {r : ℕ}

theorem one_hole_no_minus_one (h : Failure3 F)
    (hx : x ∈ usedPoints F) (hy : y ∈ usedPoints F) (hxy : x ≠ y)
    (hu : missingLink F x y = {z})
    (hr : 3 ≤ r) (hUcard : U.card = r + 2)
    (hX : X ∈ U.powersetCard r)
    (hUsub : U ⊆ (rest x y F).erase z)
    (hD : twins x y F = U.powersetCard r \ {X}) : False := by
  by_cases hUeq : U = (rest x y F).erase z
  · have hz_mem := in_missing.mp (hu ▸ mem_singleton_self z)
    have hrest_sub : (rest x y F).erase z ⊆ usedPoints F :=
      (erase_subset _ _).trans fun i hi => (pair_rest_iff.mp hi).1
    have hxyz_sub : ({x, y, z} : Finset α) ⊆ usedPoints F := fun i hi => by
      simp only [mem_insert, mem_singleton] at hi
      rcases hi with rfl | rfl | rfl
      · exact hx
      · exact hy
      · exact hz_mem.1
    have hQ_eq : usedPoints F = ({x, y, z} : Finset α) ∪ (rest x y F).erase z := by
      ext i; simp only [mem_union, mem_insert, mem_singleton, mem_erase, pair_rest_iff]
      constructor
      · intro hi
        by_cases hix : i = x; · exact Or.inl (Or.inl hix)
        by_cases hiy : i = y; · exact Or.inl (Or.inr (Or.inl hiy))
        by_cases hiz : i = z; · exact Or.inl (Or.inr (Or.inr hiz))
        exact Or.inr ⟨hiz, hi, hix, hiy⟩
      · rintro ((rfl | rfl | rfl) | ⟨_, hi, _, _⟩)
        · exact hx
        · exact hy
        · exact hz_mem.1
        · exact hi
    have hQ9 : 9 ≤ (usedPoints F).card := by
      obtain ⟨_, _, _, _, _, _, hq⟩ := counter_two_middle (Q := usedPoints F)
        (fun _ ha => in_used ha) (by decide) h.nonempty h.ac h.vc h.large h.bad h.not_layer
      omega
    have hge6 : 6 ≤ ((rest x y F).erase z).card := by
      have hc := card_union_le ({x, y, z} : Finset α) ((rest x y F).erase z)
      rw [← hQ_eq] at hc
      have h3 : ({x, y, z} : Finset α).card ≤ 3 :=
        (card_insert_le _ _).trans (Nat.succ_le_succ ((card_insert_le _ _).trans (by simp)))
      omega
    exact one_hole_no_full_rest h hx hy hxy hu hge6 (X := X) (by
      rw [← hUeq, show U.card - 2 = r by omega]; exact hD.symm.subset)
  · have hdiff : (((rest x y F).erase z) \ U).Nonempty :=
      sdiff_nonempty.mpr fun hs => hUeq (Subset.antisymm hUsub hs)
    obtain ⟨w, hw⟩ := hdiff
    obtain ⟨hw_er, hw_nU⟩ := mem_sdiff.mp hw
    obtain ⟨hwz, hw_rest⟩ := mem_erase.mp hw_er
    obtain ⟨hwQ, hwx, hwy⟩ := pair_rest_iff.mp hw_rest
    have hw_not_miss : w ∉ missingLink F x y := by rw [hu, mem_singleton]; exact hwz
    have hw_not_hole : ¬ Hole F x y w := fun hh =>
      hw_not_miss (in_missing.mpr ⟨hwQ, hwx, hwy, hh⟩)
    obtain ⟨A, hAF, hxA, hyA, hwA⟩ := not_not.mp (by
      intro hno; exact hw_not_hole hno)
    have hA4 : 4 ≤ A.card := h.large A hAF
    have htri_le : ({x, y, w} : Finset α).card ≤ 3 :=
      (card_insert_le _ _).trans (Nat.succ_le_succ ((card_insert_le _ _).trans (by simp)))
    have hrem : (A \ {x, y, w}).Nonempty := by
      rw [card_pos.symm]
      have hc := card_sdiff_add_card_inter A {x, y, w}
      have hi : (A ∩ {x, y, w}).card ≤ 3 := (card_le_card inter_subset_right).trans htri_le
      omega
    obtain ⟨u, hu_mem⟩ := hrem
    obtain ⟨huA, hu_ntri⟩ := mem_sdiff.mp hu_mem
    have hux : u ≠ x := fun e => hu_ntri (by simp [e])
    have huy : u ≠ y := fun e => hu_ntri (by simp [e])
    have huw : u ≠ w := fun e => hu_ntri (by simp [e])
    have huw_K : ({u, w} : Finset α) ∈ twins x y (shadow 3 F) := by
      rw [swap_pair_iff hxy hux huy hwx hwy huw]
      exact ⟨fun hh => hh ⟨A, hAF, hxA, huA, hwA⟩, fun hh => hh ⟨A, hAF, hyA, huA, hwA⟩⟩
    have hU2_sub : U.powersetCard 2 ⊆ shadow 2 (twins x y F) := by
      intro E hE
      obtain ⟨hEU, hEc⟩ := mem_powersetCard.mp hE
      have hdiff_c : (U \ E).card = r := by rw [card_sdiff_of_subset hEU, hUcard, hEc]; omega
      have hchoose_gt : 1 < ((U \ E).powersetCard (r - 2)).card := by
        rw [card_powersetCard, hdiff_c]
        have heq : r.choose (r - 2) = r.choose 2 := by
          rw [← Nat.choose_symm (by omega : 2 ≤ r)]
        rw [heq]
        have h3 : Nat.choose 3 2 ≤ r.choose 2 := Nat.choose_le_choose 2 hr
        norm_num [Nat.choose] at h3
        omega
      obtain ⟨S1, hS1, S2, hS2, hne⟩ := one_lt_card.mp hchoose_gt
      have hmk (S : Finset α) (hS : S ∈ (U \ E).powersetCard (r - 2)) :
          E ∪ S ∈ U.powersetCard r := by
        obtain ⟨hSd, hSc⟩ := mem_powersetCard.mp hS
        have hdisj : Disjoint E S := disjoint_left.mpr fun a ha1 ha2 =>
          (mem_sdiff.mp (hSd ha2)).2 ha1
        exact mem_powersetCard.mpr ⟨union_subset hEU (hSd.trans sdiff_subset), by
          rw [card_union_of_disjoint hdisj, hEc, hSc]; omega⟩
      have hne_u : E ∪ S1 ≠ E ∪ S2 := fun he => hne (by
        have h1 : Disjoint E S1 := disjoint_left.mpr fun a ha1 ha2 =>
          (mem_sdiff.mp ((mem_powersetCard.mp hS1).1 ha2)).2 ha1
        have h2 : Disjoint E S2 := disjoint_left.mpr fun a ha1 ha2 =>
          (mem_sdiff.mp ((mem_powersetCard.mp hS2).1 ha2)).2 ha1
        ext a; have := Finset.ext_iff.mp he a
        simp only [mem_union] at this
        constructor
        · intro ha1; exact (this.mp (Or.inr ha1)).resolve_left (disjoint_right.mp h1 ha1)
        · intro ha2; exact (this.mpr (Or.inr ha2)).resolve_left (disjoint_right.mp h2 ha2))
      have hpick : ∃ B ∈ U.powersetCard r, B ≠ X ∧ E ⊆ B := by
        by_cases h1 : E ∪ S1 = X
        · exact ⟨E ∪ S2, hmk S2 hS2, fun h2 => hne_u (h1.trans h2.symm), subset_union_left⟩
        · exact ⟨E ∪ S1, hmk S1 hS1, h1, subset_union_left⟩
      obtain ⟨B, hBU, hBneX, hEB⟩ := hpick
      exact mem_shadow.mpr ⟨hEc, B, hD ▸ mem_sdiff.mpr ⟨hBU, fun hh =>
        hBneX (mem_singleton.mp hh)⟩, hEB⟩
    have hU2_K : insert ({u, w} : Finset α) (U.powersetCard 2) ⊆ twins x y (shadow 3 F) :=
      insert_subset_iff.mpr ⟨huw_K, hU2_sub.trans (shadow_twins h.ac x y)⟩
    have hnot_in : ({u, w} : Finset α) ∉ U.powersetCard 2 := fun hm =>
      hw_nU ((mem_powersetCard.mp hm).1 (mem_insert_of_mem (mem_singleton_self w)))
    have hU2_card : (U.powersetCard 2).card = (twins x y F).card + 1 := by
      have hDc : (twins x y F).card = (U.powersetCard r).card - 1 := by
        rw [hD, card_sdiff_of_subset (singleton_subset_iff.mpr hX), card_singleton]
      rw [hDc, card_powersetCard, card_powersetCard, hUcard,
        show (r + 2).choose r = (r + 2).choose 2 by
          simpa using Nat.choose_symm (n := r + 2) (k := 2) (by omega)]
      have hpos : 1 ≤ (r + 2).choose 2 := by
        have h3 : Nat.choose 5 2 ≤ (r + 2).choose 2 := Nat.choose_le_choose 2 (by omega)
        exact le_trans (by decide : 1 ≤ Nat.choose 5 2) h3
      omega
    have hKge : (twins x y F).card + 2 ≤ (twins x y (shadow 3 F)).card := by
      have hc := card_le_card hU2_K
      rw [card_insert_of_notMem hnot_in, hU2_card] at hc
      exact hc
    have hDne : (twins x y F).Nonempty := card_pos.mp (by
      have hDc : (twins x y F).card = (r + 2).choose 2 - 1 := by
        rw [hD, card_sdiff_of_subset (singleton_subset_iff.mpr hX), card_singleton,
          card_powersetCard, hUcard, show (r + 2).choose r = (r + 2).choose 2 by
            simpa using Nat.choose_symm (n := r + 2) (k := 2) (by omega)]
      have h3 : 2 ≤ (r + 2).choose 2 :=
        le_trans (by decide : 2 ≤ Nat.choose 5 2) (Nat.choose_le_choose 2 (by omega))
      omega)
    have h1 := cut_identity h.ac x y
    have h2 := cut_identity (shadow_ac 3 F) x y
    have hallow := single_allowance hxy hu
    have hs := strict_allowance (by decide : 3 ≤ 3) h.ac h.vc h.large hDne
    have hbad := h.bad
    omega

end VCShadow.Sections
#print axioms VCShadow.Sections.one_hole_no_minus_one
