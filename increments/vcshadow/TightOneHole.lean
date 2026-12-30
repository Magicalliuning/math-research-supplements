import SevenClassify
import OneHoleFullU
import OneHoleMinusOne
import TenFiniteThree

/-!
# Excluding complete-layer and layer-minus-one double sections at single-hole pairs

For any **minimal tight** dimension-three failure `Tight 3 F` (`Failure3 F`) of
arbitrary support size `n`, and any single-hole pair `missingLink F x y = {z}`:

1. (`tight_no_private_face`) In any minimal tight family `Tight d F` with
   `2 ≤ F.card`, no member `A ∈ F` has a private `d`-face.
2. (`one_hole_no_full_rest_all`) Even without minimal tightness, `twins x y F`
   cannot contain `(rest x y F).powersetCard (|rest x y F| - 2) \ {X}` (with
   `|rest x y F| ≥ 6`), because every pair in `rest x y F` would then have empty
   `missingLink`, contradicting `all_pairs_miss`.
3. (`tight_one_hole_no_layer`) Combining (1), (2), `OneHoleFullU.one_hole_no_full_rest`,
   and `OneHoleMinusOne.one_hole_no_minus_one`, `twins x y F` can be **neither** a
   complete layer `Layer 2` **nor** a single-omission layer `U.powersetCard r \ {X}`
   (`3 ≤ r`, `U.card = r + 2`, `X ∈ U.powersetCard r`) on **any** subset `U`.
4. (`tight_one_hole_twins_ge_eight`) Combining (3) with `SevenClassify.seven_gap_one_classify`,
   every single-hole pair of any minimal tight `Failure3` family (of any support
   size `n`) satisfies `8 ≤ (usedPoints (twins x y F)).card`.
5. (`ten_tight_one_hole_full_support`) For `n = 10`, any single-hole pair of a
   minimal tight `Failure3` family must use all eight remaining points
   (`usedPoints (twins x y F) = rest x y F`), with `twins x y F` neither a
   complete layer nor a single-omission layer.
-/
namespace VCShadow.Sections
open Finset
variable {α : Type*} [DecidableEq α] [Fintype α]

omit [Fintype α] in
theorem tight_no_private_face {d : ℕ} {F : Finset (Finset α)}
    (ht : Tight d F) (hcard : 2 ≤ F.card)
    {A T : Finset α} (hAF : A ∈ F) (hT : T ∈ shadow d F)
    (hpriv : ∀ B ∈ F, T ⊆ B → B = A) : False := by
  let G := F.erase A
  have hGsub : G ⊂ F := erase_ssubset hAF
  have hGne : G.Nonempty := card_pos.mp (by rw [card_erase_of_mem hAF]; omega)
  have hTnG : T ∉ shadow d G := fun hTG => by
    obtain ⟨_, B, hBG, hTB⟩ := mem_shadow.mp hTG
    exact (mem_erase.mp hBG).1 (hpriv B (mem_erase.mp hBG).2 hTB)
  have hsh_sub : shadow d G ⊆ (shadow d F).erase T :=
    subset_erase.mpr ⟨shadow_mono (erase_subset _ _), hTnG⟩
  have hsh_le : (shadow d G).card + 1 ≤ (shadow d F).card := by
    have hc := card_le_card hsh_sub
    have he := card_erase_add_one hT
    omega
  have hstrict := ht.strict G hGsub hGne
  have hGc : G.card + 1 = F.card := card_erase_add_one hAF
  have hEq := ht.equal
  omega

theorem one_hole_no_full_rest_all {F : Finset (Finset α)} {x y : α} {X : Finset α}
    (h : Failure3 F) (hx : x ∈ usedPoints F) (hy : y ∈ usedPoints F) (hxy : x ≠ y)
    (hge : 6 ≤ (rest x y F).card)
    (hsub : (rest x y F).powersetCard ((rest x y F).card - 2) \ {X} ⊆ twins x y F) :
    False := by
  let U := rest x y F
  let r := U.card - 2
  have hU_ge6 : 6 ≤ U.card := hge
  have hr4 : 4 ≤ r := by omega
  obtain ⟨u1, hu1U, u2, hu2U, hne⟩ := one_lt_card.mp (show 1 < U.card by omega)
  have hu1Q : u1 ∈ usedPoints F := (pair_rest_iff.mp hu1U).1
  have hu2Q : u2 ∈ usedPoints F := (pair_rest_iff.mp hu2U).1
  have hall := all_pairs_miss h.nonempty h.ac h.vc h.large h.bad h.not_layer
  obtain ⟨w, hwQ, hwu1, hwu2, hwhole⟩ := hall u1 hu1Q u2 hu2Q hne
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
    obtain ⟨R1, hR1, R2, hR2, hneR⟩ := one_lt_card.mp (show 1 < ((U \ S).powersetCard (r - S.card)).card by omega)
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
    · exact ⟨S ∪ R2, hsub (mem_sdiff.mpr ⟨(hmk R2 hR2).1, fun hm => hmk_ne h1X (mem_singleton.mp hm)⟩),
        (hmk R2 hR2).2⟩
    · exact ⟨S ∪ R1, hsub (mem_sdiff.mpr ⟨(hmk R1 hR1).1, fun hm => h1X (mem_singleton.mp hm)⟩),
        (hmk R1 hR1).2⟩
  have hpair_sub : ({u1, u2} : Finset α) ⊆ U :=
    insert_subset_iff.mpr ⟨hu1U, singleton_subset_iff.mpr hu2U⟩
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
  have hwU : w ∈ U := pair_rest_iff.mpr ⟨hwQ, hwx, hwy⟩
  have htri_sub : ({w, u1, u2} : Finset α) ⊆ U := insert_subset_iff.mpr ⟨hwU, hpair_sub⟩
  have htri_card : ({w, u1, u2} : Finset α).card = 3 := by
    rw [card_insert_of_notMem (by simp [hwu1, hwu2]), card_pair hne]
  obtain ⟨B, hB, htB⟩ := exists_in_D {w, u1, u2} htri_sub (by omega) (by omega)
  exact hwhole ⟨insert x B, (twins_lift h.ac hB).2.2.1,
    mem_insert_of_mem (htB (mem_insert_of_mem (mem_insert_self _ _))),
    mem_insert_of_mem (htB (mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _)))),
    mem_insert_of_mem (htB (mem_insert_self _ _))⟩

omit [Fintype α] in
private theorem layer_shadow_two_eq {U : Finset α} {r : ℕ}
    (hr : 3 ≤ r) (hU : U.card = r + 2) :
    shadow 2 (U.powersetCard r) = U.powersetCard 2 := by
  ext E; rw [mem_shadow, mem_powersetCard]
  constructor
  · rintro ⟨hEc, A, hA, hEA⟩
    exact ⟨hEA.trans (mem_powersetCard.mp hA).1, hEc⟩
  · rintro ⟨hEU, hEc⟩
    obtain ⟨A, hEA, hAU, hAc⟩ := exists_subsuperset_card_eq (n := r) hEU (by omega) (by omega)
    exact ⟨hEc, A, mem_powersetCard.mpr ⟨hAU, hAc⟩, hEA⟩

omit [Fintype α] in
private theorem layer_minus_one_shadow_two_eq {U X : Finset α} {r : ℕ}
    (hr : 3 ≤ r) (hU : U.card = r + 2) :
    shadow 2 (U.powersetCard r \ {X}) = U.powersetCard 2 := by
  ext E; rw [mem_shadow, mem_powersetCard]
  constructor
  · rintro ⟨hEc, A, hA, hEA⟩
    exact ⟨hEA.trans (mem_powersetCard.mp (mem_sdiff.mp hA).1).1, hEc⟩
  · rintro ⟨hEU, hEc⟩
    have hdiff_c : (U \ E).card = r := by rw [card_sdiff_of_subset hEU, hU, hEc]; omega
    have hgt : 1 < ((U \ E).powersetCard (r - 2)).card := by
      rw [card_powersetCard, hdiff_c, show r.choose (r - 2) = r.choose 2 by
        simpa using Nat.choose_symm (n := r) (k := 2) (by omega)]
      have h3 : 3 ≤ r.choose 2 :=
        le_trans (by decide : 3 ≤ Nat.choose 3 2) (Nat.choose_le_choose 2 hr)
      omega
    obtain ⟨S1, hS1, S2, hS2, hne⟩ := one_lt_card.mp hgt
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
      ext a; have hiff := Finset.ext_iff.mp he a
      simp only [mem_union] at hiff
      constructor
      · intro ha1; exact (hiff.mp (Or.inr ha1)).resolve_left (disjoint_right.mp h1 ha1)
      · intro ha2; exact (hiff.mpr (Or.inr ha2)).resolve_left (disjoint_right.mp h2 ha2))
    have hpick : ∃ A ∈ U.powersetCard r, A ≠ X ∧ E ⊆ A := by
      by_cases h1 : E ∪ S1 = X
      · exact ⟨E ∪ S2, hmk S2 hS2, fun h2 => hne_u (h1.trans h2.symm), subset_union_left⟩
      · exact ⟨E ∪ S1, hmk S1 hS1, h1, subset_union_left⟩
    obtain ⟨A, hAU, hAneX, hEA⟩ := hpick
    exact ⟨hEc, A, mem_sdiff.mpr ⟨hAU, fun hh => hAneX (mem_singleton.mp hh)⟩, hEA⟩

omit [Fintype α] in
private theorem pair_through_outside {F : Finset (Finset α)} {x y z : α}
    (h : Failure3 F) (hxy : x ≠ y) (hu : missingLink F x y = {z})
    {w : α} (hw : w ∈ (rest x y F \ usedPoints (twins x y F)).erase z) :
    ∃ A ∈ F, x ∈ A ∧ y ∈ A ∧ w ∈ A ∧
      ∃ u ∈ A, u ≠ x ∧ u ≠ y ∧ u ≠ w ∧
        ({u, w} : Finset α) ∈ twins x y (shadow 3 F) \ (usedPoints (twins x y F)).powersetCard 2 := by
  obtain ⟨hwz, hw_sd⟩ := mem_erase.mp hw
  obtain ⟨hw_rest, hw_nU⟩ := mem_sdiff.mp hw_sd
  obtain ⟨hwQ, hwx, hwy⟩ := pair_rest_iff.mp hw_rest
  have hw_nmiss : w ∉ missingLink F x y := by rw [hu, mem_singleton]; exact hwz
  have hnhole : ¬ Hole F x y w := fun hh => hw_nmiss (in_missing.mpr ⟨hwQ, hwx, hwy, hh⟩)
  obtain ⟨A, hAF, hxA, hyA, hwA⟩ := not_not.mp
    (show ¬ ¬ ∃ A ∈ F, x ∈ A ∧ y ∈ A ∧ w ∈ A from hnhole)
  have hA4 : 4 ≤ A.card := h.large A hAF
  have htri_le : ({x, y, w} : Finset α).card ≤ 3 :=
    (card_insert_le _ _).trans (Nat.succ_le_succ ((card_insert_le _ _).trans (by simp)))
  have hrem : (A \ {x, y, w}).Nonempty := card_pos.mp (by
    have hc := card_sdiff_add_card_inter A {x, y, w}
    have hi : (A ∩ {x, y, w}).card ≤ 3 := (card_le_card inter_subset_right).trans htri_le
    omega)
  obtain ⟨u, hu_mem⟩ := hrem
  obtain ⟨huA, hu_ntri⟩ := mem_sdiff.mp hu_mem
  have hux : u ≠ x := fun e => hu_ntri (by simp [e])
  have huy : u ≠ y := fun e => hu_ntri (by simp [e])
  have huw : u ≠ w := fun e => hu_ntri (by simp [e])
  have huw_K : ({u, w} : Finset α) ∈ twins x y (shadow 3 F) := by
    rw [swap_pair_iff hxy hux huy hwx hwy huw]
    exact ⟨fun hh => hh ⟨A, hAF, hxA, huA, hwA⟩, fun hh => hh ⟨A, hAF, hyA, huA, hwA⟩⟩
  have huw_nU2 : ({u, w} : Finset α) ∉ (usedPoints (twins x y F)).powersetCard 2 := fun hm =>
    hw_nU ((mem_powersetCard.mp hm).1 (mem_insert_of_mem (mem_singleton_self w)))
  exact ⟨A, hAF, hxA, hyA, hwA, u, huA, hux, huy, huw, mem_sdiff.mpr ⟨huw_K, huw_nU2⟩⟩

private theorem one_hole_twins_nonempty_any {F : Finset (Finset α)} {x y z : α}
    (h : Failure3 F) (hx : x ∈ usedPoints F) (hy : y ∈ usedPoints F) (hxy : x ≠ y)
    (hu : missingLink F x y = {z}) :
    (twins x y F).Nonempty := by
  let D := twins x y F
  let K := twins x y (shadow 3 F)
  let U := usedPoints D
  have h1 := cut_identity h.ac x y
  have h2 := cut_identity (shadow_ac 3 F) x y
  have hallow := single_allowance hxy hu
  have hQ10 : 10 ≤ (usedPoints F).card := h.support_ge_ten
  have hrest_card : (rest x y F).card + 2 = (usedPoints F).card := by
    have hQ : usedPoints F = insert x (insert y (rest x y F)) := by
      ext i; simp only [mem_insert, pair_rest_iff]
      constructor
      · intro hi
        by_cases hix : i = x; · exact Or.inl hix
        by_cases hiy : i = y; · exact Or.inr (Or.inl hiy)
        exact Or.inr (Or.inr ⟨hi, hix, hiy⟩)
      · rintro (rfl | rfl | ⟨hi, _, _⟩); exact hx; exact hy; exact hi
    have hx_nr : x ∉ rest x y F := fun hm => (pair_rest_iff.mp hm).2.1 rfl
    have hy_nr : y ∉ rest x y F := fun hm => (pair_rest_iff.mp hm).2.2 rfl
    rw [hQ, card_insert_of_notMem (by simp [hxy, hx_nr]), card_insert_of_notMem hy_nr]
  by_contra! hDe
  have hUempty : U = ∅ := by
    dsimp only [U, D]; rw [hDe]; ext i; simp [mem_used]
  have hrest_er_ge7 : 7 ≤ ((rest x y F).erase z).card := by
    by_cases hz : z ∈ rest x y F
    · rw [card_erase_of_mem hz]; omega
    · rw [erase_eq_of_notMem hz]; omega
  obtain ⟨w1, hw1⟩ := card_pos.mp (by omega : 0 < ((rest x y F).erase z).card)
  have hw1' : w1 ∈ (rest x y F \ U).erase z := by rwa [hUempty, sdiff_empty]
  obtain ⟨_, _, _, _, _, u1, _, _, _, _, h1_sd⟩ := pair_through_outside h hxy hu hw1'
  have hsub2 : ((rest x y F).erase z \ {u1, w1}).Nonempty := card_pos.mp (by
    have hc := card_sdiff_add_card_inter ((rest x y F).erase z) {u1, w1}
    have hi : (((rest x y F).erase z) ∩ {u1, w1}).card ≤ 2 :=
      (card_le_card inter_subset_right).trans card_le_two
    omega)
  obtain ⟨w2, hw2_mem⟩ := hsub2
  obtain ⟨hw2_er, hw2_n⟩ := mem_sdiff.mp hw2_mem
  have hw2' : w2 ∈ (rest x y F \ U).erase z := by rwa [hUempty, sdiff_empty]
  obtain ⟨_, _, _, _, _, u2, _, _, _, _, h2_sd⟩ := pair_through_outside h hxy hu hw2'
  have hsub3 : ((rest x y F).erase z \ ({u1, w1} ∪ {u2, w2})).Nonempty := card_pos.mp (by
    have hc := card_sdiff_add_card_inter ((rest x y F).erase z) ({u1, w1} ∪ {u2, w2})
    have hi : (((rest x y F).erase z) ∩ ({u1, w1} ∪ {u2, w2})).card ≤ 4 :=
      (card_le_card inter_subset_right).trans ((card_union_le _ _).trans (by
        have := card_le_two (a := u1) (b := w1)
        have := card_le_two (a := u2) (b := w2)
        omega))
    omega)
  obtain ⟨w3, hw3_mem⟩ := hsub3
  obtain ⟨hw3_er, hw3_n⟩ := mem_sdiff.mp hw3_mem
  have hw3' : w3 ∈ (rest x y F \ U).erase z := by rwa [hUempty, sdiff_empty]
  obtain ⟨_, _, _, _, _, u3, _, _, _, _, h3_sd⟩ := pair_through_outside h hxy hu hw3'
  have hne12 : ({u1, w1} : Finset α) ≠ {u2, w2} := fun he =>
    hw2_n (he ▸ mem_insert_of_mem (mem_singleton_self w2))
  have hne13 : ({u1, w1} : Finset α) ≠ {u3, w3} := fun he =>
    hw3_n (mem_union_left _ (he ▸ mem_insert_of_mem (mem_singleton_self w3)))
  have hne23 : ({u2, w2} : Finset α) ≠ {u3, w3} := fun he =>
    hw3_n (mem_union_right _ (he ▸ mem_insert_of_mem (mem_singleton_self w3)))
  have hKge3 : 3 ≤ K.card := by
    have hc := card_le_card (show
      ({({u1, w1} : Finset α), {u2, w2}, {u3, w3}} : Finset (Finset α)) ⊆ K by
      intro E hE
      simp only [mem_insert, mem_singleton] at hE
      rcases hE with rfl | rfl | rfl
      · exact (mem_sdiff.mp h1_sd).1
      · exact (mem_sdiff.mp h2_sd).1
      · exact (mem_sdiff.mp h3_sd).1)
    rw [card_insert_of_notMem (by simp [hne12, hne13]), card_pair hne23] at hc
    exact hc
  have hs : (cut x y F).card ≤ (cut x y (shadow 3 F)).card + (allowance 3 F x y).card :=
    cut_allowance (by decide : 2 ≤ 3) h.ac h.vc h.large x y
  change (cut x y F).card + (twins x y F).card = F.card at h1
  change (cut x y (shadow 3 F)).card + K.card = (shadow 3 F).card at h2
  rw [hDe, card_empty] at h1
  have := h.bad
  omega

theorem tight_one_hole_no_layer {F : Finset (Finset α)} {x y z : α}
    (ht : Tight 3 F) (h : Failure3 F)
    (hx : x ∈ usedPoints F) (hy : y ∈ usedPoints F) (hxy : x ≠ y)
    (hu : missingLink F x y = {z}) :
    ¬ Layer 2 (twins x y F) ∧
    ¬ ∃ r X, 3 ≤ r ∧ (usedPoints (twins x y F)).card = r + 2 ∧
        X ∈ (usedPoints (twins x y F)).powersetCard r ∧
        twins x y F = (usedPoints (twins x y F)).powersetCard r \ {X} := by
  let D := twins x y F
  let K := twins x y (shadow 3 F)
  let U := usedPoints D
  have hDne : D.Nonempty := one_hole_twins_nonempty_any h hx hy hxy hu
  have h1 := cut_identity h.ac x y
  have h2 := cut_identity (shadow_ac 3 F) x y
  have hallow := single_allowance hxy hu
  have hs := strict_allowance (by decide : 3 ≤ 3) h.ac h.vc h.large hDne
  have hKgap : K.card ≤ D.card + 1 := by
    change (cut x y F).card + D.card = F.card at h1
    change (cut x y (shadow 3 F)).card + K.card = (shadow 3 F).card at h2
    have := h.bad
    omega
  have hU_sub_rest : U ⊆ rest x y F := fun i hi => by
    obtain ⟨A, hA, hiA⟩ := mem_used.mp hi
    obtain ⟨hnx, hny, hxA, _⟩ := twins_lift h.ac hA
    exact pair_rest_iff.mpr ⟨in_used hxA (mem_insert_of_mem hiA),
      fun e => hnx (e ▸ hiA), fun e => hny (e ▸ hiA)⟩
  have hQ10 : 10 ≤ (usedPoints F).card := h.support_ge_ten
  have hrest_ge8 : 8 ≤ (rest x y F).card := by
    have hQ : usedPoints F = insert x (insert y (rest x y F)) := by
      ext i; simp only [mem_insert, pair_rest_iff]
      constructor
      · intro hi
        by_cases hix : i = x; · exact Or.inl hix
        by_cases hiy : i = y; · exact Or.inr (Or.inl hiy)
        exact Or.inr (Or.inr ⟨hi, hix, hiy⟩)
      · rintro (rfl | rfl | ⟨hi, _, _⟩); exact hx; exact hy; exact hi
    have hx_nr : x ∉ rest x y F := fun hm => (pair_rest_iff.mp hm).2.1 rfl
    have hy_nr : y ∉ rest x y F := fun hm => (pair_rest_iff.mp hm).2.2 rfl
    have hc := congrArg card hQ
    rw [card_insert_of_notMem (by simp [hxy, hx_nr]), card_insert_of_notMem hy_nr] at hc
    omega
  have hz_miss := in_missing.mp (hu ▸ mem_singleton_self z)
  have hzR : z ∈ rest x y F := pair_rest_iff.mpr ⟨hz_miss.1, hz_miss.2.1, hz_miss.2.2.1⟩
  have hF2 : 2 ≤ F.card := by
    obtain ⟨A, hA⟩ := hDne
    obtain ⟨hnx, hny, hxA, hyA⟩ := twins_lift h.ac hA
    have hne : insert x A ≠ insert y A := fun he => by
      have hx_in : x ∈ insert y A := he ▸ mem_insert_self x A
      exact (mem_insert.mp hx_in).elim hxy hnx
    have hc := card_le_card (insert_subset_iff.mpr ⟨hxA, singleton_subset_iff.mpr hyA⟩)
    rwa [card_pair hne] at hc
  constructor
  · rintro ⟨r, Q', hr, hQ', hD'⟩
    change D = Q'.powersetCard r at hD'
    have hQ'U : Q' = U := by
      ext i; constructor
      · intro hiQ'
        obtain ⟨A, hAi, hAQ', hAc⟩ := exists_subsuperset_card_eq (n := r)
          (singleton_subset_iff.mpr hiQ') (by rw [card_singleton]; omega) (by rw [hQ']; omega)
        exact in_used (hD'.symm ▸ mem_powersetCard.mpr ⟨hAQ', hAc⟩) (hAi (mem_singleton_self i))
      · intro hiU
        obtain ⟨A, hA, hiA⟩ := mem_used.mp hiU
        exact (mem_powersetCard.mp (hD' ▸ hA)).1 hiA
    subst hQ'U
    have hr3 : 3 ≤ r := by omega
    by_cases hUeq : U = rest x y F
    · exact one_hole_no_full_rest_all h hx hy hxy (by omega) (X := ∅)
        (by rw [← hUeq, show U.card - 2 = r by omega, ← hD']; exact sdiff_subset)
    by_cases hUer : U = (rest x y F).erase z
    · have hge6 : 6 ≤ ((rest x y F).erase z).card := by
        have := card_erase_add_one hzR; omega
      exact one_hole_no_full_rest h hx hy hxy hu hge6 (X := ∅)
        (by rw [← hUer, show U.card - 2 = r by omega, ← hD']; exact sdiff_subset)
    have hdiff_ne : ((rest x y F \ U).erase z).Nonempty := by
      by_contra! hem
      have hsub : rest x y F \ U ⊆ {z} := fun w hw => by
        by_contra hwz
        have hwne : w ≠ z := fun e => hwz (e ▸ mem_singleton_self z)
        exact notMem_empty w (hem ▸ mem_erase.mpr ⟨hwne, hw⟩)
      by_cases hzU : z ∈ U
      · apply hUeq
        refine Subset.antisymm hU_sub_rest fun w hw => ?_
        by_contra hwnU
        have := mem_singleton.mp (hsub (mem_sdiff.mpr ⟨hw, hwnU⟩))
        exact hwnU (this ▸ hzU)
      · apply hUer
        refine Subset.antisymm (subset_erase.mpr ⟨hU_sub_rest, hzU⟩) fun w hw => ?_
        obtain ⟨hwz, hwR⟩ := mem_erase.mp hw
        by_contra hwnU
        exact hwz (mem_singleton.mp (hsub (mem_sdiff.mpr ⟨hwR, hwnU⟩)))
    obtain ⟨w_ex, hw_ex⟩ := hdiff_ne
    obtain ⟨A_ex, hAexF, hxAex, hyAex, hwAex, u_ex, _, _, _, _, hex_sd⟩ :=
      pair_through_outside h hxy hu hw_ex
    have hU2_sub : U.powersetCard 2 ⊆ K :=
      (layer_shadow_two_eq hr3 hQ').symm.subset.trans (hD' ▸ shadow_twins h.ac x y)
    have hDc : D.card = (U.powersetCard 2).card := by
      rw [hD', card_powersetCard, card_powersetCard, hQ',
        show (r + 2).choose r = (r + 2).choose 2 by
          simpa using Nat.choose_symm (n := r + 2) (k := 2) (by omega)]
    have hextra_le1 : (K \ U.powersetCard 2).card ≤ 1 := by
      have := card_sdiff_add_card_eq_card hU2_sub; omega
    have hex_eq : K \ U.powersetCard 2 = {{u_ex, w_ex}} :=
      (eq_of_subset_of_card_le (singleton_subset_iff.mpr hex_sd)
        (by rw [card_singleton]; omega)).symm
    have hw_sd := (mem_erase.mp hw_ex).2
    have hw_nU : w_ex ∉ U := (mem_sdiff.mp hw_sd).2
    have hwx : w_ex ≠ x := (pair_rest_iff.mp (mem_sdiff.mp hw_sd).1).2.1
    have hwy : w_ex ≠ y := (pair_rest_iff.mp (mem_sdiff.mp hw_sd).1).2.2
    have hA_uniq (B : Finset α) (hBF : B ∈ F) (hsub3 : ({x, y, w_ex} : Finset α) ⊆ B) :
        B = {x, y, u_ex, w_ex} := by
      have hxB : x ∈ B := hsub3 (mem_insert_self _ _)
      have hyB : y ∈ B := hsub3 (mem_insert_of_mem (mem_insert_self _ _))
      have hwB : w_ex ∈ B := hsub3 (mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _)))
      have hB_sub : B ⊆ {x, y, u_ex, w_ex} := fun p hpB => by
        by_cases hpx : p = x; · simp [hpx]
        by_cases hpy : p = y; · simp [hpy]
        by_cases hpw : p = w_ex; · simp [hpw]
        have hpw_K : ({p, w_ex} : Finset α) ∈ K := by
          rw [swap_pair_iff hxy hpx hpy hwx hwy hpw]
          exact ⟨fun hh => hh ⟨B, hBF, hxB, hpB, hwB⟩, fun hh => hh ⟨B, hBF, hyB, hpB, hwB⟩⟩
        have hpw_nU2 : ({p, w_ex} : Finset α) ∉ U.powersetCard 2 := fun hm =>
          hw_nU ((mem_powersetCard.mp hm).1 (mem_insert_of_mem (mem_singleton_self w_ex)))
        have hpw_eq : ({p, w_ex} : Finset α) = {u_ex, w_ex} := by
          have hm : ({p, w_ex} : Finset α) ∈ K \ U.powersetCard 2 := mem_sdiff.mpr ⟨hpw_K, hpw_nU2⟩
          rw [hex_eq, mem_singleton] at hm; exact hm
        have hm : p ∈ ({u_ex, w_ex} : Finset α) := by
          rw [← hpw_eq]; exact mem_insert_self p _
        rcases mem_insert.mp hm with rfl | hpm
        · exact mem_insert_of_mem (mem_insert_of_mem (mem_insert_self _ _))
        · rw [mem_singleton.mp hpm]
          exact mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _)))
      have h4_le : ({x, y, u_ex, w_ex} : Finset α).card ≤ 4 :=
        (card_insert_le _ _).trans (Nat.succ_le_succ ((card_insert_le _ _).trans
          (Nat.succ_le_succ ((card_insert_le _ _).trans (by simp)))))
      exact eq_of_subset_of_card_le hB_sub (h4_le.trans (h.large B hBF))
    have hAex_eq : A_ex = {x, y, u_ex, w_ex} :=
      hA_uniq A_ex hAexF (insert_subset_iff.mpr ⟨hxAex, insert_subset_iff.mpr ⟨hyAex, singleton_subset_iff.mpr hwAex⟩⟩)
    have htri_sh : ({x, y, w_ex} : Finset α) ∈ shadow 3 F := by
      refine mem_shadow.mpr ⟨?_, A_ex, hAexF, insert_subset_iff.mpr
        ⟨hxAex, insert_subset_iff.mpr ⟨hyAex, singleton_subset_iff.mpr hwAex⟩⟩⟩
      rw [card_insert_of_notMem (by simp [hxy, hwx.symm]), card_pair hwy.symm]
    exact tight_no_private_face ht hF2 hAexF htri_sh fun B hBF hsub3 =>
      (hA_uniq B hBF hsub3).trans hAex_eq.symm
  · rintro ⟨r, X, hr, hUr, hX, hD'⟩
    change U.card = r + 2 at hUr
    change D = U.powersetCard r \ {X} at hD'
    by_cases hzU : z ∈ U
    · by_cases hUeq : U = rest x y F
      · exact one_hole_no_full_rest_all h hx hy hxy (by omega) (X := X)
          (by rw [← hUeq, show U.card - 2 = r by omega]; exact hD'.symm.subset)
      · have hdiff_pos : 0 < (rest x y F \ U).card :=
          card_pos.mpr (sdiff_nonempty.mpr fun hs => hUeq (Subset.antisymm hU_sub_rest hs))
        obtain ⟨w, hw_sd⟩ := card_pos.mp hdiff_pos
        have hw_er : w ∈ (rest x y F \ U).erase z :=
          mem_erase.mpr ⟨fun e => (mem_sdiff.mp hw_sd).2 (e ▸ hzU), hw_sd⟩
        obtain ⟨_, _, _, _, _, u, _, _, _, _, hex⟩ := pair_through_outside h hxy hu hw_er
        have hU2_sub : U.powersetCard 2 ⊆ K :=
          (layer_minus_one_shadow_two_eq hr hUr (X := X)).symm.subset.trans
            (hD' ▸ shadow_twins h.ac x y)
        have hsubK : insert ({u, w} : Finset α) (U.powersetCard 2) ⊆ K :=
          insert_subset_iff.mpr ⟨(mem_sdiff.mp hex).1, hU2_sub⟩
        have hDc : D.card = (r + 2).choose 2 - 1 := by
          rw [hD', card_sdiff_of_subset (singleton_subset_iff.mpr hX), card_singleton,
            card_powersetCard, hUr, show (r + 2).choose r = (r + 2).choose 2 by
              simpa using Nat.choose_symm (n := r + 2) (k := 2) (by omega)]
        have hpos : 1 ≤ (r + 2).choose 2 := Nat.choose_pos (by omega)
        have hc := card_le_card hsubK
        rw [card_insert_of_notMem (mem_sdiff.mp hex).2, card_powersetCard, hUr] at hc
        omega
    · exact one_hole_no_minus_one h hx hy hxy hu hr hUr hX
        (subset_erase.mpr ⟨hU_sub_rest, hzU⟩) hD'

theorem tight_one_hole_twins_ge_eight {F : Finset (Finset α)} {x y z : α}
    (ht : Tight 3 F) (h : Failure3 F)
    (hx : x ∈ usedPoints F) (hy : y ∈ usedPoints F) (hxy : x ≠ y)
    (hu : missingLink F x y = {z}) :
    8 ≤ (usedPoints (twins x y F)).card := by
  by_contra! hlt
  have hle7 : (usedPoints (twins x y F)).card ≤ 7 := Nat.lt_succ_iff.mp hlt
  have hDne : (twins x y F).Nonempty := one_hole_twins_nonempty_any h hx hy hxy hu
  have h1 := cut_identity h.ac x y
  have h2 := cut_identity (shadow_ac 3 F) x y
  have hallow := single_allowance hxy hu
  have hs := strict_allowance (by decide : 3 ≤ 3) h.ac h.vc h.large hDne
  have hKgap : (twins x y (shadow 3 F)).card ≤ (twins x y F).card + 1 := by
    have := h.bad; omega
  have hDgap : (shadow 2 (twins x y F)).card ≤ (twins x y F).card + 1 :=
    (card_le_card (shadow_twins h.ac x y)).trans hKgap
  have hcls := seven_gap_one_classify hDne (twins_ac h.ac x y)
    (double_vc (project_vc h.vc x) y) (twins_rank (k := 2) h.ac h.large x y) hDgap hle7
  have hno := tight_one_hole_no_layer ht h hx hy hxy hu
  exact hcls.elim hno.1 hno.2

theorem ten_tight_one_hole_full_support {F : Finset (Finset α)} {x y z : α}
    (ht : Tight 3 F) (h : Failure3 F) (hQ10 : (usedPoints F).card = 10)
    (hx : x ∈ usedPoints F) (hy : y ∈ usedPoints F) (hxy : x ≠ y)
    (hu : missingLink F x y = {z}) :
    usedPoints (twins x y F) = rest x y F ∧
    ¬ Layer 2 (twins x y F) ∧
    ¬ ∃ r X, 3 ≤ r ∧ (usedPoints (twins x y F)).card = r + 2 ∧
        X ∈ (usedPoints (twins x y F)).powersetCard r ∧
        twins x y F = (usedPoints (twins x y F)).powersetCard r \ {X} := by
  have hge8 := tight_one_hole_twins_ge_eight ht h hx hy hxy hu
  have hU_sub : usedPoints (twins x y F) ⊆ rest x y F := fun i hi => by
    obtain ⟨A, hA, hiA⟩ := mem_used.mp hi
    obtain ⟨hnx, hny, hxA, _⟩ := twins_lift h.ac hA
    exact pair_rest_iff.mpr ⟨in_used hxA (mem_insert_of_mem hiA),
      fun e => hnx (e ▸ hiA), fun e => hny (e ▸ hiA)⟩
  have hrest8 : (rest x y F).card = 8 := by
    have hQ : usedPoints F = insert x (insert y (rest x y F)) := by
      ext i; simp only [mem_insert, pair_rest_iff]
      constructor
      · intro hi
        by_cases hix : i = x; · exact Or.inl hix
        by_cases hiy : i = y; · exact Or.inr (Or.inl hiy)
        exact Or.inr (Or.inr ⟨hi, hix, hiy⟩)
      · rintro (rfl | rfl | ⟨hi, _, _⟩); exact hx; exact hy; exact hi
    have hx_nr : x ∉ rest x y F := fun hm => (pair_rest_iff.mp hm).2.1 rfl
    have hy_nr : y ∉ rest x y F := fun hm => (pair_rest_iff.mp hm).2.2 rfl
    have hc := congrArg card hQ
    rw [card_insert_of_notMem (by simp [hxy, hx_nr]), card_insert_of_notMem hy_nr, hQ10] at hc
    omega
  exact ⟨eq_of_subset_of_card_le hU_sub (by omega), tight_one_hole_no_layer ht h hx hy hxy hu⟩

end VCShadow.Sections
#print axioms VCShadow.Sections.tight_no_private_face
#print axioms VCShadow.Sections.one_hole_no_full_rest_all
#print axioms VCShadow.Sections.tight_one_hole_no_layer
#print axioms VCShadow.Sections.tight_one_hole_twins_ge_eight
#print axioms VCShadow.Sections.ten_tight_one_hole_full_support
