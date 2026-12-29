import SevenClassify
import OneHoleFullU
import OneHoleMinusOne
import TenFiniteThree

/-!
# Classification of single-hole pairs on ten points with `|usedPoints (twins x y F)| ≤ 7`

For any `Failure3 F` with `(usedPoints F).card = 10` and a single-hole pair
`missingLink F x y = {z}` whose double section `D := twins x y F` satisfies
`(usedPoints D).card ≤ 7`:

1. `D` cannot be a single-omission layer `U.powersetCard r \ {X}` (ruled out by
   `OneHoleMinusOne.one_hole_no_minus_one` when `z ∉ U`, and by an extra pair
   in `twins x y (shadow 3 F) \ U.powersetCard 2` when `z ∈ U`).
2. Hence `D = U.powersetCard (U.card - 2)` with `U.card ∈ {5, 6, 7}`.
3. The case `(U.card = 7, z ∉ U)` is killed by `OneHoleFullU.one_hole_no_full_rest`,
   and `(U.card = 5, z ∈ U)` is killed because `|rest x y F \ U| = 3 > 2`.
4. The remaining four cases (`(7, z ∈ U)`, `(6, z ∈ U)`, `(6, z ∉ U)`, `(5, z ∉ U)`)
   each have `K = U.powersetCard 2 ∪ {{u0, w0}}` with full 4-set rigidity at the
   extra point(s) in `(rest x y F \ U).erase z`.
-/
namespace VCShadow.Sections
open Finset
variable {α : Type*} [DecidableEq α] [Fintype α] {F : Finset (Finset α)}
  {x y z : α}

omit [Fintype α] in
private theorem used_powersetCard_eq {U : Finset α} {r : ℕ}
    (hr : 3 ≤ r) (hU : U.card = r + 2) :
    usedPoints (U.powersetCard r) = U := by
  ext i; constructor
  · intro hi
    obtain ⟨A, hA, hiA⟩ := mem_used.mp hi
    exact (mem_powersetCard.mp hA).1 hiA
  · intro hiU
    obtain ⟨A, hAi, hAU, hAc⟩ := exists_subsuperset_card_eq (n := r)
      (singleton_subset_iff.mpr hiU) (by rw [card_singleton]; omega) (by omega)
    exact in_used (mem_powersetCard.mpr ⟨hAU, hAc⟩) (hAi (mem_singleton_self i))

omit [Fintype α] in
private theorem layer_shadow_two' {U : Finset α} {r : ℕ}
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
private theorem layer_minus_one_shadow_two' {U X : Finset α} {r : ℕ}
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
private theorem pair_through_nonhole' (h : Failure3 F)
    (hxy : x ≠ y) (hu : missingLink F x y = {z})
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

omit [Fintype α] in
private theorem one_hole_ten_twins_nonempty (h : Failure3 F)
    (hrest_card : (rest x y F).card = 8)
    (hxy : x ≠ y) (hu : missingLink F x y = {z}) (hzR : z ∈ rest x y F) :
    (twins x y F).Nonempty := by
  let D := twins x y F
  let K := twins x y (shadow 3 F)
  let U := usedPoints D
  have h1 := cut_identity h.ac x y
  have h2 := cut_identity (shadow_ac 3 F) x y
  have hallow := single_allowance hxy hu
  by_contra! hDe
  have hUempty : U = ∅ := by
    dsimp only [U, D]; rw [hDe]; ext i; simp [mem_used]
  have hrest_er7 : ((rest x y F).erase z).card = 7 := by
    have := card_erase_add_one hzR; omega
  obtain ⟨w1, hw1⟩ := card_pos.mp (by omega : 0 < ((rest x y F).erase z).card)
  have hw1' : w1 ∈ (rest x y F \ U).erase z := by rwa [hUempty, sdiff_empty]
  obtain ⟨_, _, _, _, _, u1, _, _, _, _, h1_sd⟩ := pair_through_nonhole' h hxy hu hw1'
  have hsub2 : ((rest x y F).erase z \ {u1, w1}).Nonempty := card_pos.mp (by
    have hc := card_sdiff_add_card_inter ((rest x y F).erase z) {u1, w1}
    have hi : (((rest x y F).erase z) ∩ {u1, w1}).card ≤ 2 :=
      (card_le_card inter_subset_right).trans card_le_two
    omega)
  obtain ⟨w2, hw2_mem⟩ := hsub2
  obtain ⟨hw2_er, hw2_n⟩ := mem_sdiff.mp hw2_mem
  have hw2' : w2 ∈ (rest x y F \ U).erase z := by rwa [hUempty, sdiff_empty]
  obtain ⟨_, _, _, _, _, u2, _, _, _, _, h2_sd⟩ := pair_through_nonhole' h hxy hu hw2'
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
  obtain ⟨_, _, _, _, _, u3, _, _, _, _, h3_sd⟩ := pair_through_nonhole' h hxy hu hw3'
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

omit [Fintype α] in
private theorem one_hole_ten_rigidity (h : Failure3 F) (hxy : x ≠ y)
    {u_ex w_ex : α}
    (hex_eq : twins x y (shadow 3 F) \ (usedPoints (twins x y F)).powersetCard 2 = {{u_ex, w_ex}}) :
    ∀ A ∈ F, x ∈ A → y ∈ A → ∀ w ∈ (rest x y F \ usedPoints (twins x y F)).erase z, w ∈ A →
      A = {x, y, u_ex, w_ex} := by
  let U := usedPoints (twins x y F)
  let K := twins x y (shadow 3 F)
  intro A hAF hxA hyA w hw_er hwA
  have hw_sd := (mem_erase.mp hw_er).2
  have hw_rest := (mem_sdiff.mp hw_sd).1
  have hw_nU := (mem_sdiff.mp hw_sd).2
  have hwx := (pair_rest_iff.mp hw_rest).2.1
  have hwy := (pair_rest_iff.mp hw_rest).2.2
  have hA_sub : A ⊆ {x, y, u_ex, w_ex} := fun p hpA => by
    by_cases hpx : p = x; · simp [hpx]
    by_cases hpy : p = y; · simp [hpy]
    by_cases hpw : p = w
    · subst hpw
      have hA4 := h.large A hAF
      have htri_le : ({x, y, p} : Finset α).card ≤ 3 :=
        (card_insert_le _ _).trans (Nat.succ_le_succ ((card_insert_le _ _).trans (by simp)))
      obtain ⟨q, hq_mem⟩ := card_pos.mp (show 0 < (A \ {x, y, p}).card by
        have hc := card_sdiff_add_card_inter A {x, y, p}
        have hi := (card_le_card (inter_subset_right (s₁ := A) (s₂ := {x, y, p}))).trans htri_le
        omega)
      obtain ⟨hqA, hq_ntri⟩ := mem_sdiff.mp hq_mem
      have hqx : q ≠ x := fun e => hq_ntri (by simp [e])
      have hqy : q ≠ y := fun e => hq_ntri (by simp [e])
      have hqp : q ≠ p := fun e => hq_ntri (by simp [e])
      have hqp_K : ({q, p} : Finset α) ∈ K := by
        rw [swap_pair_iff hxy hqx hqy hwx hwy hqp]
        exact ⟨fun hh => hh ⟨A, hAF, hxA, hqA, hpA⟩, fun hh => hh ⟨A, hAF, hyA, hqA, hpA⟩⟩
      have hqp_nU2 : ({q, p} : Finset α) ∉ U.powersetCard 2 := fun hm =>
        hw_nU ((mem_powersetCard.mp hm).1 (mem_insert_of_mem (mem_singleton_self p)))
      have hqp_eq : ({q, p} : Finset α) = {u_ex, w_ex} := by
        have hm : ({q, p} : Finset α) ∈ K \ U.powersetCard 2 := mem_sdiff.mpr ⟨hqp_K, hqp_nU2⟩
        rw [hex_eq, mem_singleton] at hm
        exact hm
      have hm : p ∈ ({u_ex, w_ex} : Finset α) := by
        rw [← hqp_eq]; exact mem_insert_of_mem (mem_singleton_self p)
      rcases mem_insert.mp hm with rfl | hpm
      · exact mem_insert_of_mem (mem_insert_of_mem (mem_insert_self _ _))
      · rw [mem_singleton.mp hpm]
        exact mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _)))
    · have hpw_K : ({p, w} : Finset α) ∈ K := by
        rw [swap_pair_iff hxy hpx hpy hwx hwy hpw]
        exact ⟨fun hh => hh ⟨A, hAF, hxA, hpA, hwA⟩, fun hh => hh ⟨A, hAF, hyA, hpA, hwA⟩⟩
      have hpw_nU2 : ({p, w} : Finset α) ∉ U.powersetCard 2 := fun hm =>
        hw_nU ((mem_powersetCard.mp hm).1 (mem_insert_of_mem (mem_singleton_self w)))
      have hpw_eq : ({p, w} : Finset α) = {u_ex, w_ex} := by
        have hm : ({p, w} : Finset α) ∈ K \ U.powersetCard 2 := mem_sdiff.mpr ⟨hpw_K, hpw_nU2⟩
        rw [hex_eq, mem_singleton] at hm
        exact hm
      have hm : p ∈ ({u_ex, w_ex} : Finset α) := by
        rw [← hpw_eq]; exact mem_insert_self p _
      rcases mem_insert.mp hm with rfl | hpm
      · exact mem_insert_of_mem (mem_insert_of_mem (mem_insert_self _ _))
      · rw [mem_singleton.mp hpm]
        exact mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _)))
  have h4_le : ({x, y, u_ex, w_ex} : Finset α).card ≤ 4 :=
    (card_insert_le _ _).trans (Nat.succ_le_succ ((card_insert_le _ _).trans
      (Nat.succ_le_succ ((card_insert_le _ _).trans (by simp)))))
  exact eq_of_subset_of_card_le hA_sub (h4_le.trans (h.large A hAF))

theorem one_hole_ten_classify_of_le_seven (h : Failure3 F)
    (hQ10 : (usedPoints F).card = 10)
    (hx : x ∈ usedPoints F) (hy : y ∈ usedPoints F) (hxy : x ≠ y)
    (hu : missingLink F x y = {z})
    (hsmall : (usedPoints (twins x y F)).card ≤ 7) :
    let D := twins x y F
    let K := twins x y (shadow 3 F)
    let U := usedPoints D
    (U.card = 5 ∨ U.card = 6 ∨ U.card = 7) ∧
    D = U.powersetCard (U.card - 2) ∧
    ((U.card = 7 ∧ z ∈ U ∧
       ∃ w u0, w ∉ U ∧ u0 ∈ U ∧ w ≠ z ∧
         rest x y F \ U = {w} ∧
         K = U.powersetCard 2 ∪ {{u0, w}} ∧
         (∀ A ∈ F, x ∈ A → y ∈ A → w ∈ A → A = {x, y, u0, w})) ∨
     (U.card = 6 ∧ z ∈ U ∧
       ∃ w1 w2, w1 ≠ w2 ∧ w1 ∉ U ∧ w2 ∉ U ∧ w1 ≠ z ∧ w2 ≠ z ∧
         rest x y F \ U = {w1, w2} ∧
         K = U.powersetCard 2 ∪ {{w1, w2}} ∧
         (∀ A ∈ F, x ∈ A → y ∈ A → (w1 ∈ A ∨ w2 ∈ A) → A = {x, y, w1, w2})) ∨
     (U.card = 6 ∧ z ∉ U ∧
       ∃ w u0, w ∉ insert z U ∧ u0 ∈ U ∧ w ≠ z ∧
         rest x y F \ insert z U = {w} ∧
         K = U.powersetCard 2 ∪ {{u0, w}} ∧
         (∀ A ∈ F, x ∈ A → y ∈ A → w ∈ A → A = {x, y, u0, w})) ∨
     (U.card = 5 ∧ z ∉ U ∧
       ∃ w1 w2, w1 ≠ w2 ∧ w1 ∉ insert z U ∧ w2 ∉ insert z U ∧ w1 ≠ z ∧ w2 ≠ z ∧
         rest x y F \ insert z U = {w1, w2} ∧
         K = U.powersetCard 2 ∪ {{w1, w2}} ∧
         (∀ A ∈ F, x ∈ A → y ∈ A → (w1 ∈ A ∨ w2 ∈ A) → A = {x, y, w1, w2}))) := by
  intro D K U
  have h1 := cut_identity h.ac x y
  have h2 := cut_identity (shadow_ac 3 F) x y
  have hallow := single_allowance hxy hu
  have hz_miss := in_missing.mp (hu ▸ mem_singleton_self z)
  have hzR : z ∈ rest x y F := pair_rest_iff.mpr ⟨hz_miss.1, hz_miss.2.1, hz_miss.2.2.1⟩
  have hrest_card : (rest x y F).card = 8 := by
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
  have hDne : D.Nonempty := one_hole_ten_twins_nonempty h hrest_card hxy hu hzR
  have hs := strict_allowance (by decide : 3 ≤ 3) h.ac h.vc h.large hDne
  have hKgap : K.card ≤ D.card + 1 := by
    change (cut x y F).card + D.card = F.card at h1
    change (cut x y (shadow 3 F)).card + K.card = (shadow 3 F).card at h2
    have := h.bad
    omega
  have hDac : IsAC D := twins_ac h.ac x y
  have hDvc : D.vcDim ≤ 2 := double_vc (project_vc h.vc x) y
  have hDl : Large 2 D := twins_rank (k := 2) h.ac h.large x y
  have hDgap : (shadow 2 D).card ≤ D.card + 1 :=
    (card_le_card (shadow_twins h.ac x y)).trans hKgap
  have hU_ge5 : 5 ≤ U.card := by
    by_contra! hlt
    exact hDgap.not_gt (four_gap hDac hDl hDne (Nat.lt_succ_iff.mp hlt))
  have hU_sub_rest : U ⊆ rest x y F := fun i hi => by
    obtain ⟨A, hA, hiA⟩ := mem_used.mp hi
    obtain ⟨hnx, hny, hxA, _⟩ := twins_lift h.ac hA
    exact pair_rest_iff.mpr ⟨in_used hxA (mem_insert_of_mem hiA),
      fun e => hnx (e ▸ hiA), fun e => hny (e ▸ hiA)⟩
  have hU_le7 : U.card ≤ 7 := hsmall
  have hcls := seven_gap_one_classify hDne hDac hDvc hDl hDgap hsmall
  have hlayer : ∃ r, 3 ≤ r ∧ U.card = r + 2 ∧ D = U.powersetCard r := by
    rcases hcls with ⟨r, Q', hr, hQ', hD'⟩ | ⟨r, X, hr, hUr, hX, hD'⟩
    · have hQ'U : Q' = U := by
        have : usedPoints D = Q' := by
          rw [hD']; exact used_powersetCard_eq (by omega) hQ'
        exact this.symm
      exact ⟨r, by omega, by rw [← hQ'U, hQ'], by rw [← hQ'U, hD']⟩
    · exfalso
      change U.card = r + 2 at hUr
      by_cases hzU : z ∈ U
      · have hdiff_pos : 0 < (rest x y F \ U).card := by
          rw [card_sdiff_of_subset hU_sub_rest, hrest_card]; omega
        obtain ⟨w, hw_sd⟩ := card_pos.mp hdiff_pos
        have hw_er : w ∈ (rest x y F \ U).erase z :=
          mem_erase.mpr ⟨fun e => (mem_sdiff.mp hw_sd).2 (e ▸ hzU), hw_sd⟩
        obtain ⟨_, _, _, _, _, u, _, _, _, _, hex⟩ := pair_through_nonhole' h hxy hu hw_er
        have hU2_sub : U.powersetCard 2 ⊆ K :=
          (layer_minus_one_shadow_two' hr hUr (X := X)).symm.subset.trans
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
  obtain ⟨r, hr3, hUr, hDeq⟩ := hlayer
  have hU_567 : U.card = 5 ∨ U.card = 6 ∨ U.card = 7 := by omega
  have hr_eq : r = U.card - 2 := by omega
  have hD_eq : D = U.powersetCard (U.card - 2) := by rwa [← hr_eq]
  refine ⟨hU_567, hD_eq, ?_⟩
  have hU2_sub : U.powersetCard 2 ⊆ K :=
    (layer_shadow_two' hr3 hUr).symm.subset.trans (hDeq ▸ shadow_twins h.ac x y)
  have hDc : D.card = (U.powersetCard 2).card := by
    rw [hDeq, card_powersetCard, card_powersetCard, hUr,
      show (r + 2).choose r = (r + 2).choose 2 by
        simpa using Nat.choose_symm (n := r + 2) (k := 2) (by omega)]
  have hextra_le1 : (K \ U.powersetCard 2).card ≤ 1 := by
    have := card_sdiff_add_card_eq_card hU2_sub
    omega
  have hz_not_full : U.card = 7 → z ∈ U := fun hU7 => by
    by_contra hzU
    have hUeq : U = (rest x y F).erase z := eq_of_subset_of_card_le
      (subset_erase.mpr ⟨hU_sub_rest, hzU⟩)
      (by have := card_erase_add_one hzR; omega)
    have hge6 : 6 ≤ ((rest x y F).erase z).card := by rw [← hUeq, hU7]; decide
    have hr5 : U.card - 2 = r := by omega
    exact one_hole_no_full_rest h hx hy hxy hu hge6 (X := ∅)
      (by rw [← hUeq, hr5, ← hDeq]; exact sdiff_subset)
  have hdiff_er_ne : ((rest x y F \ U).erase z).Nonempty := by
    by_cases hU7 : U.card = 7
    · have hzU := hz_not_full hU7
      have hc : (rest x y F \ U).card = 1 := by
        rw [card_sdiff_of_subset hU_sub_rest, hrest_card, hU7]
      obtain ⟨w, hw⟩ := card_pos.mp (by omega : 0 < (rest x y F \ U).card)
      exact ⟨w, mem_erase.mpr ⟨fun e => (mem_sdiff.mp hw).2 (e ▸ hzU), hw⟩⟩
    · have hc : 2 ≤ (rest x y F \ U).card := by
        rw [card_sdiff_of_subset hU_sub_rest, hrest_card]; omega
      exact card_pos.mp (by
        by_cases hz : z ∈ rest x y F \ U
        · rw [card_erase_of_mem hz]; omega
        · rw [erase_eq_of_notMem hz]; omega)
  obtain ⟨w_ex, hw_ex⟩ := hdiff_er_ne
  obtain ⟨A_ex, hAexF, hxAex, hyAex, hwAex, u_ex, huAex, hux_ex, huy_ex, huw_ex, hex_sd⟩ :=
    pair_through_nonhole' h hxy hu hw_ex
  have hex_eq : K \ U.powersetCard 2 = {{u_ex, w_ex}} :=
    (eq_of_subset_of_card_le (singleton_subset_iff.mpr hex_sd)
      (by rw [card_singleton]; omega)).symm
  have hK_eq : K = U.powersetCard 2 ∪ {{u_ex, w_ex}} := by
    rw [← hex_eq, union_sdiff_of_subset hU2_sub]
  have hrig : ∀ A ∈ F, x ∈ A → y ∈ A → ∀ w ∈ (rest x y F \ U).erase z, w ∈ A →
      A = {x, y, u_ex, w_ex} := one_hole_ten_rigidity h hxy hex_eq
  have hsub_pair : (rest x y F \ U).erase z ⊆ {u_ex, w_ex} := fun w hw => by
    have hwz := (mem_erase.mp hw).1
    have hw_rest := (mem_sdiff.mp (mem_erase.mp hw).2).1
    obtain ⟨hwQ, hwx, hwy⟩ := pair_rest_iff.mp hw_rest
    have hnhole : ¬ Hole F x y w := fun hh =>
      hwz (mem_singleton.mp (hu ▸ in_missing.mpr ⟨hwQ, hwx, hwy, hh⟩))
    obtain ⟨A, hAF, hxA, hyA, hwA⟩ := not_not.mp
      (show ¬ ¬ ∃ A ∈ F, x ∈ A ∧ y ∈ A ∧ w ∈ A from hnhole)
    have hAeq := hrig A hAF hxA hyA w hw hwA
    rw [hAeq] at hwA
    simp only [mem_insert, mem_singleton] at hwA ⊢
    exact hwA.elim (fun e => (hwx e).elim)
      (fun o => o.elim (fun e => (hwy e).elim) id)
  have hAex_eq : A_ex = {x, y, u_ex, w_ex} := hrig A_ex hAexF hxAex hyAex w_ex hw_ex hwAex
  have hu_ex_z : u_ex ≠ z := fun e =>
    hz_miss.2.2.2 ⟨A_ex, hAexF, hxAex, hyAex, e ▸ huAex⟩
  have hw_ex_z : w_ex ≠ z := (mem_erase.mp hw_ex).1
  have hu_ex_rest : u_ex ∈ rest x y F :=
    pair_rest_iff.mpr ⟨in_used hAexF huAex, hux_ex, huy_ex⟩
  have hw_ex_nU : w_ex ∉ U := (mem_sdiff.mp (mem_erase.mp hw_ex).2).2
  have hsd_er : rest x y F \ insert z U = (rest x y F \ U).erase z := by
    ext i; simp only [mem_sdiff, mem_insert, mem_erase, not_or]
    exact ⟨fun ⟨h1, h2, h3⟩ => ⟨h2, h1, h3⟩, fun ⟨h2, h1, h3⟩ => ⟨h1, h2, h3⟩⟩
  rcases hU_567 with hU5 | hU6 | hU7
  · refine Or.inr (Or.inr (Or.inr ?_))
    have hsd : (rest x y F \ U).card = 3 := by
      rw [card_sdiff_of_subset hU_sub_rest, hrest_card, hU5]
    have hzU : z ∉ U := fun hzU => by
      have h3 : ((rest x y F \ U).erase z).card = 3 := by
        rw [erase_eq_of_notMem (fun hm => (mem_sdiff.mp hm).2 hzU), hsd]
      have := (card_le_card hsub_pair).trans (card_le_two (a := u_ex) (b := w_ex))
      omega
    have hc : ((rest x y F \ U).erase z).card = 2 := by
      rw [card_erase_of_mem (mem_sdiff.mpr ⟨hzR, hzU⟩), hsd]
    have hsd_eq : rest x y F \ insert z U = {u_ex, w_ex} := by
      rw [hsd_er]; exact eq_of_subset_of_card_le hsub_pair (by rw [hc]; exact card_le_two)
    have hu_in_sd : u_ex ∈ rest x y F \ insert z U := hsd_eq.symm ▸ mem_insert_self _ _
    have hw_in_sd : w_ex ∈ rest x y F \ insert z U :=
      hsd_eq.symm ▸ mem_insert_of_mem (mem_singleton_self _)
    exact ⟨hU5, hzU, u_ex, w_ex, huw_ex, (mem_sdiff.mp hu_in_sd).2, (mem_sdiff.mp hw_in_sd).2,
      hu_ex_z, hw_ex_z, hsd_eq, hK_eq, fun A hAF hxA hyA h12 =>
        h12.elim (hrig A hAF hxA hyA u_ex (hsd_er ▸ hu_in_sd))
          (hrig A hAF hxA hyA w_ex (hsd_er ▸ hw_in_sd))⟩
  · have hsd : (rest x y F \ U).card = 2 := by
      rw [card_sdiff_of_subset hU_sub_rest, hrest_card, hU6]
    by_cases hzU : z ∈ U
    · refine Or.inr (Or.inl ?_)
      have hEq1 : (rest x y F \ U).erase z = rest x y F \ U :=
        erase_eq_of_notMem (fun hm => (mem_sdiff.mp hm).2 hzU)
      have hsd_eq : rest x y F \ U = {u_ex, w_ex} :=
        eq_of_subset_of_card_le (hEq1 ▸ hsub_pair) (by rw [hsd]; exact card_le_two)
      have hu_in_sd : u_ex ∈ rest x y F \ U := hsd_eq.symm ▸ mem_insert_self _ _
      have hw_in_sd : w_ex ∈ rest x y F \ U :=
        hsd_eq.symm ▸ mem_insert_of_mem (mem_singleton_self _)
      exact ⟨hU6, hzU, u_ex, w_ex, huw_ex, (mem_sdiff.mp hu_in_sd).2, hw_ex_nU, hu_ex_z, hw_ex_z,
        hsd_eq, hK_eq, fun A hAF hxA hyA h12 =>
          h12.elim (hrig A hAF hxA hyA u_ex (hEq1.symm ▸ hu_in_sd))
            (hrig A hAF hxA hyA w_ex (hEq1.symm ▸ hw_in_sd))⟩
    · refine Or.inr (Or.inr (Or.inl ?_))
      have hsd_eq : rest x y F \ insert z U = {w_ex} := by
        rw [hsd_er]
        exact (eq_of_subset_of_card_le (singleton_subset_iff.mpr hw_ex)
          (by rw [card_singleton, card_erase_of_mem (mem_sdiff.mpr ⟨hzR, hzU⟩), hsd])).symm
      have hu_inU : u_ex ∈ U := by
        by_contra hnuU
        have hm : u_ex ∈ rest x y F \ insert z U :=
          mem_sdiff.mpr ⟨hu_ex_rest, by simp [hu_ex_z, hnuU]⟩
        rw [hsd_eq, mem_singleton] at hm
        exact huw_ex hm
      exact ⟨hU6, hzU, w_ex, u_ex,
        (mem_sdiff.mp (hsd_eq.symm ▸ mem_singleton_self _)).2, hu_inU, hw_ex_z,
        hsd_eq, hK_eq, fun A hAF hxA hyA hwA => hrig A hAF hxA hyA w_ex hw_ex hwA⟩
  · refine Or.inl ?_
    have hzU := hz_not_full hU7
    have hsd : (rest x y F \ U).card = 1 := by
      rw [card_sdiff_of_subset hU_sub_rest, hrest_card, hU7]
    have hsd_eq : rest x y F \ U = {w_ex} :=
      (eq_of_subset_of_card_le (singleton_subset_iff.mpr (mem_erase.mp hw_ex).2)
        (by rw [card_singleton, hsd])).symm
    have hu_inU : u_ex ∈ U := by
      by_contra hnuU
      have hm : u_ex ∈ rest x y F \ U := mem_sdiff.mpr ⟨hu_ex_rest, hnuU⟩
      rw [hsd_eq, mem_singleton] at hm
      exact huw_ex hm
    exact ⟨hU7, hzU, w_ex, u_ex, hw_ex_nU, hu_inU, hw_ex_z,
      hsd_eq, hK_eq, fun A hAF hxA hyA hwA => hrig A hAF hxA hyA w_ex hw_ex hwA⟩

end VCShadow.Sections
#print axioms VCShadow.Sections.one_hole_ten_classify_of_le_seven