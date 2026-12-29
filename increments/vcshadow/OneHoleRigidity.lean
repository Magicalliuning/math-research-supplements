import TenFiniteThree

/-!
# Rigidity of small double sections at a single-hole pair in dimension three

Let `F` be a `Failure3` family with a single-hole pair `missingLink F x y = {z}`
and let `D := twins x y F`, `K := twins x y (shadow 3 F)`, `U := usedPoints D`.
Whenever `U.card ≤ 6`:

1. `D` cannot be a single-omission layer `U.powersetCard r \ {X}` (since
   `Failure3.support_ge_ten` implies `|(rest x y F) \ U| ≥ 2`, so some
   `w ∈ (rest x y F \ U).erase z` lies in a 4-set with `{x, y}`, forcing an
   extra pair in `K \ U.powersetCard 2` and `|K| ≥ |D| + 2`).
2. Hence `D = U.powersetCard r` with `r ∈ {3, 4}` and `U.card = r + 2 ∈ {5, 6}`.
3. There exists a unique pair `{u0, w0} ∉ U.powersetCard 2` such that
   `K = U.powersetCard 2 ∪ {{u0, w0}}`, `(rest x y F \ U).erase z ⊆ {u0, w0}`,
   and every `A ∈ F` containing `{x, y}` and a point of `(rest x y F \ U).erase z`
   equals `{x, y, u0, w0}`.
4. In particular, `(usedPoints F).card ≤ 11`, and if `z ∈ U` then
   `(usedPoints F).card = 10`, `U.card = 6`, and `rest x y F \ U = {u0, w0}`.
-/
namespace VCShadow.Sections
open Finset
variable {α : Type*} [DecidableEq α] [Fintype α] {F : Finset (Finset α)}
  {x y z : α}

omit [Fintype α] in
private theorem layer_shadow_two {U : Finset α} {r : ℕ}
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
private theorem layer_minus_one_shadow_two {U X : Finset α} {r : ℕ}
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
private theorem pair_through_nonhole (h : Failure3 F)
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
  obtain ⟨A, hAF, hxA, hyA, hwA⟩ := not_not.mp (show ¬ ¬ ∃ A ∈ F, x ∈ A ∧ y ∈ A ∧ w ∈ A from hnhole)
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

theorem one_hole_small_twins_rigid (h : Failure3 F)
    (hx : x ∈ usedPoints F) (hy : y ∈ usedPoints F) (hxy : x ≠ y)
    (hu : missingLink F x y = {z})
    (hsmall : (usedPoints (twins x y F)).card ≤ 6) :
    let D := twins x y F
    let K := twins x y (shadow 3 F)
    let U := usedPoints D
    ∃ r, (r = 3 ∨ r = 4) ∧ U.card = r + 2 ∧ D = U.powersetCard r ∧
      ∃ u0 w0, u0 ≠ w0 ∧ ({u0, w0} : Finset α) ∉ U.powersetCard 2 ∧
        K = U.powersetCard 2 ∪ {{u0, w0}} ∧
        (rest x y F \ U).erase z ⊆ {u0, w0} ∧
        (∀ A ∈ F, x ∈ A → y ∈ A → ∀ w ∈ (rest x y F \ U).erase z, w ∈ A →
          A = {x, y, u0, w0}) ∧
        (usedPoints F).card ≤ 11 ∧
        (z ∈ U → (usedPoints F).card = 10 ∧ U.card = 6 ∧ rest x y F \ U = {u0, w0}) := by
  intro D K U
  have h1 := cut_identity h.ac x y
  have h2 := cut_identity (shadow_ac 3 F) x y
  have hallow := single_allowance hxy hu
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
  have hQ10 : 10 ≤ (usedPoints F).card := h.support_ge_ten
  have hDne : D.Nonempty := by
    by_contra! hDe
    have hUempty : U = ∅ := by
      change usedPoints D = ∅; rw [hDe]; ext i; simp [mem_used]
    have hrest_er_ge7 : 7 ≤ ((rest x y F).erase z).card := by
      by_cases hz : z ∈ rest x y F
      · rw [card_erase_of_mem hz]; omega
      · rw [erase_eq_of_notMem hz]; omega
    obtain ⟨w1, hw1⟩ := card_pos.mp (show 0 < ((rest x y F).erase z).card by omega)
    have hw1' : w1 ∈ (rest x y F \ U).erase z := by rwa [hUempty, sdiff_empty]
    obtain ⟨_, _, _, _, _, u1, _, _, _, _, h1_sd⟩ := pair_through_nonhole h hxy hu hw1'
    have hsub2 : ((rest x y F).erase z \ {u1, w1}).Nonempty := card_pos.mp (by
      have hc := card_sdiff_add_card_inter ((rest x y F).erase z) {u1, w1}
      have hi : (((rest x y F).erase z) ∩ {u1, w1}).card ≤ 2 :=
        (card_le_card inter_subset_right).trans card_le_two
      omega)
    obtain ⟨w2, hw2_mem⟩ := hsub2
    obtain ⟨hw2_er, hw2_n⟩ := mem_sdiff.mp hw2_mem
    have hw2' : w2 ∈ (rest x y F \ U).erase z := by rwa [hUempty, sdiff_empty]
    obtain ⟨_, _, _, _, _, u2, _, _, _, _, h2_sd⟩ := pair_through_nonhole h hxy hu hw2'
    have hsub3 : ((rest x y F).erase z \ ({u1, w1} ∪ {u2, w2})).Nonempty := card_pos.mp (by
      have hc := card_sdiff_add_card_inter ((rest x y F).erase z) ({u1, w1} ∪ {u2, w2})
      have hi : (((rest x y F).erase z) ∩ ({u1, w1} ∪ {u2, w2})).card ≤ 4 :=
        (card_le_card inter_subset_right).trans ((card_union_le _ _).trans
          (Nat.add_le_add card_le_two card_le_two))
      omega)
    obtain ⟨w3, hw3_mem⟩ := hsub3
    obtain ⟨hw3_er, hw3_n⟩ := mem_sdiff.mp hw3_mem
    have hw3' : w3 ∈ (rest x y F \ U).erase z := by rwa [hUempty, sdiff_empty]
    obtain ⟨_, _, _, _, _, u3, _, _, _, _, h3_sd⟩ := pair_through_nonhole h hxy hu hw3'
    have hne12 : ({u1, w1} : Finset α) ≠ {u2, w2} := fun he =>
      hw2_n (he ▸ mem_insert_of_mem (mem_singleton_self w2))
    have hne13 : ({u1, w1} : Finset α) ≠ {u3, w3} := fun he =>
      hw3_n (mem_union_left _ (he ▸ mem_insert_of_mem (mem_singleton_self w3)))
    have hne23 : ({u2, w2} : Finset α) ≠ {u3, w3} := fun he =>
      hw3_n (mem_union_right _ (he ▸ mem_insert_of_mem (mem_singleton_self w3)))
    have hKge3 : 3 ≤ (twins x y (shadow 3 F)).card := by
      have hc := card_le_card (show
        ({({u1, w1} : Finset α), {u2, w2}, {u3, w3}} : Finset (Finset α)) ⊆
          twins x y (shadow 3 F) by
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
    change (cut x y F).card + D.card = F.card at h1
    change (cut x y (shadow 3 F)).card + (twins x y (shadow 3 F)).card = (shadow 3 F).card at h2
    rw [hDe, card_empty] at h1
    have := h.bad
    omega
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
  have hU_le6 : U.card ≤ 6 := hsmall
  have hdiff_ge2 : 2 ≤ (rest x y F \ U).card := by
    rw [card_sdiff_of_subset hU_sub_rest]; omega
  have hdiff_er_ne : ((rest x y F \ U).erase z).Nonempty := card_pos.mp (by
    by_cases hz : z ∈ rest x y F \ U
    · rw [card_erase_of_mem hz]; omega
    · rw [erase_eq_of_notMem hz]; omega)
  obtain ⟨w_ex, hw_ex⟩ := hdiff_er_ne
  obtain ⟨_, _, _, _, _, u_ex, _, _, _, _, hex_extra⟩ :=
    pair_through_nonhole h hxy hu hw_ex
  have hcls := six_gap_one_classify hDne hDac hDvc hDl hDgap hsmall
  have hlayer : ∃ r, 3 ≤ r ∧ U.card = r + 2 ∧ D = U.powersetCard r := by
    rcases hcls with ⟨r, Q', hr, hQ', hD'⟩ | ⟨r, X, hr, hUr, hX, hD'⟩
    · have hQ'U : Q' = U := by
        ext i; constructor
        · intro hiQ'
          obtain ⟨A, hAi, hAQ', hAc⟩ := exists_subsuperset_card_eq (n := r)
            (singleton_subset_iff.mpr hiQ') (by rw [card_singleton]; omega) (by rw [hQ']; omega)
          exact in_used (hD'.symm ▸ mem_powersetCard.mpr ⟨hAQ', hAc⟩) (hAi (mem_singleton_self i))
        · intro hiU
          obtain ⟨A, hA, hiA⟩ := mem_used.mp hiU
          exact (mem_powersetCard.mp (hD' ▸ hA)).1 hiA
      exact ⟨r, by omega, by rw [← hQ'U, hQ'], by rw [← hQ'U, hD']⟩
    · exfalso
      have hU2_sub : U.powersetCard 2 ⊆ K :=
        (layer_minus_one_shadow_two hr hUr (X := X)).symm.subset.trans
          (hD' ▸ shadow_twins h.ac x y)
      have hsubK : insert ({u_ex, w_ex} : Finset α) (U.powersetCard 2) ⊆ K :=
        insert_subset_iff.mpr ⟨(mem_sdiff.mp hex_extra).1, hU2_sub⟩
      change U.card = r + 2 at hUr
      have hDc : D.card = (r + 2).choose 2 - 1 := by
        rw [hD', card_sdiff_of_subset (singleton_subset_iff.mpr hX), card_singleton,
          card_powersetCard, show (usedPoints D) = U from rfl, hUr,
          show (r + 2).choose r = (r + 2).choose 2 by
            simpa using Nat.choose_symm (n := r + 2) (k := 2) (by omega)]
      have hpos : 1 ≤ (r + 2).choose 2 :=
        le_trans (by decide : 1 ≤ Nat.choose 5 2) (Nat.choose_le_choose 2 (by omega))
      have hc := card_le_card hsubK
      rw [card_insert_of_notMem (mem_sdiff.mp hex_extra).2, card_powersetCard, hUr] at hc
      omega
  obtain ⟨r, hr3, hUr, hDeq⟩ := hlayer
  have hr34 : r = 3 ∨ r = 4 := by omega
  have hU2_sub : U.powersetCard 2 ⊆ K :=
    (layer_shadow_two hr3 hUr).symm.subset.trans (hDeq ▸ shadow_twins h.ac x y)
  have hDc : D.card = (U.powersetCard 2).card := by
    rw [hDeq, card_powersetCard, card_powersetCard, hUr,
      show (r + 2).choose r = (r + 2).choose 2 by
        simpa using Nat.choose_symm (n := r + 2) (k := 2) (by omega)]
  have hKeq : K = U.powersetCard 2 ∪ {{u_ex, w_ex}} := by
    have hsub : insert ({u_ex, w_ex} : Finset α) (U.powersetCard 2) ⊆ K :=
      insert_subset_iff.mpr ⟨(mem_sdiff.mp hex_extra).1, hU2_sub⟩
    have hc : K.card ≤ (insert ({u_ex, w_ex} : Finset α) (U.powersetCard 2)).card := by
      rw [card_insert_of_notMem (mem_sdiff.mp hex_extra).2, ← hDc]; exact hKgap
    rw [← eq_of_subset_of_card_le hsub hc, insert_eq, union_comm]
  have hpair_uniq (E : Finset α) (hEK : E ∈ K) (hEnU : E ∉ U.powersetCard 2) :
      E = {u_ex, w_ex} := by
    rw [hKeq, mem_union, mem_singleton] at hEK
    exact hEK.resolve_left hEnU
  have hne_uw : u_ex ≠ w_ex := by
    intro e; subst e
    have hK2 : ∀ E ∈ K, E.card = 2 := fun E hE => by
      have hEc := (mem_shadow.mp (twins_lift (shadow_ac 3 F) hE).2.2.1).1
      rw [card_insert_of_notMem (twins_lift (shadow_ac 3 F) hE).1] at hEc; omega
    have h1 := hK2 {u_ex, u_ex} (mem_sdiff.mp hex_extra).1
    simp at h1
  have hsub_er : (rest x y F \ U).erase z ⊆ {u_ex, w_ex} := by
    intro w hw
    obtain ⟨_, _, _, _, _, u, _, _, _, _, huw_sd⟩ := pair_through_nonhole h hxy hu hw
    have heq := hpair_uniq {u, w} (mem_sdiff.mp huw_sd).1 (mem_sdiff.mp huw_sd).2
    exact heq ▸ mem_insert_of_mem (mem_singleton_self w)
  have hA_uniq : ∀ A ∈ F, x ∈ A → y ∈ A → ∀ w ∈ (rest x y F \ U).erase z, w ∈ A →
      A = {x, y, u_ex, w_ex} := by
    intro A hAF hxA hyA w hw hwA
    have hw_nU : w ∉ U := (mem_sdiff.mp (mem_erase.mp hw).2).2
    have hwx : w ≠ x := (pair_rest_iff.mp (mem_sdiff.mp (mem_erase.mp hw).2).1).2.1
    have hwy : w ≠ y := (pair_rest_iff.mp (mem_sdiff.mp (mem_erase.mp hw).2).1).2.2
    have hsub : A ⊆ {x, y, u_ex, w_ex} := by
      intro v hvA
      by_cases hvx : v = x; · simp [hvx]
      by_cases hvy : v = y; · simp [hvy]
      by_cases hvw : v = w
      · have hm : w ∈ ({u_ex, w_ex} : Finset α) := hsub_er hw
        subst hvw
        rcases mem_insert.mp hm with rfl | hm'
        · exact mem_insert_of_mem (mem_insert_of_mem (mem_insert_self _ _))
        · exact mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem hm'))
      have hvw_K : ({v, w} : Finset α) ∈ K := by
        rw [swap_pair_iff hxy hvx hvy hwx hwy hvw]
        exact ⟨fun hh => hh ⟨A, hAF, hxA, hvA, hwA⟩, fun hh => hh ⟨A, hAF, hyA, hvA, hwA⟩⟩
      have hvw_nU2 : ({v, w} : Finset α) ∉ U.powersetCard 2 := fun hm =>
        hw_nU ((mem_powersetCard.mp hm).1 (mem_insert_of_mem (mem_singleton_self w)))
      have hm : v ∈ ({u_ex, w_ex} : Finset α) :=
        hpair_uniq {v, w} hvw_K hvw_nU2 ▸ mem_insert_self v {w}
      rcases mem_insert.mp hm with rfl | hm'
      · exact mem_insert_of_mem (mem_insert_of_mem (mem_insert_self _ _))
      · exact mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem hm'))
    have hA4 : 4 ≤ A.card := h.large A hAF
    have h4_le : ({x, y, u_ex, w_ex} : Finset α).card ≤ 4 :=
      (card_insert_le _ _).trans (Nat.succ_le_succ ((card_insert_le _ _).trans
        (Nat.succ_le_succ ((card_insert_le _ _).trans (by simp)))))
    exact eq_of_subset_of_card_le hsub (h4_le.trans hA4)
  have hQ_le11 : (usedPoints F).card ≤ 11 := by
    have hdiff_le3 : (rest x y F \ U).card ≤ 3 := by
      have hsub' : rest x y F \ U ⊆ insert z {u_ex, w_ex} := fun w hw => by
        by_cases hwz : w = z
        · exact hwz ▸ mem_insert_self _ _
        · exact mem_insert_of_mem (hsub_er (mem_erase.mpr ⟨hwz, hw⟩))
      exact (card_le_card hsub').trans
        ((card_insert_le _ _).trans (Nat.succ_le_succ (card_le_two)))
    have hsd := card_sdiff_of_subset hU_sub_rest
    omega
  have hz_case : z ∈ U → (usedPoints F).card = 10 ∧ U.card = 6 ∧ rest x y F \ U = {u_ex, w_ex} := by
    intro hzU
    have hnz : z ∉ rest x y F \ U := fun hm => (mem_sdiff.mp hm).2 hzU
    have hsub' : rest x y F \ U ⊆ {u_ex, w_ex} := by
      rw [← erase_eq_of_notMem hnz]; exact hsub_er
    have hle2 : (rest x y F \ U).card ≤ 2 := (card_le_card hsub').trans (by rw [card_pair hne_uw])
    have hsd := card_sdiff_of_subset hU_sub_rest
    have hQ10' : (usedPoints F).card = 10 := by omega
    have hU6' : U.card = 6 := by omega
    have hdiff2 : (rest x y F \ U).card = 2 := by omega
    have heq' : rest x y F \ U = {u_ex, w_ex} :=
      eq_of_subset_of_card_le hsub' (by rw [card_pair hne_uw, hdiff2])
    exact ⟨hQ10', hU6', heq'⟩
  exact ⟨r, hr34, hUr, hDeq, u_ex, w_ex, hne_uw, (mem_sdiff.mp hex_extra).2,
    hKeq, hsub_er, hA_uniq, hQ_le11, hz_case⟩

end VCShadow.Sections
#print axioms VCShadow.Sections.one_hole_small_twins_rigid
