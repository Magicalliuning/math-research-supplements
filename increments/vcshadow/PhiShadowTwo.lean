import PhiShadow

/-!
# Universal shadow-two floor for `|shat C| ≤ 2` (`2 * |C| ≤ |shadow 2 C| + 3`)

Extending `PhiShadow` to arbitrary finite ground sets and arbitrary `|C|` with
`(shatteredPairs C).card ≤ 2`:

1. (`vc2_le3_card_le_shat1`) Every VC-2 antichain `A` with `2 ≤ A.card` and
   `(shatteredPairs A).card ≤ 3` satisfies `A.card ≤ (shat1 A).card`.
2. (`vc2_le3_common_inter_used_add_eq`) Whenever `1 ≤ (usedPoints M \ shat1 M).card`
   and `(shatteredPairs M).card ≤ 3` (`IsAC M`, `M.vcDim ≤ 2`, `2 ≤ M.card`),
   for **every** `Q : Finset α`:
   `2 * M.card + (usedPoints M \ shat1 M).card ≤ (usedPoints M).card + |E_Q M| + |shat1 M \ Q|`.
3. (`vc2_shat_eq_one_large1_used_add_eq`) Every antichain `M` with `Large 1 M`
   and `(shatteredPairs M).card = 1` satisfies, for **every** `Q : Finset α`:
   `2 * M.card ≤ (usedPoints M).card + |E_Q M| + |shat1 M \ Q|` (zero excess!).
4. (`vc2_le2_common_inter_shadow_surplus`) Common-intersection shadow surplus for
   `N` with `N.vcDim ≤ 2`, `(shatteredPairs N).card ≤ 2`, `Large 2 N`, `2 ≤ N.card`.
5. (`shat_eq_two_large2_shadow`, `shat_le_two_large2_shadow`) **Universal `|shat| ≤ 2` shadow floor**:
   every VC-2 antichain `C` with `Large 2 C` (`3 ≤ |A|`) and
   `(shatteredPairs C).card ≤ 2` satisfies `2 * C.card ≤ (shadow 2 C).card + 3`
   on **arbitrary finite ground sets**.
-/

namespace VCShadow.Sections
open Finset
variable {α : Type*} [DecidableEq α]

private theorem shatters_mono_p2 {F : Finset (Finset α)} {P E : Finset α}
    (hE : F.Shatters E) (hPE : P ⊆ E) : F.Shatters P := fun S hSP => by
  obtain ⟨A, hAF, hEq⟩ := hE (hSP.trans hPE)
  refine ⟨A, hAF, ?_⟩
  ext i; simp only [mem_inter]
  constructor
  · rintro ⟨hiP, hiA⟩
    have : i ∈ E ∩ A := mem_inter.mpr ⟨hPE hiP, hiA⟩
    rwa [hEq] at this
  · intro hiS
    have : i ∈ E ∩ A := hEq.symm ▸ hiS
    exact ⟨hSP hiS, (mem_inter.mp this).2⟩

private theorem choose_two_ge_self2 {k : ℕ} (hk : 3 ≤ k) : k ≤ k.choose 2 := by
  induction k, hk using Nat.le_induction with
  | base => decide
  | succ m hm ih =>
    rw [Nat.choose_succ_succ, Nat.choose_one_right, show Nat.succ 1 = 2 by rfl]
    omega

private theorem shat1_member_sub_p2 [Fintype α] (F : Finset (Finset α)) (x : α) :
    shat1 (F.memberSubfamily x) ⊆ (shat1 F).erase x := fun y hy => by
  have hyx : y ≠ x := fun hxy => by
    subst hxy
    obtain ⟨S, hSM, hEq⟩ := mem_shat1.mp hy (Subset.rfl : ({y} : Finset α) ⊆ {y})
    have hyS : y ∈ S := (mem_inter.mp (hEq.symm ▸ mem_singleton_self y)).2
    exact (mem_memberSubfamily.mp hSM).2 hyS
  refine mem_erase.mpr ⟨hyx, mem_shat1.mpr fun S hS => ?_⟩
  obtain ⟨A, hAM, hEq⟩ := mem_shat1.mp hy hS
  refine ⟨insert x A, (mem_memberSubfamily.mp hAM).1, ?_⟩
  rw [← hEq]; ext i; simp only [mem_inter, mem_insert]
  exact ⟨fun ⟨hiy, hi⟩ => ⟨hiy, hi.resolve_left (fun h => hyx ((mem_singleton.mp hiy).symm ▸ h))⟩,
    fun ⟨hiy, hi⟩ => ⟨hiy, Or.inr hi⟩⟩

private theorem shat1_nonmember_sub_p2 [Fintype α] (F : Finset (Finset α)) (x : α) :
    shat1 (F.nonMemberSubfamily x) ⊆ (shat1 F).erase x := fun y hy => by
  have hyx : y ≠ x := fun hxy => by
    subst hxy
    obtain ⟨S, hSN, hEq⟩ := mem_shat1.mp hy (Subset.rfl : ({y} : Finset α) ⊆ {y})
    have hyS : y ∈ S := (mem_inter.mp (hEq.symm ▸ mem_singleton_self y)).2
    exact (mem_nonMemberSubfamily.mp hSN).2 hyS
  refine mem_erase.mpr ⟨hyx, mem_shat1.mpr fun S hS => ?_⟩
  obtain ⟨A, hAN, hEq⟩ := mem_shat1.mp hy hS
  exact ⟨A, (mem_nonMemberSubfamily.mp hAN).1, hEq⟩

private theorem used_member_sub_erase_p2 (F : Finset (Finset α)) (x : α) :
    usedPoints (F.memberSubfamily x) ⊆ (usedPoints F).erase x := fun i hi => by
  obtain ⟨A, hA, hiA⟩ := mem_used.mp hi
  obtain ⟨hAF, hnxA⟩ := mem_memberSubfamily.mp hA
  exact mem_erase.mpr ⟨fun h => hnxA (h ▸ hiA), in_used hAF (mem_insert_of_mem hiA)⟩

private theorem used_nonmember_sub_erase_p2 (F : Finset (Finset α)) (x : α) :
    usedPoints (F.nonMemberSubfamily x) ⊆ (usedPoints F).erase x := fun i hi => by
  obtain ⟨A, hA, hiA⟩ := mem_used.mp hi
  obtain ⟨hAF, hnxA⟩ := mem_nonMemberSubfamily.mp hA
  exact mem_erase.mpr ⟨fun h => hnxA (h ▸ hiA), in_used hAF hiA⟩

private theorem vc1_of_shat_empty_p2 [Fintype α] {F : Finset (Finset α)}
    (h0 : (shatteredPairs F).card = 0) : F.vcDim ≤ 1 := by
  refine vc_iff.mpr fun E hE => ?_
  by_contra! hge2
  obtain ⟨P, hPE, hPc2⟩ := exists_subset_card_eq hge2
  have hPin : P ∈ shatteredPairs F := mem_filter.mpr ⟨mem_shatterer.mpr (shatters_mono_p2 hE hPE), hPc2⟩
  have := card_pos.mpr ⟨P, hPin⟩; omega

private theorem shat_pair_of_inter_shat1 [Fintype α] {F : Finset (Finset α)} {a y : α}
    (hyM : y ∈ shat1 (F.memberSubfamily a)) (hyN : y ∈ shat1 (F.nonMemberSubfamily a)) :
    ({a, y} : Finset α) ∈ shatteredPairs F := by
  have hya : y ≠ a := (mem_erase.mp (shat1_member_sub_p2 F a hyM)).1
  refine mem_filter.mpr ⟨mem_shatterer.mpr fun S hS => ?_, card_pair hya.symm⟩
  by_cases haS : a ∈ S
  · obtain ⟨A, hAM, hEq⟩ := mem_shat1.mp hyM (show S.erase a ⊆ {y} by
      intro i hi; exact (mem_insert.mp (hS (mem_of_mem_erase hi))).resolve_left (mem_erase.mp hi).1)
    refine ⟨insert a A, (mem_memberSubfamily.mp hAM).1, ?_⟩
    ext i; simp only [mem_inter, mem_insert, mem_singleton]
    constructor
    · rintro ⟨hia | hiy, hi⟩
      · exact hia ▸ haS
      · rw [hiy] at hi ⊢
        have : y ∈ ({y} : Finset α) ∩ A := mem_inter.mpr ⟨mem_singleton_self y, hi.resolve_left hya⟩
        rw [hEq] at this; exact mem_of_mem_erase this
    · intro hiS
      by_cases hia : i = a
      · exact ⟨Or.inl hia, Or.inl hia⟩
      · have hiy : i = y := mem_singleton.mp ((mem_insert.mp (hS hiS)).resolve_left hia)
        rw [hiy] at hiS ⊢
        have : y ∈ ({y} : Finset α) ∩ A := hEq.symm ▸ mem_erase.mpr ⟨hya, hiS⟩
        exact ⟨Or.inr rfl, Or.inr (mem_inter.mp this).2⟩
  · obtain ⟨A, hAN, hEq⟩ := mem_shat1.mp hyN (show S ⊆ {y} by
      intro i hi; exact (mem_insert.mp (hS hi)).resolve_left (fun h => haS (h ▸ hi)))
    refine ⟨A, (mem_nonMemberSubfamily.mp hAN).1, ?_⟩
    ext i; simp only [mem_inter, mem_insert, mem_singleton]
    constructor
    · rintro ⟨hia | hiy, hi⟩
      · exact ((mem_nonMemberSubfamily.mp hAN).2 (hia ▸ hi)).elim
      · rw [hiy] at hi ⊢
        have : y ∈ ({y} : Finset α) ∩ A := mem_inter.mpr ⟨mem_singleton_self y, hi⟩
        rwa [hEq] at this
    · intro hiS
      have hia : i ≠ a := fun h => haS (h ▸ hiS)
      have hiy : i = y := mem_singleton.mp ((mem_insert.mp (hS hiS)).resolve_left hia)
      rw [hiy] at hiS ⊢
      have : y ∈ ({y} : Finset α) ∩ A := hEq.symm ▸ hiS
      exact ⟨Or.inr rfl, (mem_inter.mp this).2⟩

private theorem shat_pair_split_sides [Fintype α] {F : Finset (Finset α)} {a b : α}
    (hab : a ≠ b) (hP : ({a, b} : Finset α) ∈ shatteredPairs F) :
    b ∈ shat1 (F.memberSubfamily a) ∧ b ∈ shat1 (F.nonMemberSubfamily a) ∧
    2 ≤ (F.memberSubfamily a).card ∧ 2 ≤ (F.nonMemberSubfamily a).card := by
  have hsh : F.Shatters {a, b} := mem_shatterer.mp (mem_filter.mp hP).1
  have hbM : b ∈ shat1 (F.memberSubfamily a) := mem_shat1.mpr fun S hS => by
    rcases S.eq_empty_or_nonempty with rfl | hSne
    · obtain ⟨A, hAF, hEq⟩ := hsh (singleton_subset_iff.mpr (mem_insert_self a {b}))
      have haA : a ∈ A := (mem_inter.mp (hEq.symm ▸ mem_singleton_self a)).2
      have hnbA : b ∉ A := fun hbA => hab.symm (mem_singleton.mp (hEq ▸ mem_inter.mpr ⟨mem_insert_of_mem (mem_singleton_self b), hbA⟩))
      refine ⟨A.erase a, mem_memberSubfamily.mpr ⟨by rwa [insert_erase haA], notMem_erase a A⟩, ?_⟩
      ext i; simp only [mem_inter, mem_singleton, mem_erase, notMem_empty, iff_false, not_and]
      rintro rfl _ hbA; exact hnbA hbA
    · have hSb : S = {b} := eq_of_subset_of_card_le hS (by rw [card_singleton]; exact card_pos.mpr hSne)
      subst hSb
      obtain ⟨A, hAF, hEq⟩ := hsh (Subset.rfl : ({a, b} : Finset α) ⊆ {a, b})
      have haA : a ∈ A := (mem_inter.mp (hEq.symm ▸ mem_insert_self a {b})).2
      have hbA : b ∈ A := (mem_inter.mp (hEq.symm ▸ mem_insert_of_mem (mem_singleton_self b))).2
      refine ⟨A.erase a, mem_memberSubfamily.mpr ⟨by rwa [insert_erase haA], notMem_erase a A⟩, ?_⟩
      ext i; simp only [mem_inter, mem_singleton, mem_erase, and_iff_left_iff_imp]; rintro rfl; exact ⟨hab.symm, hbA⟩
  have hbN : b ∈ shat1 (F.nonMemberSubfamily a) := mem_shat1.mpr fun S hS => by
    rcases S.eq_empty_or_nonempty with rfl | hSne
    · obtain ⟨A, hAF, hEq⟩ := hsh (empty_subset _)
      have hnaA : a ∉ A := fun haA => notMem_empty a (hEq ▸ mem_inter.mpr ⟨mem_insert_self a {b}, haA⟩)
      have hnbA : b ∉ A := fun hbA => notMem_empty b (hEq ▸ mem_inter.mpr ⟨mem_insert_of_mem (mem_singleton_self b), hbA⟩)
      refine ⟨A, mem_nonMemberSubfamily.mpr ⟨hAF, hnaA⟩, ?_⟩
      ext i; simp only [mem_inter, mem_singleton, notMem_empty, iff_false, not_and]; rintro rfl; exact hnbA
    · have hSb : S = {b} := eq_of_subset_of_card_le hS (by rw [card_singleton]; exact card_pos.mpr hSne)
      subst hSb
      obtain ⟨A, hAF, hEq⟩ := hsh (singleton_subset_iff.mpr (mem_insert_of_mem (mem_singleton_self b)))
      have hnaA : a ∉ A := fun haA => hab (mem_singleton.mp (hEq ▸ mem_inter.mpr ⟨mem_insert_self a {b}, haA⟩))
      have hbA : b ∈ A := (mem_inter.mp (hEq.symm ▸ mem_singleton_self b)).2
      refine ⟨A, mem_nonMemberSubfamily.mpr ⟨hAF, hnaA⟩, ?_⟩
      ext i; simp only [mem_inter, mem_singleton, and_iff_left_iff_imp]; rintro rfl; exact hbA
  have hM2 : 2 ≤ (F.memberSubfamily a).card := by
    obtain ⟨A1, h1, hEq1⟩ := mem_shat1.mp hbM (empty_subset _)
    obtain ⟨A2, h2, hEq2⟩ := mem_shat1.mp hbM (Subset.rfl : ({b} : Finset α) ⊆ {b})
    have hne : A1 ≠ A2 := fun h => by subst h; rw [hEq1] at hEq2; exact notMem_empty b (hEq2.symm ▸ mem_singleton_self b)
    exact one_lt_card.mpr ⟨A1, h1, A2, h2, hne⟩
  have hN2 : 2 ≤ (F.nonMemberSubfamily a).card := by
    obtain ⟨A1, h1, hEq1⟩ := mem_shat1.mp hbN (empty_subset _)
    obtain ⟨A2, h2, hEq2⟩ := mem_shat1.mp hbN (Subset.rfl : ({b} : Finset α) ⊆ {b})
    have hne : A1 ≠ A2 := fun h => by subst h; rw [hEq1] at hEq2; exact notMem_empty b (hEq2.symm ▸ mem_singleton_self b)
    exact one_lt_card.mpr ⟨A1, h1, A2, h2, hne⟩
  exact ⟨hbM, hbN, hM2, hN2⟩

private theorem shat_member_sub_p2 [Fintype α] (F : Finset (Finset α)) (a : α) :
    shatteredPairs (F.memberSubfamily a) ⊆ (shatteredPairs F).filter fun P => a ∉ P := fun P hP => by
  obtain ⟨hsh_m, hPc⟩ := mem_filter.mp hP
  have hsh := mem_shatterer.mp hsh_m
  have hna : a ∉ P := fun haP => by
    obtain ⟨A, hAM, hPA⟩ := hsh.exists_superset
    exact (mem_memberSubfamily.mp hAM).2 (hPA haP)
  have hshF : F.Shatters P := fun S hSP => by
    obtain ⟨A, hAM, hEq⟩ := hsh hSP
    refine ⟨insert a A, (mem_memberSubfamily.mp hAM).1, ?_⟩
    rw [← hEq]; ext i; simp only [mem_inter, mem_insert]
    exact ⟨fun ⟨hiP, hi⟩ => ⟨hiP, hi.resolve_left (fun h => hna (h ▸ hiP))⟩, fun ⟨hiP, hi⟩ => ⟨hiP, Or.inr hi⟩⟩
  exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_shatterer.mpr hshF, hPc⟩, hna⟩

private theorem shat_nonmember_sub_p2 [Fintype α] (F : Finset (Finset α)) (a : α) :
    shatteredPairs (F.nonMemberSubfamily a) ⊆ (shatteredPairs F).filter fun P => a ∉ P := fun P hP => by
  obtain ⟨hsh_m, hPc⟩ := mem_filter.mp hP
  have hsh := mem_shatterer.mp hsh_m
  have hna : a ∉ P := fun haP => by
    obtain ⟨A, hAN, hPA⟩ := hsh.exists_superset
    exact (mem_nonMemberSubfamily.mp hAN).2 (hPA haP)
  have hshF : F.Shatters P := fun S hSP => by
    obtain ⟨A, hAN, hEq⟩ := hsh hSP
    exact ⟨A, (mem_nonMemberSubfamily.mp hAN).1, hEq⟩
  exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_shatterer.mpr hshF, hPc⟩, hna⟩

/-- Every VC-2 antichain `A` with `2 ≤ A.card` and `(shatteredPairs A).card ≤ 3`
satisfies `A.card ≤ (shat1 A).card`. -/
theorem vc2_le3_card_le_shat1 [Fintype α] {A : Finset (Finset α)}
    (hac : IsAC A) (hv : A.vcDim ≤ 2) (h2 : 2 ≤ A.card)
    (hsh3 : (shatteredPairs A).card ≤ 3) :
    A.card ≤ (shat1 A).card := by
  by_contra! hgt
  have := vc2_ac_shat_deficit_le (shat1 A).card hac hv rfl h2 (by omega)
  omega

/-- Common-intersection charging surplus for any VC-2 antichain `M` with `2 ≤ M.card`,
`(shatteredPairs M).card ≤ 3`, and `1 ≤ (usedPoints M \ shat1 M).card`. -/
theorem vc2_le3_common_inter_used_add_eq [Fintype α] {M : Finset (Finset α)} (Q : Finset α)
    (hac : IsAC M) (hv : M.vcDim ≤ 2) (h2 : 2 ≤ M.card)
    (hsh3 : (shatteredPairs M).card ≤ 3) (hIpos : 1 ≤ (usedPoints M \ shat1 M).card) :
    2 * M.card + (usedPoints M \ shat1 M).card ≤ (usedPoints M).card +
      ((shadow 2 M).filter fun e => ¬ Disjoint e Q).card + (shat1 M \ Q).card := by
  let I := usedPoints M \ shat1 M
  let S := shat1 M
  change 1 ≤ I.card at hIpos
  have hMleS : M.card ≤ S.card := vc2_le3_card_le_shat1 hac hv h2 hsh3
  obtain ⟨i0, hi0I⟩ := card_pos.mp (by omega : 0 < I.card)
  have hi0nS : i0 ∉ S := (mem_sdiff.mp hi0I).2
  let stars := (S ∩ Q).image fun y => ({i0, y} : Finset α)
  have hstars_card : stars.card = (S ∩ Q).card := card_image_of_injOn fun y1 hy1 y2 _ he => by
    have hne : y1 ≠ i0 := fun h => hi0nS (h ▸ (mem_inter.mp hy1).1)
    have hm : y1 ∈ ({i0, y2} : Finset α) := by rw [← he]; exact mem_insert_of_mem (mem_singleton_self _)
    exact mem_singleton.mp ((mem_insert.mp hm).resolve_left hne)
  have hstars_sub : stars ⊆ (shadow 2 M).filter fun e => ¬ Disjoint e Q := fun e he => by
    obtain ⟨y, hy, rfl⟩ := mem_image.mp he
    obtain ⟨hyS, hyQ⟩ := mem_inter.mp hy
    have hne : i0 ≠ y := fun h => hi0nS (h ▸ hyS)
    obtain ⟨A, hAM, hyA⟩ := mem_used.mp (shat1_subset_used M hyS)
    have hi0A : i0 ∈ A := mem_all_of_used_sdiff_shat1 hi0I hAM
    exact mem_filter.mpr ⟨mem_shadow.mpr ⟨card_pair hne, A, hAM,
      insert_subset_iff.mpr ⟨hi0A, singleton_subset_iff.mpr hyA⟩⟩,
      fun hd => disjoint_left.mp hd (mem_insert_of_mem (mem_singleton_self _)) hyQ⟩
  have hEQ_ge : (S ∩ Q).card ≤ ((shadow 2 M).filter fun e => ¬ Disjoint e Q).card :=
    hstars_card ▸ card_le_card hstars_sub
  have hUeq : I.card + S.card = (usedPoints M).card := card_sdiff_add_card_eq_card (shat1_subset_used M)
  have hSsplit : (S \ Q).card + (S ∩ Q).card = S.card := card_sdiff_add_card_inter S Q
  change 2 * M.card + I.card ≤ (usedPoints M).card +
    ((shadow 2 M).filter fun e => ¬ Disjoint e Q).card + (S \ Q).card
  omega

/-- Universal `|shat| = 1`, `Large 1` edge-charging lemma with **zero excess**:
for every antichain `M` with `Large 1 M`, `(shatteredPairs M).card = 1`, and every `Q : Finset α`,
`2 * M.card ≤ (usedPoints M).card + |E_Q M| + |shat1 M \ Q|`. -/
theorem vc2_shat_eq_one_large1_used_add_eq [Fintype α] {M : Finset (Finset α)} (Q : Finset α)
    (hac : IsAC M) (hl : Large 1 M) (hsh1 : (shatteredPairs M).card = 1) :
    2 * M.card ≤ (usedPoints M).card +
      ((shadow 2 M).filter fun e => ¬ Disjoint e Q).card + (shat1 M \ Q).card := by
  obtain ⟨P0, hP0eq⟩ := card_eq_one.mp hsh1
  have hP0m : P0 ∈ shatteredPairs M := hP0eq ▸ mem_singleton_self P0
  obtain ⟨c, d, hcd, rfl⟩ := card_eq_two.mp (mem_filter.mp hP0m).2
  let M1 := M.memberSubfamily c
  let M0 := M.nonMemberSubfamily c
  have hpart : M1.card + M0.card = M.card := card_memberSubfamily_add_card_nonMemberSubfamily c M
  obtain ⟨hd1, hd0, hM1_2, hM0_2⟩ := shat_pair_split_sides hcd hP0m
  change d ∈ shat1 M1 at hd1
  change d ∈ shat1 M0 at hd0
  change 2 ≤ M1.card at hM1_2
  change 2 ≤ M0.card at hM0_2
  -- Both `M1` and `M0` have `vcDim ≤ 1`!
  have hM1_vc1 : M1.vcDim ≤ 1 := vc1_of_shat_empty_p2 (by
    rw [card_eq_zero]; ext P; simp only [notMem_empty, iff_false]
    intro hP
    have hm := mem_filter.mp (shat_member_sub_p2 M c hP)
    rw [hP0eq, mem_singleton] at hm
    exact hm.2 (hm.1.symm ▸ mem_insert_self c {d}))
  have hM0_vc1 : M0.vcDim ≤ 1 := vc1_of_shat_empty_p2 (by
    rw [card_eq_zero]; ext P; simp only [notMem_empty, iff_false]
    intro hP
    have hm := mem_filter.mp (shat_nonmember_sub_p2 M c hP)
    rw [hP0eq, mem_singleton] at hm
    exact hm.2 (hm.1.symm ▸ mem_insert_self c {d}))
  have hM1_le_s1 : M1.card ≤ (shat1 M1).card := vc1_card_le_shat1 (link_ac hac c) hM1_vc1 hM1_2
  -- `shat1 M1 ∩ shat1 M0 ⊆ {d}`!
  have hinter : shat1 M1 ∩ shat1 M0 ⊆ {d} := fun y hy => by
    obtain ⟨hy1, hy0⟩ := mem_inter.mp hy
    have hcy : y ≠ c := (mem_erase.mp (shat1_member_sub_p2 M c hy1)).1
    have hcy_in := shat_pair_of_inter_shat1 hy1 hy0
    rw [hP0eq, mem_singleton] at hcy_in
    have hycd : y ∈ ({c, d} : Finset α) := hcy_in ▸ mem_insert_of_mem (mem_singleton_self y)
    exact mem_singleton.mpr (mem_singleton.mp ((mem_insert.mp hycd).resolve_left hcy))
  -- Combine `vc1_large1_used_add_eq` and `vc2_le3_common_inter_used_add_eq` on `M0`!
  let I0 := usedPoints M0 \ shat1 M0
  let EQ0 := (shadow 2 M0).filter fun e => ¬ Disjoint e Q
  let EQ := (shadow 2 M).filter fun e => ¬ Disjoint e Q
  have hM0_bound : 2 * M0.card + I0.card ≤ (usedPoints M0).card + EQ0.card + (shat1 M0 \ Q).card := by
    by_cases hI0 : I0.card = 0
    · have h := vc1_large1_used_add_eq (M := M0) M0.card Q (hac.subfamily (omit_sub M c)) hM0_vc1 (hl.subfamily (omit_sub M c)) rfl
      change 2 * M0.card ≤ (usedPoints M0).card + EQ0.card + (shat1 M0 \ Q).card at h
      omega
    · have hsh0 : (shatteredPairs M0).card ≤ 3 := by
        have : (shatteredPairs M0).card = 0 := by
          rw [card_eq_zero]; ext P; simp only [notMem_empty, iff_false]
          intro hP; have hm := mem_filter.mp (shat_nonmember_sub_p2 M c hP)
          rw [hP0eq, mem_singleton] at hm; exact hm.2 (hm.1.symm ▸ mem_insert_self c {d})
        omega
      have h := vc2_le3_common_inter_used_add_eq (M := M0) Q (hac.subfamily (omit_sub M c))
        (hM0_vc1.trans (by decide)) hM0_2 hsh0 (show 1 ≤ (usedPoints M0 \ shat1 M0).card by change 1 ≤ I0.card; omega)
      change 2 * M0.card + I0.card ≤ (usedPoints M0).card + EQ0.card + (shat1 M0 \ Q).card at h
      exact h
  -- `c ∈ shat1 M`!
  have hc_sh : c ∈ shat1 M := mem_shat1.mpr fun S hS => by
    rcases S.eq_empty_or_nonempty with rfl | hSne
    · obtain ⟨A, hAM0⟩ := card_pos.mp (by omega : 0 < M0.card)
      obtain ⟨hAM, hncA⟩ := mem_nonMemberSubfamily.mp hAM0
      exact ⟨A, hAM, by ext i; simp only [mem_inter, mem_singleton, notMem_empty, iff_false, not_and]; rintro rfl; exact hncA⟩
    · have hSc : S = {c} := eq_of_subset_of_card_le hS (by rw [card_singleton]; exact card_pos.mpr hSne)
      subst hSc
      obtain ⟨A, hAM1⟩ := card_pos.mp (by omega : 0 < M1.card)
      obtain ⟨hcAM, _⟩ := mem_memberSubfamily.mp hAM1
      exact ⟨insert c A, hcAM, by ext i; simp only [mem_inter, mem_singleton, and_iff_left_iff_imp]; rintro rfl; exact mem_insert_self _ _⟩
  -- New used points: `insert c ((shat1 M1).erase d \ I0)` is disjoint from `usedPoints M0` and sits in `usedPoints M`!
  let newU := insert c (((shat1 M1).erase d) \ I0)
  have hnc_U0 : c ∉ usedPoints M0 := fun hc0 => (mem_erase.mp (used_nonmember_sub_erase_p2 M c hc0)).1 rfl
  have hnc_S1 : c ∉ ((shat1 M1).erase d) \ I0 := fun hc1 =>
    (mem_erase.mp (shat1_member_sub_p2 M c (mem_of_mem_erase (mem_sdiff.mp hc1).1))).1 rfl
  have hnewU_sub : newU ⊆ usedPoints M := insert_subset_iff.mpr ⟨shat1_subset_used M hc_sh, fun y hy =>
    (mem_erase.mp (used_member_sub_erase_p2 M c (shat1_subset_used M1 (mem_of_mem_erase (mem_sdiff.mp hy).1)))).2⟩
  have hnewU_disj : Disjoint newU (usedPoints M0) := disjoint_left.mpr fun y hy1 hy0 => by
    rcases mem_insert.mp hy1 with rfl | hy1'
    · exact hnc_U0 hy0
    · obtain ⟨hye, hnyI0⟩ := mem_sdiff.mp hy1'
      obtain ⟨hyd, hyS1⟩ := mem_erase.mp hye
      have hyS0 : y ∈ shat1 M0 := by by_contra hns; exact hnyI0 (mem_sdiff.mpr ⟨hy0, hns⟩)
      exact hyd (mem_singleton.mp (hinter (mem_inter.mpr ⟨hyS1, hyS0⟩)))
  have hU_gain : (usedPoints M0).card + (shat1 M1).card ≤ (usedPoints M).card + I0.card := by
    have h1 := card_le_card (union_subset hnewU_sub (fun y hy => (mem_erase.mp (used_nonmember_sub_erase_p2 M c hy)).2))
    rw [card_union_of_disjoint hnewU_disj, card_insert_of_notMem hnc_S1] at h1
    have h2 := card_sdiff_add_card_inter ((shat1 M1).erase d) I0
    have h3 : (((shat1 M1).erase d) ∩ I0).card ≤ I0.card := card_le_card inter_subset_right
    have h4 := card_erase_add_one hd1
    omega
  -- Monotonicity of `EQ0 ⊆ EQ` and `shat1 M0 \ Q ⊆ shat1 M \ Q`!
  have hEQ0_sub : EQ0 ⊆ EQ := fun e he => by
    obtain ⟨heS, hnd⟩ := mem_filter.mp he
    exact mem_filter.mpr ⟨shadow_mono (omit_sub M c) heS, hnd⟩
  have hS0Q_sub : shat1 M0 \ Q ⊆ shat1 M \ Q := fun y hy => by
    obtain ⟨hy0, hnyQ⟩ := mem_sdiff.mp hy
    exact mem_sdiff.mpr ⟨(mem_erase.mp (shat1_nonmember_sub_p2 M c hy0)).2, hnyQ⟩
  -- Star edges `{c, y}` for `y ∈ shat1 M1` are in `shadow 2 M` and disjoint from `shadow 2 M0`!
  have hstar_sh : ∀ y ∈ shat1 M1, ({c, y} : Finset α) ∈ shadow 2 M := fun y hy => by
    obtain ⟨A, hAM1, hyA⟩ := mem_used.mp (shat1_subset_used M1 hy)
    obtain ⟨hcAM, hncA⟩ := mem_memberSubfamily.mp hAM1
    have hyc : y ≠ c := fun h => hncA (h ▸ hyA)
    exact mem_shadow.mpr ⟨card_pair hyc.symm, insert c A, hcAM,
      insert_subset_iff.mpr ⟨mem_insert_self _ _, singleton_subset_iff.mpr (mem_insert_of_mem hyA)⟩⟩
  have hstar_inj : ∀ S : Finset α, S ⊆ shat1 M1 →
      Set.InjOn (fun y => ({c, y} : Finset α)) (S : Set α) := fun S hS y1 hy1 y2 _ he => by
    dsimp only at he
    have h1c : y1 ≠ c := (mem_erase.mp (shat1_member_sub_p2 M c (hS hy1))).1
    have hm : y1 ∈ ({c, y2} : Finset α) := by rw [← he]; exact mem_insert_of_mem (mem_singleton_self _)
    exact mem_singleton.mp ((mem_insert.mp hm).resolve_left h1c)
  have hS0Q_le := card_le_card hS0Q_sub
  by_cases hcQ : c ∈ Q
  · -- `c ∈ Q`: ALL `{c, y}` (`y ∈ shat1 M1`) are in `EQ \ EQ0`!
    let stars := (shat1 M1).image fun y => ({c, y} : Finset α)
    have hsc : stars.card = (shat1 M1).card := card_image_of_injOn (hstar_inj _ Subset.rfl)
    have hss : stars ⊆ EQ := fun e he => by
      obtain ⟨y, hy, rfl⟩ := mem_image.mp he
      exact mem_filter.mpr ⟨hstar_sh y hy, fun hd => disjoint_left.mp hd (mem_insert_self _ _) hcQ⟩
    have hsd : Disjoint stars EQ0 := disjoint_left.mpr fun e h1 h2 => by
      obtain ⟨y, _, rfl⟩ := mem_image.mp h1
      obtain ⟨_, A, hAM0, heA⟩ := mem_shadow.mp (mem_filter.mp h2).1
      exact (mem_nonMemberSubfamily.mp hAM0).2 (heA (mem_insert_self _ _))
    have hEQ_gain : EQ0.card + (shat1 M1).card ≤ EQ.card := by
      have := card_le_card (union_subset hss hEQ0_sub)
      rw [card_union_of_disjoint hsd, hsc] at this; omega
    change 2 * M.card ≤ (usedPoints M).card + EQ.card + (shat1 M \ Q).card
    omega
  · -- `c ∉ Q`: `((shat1 M1).erase d) ∩ Q` gives stars in `EQ \ EQ0`, and `insert c (((shat1 M1).erase d) \ Q)` sits in `(shat1 M \ Q) \ (shat1 M0 \ Q)`!
    let starsQ := (((shat1 M1).erase d) ∩ Q).image fun y => ({c, y} : Finset α)
    have hsqc : starsQ.card = (((shat1 M1).erase d) ∩ Q).card :=
      card_image_of_injOn (hstar_inj _ (inter_subset_left.trans (erase_subset _ _)))
    have hsqs : starsQ ⊆ EQ := fun e he => by
      obtain ⟨y, hy, rfl⟩ := mem_image.mp he
      obtain ⟨hye, hyQ⟩ := mem_inter.mp hy
      exact mem_filter.mpr ⟨hstar_sh y (mem_of_mem_erase hye),
        fun hd => disjoint_left.mp hd (mem_insert_of_mem (mem_singleton_self _)) hyQ⟩
    have hsqd : Disjoint starsQ EQ0 := disjoint_left.mpr fun e h1 h2 => by
      obtain ⟨y, _, rfl⟩ := mem_image.mp h1
      obtain ⟨_, A, hAM0, heA⟩ := mem_shadow.mp (mem_filter.mp h2).1
      exact (mem_nonMemberSubfamily.mp hAM0).2 (heA (mem_insert_self _ _))
    have hEQ_gain : EQ0.card + (((shat1 M1).erase d) ∩ Q).card ≤ EQ.card := by
      have := card_le_card (union_subset hsqs hEQ0_sub)
      rw [card_union_of_disjoint hsqd, hsqc] at this; omega
    let newSQ := insert c (((shat1 M1).erase d) \ Q)
    have hnc_nsq : c ∉ ((shat1 M1).erase d) \ Q := fun hc1 =>
      (mem_erase.mp (shat1_member_sub_p2 M c (mem_of_mem_erase (mem_sdiff.mp hc1).1))).1 rfl
    have hnsq_sub : newSQ ⊆ shat1 M \ Q := insert_subset_iff.mpr ⟨mem_sdiff.mpr ⟨hc_sh, hcQ⟩, fun y hy => by
      obtain ⟨hye, hnyQ⟩ := mem_sdiff.mp hy
      exact mem_sdiff.mpr ⟨(mem_erase.mp (shat1_member_sub_p2 M c (mem_of_mem_erase hye))).2, hnyQ⟩⟩
    have hnsq_disj : Disjoint newSQ (shat1 M0 \ Q) := disjoint_left.mpr fun y h1 h2 => by
      have hyS0 : y ∈ shat1 M0 := (mem_sdiff.mp h2).1
      rcases mem_insert.mp h1 with hyc | h1'
      · exact (mem_erase.mp (shat1_nonmember_sub_p2 M c hyS0)).1 hyc
      · obtain ⟨hyd, hyS1⟩ := mem_erase.mp (mem_sdiff.mp h1').1
        exact hyd (mem_singleton.mp (hinter (mem_inter.mpr ⟨hyS1, hyS0⟩)))
    have hSQ_gain : (shat1 M0 \ Q).card + 1 + (((shat1 M1).erase d) \ Q).card ≤ (shat1 M \ Q).card := by
      have := card_le_card (union_subset hnsq_sub hS0Q_sub)
      rw [card_union_of_disjoint hnsq_disj, card_insert_of_notMem hnc_nsq] at this; omega
    have hsplit := card_sdiff_add_card_inter ((shat1 M1).erase d) Q
    have h4 := card_erase_add_one hd1
    change 2 * M.card ≤ (usedPoints M).card + EQ.card + (shat1 M \ Q).card
    omega

/-- Common-intersection shadow surplus for any VC-2 antichain `N` with `Large 2 N`,
`2 ≤ N.card`, and `(shatteredPairs N).card ≤ 2`. -/
theorem vc2_le2_common_inter_shadow_surplus [Fintype α] {N : Finset (Finset α)}
    (hac : IsAC N) (hv : N.vcDim ≤ 2) (hl : Large 2 N) (h2 : 2 ≤ N.card)
    (hsh2 : (shatteredPairs N).card ≤ 2) :
    let r := (usedPoints N \ shat1 N).card
    (r = 1 → 2 * N.card ≤ (shadow 2 N).card) ∧
    (r = 2 → 2 * N.card + 1 ≤ (shadow 2 N).card) ∧
    (3 ≤ r → 2 * N.card + r + 1 ≤ (shadow 2 N).card) := by
  intro r
  let I := usedPoints N \ shat1 N
  let S := shat1 N
  have hdisj_IS : Disjoint I S := disjoint_sdiff_self_left
  have hIN : ∀ A ∈ N, I ⊆ A := fun A hA i hi => mem_all_of_used_sdiff_shat1 hi hA
  have hNleS : N.card ≤ S.card := vc2_le3_card_le_shat1 hac hv h2 (by omega)
  let N' := N.image (· \ I)
  have hinj : Set.InjOn (· \ I) (N : Set (Finset α)) := fun A hA B hB heq => by
    dsimp only at heq
    rw [← sdiff_union_of_subset (hIN A hA), ← sdiff_union_of_subset (hIN B hB), heq]
  have hN'c : N'.card = N.card := card_image_of_injOn hinj
  have hN'ac : IsAC N' := fun X hX Y hY hXY => by
    obtain ⟨A, hA, rfl⟩ := mem_image.mp hX
    obtain ⟨B, hB, rfl⟩ := mem_image.mp hY
    have hAB : A ⊆ B := by
      rw [← sdiff_union_of_subset (hIN A hA), ← sdiff_union_of_subset (hIN B hB)]
      exact union_subset_union hXY Subset.rfl
    rw [hac A hA B hB hAB]
  have hN'vc : N'.vcDim ≤ 2 := by
    refine vc_iff.mpr fun E hE => ?_
    have hdisj : Disjoint E I := disjoint_left.mpr fun x hxE hxI => by
      obtain ⟨X, hXN', hEq⟩ := hE (singleton_subset_iff.mpr hxE)
      obtain ⟨A, _, rfl⟩ := mem_image.mp hXN'
      have hxA : x ∈ E ∩ (A \ I) := hEq.symm ▸ mem_singleton_self x
      exact (mem_sdiff.mp (mem_inter.mp hxA).2).2 hxI
    have hEN : N.Shatters E := fun P hPE => by
      obtain ⟨X, hXN', hEq⟩ := hE hPE
      obtain ⟨A, hAN, rfl⟩ := mem_image.mp hXN'
      refine ⟨A, hAN, ?_⟩
      rw [← hEq]; ext x; simp only [mem_inter, mem_sdiff]
      exact ⟨fun ⟨hxE, hxA⟩ => ⟨hxE, hxA, disjoint_left.mp hdisj hxE⟩, fun ⟨hxE, hxA, _⟩ => ⟨hxE, hxA⟩⟩
    exact hEN.card_le_vcDim.trans hv
  let E_II := I.powersetCard 2
  let E_IS := (I ×ˢ S).image fun p => ({p.1, p.2} : Finset α)
  let E_SS := shadow 2 N'
  have hEII_sub : E_II ⊆ shadow 2 N := fun e he => by
    obtain ⟨heI, hec⟩ := mem_powersetCard.mp he
    obtain ⟨A, hAN⟩ := card_pos.mp (by omega : 0 < N.card)
    exact mem_shadow.mpr ⟨hec, A, hAN, heI.trans (hIN A hAN)⟩
  have hEIS_sub : E_IS ⊆ shadow 2 N := fun e he => by
    obtain ⟨⟨i, j⟩, hp, rfl⟩ := mem_image.mp he
    obtain ⟨hiI, hjS⟩ := mem_product.mp hp
    have hij : i ≠ j := fun h => disjoint_left.mp hdisj_IS hiI (h ▸ hjS)
    obtain ⟨A, hAN, hjA⟩ := mem_used.mp (shat1_subset_used N hjS)
    exact mem_shadow.mpr ⟨card_pair hij, A, hAN,
      insert_subset_iff.mpr ⟨hIN A hAN hiI, singleton_subset_iff.mpr hjA⟩⟩
  have hESS_sub : E_SS ⊆ shadow 2 N := fun e he => by
    obtain ⟨hec, X, hXN', heX⟩ := mem_shadow.mp he
    obtain ⟨A, hAN, rfl⟩ := mem_image.mp hXN'
    exact mem_shadow.mpr ⟨hec, A, hAN, heX.trans sdiff_subset⟩
  have hEIS_card : E_IS.card = r * S.card := by
    rw [← card_product I S]
    refine card_image_of_injOn fun p1 h1 p2 h2 he => ?_
    obtain ⟨hp1I, hp1S⟩ := mem_product.mp h1
    obtain ⟨hp2I, hp2S⟩ := mem_product.mp h2
    have h1m : p1.1 ∈ ({p2.1, p2.2} : Finset α) := he ▸ mem_insert_self _ _
    have hp1eq : p1.1 = p2.1 := (mem_insert.mp h1m).resolve_right fun h =>
      disjoint_left.mp hdisj_IS hp1I (mem_singleton.mp h ▸ hp2S)
    have h2m : p1.2 ∈ ({p2.1, p2.2} : Finset α) := he ▸ mem_insert_of_mem (mem_singleton_self _)
    have hp2eq : p1.2 = p2.2 := mem_singleton.mp ((mem_insert.mp h2m).resolve_left fun h =>
      disjoint_left.mp hdisj_IS hp2I (h ▸ hp1S))
    exact Prod.ext hp1eq hp2eq
  have hd_II_IS : Disjoint E_II E_IS := disjoint_left.mpr fun e h1 h2 => by
    obtain ⟨⟨i, j⟩, hp, rfl⟩ := mem_image.mp h2
    exact disjoint_left.mp hdisj_IS ((mem_powersetCard.mp h1).1 (mem_insert_of_mem (mem_singleton_self _)))
      (mem_product.mp hp).2
  have hd_II_SS : Disjoint E_II E_SS := disjoint_left.mpr fun e h1 h2 => by
    obtain ⟨_, X, hXN', heX⟩ := mem_shadow.mp h2
    obtain ⟨A, _, rfl⟩ := mem_image.mp hXN'
    obtain ⟨x, hx⟩ := card_pos.mp (by rw [(mem_powersetCard.mp h1).2]; decide : 0 < e.card)
    exact (mem_sdiff.mp (heX hx)).2 ((mem_powersetCard.mp h1).1 hx)
  have hd_IS_SS : Disjoint E_IS E_SS := disjoint_left.mpr fun e h1 h2 => by
    obtain ⟨⟨i, j⟩, hp, rfl⟩ := mem_image.mp h1
    obtain ⟨_, X, hXN', heX⟩ := mem_shadow.mp h2
    obtain ⟨A, _, rfl⟩ := mem_image.mp hXN'
    exact (mem_sdiff.mp (heX (mem_insert_self _ _))).2 (mem_product.mp hp).1
  have htot : r.choose 2 + r * S.card + E_SS.card ≤ (shadow 2 N).card := by
    have hc := card_le_card (union_subset (union_subset hEII_sub hEIS_sub) hESS_sub)
    rw [card_union_of_disjoint (disjoint_union_left.mpr ⟨hd_II_SS, hd_IS_SS⟩),
      card_union_of_disjoint hd_II_IS, card_powersetCard, hEIS_card] at hc
    exact hc
  have hIr : I.card = r := rfl
  refine ⟨fun hr1 => ?_, fun hr2 => ?_, fun hr3 => ?_⟩
  · have hN'l1 : Large 1 N' := fun X hX => by
      obtain ⟨A, hA, rfl⟩ := mem_image.mp hX
      have hA3 := hl A hA
      rw [card_sdiff_of_subset (hIN A hA)]; omega
    have hE_ge := shadow_two_ge_card_of_large_one hN'ac hN'vc hN'l1
    change N'.card ≤ E_SS.card at hE_ge
    rw [hr1, one_mul] at htot; omega
  · rw [hr2, show Nat.choose 2 2 = 1 by decide] at htot; omega
  · have hch_ge : r ≤ r.choose 2 := choose_two_ge_self2 hr3
    have hS2 : 2 ≤ S.card := by omega
    have hmul : 2 * N.card + 2 * (r - 2) ≤ r * S.card := by
      have h1 : 2 * N.card + 2 * (r - 2) ≤ 2 * S.card + (r - 2) * S.card := by nlinarith
      have h2 : 2 * S.card + (r - 2) * S.card = r * S.card := by
        rw [← add_mul, show 2 + (r - 2) = r by omega]
      omega
    omega

/-- **Universal `|shat| = 2` shadow floor** (arbitrary finite ground set, arbitrary `|C|`):
every VC-2 antichain `C` with `Large 2 C` (`3 ≤ |A|`) and `(shatteredPairs C).card = 2`
satisfies `2 * C.card ≤ (shadow 2 C).card + 3`. -/
theorem shat_eq_two_large2_shadow [Fintype α] {C : Finset (Finset α)}
    (hac : IsAC C) (hv : C.vcDim ≤ 2) (hl : Large 2 C)
    (hsh2 : (shatteredPairs C).card = 2) :
    2 * C.card ≤ (shadow 2 C).card + 3 := by
  obtain ⟨P1, P2, _hP12, hPeq⟩ := card_eq_two.mp hsh2
  have hP1m : P1 ∈ shatteredPairs C := hPeq ▸ mem_insert_self P1 {P2}
  have hP2m : P2 ∈ shatteredPairs C := hPeq ▸ mem_insert_of_mem (mem_singleton_self P2)
  obtain ⟨a, b, hab, rfl⟩ := card_eq_two.mp (mem_filter.mp hP1m).2
  let M := C.memberSubfamily a
  let N := C.nonMemberSubfamily a
  have hpart : M.card + N.card = C.card := card_memberSubfamily_add_card_nonMemberSubfamily a C
  obtain ⟨hbM, hbN, hM2, hN2⟩ := shat_pair_split_sides hab hP1m
  change b ∈ shat1 M at hbM
  change b ∈ shat1 N at hbN
  change 2 ≤ M.card at hM2
  change 2 ≤ N.card at hN2
  -- Shadow split into stars at `a`, `E_Q M`, and `shadow 2 N`!
  let Q := shat1 M \ usedPoints N
  let I := usedPoints N \ shat1 N
  let stars := (usedPoints M).image fun y => ({a, y} : Finset α)
  let EQ := (shadow 2 M).filter fun e => ¬ Disjoint e Q
  have hstars_card : stars.card = (usedPoints M).card := card_image_of_injOn fun y1 hy1 y2 _ he => by
    have h1a : y1 ≠ a := (mem_erase.mp (used_member_sub_erase_p2 C a hy1)).1
    have hm : y1 ∈ ({a, y2} : Finset α) := by rw [← he]; exact mem_insert_of_mem (mem_singleton_self _)
    exact mem_singleton.mp ((mem_insert.mp hm).resolve_left h1a)
  have hstars_sub : stars ⊆ shadow 2 C := fun e he => by
    obtain ⟨y, hy, rfl⟩ := mem_image.mp he
    obtain ⟨A, hAM, hyA⟩ := mem_used.mp hy
    obtain ⟨haAC, hnaA⟩ := mem_memberSubfamily.mp hAM
    have hya : y ≠ a := fun h => hnaA (h ▸ hyA)
    exact mem_shadow.mpr ⟨card_pair hya.symm, insert a A, haAC,
      insert_subset_iff.mpr ⟨mem_insert_self _ _, singleton_subset_iff.mpr (mem_insert_of_mem hyA)⟩⟩
  have hEQ_sub : EQ ⊆ shadow 2 C := fun e he => by
    obtain ⟨hec, A, hAM, heA⟩ := mem_shadow.mp (mem_filter.mp he).1
    exact mem_shadow.mpr ⟨hec, insert a A, (mem_memberSubfamily.mp hAM).1, heA.trans (subset_insert _ _)⟩
  have hNsh_sub : shadow 2 N ⊆ shadow 2 C := shadow_mono (omit_sub C a)
  have hd_EQ_N : Disjoint EQ (shadow 2 N) := disjoint_left.mpr fun e h1 h2 => by
    obtain ⟨x, hxe, hxQ⟩ := Finset.not_disjoint_iff.mp (mem_filter.mp h1).2
    obtain ⟨_, A, hAN, heA⟩ := mem_shadow.mp h2
    exact (mem_sdiff.mp hxQ).2 (in_used hAN (heA hxe))
  have hd_stars_EQ : Disjoint stars EQ := disjoint_left.mpr fun e h1 h2 => by
    obtain ⟨y, _, rfl⟩ := mem_image.mp h1
    obtain ⟨_, A, hAM, heA⟩ := mem_shadow.mp (mem_filter.mp h2).1
    exact (mem_memberSubfamily.mp hAM).2 (heA (mem_insert_self _ _))
  have hd_stars_N : Disjoint stars (shadow 2 N) := disjoint_left.mpr fun e h1 h2 => by
    obtain ⟨y, _, rfl⟩ := mem_image.mp h1
    obtain ⟨_, A, hAN, heA⟩ := mem_shadow.mp h2
    exact (mem_nonMemberSubfamily.mp hAN).2 (heA (mem_insert_self _ _))
  have hsh_tot : (usedPoints M).card + EQ.card + (shadow 2 N).card ≤ (shadow 2 C).card := by
    have hc := card_le_card (union_subset (union_subset hstars_sub hEQ_sub) hNsh_sub)
    rw [card_union_of_disjoint (disjoint_union_left.mpr ⟨hd_stars_N, hd_EQ_N⟩),
      card_union_of_disjoint hd_stars_EQ, hstars_card] at hc
    exact hc
  by_cases haP2 : a ∈ P2
  · -- Case 1: `a ∈ P2`, so BOTH shattered pairs contain `a`! Both `M` and `N` are VC-1!
    have hP2c : P2.card = 2 := (mem_filter.mp hP2m).2
    obtain ⟨b2, hb2eq⟩ := card_eq_one.mp (show (P2.erase a).card = 1 by have := card_erase_add_one haP2; omega)
    have hP2_eq : P2 = {a, b2} := by rw [← insert_erase haP2, hb2eq]
    have hMvc1 : M.vcDim ≤ 1 := vc1_of_shat_empty_p2 (by
      rw [card_eq_zero]; ext P; simp only [notMem_empty, iff_false]
      intro hP; have hm := mem_filter.mp (shat_member_sub_p2 C a hP)
      rw [hPeq] at hm
      rcases mem_insert.mp hm.1 with rfl | h2
      · exact hm.2 (mem_insert_self a {b})
      · exact hm.2 (mem_singleton.mp h2 ▸ haP2))
    have hNvc1 : N.vcDim ≤ 1 := vc1_of_shat_empty_p2 (by
      rw [card_eq_zero]; ext P; simp only [notMem_empty, iff_false]
      intro hP; have hm := mem_filter.mp (shat_nonmember_sub_p2 C a hP)
      rw [hPeq] at hm
      rcases mem_insert.mp hm.1 with rfl | h2
      · exact hm.2 (mem_insert_self a {b})
      · exact hm.2 (mem_singleton.mp h2 ▸ haP2))
    have hinter : shat1 M ∩ shat1 N ⊆ {b, b2} := fun y hy => by
      obtain ⟨hyM, hyN⟩ := mem_inter.mp hy
      have hya : y ≠ a := (mem_erase.mp (shat1_member_sub_p2 C a hyM)).1
      have hay := shat_pair_of_inter_shat1 hyM hyN
      rw [hPeq] at hay
      rcases mem_insert.mp hay with h1 | h2
      · have hyab : y ∈ ({a, b} : Finset α) := h1 ▸ mem_insert_of_mem (mem_singleton_self y)
        exact mem_insert.mpr (Or.inl (mem_singleton.mp ((mem_insert.mp hyab).resolve_left hya)))
      · have hyab2 : y ∈ ({a, b2} : Finset α) := (hP2_eq ▸ mem_singleton.mp h2) ▸ mem_insert_of_mem (mem_singleton_self y)
        exact mem_insert_of_mem (mem_singleton.mpr (mem_singleton.mp ((mem_insert.mp hyab2).resolve_left hya)))
    have hs1Q_sub : shat1 M \ Q ⊆ insert b (insert b2 I) := fun y hy => by
      obtain ⟨hyM, hnyQ⟩ := mem_sdiff.mp hy
      have hyUN : y ∈ usedPoints N := by by_contra hnu; exact hnyQ (mem_sdiff.mpr ⟨hyM, hnu⟩)
      by_cases hySN : y ∈ shat1 N
      · rcases mem_insert.mp (hinter (mem_inter.mpr ⟨hyM, hySN⟩)) with rfl | h2
        · exact mem_insert_self _ _
        · exact mem_insert_of_mem (mem_insert.mpr (Or.inl (mem_singleton.mp h2)))
      · exact mem_insert_of_mem (mem_insert_of_mem (mem_sdiff.mpr ⟨hyUN, hySN⟩))
    have hs1Q_le : (shat1 M \ Q).card ≤ 2 + I.card :=
      (card_le_card hs1Q_sub).trans (by have := card_insert_le b (insert b2 I); have := card_insert_le b2 I; omega)
    have hM_bound := vc1_large1_used_add_eq (M := M) M.card Q (link_ac hac a) hMvc1 (link_min hl a) rfl
    change 2 * M.card ≤ (usedPoints M).card + EQ.card + (shat1 M \ Q).card at hM_bound
    have hsur := vc1_common_inter_shadow_surplus (N := N) (hac.subfamily (omit_sub C a)) hNvc1 (hl.subfamily (omit_sub C a)) hN2
    change (I.card = 1 → 2 * N.card ≤ (shadow 2 N).card) ∧
      (I.card = 2 → 2 * N.card + 1 ≤ (shadow 2 N).card) ∧
      (3 ≤ I.card → 2 * N.card + I.card + 1 ≤ (shadow 2 N).card) at hsur
    by_cases hI0 : I.card = 0
    · have hNsh_ge : 2 * N.card ≤ (shadow 2 N).card := by
        by_cases hN4 : N.card = 4
        · rcases vc1_large2_four_max (C := N) (hac.subfamily (omit_sub C a)) hNvc1 (hl.subfamily (omit_sub C a)) hN4 with h8 | ⟨Q4, hQ4c, hNeq, _⟩
          · omega
          · exfalso
            have hnaQ4 : a ∉ Q4 := fun haQ4 => by
              obtain ⟨R, hRsub, hRc⟩ := exists_subset_card_eq (show 2 ≤ (Q4.erase a).card by
                have := card_erase_add_one haQ4; omega)
              have hAN : insert a R ∈ N := hNeq.symm ▸ mem_powersetCard.mpr
                ⟨insert_subset_iff.mpr ⟨haQ4, hRsub.trans (erase_subset _ _)⟩,
                  by rw [card_insert_of_notMem (fun h => (mem_erase.mp (hRsub h)).1 rfl), hRc]⟩
              exact (mem_nonMemberSubfamily.mp hAN).2 (mem_insert_self _ _)
            have hbQ4 : b ∈ Q4 := by
              obtain ⟨A, hAN, hbA⟩ := mem_used.mp (shat1_subset_used N hbN)
              exact (mem_powersetCard.mp (hNeq ▸ hAN)).1 hbA
            obtain ⟨A, hAM, hEqA⟩ := mem_shat1.mp hbM (empty_subset _)
            have hnbA : b ∉ A := fun hbA => notMem_empty b (hEqA ▸ mem_inter.mpr ⟨mem_singleton_self b, hbA⟩)
            have hAQ4_le2 : (A ∩ Q4).card ≤ 2 := by
              by_contra! hge3
              have hsub : A ∩ Q4 ⊆ Q4.erase b := fun i hi =>
                mem_erase.mpr ⟨fun h => hnbA (h ▸ (mem_inter.mp hi).1), (mem_inter.mp hi).2⟩
              have h3 : (Q4.erase b).card = 3 := by have := card_erase_add_one hbQ4; omega
              have heq : A ∩ Q4 = Q4.erase b := eq_of_subset_of_card_le hsub (by omega)
              have hQ4b_N : Q4.erase b ∈ N := hNeq.symm ▸ mem_powersetCard.mpr ⟨erase_subset _ _, h3⟩
              have heqC := hac _ (omit_sub C a hQ4b_N) _ (mem_memberSubfamily.mp hAM).1
                ((heq ▸ inter_subset_left).trans (subset_insert _ _))
              exact (mem_nonMemberSubfamily.mp hQ4b_N).2 (heqC.symm ▸ mem_insert_self a A)
            have hsd_ge2 : 2 ≤ (Q4 \ A).card := by
              have h1 := card_sdiff_add_card_inter Q4 A; rw [inter_comm] at h1; omega
            obtain ⟨P, hPsub, hPc2⟩ := exists_subset_card_eq hsd_ge2
            have hPQ4 : P ⊆ Q4 := hPsub.trans sdiff_subset
            have hPshC : C.Shatters P := fun S hSP => by
              rcases S.eq_empty_or_nonempty with rfl | hSne
              · refine ⟨insert a A, (mem_memberSubfamily.mp hAM).1, ?_⟩
                ext i; simp only [mem_inter, mem_insert, notMem_empty, iff_false, not_and]
                rintro hiP (rfl | hiA)
                · exact hnaQ4 (hPQ4 hiP)
                · exact (mem_sdiff.mp (hPsub hiP)).2 hiA
              · by_cases hS2 : S.card = 2
                · have hSPeq : S = P := eq_of_subset_of_card_le hSP (by omega)
                  subst hSPeq
                  obtain ⟨z, hz⟩ := card_pos.mp (show 0 < (Q4 \ S).card by
                    rw [card_sdiff_of_subset hPQ4, hQ4c, hPc2]; decide)
                  obtain ⟨hzQ4, hnzS⟩ := mem_sdiff.mp hz
                  have hmem : Q4.erase z ∈ N := hNeq.symm ▸ mem_powersetCard.mpr ⟨erase_subset _ _, by
                    have := card_erase_add_one hzQ4; omega⟩
                  refine ⟨Q4.erase z, omit_sub C a hmem, ?_⟩
                  ext i; simp only [mem_inter, mem_erase, and_iff_left_iff_imp]
                  intro hiS; exact ⟨fun h => hnzS (h ▸ hiS), hPQ4 hiS⟩
                · have hS1 : S.card = 1 := by have := card_pos.mpr hSne; have := card_le_card hSP; omega
                  obtain ⟨u, rfl⟩ := card_eq_one.mp hS1
                  obtain ⟨v, hv⟩ := card_pos.mp (show 0 < (P.erase u).card by
                    have := card_erase_add_one (singleton_subset_iff.mp hSP); omega)
                  obtain ⟨hvu, hvP⟩ := mem_erase.mp hv
                  have hmem : Q4.erase v ∈ N := hNeq.symm ▸ mem_powersetCard.mpr ⟨erase_subset _ _, by
                    have := card_erase_add_one (hPQ4 hvP); omega⟩
                  refine ⟨Q4.erase v, omit_sub C a hmem, ?_⟩
                  ext i; simp only [mem_inter, mem_erase, mem_singleton]
                  constructor
                  · rintro ⟨hiP, hiv, _⟩
                    by_contra hiu
                    have hPeq : P = {u, v} := (eq_of_subset_of_card_le
                      (insert_subset_iff.mpr ⟨singleton_subset_iff.mp hSP, singleton_subset_iff.mpr hvP⟩)
                      (by rw [card_pair hvu.symm]; omega)).symm
                    rw [hPeq] at hiP
                    rcases mem_insert.mp hiP with rfl | hv'
                    · exact hiu rfl
                    · exact hiv (mem_singleton.mp hv')
                  · rintro rfl; exact ⟨singleton_subset_iff.mp hSP, hvu.symm, hPQ4 (singleton_subset_iff.mp hSP)⟩
            have hPin : P ∈ shatteredPairs C := mem_filter.mpr ⟨mem_shatterer.mpr hPshC, hPc2⟩
            rw [hPeq] at hPin
            rcases mem_insert.mp hPin with h1 | h2
            · exact hnaQ4 (hPQ4 (h1.symm ▸ mem_insert_self a {b}))
            · exact hnaQ4 (hPQ4 (mem_singleton.mp h2 ▸ haP2))
        · exact (vc1_large2_shadow_ge_double N.card (hac.subfamily (omit_sub C a)) hNvc1 (hl.subfamily (omit_sub C a)) rfl).2 hN4
      omega
    · by_cases hI1 : I.card = 1
      · have := hsur.1 hI1; omega
      · by_cases hI2 : I.card = 2
        · have := hsur.2.1 hI2; omega
        · have := hsur.2.2 (by omega); omega
  · -- Case 2: `a ∉ P2`, so `{a, b}` is the UNIQUE shattered pair containing `a`!
    -- Thus `shat1 M ∩ shat1 N ⊆ {b}`, and `(shatteredPairs M).card ≤ 1`, `(shatteredPairs N).card ≤ 1`!
    have hMsh1 : (shatteredPairs M).card ≤ 1 := by
      have hsub : shatteredPairs M ⊆ {P2} := fun P hP => by
        have hm := mem_filter.mp (shat_member_sub_p2 C a hP)
        rw [hPeq] at hm
        rcases mem_insert.mp hm.1 with rfl | h2
        · exact (hm.2 (mem_insert_self a {b})).elim
        · exact h2
      exact (card_le_card hsub).trans_eq (card_singleton P2)
    have hNsh1 : (shatteredPairs N).card ≤ 1 := by
      have hsub : shatteredPairs N ⊆ {P2} := fun P hP => by
        have hm := mem_filter.mp (shat_nonmember_sub_p2 C a hP)
        rw [hPeq] at hm
        rcases mem_insert.mp hm.1 with rfl | h2
        · exact (hm.2 (mem_insert_self a {b})).elim
        · exact h2
      exact (card_le_card hsub).trans_eq (card_singleton P2)
    have hinter : shat1 M ∩ shat1 N ⊆ {b} := fun y hy => by
      obtain ⟨hyM, hyN⟩ := mem_inter.mp hy
      have hya : y ≠ a := (mem_erase.mp (shat1_member_sub_p2 C a hyM)).1
      have hay := shat_pair_of_inter_shat1 hyM hyN
      rw [hPeq] at hay
      rcases mem_insert.mp hay with h1 | h2
      · have hyab : y ∈ ({a, b} : Finset α) := h1 ▸ mem_insert_of_mem (mem_singleton_self y)
        exact mem_singleton.mpr (mem_singleton.mp ((mem_insert.mp hyab).resolve_left hya))
      · exact (haP2 (mem_singleton.mp h2 ▸ mem_insert_self a {y})).elim
    have hs1Q_sub : shat1 M \ Q ⊆ insert b I := fun y hy => by
      obtain ⟨hyM, hnyQ⟩ := mem_sdiff.mp hy
      have hyUN : y ∈ usedPoints N := by by_contra hnu; exact hnyQ (mem_sdiff.mpr ⟨hyM, hnu⟩)
      by_cases hySN : y ∈ shat1 N
      · exact mem_insert.mpr (Or.inl (mem_singleton.mp (hinter (mem_inter.mpr ⟨hyM, hySN⟩))))
      · exact mem_insert_of_mem (mem_sdiff.mpr ⟨hyUN, hySN⟩)
    have hs1Q_le : (shat1 M \ Q).card ≤ 1 + I.card :=
      (card_le_card hs1Q_sub).trans (by have := card_insert_le b I; omega)
    have hM_bound : 2 * M.card ≤ (usedPoints M).card + EQ.card + (shat1 M \ Q).card := by
      by_cases hM0 : (shatteredPairs M).card = 0
      · have h := vc1_large1_used_add_eq (M := M) M.card Q (link_ac hac a) (vc1_of_shat_empty_p2 hM0) (link_min hl a) rfl
        change 2 * M.card ≤ (usedPoints M).card + EQ.card + (shat1 M \ Q).card at h
        exact h
      · have h := vc2_shat_eq_one_large1_used_add_eq (M := M) Q (link_ac hac a) (link_min hl a) (by omega)
        change 2 * M.card ≤ (usedPoints M).card + EQ.card + (shat1 M \ Q).card at h
        exact h
    have hsur := vc2_le2_common_inter_shadow_surplus (N := N) (hac.subfamily (omit_sub C a))
      (subfamily_vc hv (omit_sub C a)) (hl.subfamily (omit_sub C a)) hN2 (by omega)
    change (I.card = 1 → 2 * N.card ≤ (shadow 2 N).card) ∧
      (I.card = 2 → 2 * N.card + 1 ≤ (shadow 2 N).card) ∧
      (3 ≤ I.card → 2 * N.card + I.card + 1 ≤ (shadow 2 N).card) at hsur
    by_cases hI0 : I.card = 0
    · have hNsh := shat_le_one_large2_shadow (C := N) (hac.subfamily (omit_sub C a)) (hl.subfamily (omit_sub C a)) hNsh1
      omega
    · by_cases hI1 : I.card = 1
      · have := hsur.1 hI1; omega
      · by_cases hI2 : I.card = 2
        · have := hsur.2.1 hI2; omega
        · have := hsur.2.2 (by omega); omega

/-- Combined universal `|shat| ≤ 2` shadow floor: every VC-2 antichain `C` with `Large 2 C`
and `(shatteredPairs C).card ≤ 2` satisfies `2 * C.card ≤ (shadow 2 C).card + 3`. -/
theorem shat_le_two_large2_shadow [Fintype α] {C : Finset (Finset α)}
    (hac : IsAC C) (hv : C.vcDim ≤ 2) (hl : Large 2 C)
    (hsh2 : (shatteredPairs C).card ≤ 2) :
    2 * C.card ≤ (shadow 2 C).card + 3 := by
  by_cases h1 : (shatteredPairs C).card ≤ 1
  · have := shat_le_one_large2_shadow hac hl h1; omega
  · exact shat_eq_two_large2_shadow hac hv hl (by omega)

end VCShadow.Sections

#print axioms VCShadow.Sections.vc2_le3_card_le_shat1
#print axioms VCShadow.Sections.vc2_le3_common_inter_used_add_eq
#print axioms VCShadow.Sections.vc2_shat_eq_one_large1_used_add_eq
#print axioms VCShadow.Sections.vc2_le2_common_inter_shadow_surplus
#print axioms VCShadow.Sections.shat_eq_two_large2_shadow
#print axioms VCShadow.Sections.shat_le_two_large2_shadow
