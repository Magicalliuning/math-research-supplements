import GapOneUniversal

/-!
# Pair-shadow lower bounds with one or two shattered pairs

On **arbitrary** finite ground sets and arbitrary cardinalities:

1. (`vc1_large1_used_add_eq_of_card_lt_used`) Every VC-1, `Large 1` antichain `M` with
   `2 ≤ M.card` and `M.card + 1 ≤ (usedPoints M).card` satisfies the strict edge-charging
   bound `2 * M.card + 1 ≤ (usedPoints M).card + |E_Q M| + |shat1 M \ Q|` for every `Q`.
2. (`shat_eq_one_large2_extremal`) **Necessary structure at equality for one shattered pair**
   for every `Large 2` antichain `C` with `(shatteredPairs C).card = 1` (`shatteredPairs C = {{a, b}}`),
   either `2 * C.card ≤ (shadow 2 C).card + 1`, or there exists a 4-subset `Q4 ⊆ usedPoints C`
   with `{a, b} ⊆ Q4`, `Q4.powersetCard 3 ⊆ C`, and `C.card = (shat1 C).card` (hence
   `C.card + 1 ≤ (shat1 C).card` always forces `2 * C.card ≤ (shadow 2 C).card + 1`!).
3. (`shat_eq_two_large2_shadow_sharp`) **Two shattered pairs**
   every VC-2, `Large 2` antichain `C` with `(shatteredPairs C).card = 2` satisfies
   `2 * C.card ≤ (shadow 2 C).card + 2` (tightening `PhiShadowTwo.shat_eq_two_large2_shadow`
   from `+ 3` to the exact sharp bound `+ 2`).
-/

namespace VCShadow.Sections
open Finset
variable {α : Type*} [DecidableEq α]

private theorem member_vc_ps [Fintype α] {F : Finset (Finset α)} {d : ℕ}
    (hv : F.vcDim ≤ d) (x : α) : (F.memberSubfamily x).vcDim ≤ d := by
  refine vc_iff.mpr fun E hE => ?_
  have hnx : x ∉ E := fun hxE => by
    obtain ⟨S, hSM, hES⟩ := hE.exists_superset
    exact (mem_memberSubfamily.mp hSM).2 (hES hxE)
  have hF : F.Shatters E := fun S hSE => by
    obtain ⟨A, hAM, hEq⟩ := hE hSE
    refine ⟨insert x A, (mem_memberSubfamily.mp hAM).1, ?_⟩
    rw [← hEq]; ext i; simp only [mem_inter, mem_insert]
    exact ⟨fun ⟨hiE, hi⟩ => ⟨hiE, hi.resolve_left (fun h => hnx (h ▸ hiE))⟩,
      fun ⟨hiE, hi⟩ => ⟨hiE, Or.inr hi⟩⟩
  exact hF.card_le_vcDim.trans hv

private theorem shat1_member_sub_ps [Fintype α] (F : Finset (Finset α)) (x : α) :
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

private theorem shat1_nonmember_sub_ps [Fintype α] (F : Finset (Finset α)) (x : α) :
    shat1 (F.nonMemberSubfamily x) ⊆ (shat1 F).erase x := fun y hy => by
  have hyx : y ≠ x := fun hxy => by
    subst hxy
    obtain ⟨S, hSN, hEq⟩ := mem_shat1.mp hy (Subset.rfl : ({y} : Finset α) ⊆ {y})
    have hyS : y ∈ S := (mem_inter.mp (hEq.symm ▸ mem_singleton_self y)).2
    exact (mem_nonMemberSubfamily.mp hSN).2 hyS
  refine mem_erase.mpr ⟨hyx, mem_shat1.mpr fun S hS => ?_⟩
  obtain ⟨A, hAN, hEq⟩ := mem_shat1.mp hy hS
  exact ⟨A, (mem_nonMemberSubfamily.mp hAN).1, hEq⟩

private theorem used_member_sub_erase_ps (F : Finset (Finset α)) (x : α) :
    usedPoints (F.memberSubfamily x) ⊆ (usedPoints F).erase x := fun i hi => by
  obtain ⟨A, hA, hiA⟩ := mem_used.mp hi
  obtain ⟨hAF, hnxA⟩ := mem_memberSubfamily.mp hA
  exact mem_erase.mpr ⟨fun h => hnxA (h ▸ hiA), in_used hAF (mem_insert_of_mem hiA)⟩

private theorem used_nonmember_sub_erase_ps (F : Finset (Finset α)) (x : α) :
    usedPoints (F.nonMemberSubfamily x) ⊆ (usedPoints F).erase x := fun i hi => by
  obtain ⟨A, hA, hiA⟩ := mem_used.mp hi
  obtain ⟨hAF, hnxA⟩ := mem_nonMemberSubfamily.mp hA
  exact mem_erase.mpr ⟨fun h => hnxA (h ▸ hiA), in_used hAF hiA⟩

private theorem shat_member_sub_ps [Fintype α] (F : Finset (Finset α)) (x : α) :
    shatteredPairs (F.memberSubfamily x) ⊆ (shatteredPairs F).filter fun P => x ∉ P := fun E hE => by
  obtain ⟨hsh, hEc⟩ := mem_filter.mp hE
  have hnxE : x ∉ E := fun hxE => by
    obtain ⟨B, hBM, hEB⟩ := (mem_shatterer.mp hsh).exists_superset
    exact (mem_memberSubfamily.mp hBM).2 (hEB hxE)
  refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_shatterer.mpr fun S hSE => ?_, hEc⟩, hnxE⟩
  obtain ⟨B, hBM, hEq⟩ := mem_shatterer.mp hsh hSE
  refine ⟨insert x B, (mem_memberSubfamily.mp hBM).1, ?_⟩
  rw [← hEq]; ext i; simp only [mem_inter, mem_insert]
  exact ⟨fun ⟨hiE, hi⟩ => ⟨hiE, hi.resolve_left (fun h => hnxE (h ▸ hiE))⟩, fun ⟨hiE, hi⟩ => ⟨hiE, Or.inr hi⟩⟩

private theorem shat_nonmember_sub_ps [Fintype α] (F : Finset (Finset α)) (x : α) :
    shatteredPairs (F.nonMemberSubfamily x) ⊆ (shatteredPairs F).filter fun P => x ∉ P := fun E hE => by
  obtain ⟨hsh, hEc⟩ := mem_filter.mp hE
  have hnxE : x ∉ E := fun hxE => by
    obtain ⟨B, hBN, hEB⟩ := (mem_shatterer.mp hsh).exists_superset
    exact (mem_nonMemberSubfamily.mp hBN).2 (hEB hxE)
  refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_shatterer.mpr fun S hSE => ?_, hEc⟩, hnxE⟩
  obtain ⟨B, hBN, hEq⟩ := mem_shatterer.mp hsh hSE
  exact ⟨B, (mem_nonMemberSubfamily.mp hBN).1, hEq⟩

private theorem shat_pair_of_inter_shat1_ps [Fintype α] {F : Finset (Finset α)} {a y : α}
    (hyM : y ∈ shat1 (F.memberSubfamily a)) (hyN : y ∈ shat1 (F.nonMemberSubfamily a)) :
    ({a, y} : Finset α) ∈ shatteredPairs F := by
  have hya : y ≠ a := (mem_erase.mp (shat1_member_sub_ps F a hyM)).1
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

private theorem shat_pair_split_sides_ps [Fintype α] {F : Finset (Finset α)} {a b : α}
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

private theorem vc1_of_shat_zero_ps [Fintype α] {F : Finset (Finset α)}
    (h0 : (shatteredPairs F).card = 0) : F.vcDim ≤ 1 := by
  refine vc_iff.mpr fun E hE => ?_
  by_contra! hge2
  obtain ⟨P, hPE, hPc2⟩ := exists_subset_card_eq hge2
  have hPsh : F.Shatters P := fun S hSP => by
    obtain ⟨A, hAF, hEq⟩ := hE (hSP.trans hPE)
    refine ⟨A, hAF, ?_⟩
    ext i; simp only [mem_inter]
    exact ⟨fun ⟨hiP, hiA⟩ => hEq ▸ mem_inter.mpr ⟨hPE hiP, hiA⟩,
      fun hiS => ⟨hSP hiS, (mem_inter.mp (hEq.symm ▸ hiS)).2⟩⟩
  have hPin : P ∈ shatteredPairs F := mem_filter.mpr ⟨mem_shatterer.mpr hPsh, hPc2⟩
  have := card_pos.mpr ⟨P, hPin⟩; omega

set_option maxHeartbeats 1600000 in
/-- Strict VC-1 `Large 1` edge-charging bound whenever `M.card + 1 ≤ (usedPoints M).card`:
`2 * M.card + 1 ≤ (usedPoints M).card + |E_Q M| + |shat1 M \ Q|` for every `Q`. -/
theorem vc1_large1_used_add_eq_of_card_lt_used [Fintype α] :
    ∀ n : ℕ, 2 ≤ n → ∀ {M : Finset (Finset α)} (Q : Finset α),
      IsAC M → M.vcDim ≤ 1 → Large 1 M → M.card = n → n + 1 ≤ (usedPoints M).card →
      2 * n + 1 ≤ (usedPoints M).card +
        ((shadow 2 M).filter fun e => ¬ Disjoint e Q).card + (shat1 M \ Q).card := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn2 M Q hac hv hl hMc hUgt
    let EQ := (shadow 2 M).filter fun e => ¬ Disjoint e Q
    by_cases hn2' : n = 2
    · subst hn2'
      by_cases hIpos : 1 ≤ (usedPoints M \ shat1 M).card
      · have hsh0 : (shatteredPairs M).card ≤ 3 := by
          have : (shatteredPairs M).card = 0 := by
            rw [card_eq_zero]; ext P; simp only [notMem_empty, iff_false]
            intro hP; have := (mem_shatterer.mp (mem_filter.mp hP).1).card_le_vcDim
            have := (mem_filter.mp hP).2; omega
          omega
        have h := vc2_le3_common_inter_used_add_eq Q hac (hv.trans (by decide)) (by omega) hsh0 hIpos
        change 2 * M.card + (usedPoints M \ shat1 M).card ≤ (usedPoints M).card + EQ.card + (shat1 M \ Q).card at h
        change 2 * 2 + 1 ≤ (usedPoints M).card + EQ.card + (shat1 M \ Q).card
        omega
      have hUeqS : usedPoints M = shat1 M := (eq_of_subset_of_card_le (shat1_subset_used M) (by
        have := card_sdiff_add_card_eq_card (shat1_subset_used M); omega)).symm
      change 2 * 2 + 1 ≤ (usedPoints M).card + EQ.card + (shat1 M \ Q).card
      by_cases hSQ2 : 2 ≤ (shat1 M \ Q).card
      · omega
      by_cases hSQ1 : (shat1 M \ Q).card = 1
      · have hSQ_inter : 1 ≤ (shat1 M ∩ Q).card := by
          have h1 := card_sdiff_add_card_inter (shat1 M) Q
          have h2 : (shat1 M).card = (usedPoints M).card := by rw [← hUeqS]
          omega
        obtain ⟨q, hq⟩ := card_pos.mp (by omega : 0 < (shat1 M ∩ Q).card)
        obtain ⟨hqS, hqQ⟩ := mem_inter.mp hq
        obtain ⟨A, hAM, hqA⟩ := mem_used.mp (shat1_subset_used M hqS)
        obtain ⟨y, hy⟩ := card_pos.mp (show 0 < (A.erase q).card by
          have := card_erase_add_one hqA; have := hl A hAM; omega)
        have hqy_in : ({q, y} : Finset α) ∈ EQ := mem_filter.mpr
          ⟨mem_shadow.mpr ⟨card_pair (mem_erase.mp hy).1.symm, A, hAM,
            insert_subset_iff.mpr ⟨hqA, singleton_subset_iff.mpr (mem_of_mem_erase hy)⟩⟩,
            fun hd => disjoint_left.mp hd (mem_insert_self _ _) hqQ⟩
        have hEQ1 : 1 ≤ EQ.card := card_pos.mpr ⟨_, hqy_in⟩
        omega
      · have hSQ0 : (shat1 M \ Q).card = 0 := by omega
        have hUQ : usedPoints M ⊆ Q := by
          rw [hUeqS]; intro x hx; by_contra hnx
          have : x ∈ shat1 M \ Q := mem_sdiff.mpr ⟨hx, hnx⟩
          have := card_pos.mpr ⟨x, this⟩; omega
        have hEQ_eq : EQ = shadow 2 M := by
          ext e; simp only [EQ, mem_filter, and_iff_left_iff_imp]
          intro he
          obtain ⟨hec, A, hAM, heA⟩ := mem_shadow.mp he
          obtain ⟨x, hx⟩ := card_pos.mp (by omega : 0 < e.card)
          exact fun hd => disjoint_left.mp hd hx (hUQ (in_used hAM (heA hx)))
        have hsh2 := shadow_two_ge_card_of_large_one hac (hv.trans (by decide)) hl
        rw [hEQ_eq]; omega
    -- `n ≥ 3`: pick a VC-1 leaf/co-leaf `x ∈ shat1 M`!
    have hn3 : 3 ≤ n := by omega
    obtain ⟨x, hxsh, hleaf⟩ := vc1_exists_leaf (C := M) hv (by omega)
    have hxU : x ∈ usedPoints M := shat1_subset_used M hxsh
    have hpart := card_memberSubfamily_add_card_nonMemberSubfamily x M
    change 2 * n + 1 ≤ (usedPoints M).card + EQ.card + (shat1 M \ Q).card
    rcases hleaf with hM1 | hN1
    · -- Branch 1: `x` is a leaf (`|M_x| = 1`, `M' := M.nonMemberSubfamily x` has size `n - 1 ≥ 2`)!
      let M' := M.nonMemberSubfamily x
      let EQ' := (shadow 2 M').filter fun e => ¬ Disjoint e Q
      have hM'c : M'.card = n - 1 := by change (M.memberSubfamily x).card + M'.card = M.card at hpart; omega
      have hU'sub : usedPoints M' ⊆ (usedPoints M).erase x := used_nonmember_sub_erase_ps M x
      have hU'le : (usedPoints M').card + 1 ≤ (usedPoints M).card := by
        have h1 := card_le_card hU'sub; have h2 := card_erase_add_one hxU; omega
      have hEQ'sub : EQ' ⊆ EQ := fun e he => by
        obtain ⟨heS, hnd⟩ := mem_filter.mp he
        exact mem_filter.mpr ⟨shadow_mono (omit_sub M x) heS, hnd⟩
      have hS'sub : shat1 M' \ Q ⊆ (shat1 M \ Q).erase x := fun y hy => by
        obtain ⟨hy', hnyQ⟩ := mem_sdiff.mp hy
        have hye := shat1_nonmember_sub_ps M x hy'
        exact mem_erase.mpr ⟨(mem_erase.mp hye).1, mem_sdiff.mpr ⟨(mem_erase.mp hye).2, hnyQ⟩⟩
      have hgain : (EQ'.card + 1 ≤ EQ.card ∧ (shat1 M' \ Q).card ≤ (shat1 M \ Q).card) ∨
          (EQ'.card ≤ EQ.card ∧ (shat1 M' \ Q).card + 1 ≤ (shat1 M \ Q).card) := by
        by_cases hxQ : x ∈ Q
        · left
          obtain ⟨B, hB1⟩ := card_eq_one.mp hM1
          have hBM : B ∈ M.memberSubfamily x := hB1 ▸ mem_singleton_self B
          obtain ⟨hxBM, hnxB⟩ := mem_memberSubfamily.mp hBM
          obtain ⟨y, hyB⟩ := card_pos.mp (show 0 < B.card by
            have := hl _ hxBM; rw [card_insert_of_notMem hnxB] at this; omega)
          have hyx : y ≠ x := fun h => hnxB (h ▸ hyB)
          have hxy_in : ({x, y} : Finset α) ∈ EQ := mem_filter.mpr
            ⟨mem_shadow.mpr ⟨card_pair hyx.symm, insert x B, hxBM,
              insert_subset_iff.mpr ⟨mem_insert_self _ _, singleton_subset_iff.mpr (mem_insert_of_mem hyB)⟩⟩,
              fun hd => disjoint_left.mp hd (mem_insert_self _ _) hxQ⟩
          have hxy_not : ({x, y} : Finset α) ∉ EQ' := fun hm => by
            obtain ⟨_, A, hAM', heA⟩ := mem_shadow.mp (mem_filter.mp hm).1
            exact (mem_nonMemberSubfamily.mp hAM').2 (heA (mem_insert_self _ _))
          have h1 := card_le_card (insert_subset_iff.mpr ⟨hxy_in, hEQ'sub⟩)
          rw [card_insert_of_notMem hxy_not] at h1
          exact ⟨by omega, (card_le_card hS'sub).trans (card_le_card (erase_subset _ _))⟩
        · right
          have hx_in : x ∈ shat1 M \ Q := mem_sdiff.mpr ⟨hxsh, hxQ⟩
          have h1 := card_le_card hS'sub
          have h2 := card_erase_add_one hx_in
          exact ⟨card_le_card hEQ'sub, by omega⟩
      by_cases hUdrop2 : (usedPoints M').card + 2 ≤ (usedPoints M).card
      · have hbase := vc1_large1_used_add_eq (M := M') (n - 1) Q
          (hac.subfamily (omit_sub M x)) (subfamily_vc hv (omit_sub M x)) (hl.subfamily (omit_sub M x)) hM'c
        change 2 * M'.card ≤ (usedPoints M').card + EQ'.card + (shat1 M' \ Q).card at hbase
        rcases hgain with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega
      · have hih := ih (n - 1) (by omega) (by omega) (M := M') Q
          (hac.subfamily (omit_sub M x)) (subfamily_vc hv (omit_sub M x)) (hl.subfamily (omit_sub M x)) hM'c (by omega)
        change 2 * (n - 1) + 1 ≤ (usedPoints M').card + EQ'.card + (shat1 M' \ Q).card at hih
        rcases hgain with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega
    · -- Branch 2: `x` is a co-leaf (`|M_{-x}| = 1`, `M1 := M.memberSubfamily x` has size `n - 1 ≥ 2`)!
      let M1 := M.memberSubfamily x
      obtain ⟨A0, hA0eq⟩ := card_eq_one.mp hN1
      have hA0N : A0 ∈ M.nonMemberSubfamily x := hA0eq ▸ mem_singleton_self A0
      obtain ⟨hA0M, hnxA0⟩ := mem_nonMemberSubfamily.mp hA0N
      have hA02 : 2 ≤ A0.card := hl A0 hA0M
      have hM1c : M1.card = n - 1 := by change M1.card + (M.nonMemberSubfamily x).card = M.card at hpart; omega
      have hM1_le_s1 : M1.card ≤ (shat1 M1).card := vc1_card_le_shat1 (link_ac hac x) (member_vc_ps hv x) (by omega)
      have hM1_s1_le_U : (shat1 M1).card ≤ (usedPoints M1).card := card_le_card (shat1_subset_used M1)
      have hstar_in : ∀ y ∈ usedPoints M1, ({x, y} : Finset α) ∈ shadow 2 M := fun y hy => by
        obtain ⟨B, hBM1, hyB⟩ := mem_used.mp hy
        obtain ⟨hxBM, hnxB⟩ := mem_memberSubfamily.mp hBM1
        have hyx : y ≠ x := fun h => hnxB (h ▸ hyB)
        exact mem_shadow.mpr ⟨card_pair hyx.symm, insert x B, hxBM,
          insert_subset_iff.mpr ⟨mem_insert_self _ _, singleton_subset_iff.mpr (mem_insert_of_mem hyB)⟩⟩
      have hstar_inj : ∀ S : Finset α, S ⊆ usedPoints M1 →
          Set.InjOn (fun y => ({x, y} : Finset α)) (S : Set α) := fun S hS y1 hy1 y2 _ he => by
        dsimp only at he
        have hy1x : y1 ≠ x := (mem_erase.mp (used_member_sub_erase_ps M x (hS hy1))).1
        have h1 : y1 ∈ ({x, y2} : Finset α) := by rw [← he]; exact mem_insert_of_mem (mem_singleton_self _)
        exact mem_singleton.mp ((mem_insert.mp h1).resolve_left hy1x)
      by_cases hxQ : x ∈ Q
      · let stars := (usedPoints M1).image fun y => ({x, y} : Finset α)
        have hsc : stars.card = (usedPoints M1).card := card_image_of_injOn (hstar_inj _ Subset.rfl)
        have hss : stars ⊆ EQ := fun e he => by
          obtain ⟨y, hy, rfl⟩ := mem_image.mp he
          exact mem_filter.mpr ⟨hstar_in y hy, fun hd => disjoint_left.mp hd (mem_insert_self _ _) hxQ⟩
        have hEQ_ge : (usedPoints M1).card ≤ EQ.card := hsc ▸ card_le_card hss
        by_cases hU1n : n ≤ (usedPoints M1).card
        · omega
        · -- Tight: `(usedPoints M1).card = n - 1 = (shat1 M1).card`, so `shat1 M1 = usedPoints M1`!
          have hs1_eq_U : shat1 M1 = usedPoints M1 := eq_of_subset_of_card_le (shat1_subset_used M1) (by omega)
          obtain ⟨u, huA0, v, hvA0, huv⟩ := one_lt_card.mp (by omega : 1 < A0.card)
          by_cases huvQ : u ∈ Q ∨ v ∈ Q
          · have huv_in : ({u, v} : Finset α) ∈ EQ := by
              refine mem_filter.mpr ⟨mem_shadow.mpr ⟨card_pair huv, A0, hA0M,
                insert_subset_iff.mpr ⟨huA0, singleton_subset_iff.mpr hvA0⟩⟩, fun hd => ?_⟩
              rcases huvQ with huQ | hvQ
              · exact disjoint_left.mp hd (mem_insert_self _ _) huQ
              · exact disjoint_left.mp hd (mem_insert_of_mem (mem_singleton_self _)) hvQ
            have huv_not : ({u, v} : Finset α) ∉ stars := fun hm => by
              obtain ⟨y, _, he⟩ := mem_image.mp hm
              have hxuv : x ∈ ({u, v} : Finset α) := he ▸ mem_insert_self _ _
              rcases mem_insert.mp hxuv with rfl | hxv
              · exact hnxA0 huA0
              · exact hnxA0 (mem_singleton.mp hxv ▸ hvA0)
            have h1 := card_le_card (insert_subset_iff.mpr ⟨huv_in, hss⟩)
            rw [card_insert_of_notMem huv_not, hsc] at h1
            omega
          · push Not at huvQ
            have hu_sh : u ∈ shat1 M := by
              by_cases hu1 : u ∈ usedPoints M1
              · exact (mem_erase.mp (shat1_member_sub_ps M x (hs1_eq_U.symm ▸ hu1))).2
              · refine mem_shat1.mpr fun S hS => ?_
                rcases S.eq_empty_or_nonempty with rfl | hSne
                · obtain ⟨B, hBM1⟩ := card_pos.mp (by omega : 0 < M1.card)
                  obtain ⟨hxBM, _⟩ := mem_memberSubfamily.mp hBM1
                  have hnuB : u ∉ B := fun huB => hu1 (in_used hBM1 huB)
                  have hux : u ≠ x := fun h => hnxA0 (h ▸ huA0)
                  refine ⟨insert x B, hxBM, ?_⟩
                  ext i; simp only [mem_inter, mem_singleton, mem_insert, notMem_empty, iff_false, not_and]
                  rintro rfl (hux' | huB); exact hux hux'; exact hnuB huB
                · have hSu : S = {u} := eq_of_subset_of_card_le hS (by rw [card_singleton]; exact card_pos.mpr hSne)
                  subst hSu
                  exact ⟨A0, hA0M, by ext i; simp only [mem_inter, mem_singleton, and_iff_left_iff_imp]; rintro rfl; exact huA0⟩
            have hs1_pos : 1 ≤ (shat1 M \ Q).card := card_pos.mpr ⟨u, mem_sdiff.mpr ⟨hu_sh, huvQ.1⟩⟩
            omega
      · -- `x ∉ Q`: `|U(M)| ≥ n + 1`, `|EQ| ≥ |shat1 M1 ∩ Q|`, `|shat1 M \ Q| ≥ 1 + |shat1 M1 \ Q|`!
        let starsQ := (shat1 M1 ∩ Q).image fun y => ({x, y} : Finset α)
        have hsqc : starsQ.card = (shat1 M1 ∩ Q).card :=
          card_image_of_injOn (hstar_inj _ (inter_subset_left.trans (shat1_subset_used M1)))
        have hsqs : starsQ ⊆ EQ := fun e he => by
          obtain ⟨y, hy, rfl⟩ := mem_image.mp he
          obtain ⟨hyS, hyQ⟩ := mem_inter.mp hy
          exact mem_filter.mpr ⟨hstar_in y (shat1_subset_used M1 hyS),
            fun hd => disjoint_left.mp hd (mem_insert_of_mem (mem_singleton_self _)) hyQ⟩
        have hEQ_ge : (shat1 M1 ∩ Q).card ≤ EQ.card := hsqc ▸ card_le_card hsqs
        have hS_sub : insert x (shat1 M1 \ Q) ⊆ shat1 M \ Q := insert_subset_iff.mpr
          ⟨mem_sdiff.mpr ⟨hxsh, hxQ⟩, fun y hy => by
            obtain ⟨hy1, hnyQ⟩ := mem_sdiff.mp hy
            exact mem_sdiff.mpr ⟨(mem_erase.mp (shat1_member_sub_ps M x hy1)).2, hnyQ⟩⟩
        have hnx_s1 : x ∉ shat1 M1 \ Q := fun hm =>
          (mem_erase.mp (shat1_member_sub_ps M x (mem_sdiff.mp hm).1)).1 rfl
        have hS_ge : 1 + (shat1 M1 \ Q).card ≤ (shat1 M \ Q).card := by
          have := card_le_card hS_sub; rw [card_insert_of_notMem hnx_s1] at this; omega
        have hsp := card_sdiff_add_card_inter (shat1 M1) Q
        omega

set_option maxHeartbeats 2800000 in
/-- **Necessary structure for an extremal antichain with one shattered pair**
for every `Large 2` antichain `C` with `shatteredPairs C = {{a, b}}`,
either `2 * C.card ≤ (shadow 2 C).card + 1`, or there exists a 4-subset `Q4 ⊆ usedPoints C`
with `{a, b} ⊆ Q4`, `Q4.powersetCard 3 ⊆ C`, and `C.card = (shat1 C).card`. -/
theorem shat_eq_one_large2_extremal [Fintype α] {C : Finset (Finset α)} {a b : α}
    (hac : IsAC C) (hl : Large 2 C) (hab : a ≠ b)
    (hP0eq : shatteredPairs C = {{a, b}}) :
    2 * C.card ≤ (shadow 2 C).card + 1 ∨
    (∃ Q4 ⊆ usedPoints C, Q4.card = 4 ∧ ({a, b} : Finset α) ⊆ Q4 ∧
      Q4.powersetCard 3 ⊆ C ∧ C.card = (shat1 C).card) := by
  by_cases hle1 : 2 * C.card ≤ (shadow 2 C).card + 1
  · exact Or.inl hle1
  right
  have hP0m : ({a, b} : Finset α) ∈ shatteredPairs C := hP0eq ▸ mem_singleton_self _
  let M := C.memberSubfamily a
  let N := C.nonMemberSubfamily a
  have hpart : M.card + N.card = C.card := card_memberSubfamily_add_card_nonMemberSubfamily a C
  obtain ⟨hbM, hbN, hM2, hN2⟩ := shat_pair_split_sides_ps hab hP0m
  change b ∈ shat1 M at hbM
  change b ∈ shat1 N at hbN
  change 2 ≤ M.card at hM2
  change 2 ≤ N.card at hN2
  have hMvc1 : M.vcDim ≤ 1 := vc1_of_shat_zero_ps (by
    rw [card_eq_zero]; ext P; simp only [notMem_empty, iff_false]
    intro hP; have hm := mem_filter.mp (shat_member_sub_ps C a hP)
    rw [hP0eq, mem_singleton] at hm; exact hm.2 (hm.1.symm ▸ mem_insert_self a {b}))
  have hNvc1 : N.vcDim ≤ 1 := vc1_of_shat_zero_ps (by
    rw [card_eq_zero]; ext P; simp only [notMem_empty, iff_false]
    intro hP; have hm := mem_filter.mp (shat_nonmember_sub_ps C a hP)
    rw [hP0eq, mem_singleton] at hm; exact hm.2 (hm.1.symm ▸ mem_insert_self a {b}))
  have hinter : shat1 M ∩ shat1 N ⊆ {b} := fun y hy => by
    obtain ⟨hyM, hyN⟩ := mem_inter.mp hy
    have hya : y ≠ a := (mem_erase.mp (shat1_member_sub_ps C a hyM)).1
    have hay := shat_pair_of_inter_shat1_ps hyM hyN
    rw [hP0eq, mem_singleton] at hay
    have hyab : y ∈ ({a, b} : Finset α) := hay ▸ mem_insert_of_mem (mem_singleton_self y)
    exact mem_singleton.mpr (mem_singleton.mp ((mem_insert.mp hyab).resolve_left hya))
  let Q := shat1 M \ usedPoints N
  let I := usedPoints N \ shat1 N
  let stars := (usedPoints M).image fun y => ({a, y} : Finset α)
  let EQ := (shadow 2 M).filter fun e => ¬ Disjoint e Q
  have hstars_card : stars.card = (usedPoints M).card := card_image_of_injOn fun y1 hy1 y2 _ he => by

    have h1a : y1 ≠ a := (mem_erase.mp (used_member_sub_erase_ps C a hy1)).1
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
  have hs1Q_sub : shat1 M \ Q ⊆ insert b I := fun y hy => by
    obtain ⟨hyM, hnyQ⟩ := mem_sdiff.mp hy
    have hyUN : y ∈ usedPoints N := by by_contra hnu; exact hnyQ (mem_sdiff.mpr ⟨hyM, hnu⟩)
    by_cases hySN : y ∈ shat1 N
    · exact mem_insert.mpr (Or.inl (mem_singleton.mp (hinter (mem_inter.mpr ⟨hyM, hySN⟩))))
    · exact mem_insert_of_mem (mem_sdiff.mpr ⟨hyUN, hySN⟩)
  have hs1Q_le : (shat1 M \ Q).card ≤ 1 + I.card :=
    (card_le_card hs1Q_sub).trans (by have := card_insert_le b I; omega)
  have hM_bound := vc1_large1_used_add_eq (M := M) M.card Q (link_ac hac a) hMvc1 (link_min hl a) rfl
  change 2 * M.card ≤ (usedPoints M).card + EQ.card + (shat1 M \ Q).card at hM_bound
  have hsur := vc1_common_inter_shadow_surplus (N := N) (hac.subfamily (omit_sub C a)) hNvc1 (hl.subfamily (omit_sub C a)) hN2
  change (I.card = 1 → 2 * N.card ≤ (shadow 2 N).card) ∧
    (I.card = 2 → 2 * N.card + 1 ≤ (shadow 2 N).card) ∧
    (3 ≤ I.card → 2 * N.card + I.card + 1 ≤ (shadow 2 N).card) at hsur
  -- Rule out `I.card = 0` and `I.card ≥ 3`:
  have hI_pos : 1 ≤ I.card := by
    by_contra! hI0
    have hI0' : I.card = 0 := by omega
    have hNsh_ge : 2 * N.card ≤ (shadow 2 N).card := by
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
          rw [hP0eq, mem_singleton] at hPin
          exact hnaQ4 (hPQ4 (hPin.symm ▸ mem_insert_self a {b}))
      · exact (vc1_large2_shadow_ge_double N.card (hac.subfamily (omit_sub C a)) hNvc1 (hl.subfamily (omit_sub C a)) rfl).2 hN4
    omega
  have hI_le2 : I.card ≤ 2 := by
    by_contra! hge3; have := hsur.2.2 hge3; omega
  -- `M` must be tight: `(usedPoints M).card = M.card`, hence `3 ≤ M.card` and `M = (usedPoints M)^(M.card - 1)`!
  have hUM_eq_M : (usedPoints M).card = M.card := by
    have hMle : M.card ≤ (usedPoints M).card := (vc1_card_le_shat1 (link_ac hac a) hMvc1 hM2).trans (card_le_card (shat1_subset_used M))
    by_contra hne
    have hstrict := vc1_large1_used_add_eq_of_card_lt_used M.card hM2 (M := M) Q (link_ac hac a) hMvc1 (link_min hl a) rfl (by omega)
    change 2 * M.card + 1 ≤ (usedPoints M).card + EQ.card + (shat1 M \ Q).card at hstrict
    by_cases hI1 : I.card = 1
    · have := hsur.1 hI1; omega
    · have := hsur.2.1 (by omega); omega
  have hM3 : 3 ≤ M.card := by
    by_contra! hlt
    have hM2' : M.card = 2 := by omega
    obtain ⟨A1, hA1, A2, hA2, h12⟩ := one_lt_card.mp (by omega : 1 < M.card)
    have h1 := (link_min hl a) A1 hA1
    have h2 := (link_min hl a) A2 hA2
    have hA1eq : A1 = usedPoints M := eq_of_subset_of_card_le (in_used hA1) (by omega)
    have hA2eq : A2 = usedPoints M := eq_of_subset_of_card_le (in_used hA2) (by omega)
    exact h12 (hA1eq.trans hA2eq.symm)
  obtain ⟨hM_layer, hM_sh2⟩ := vc1_card_eq_used_shadow_complete M.card hM3 (A := M) (link_ac hac a) hMvc1 (link_min hl a) rfl hUM_eq_M
  have hshM_eq_UM : shat1 M = usedPoints M :=
    eq_of_subset_of_card_le (shat1_subset_used M) (by have := vc1_card_le_shat1 (A := M) (link_ac hac a) hMvc1 hM2; omega)
  -- Show `Q = ∅` (if `q ∈ Q`, then `|EQ| ≥ (M.card - 1) + ... > |Q|` unless `Q = shat1 M`, impossible since `b ∈ shat1 M \ Q`)!
  have hM_tight : (usedPoints M).card + EQ.card + (shat1 M \ Q).card = 2 * M.card := by
    by_cases hI1 : I.card = 1
    · have := hsur.1 hI1; omega
    · have := hsur.2.1 (by omega); omega
  have hQ_sub_S : Q ⊆ shat1 M := sdiff_subset
  have hEQ_eq_Q : EQ.card = Q.card := by
    have h1 := card_sdiff_add_card_eq_card hQ_sub_S
    have hsm : (shat1 M).card = M.card := (congrArg card hshM_eq_UM).trans hUM_eq_M
    omega
  have hb_in_sQ : b ∈ shat1 M \ Q := mem_sdiff.mpr ⟨hbM, fun hq => (mem_sdiff.mp hq).2 (shat1_subset_used N hbN)⟩
  have hQ_lt_M : Q.card < M.card := by
    have h1 := card_sdiff_add_card_eq_card hQ_sub_S
    have h2 : 1 ≤ (shat1 M \ Q).card := card_pos.mpr ⟨b, hb_in_sQ⟩
    have hsm : (shat1 M).card = M.card := (congrArg card hshM_eq_UM).trans hUM_eq_M
    omega
  have hQ_empty : Q = ∅ := by
    by_contra hQne
    have hQpos : 1 ≤ Q.card := card_pos.mpr (nonempty_iff_ne_empty.mpr hQne)
    -- Every pair in `(usedPoints M)^(2)` meeting `Q` is in `EQ`!
    have hshM_all : shadow 2 M = (usedPoints M).powersetCard 2 :=
      eq_of_subset_of_card_le (fun e he => by
        obtain ⟨hec, A, hAM, heA⟩ := mem_shadow.mp he
        exact mem_powersetCard.mpr ⟨heA.trans (in_used hAM), hec⟩) (by rw [card_powersetCard, hUM_eq_M, hM_sh2])
    have hEQ_ge : Q.card.choose 2 + Q.card * (M.card - Q.card) ≤ EQ.card := by
      let E1 := Q.powersetCard 2
      let E2 := (Q ×ˢ (usedPoints M \ Q)).image fun p => ({p.1, p.2} : Finset α)
      have hE1s : E1 ⊆ EQ := fun e he => by
        obtain ⟨heQ, hec⟩ := mem_powersetCard.mp he
        obtain ⟨q, hqe⟩ := card_pos.mp (by omega : 0 < e.card)
        exact mem_filter.mpr ⟨hshM_all.symm ▸ mem_powersetCard.mpr ⟨heQ.trans (hQ_sub_S.trans (shat1_subset_used M)), hec⟩,
          fun hd => disjoint_left.mp hd hqe (heQ hqe)⟩
      have hE2s : E2 ⊆ EQ := fun e he => by
        obtain ⟨⟨q, r⟩, hp, rfl⟩ := mem_image.mp he
        obtain ⟨hqQ, hr⟩ := mem_product.mp hp
        obtain ⟨hrU, hnrQ⟩ := mem_sdiff.mp hr
        have hqr : q ≠ r := fun h => hnrQ (h ▸ hqQ)
        exact mem_filter.mpr ⟨hshM_all.symm ▸ mem_powersetCard.mpr
          ⟨insert_subset_iff.mpr ⟨shat1_subset_used M (hQ_sub_S hqQ), singleton_subset_iff.mpr hrU⟩, card_pair hqr⟩,
          fun hd => disjoint_left.mp hd (mem_insert_self _ _) hqQ⟩
      have hdisj : Disjoint E1 E2 := disjoint_left.mpr fun e h1 h2 => by
        obtain ⟨⟨q, r⟩, hp, rfl⟩ := mem_image.mp h2
        exact (mem_sdiff.mp (mem_product.mp hp).2).2 ((mem_powersetCard.mp h1).1 (mem_insert_of_mem (mem_singleton_self _)))
      have hE2c : E2.card = Q.card * (M.card - Q.card) := by
        have hsd : (usedPoints M \ Q).card = M.card - Q.card := by
          rw [card_sdiff_of_subset (hQ_sub_S.trans (shat1_subset_used M)), hUM_eq_M]
        rw [← hsd, ← card_product]
        refine card_image_of_injOn fun p1 h1 p2 h2 he => ?_

        obtain ⟨hp1Q, hp1R⟩ := mem_product.mp h1
        obtain ⟨hp2Q, hp2R⟩ := mem_product.mp h2
        have h1m : p1.1 ∈ ({p2.1, p2.2} : Finset α) := he ▸ mem_insert_self _ _
        have hqeq : p1.1 = p2.1 := (mem_insert.mp h1m).resolve_right fun h =>
          (mem_sdiff.mp hp2R).2 (mem_singleton.mp h ▸ hp1Q)
        have h2m : p1.2 ∈ ({p2.1, p2.2} : Finset α) := he ▸ mem_insert_of_mem (mem_singleton_self _)
        have hreq : p1.2 = p2.2 := mem_singleton.mp ((mem_insert.mp h2m).resolve_left fun h =>
          (mem_sdiff.mp hp1R).2 (h ▸ hp2Q))
        exact Prod.ext hqeq hreq
      have hc := card_le_card (union_subset hE1s hE2s)
      rw [card_union_of_disjoint hdisj, card_powersetCard, hE2c] at hc; exact hc
    -- `Q.card.choose 2 + Q.card * (M.card - Q.card) > Q.card` for `1 ≤ Q.card < M.card`, `3 ≤ M.card`!
    by_cases hQ1 : Q.card = 1
    · rw [hQ1] at hEQ_ge; omega
    · have hQ2 : 2 ≤ Q.card := by omega
      have hch_ge : 1 ≤ Q.card.choose 2 := (show 1 = Nat.choose 2 2 by decide).trans_le (Nat.choose_le_choose 2 hQ2)
      have hmul : Q.card ≤ Q.card * (M.card - Q.card) := Nat.le_mul_of_pos_right Q.card (by omega)
      omega
  -- Now `Q = ∅`, so `shat1 M \ Q = usedPoints M` has size `M.card ≥ 3`, forcing `I.card = 2`, `M.card = 3`, `usedPoints M = insert b I`!
  have hI2 : I.card = 2 := by
    rw [hQ_empty, sdiff_empty, hshM_eq_UM, hUM_eq_M] at hs1Q_le; omega
  have hM3_eq : M.card = 3 := by
    rw [hQ_empty, sdiff_empty, hshM_eq_UM, hUM_eq_M] at hs1Q_le; omega
  have hnbI : b ∉ I := fun hbI => (mem_sdiff.mp hbI).2 hbN
  have hUM_eq_bI : usedPoints M = insert b I := by
    rw [hQ_empty, sdiff_empty, hshM_eq_UM] at hs1Q_sub
    exact eq_of_subset_of_card_le hs1Q_sub (by rw [card_insert_of_notMem hnbI, hI2, hUM_eq_M, hM3_eq])
  -- Show `insert b I ∈ N` (otherwise `N' = N.image (· \ I)` has a set of size `≥ 2`, giving `|shadow 2 N'| ≥ 1`, hence `2 * N + 2 ≤ |shadow 2 N|`)!
  have hN_tight : (shadow 2 N).card = 2 * N.card + 1 := by
    have := hsur.2.1 hI2; omega
  have hIN : ∀ A ∈ N, I ⊆ A := fun A hA i hi => mem_all_of_used_sdiff_shat1 hi hA
  have hN_all_size3 : ∀ A ∈ N, A.card = 3 := fun A hAN => by
    by_contra hne3
    have hA4 : 4 ≤ A.card := by have := (hl.subfamily (omit_sub C a)) A hAN; omega
    have hsd2 : 2 ≤ (A \ I).card := by rw [card_sdiff_of_subset (hIN A hAN), hI2]; omega
    obtain ⟨e0, he0sub, he0c2⟩ := exists_subset_card_eq hsd2
    -- `I^(2)` (1), `I × shat1 N` (`2 * |shat1 N|`), and `{e0}` are pairwise disjoint in `shadow 2 N`!
    let E_II := I.powersetCard 2
    let E_IS := (I ×ˢ shat1 N).image fun p => ({p.1, p.2} : Finset α)
    have hdisj_IS : Disjoint I (shat1 N) := disjoint_sdiff_self_left
    have hEII_sub : E_II ⊆ shadow 2 N := fun e he =>
      mem_shadow.mpr ⟨(mem_powersetCard.mp he).2, A, hAN, (mem_powersetCard.mp he).1.trans (hIN A hAN)⟩
    have hEIS_sub : E_IS ⊆ shadow 2 N := fun e he => by
      obtain ⟨⟨i, j⟩, hp, rfl⟩ := mem_image.mp he
      obtain ⟨hiI, hjS⟩ := mem_product.mp hp
      have hij : i ≠ j := fun h => disjoint_left.mp hdisj_IS hiI (h ▸ hjS)
      obtain ⟨B, hBN, hjB⟩ := mem_used.mp (shat1_subset_used N hjS)
      exact mem_shadow.mpr ⟨card_pair hij, B, hBN,
        insert_subset_iff.mpr ⟨hIN B hBN hiI, singleton_subset_iff.mpr hjB⟩⟩
    have he0_sh : e0 ∈ shadow 2 N := mem_shadow.mpr ⟨he0c2, A, hAN, he0sub.trans sdiff_subset⟩
    have he0_not_II : e0 ∉ E_II := fun hm => by
      obtain ⟨x, hx⟩ := card_pos.mp (by omega : 0 < e0.card)
      exact (mem_sdiff.mp (he0sub hx)).2 ((mem_powersetCard.mp hm).1 hx)
    have he0_not_IS : e0 ∉ E_IS := fun hm => by
      obtain ⟨⟨i, j⟩, hp, he⟩ := mem_image.mp hm
      exact (mem_sdiff.mp (he0sub (he ▸ mem_insert_self _ _))).2 (mem_product.mp hp).1
    have hd_II_IS : Disjoint E_II E_IS := disjoint_left.mpr fun e h1 h2 => by
      obtain ⟨⟨i, j⟩, hp, rfl⟩ := mem_image.mp h2
      exact disjoint_left.mp hdisj_IS ((mem_powersetCard.mp h1).1 (mem_insert_of_mem (mem_singleton_self _)))
        (mem_product.mp hp).2
    have hEIS_card : E_IS.card = 2 * (shat1 N).card := by
      rw [← hI2, ← card_product I (shat1 N)]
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
    have hN_le_S : N.card ≤ (shat1 N).card := vc1_card_le_shat1 (hac.subfamily (omit_sub C a)) hNvc1 hN2
    have hc := card_le_card (insert_subset_iff.mpr ⟨he0_sh, union_subset hEII_sub hEIS_sub⟩)
    rw [card_insert_of_notMem (by simp [he0_not_II, he0_not_IS]), card_union_of_disjoint hd_II_IS,
      card_powersetCard, hI2, show Nat.choose 2 2 = 1 by decide, hEIS_card] at hc
    omega
  -- Also `(shat1 N).card = N.card` (otherwise `1 + 2 * (N.card + 1) = 2 * N.card + 3 > 2 * N.card + 1`)!
  have hSN_eq_N : (shat1 N).card = N.card := by
    have hN_le_S : N.card ≤ (shat1 N).card := vc1_card_le_shat1 (hac.subfamily (omit_sub C a)) hNvc1 hN2
    by_contra hne
    let E_II := I.powersetCard 2
    let E_IS := (I ×ˢ shat1 N).image fun p => ({p.1, p.2} : Finset α)
    have hdisj_IS : Disjoint I (shat1 N) := disjoint_sdiff_self_left
    obtain ⟨A0, hA0N⟩ := card_pos.mp (by omega : 0 < N.card)
    have hEII_sub : E_II ⊆ shadow 2 N := fun e he =>
      mem_shadow.mpr ⟨(mem_powersetCard.mp he).2, A0, hA0N, (mem_powersetCard.mp he).1.trans (hIN A0 hA0N)⟩
    have hEIS_sub : E_IS ⊆ shadow 2 N := fun e he => by
      obtain ⟨⟨i, j⟩, hp, rfl⟩ := mem_image.mp he
      obtain ⟨hiI, hjS⟩ := mem_product.mp hp
      have hij : i ≠ j := fun h => disjoint_left.mp hdisj_IS hiI (h ▸ hjS)
      obtain ⟨B, hBN, hjB⟩ := mem_used.mp (shat1_subset_used N hjS)
      exact mem_shadow.mpr ⟨card_pair hij, B, hBN,
        insert_subset_iff.mpr ⟨hIN B hBN hiI, singleton_subset_iff.mpr hjB⟩⟩
    have hd_II_IS : Disjoint E_II E_IS := disjoint_left.mpr fun e h1 h2 => by
      obtain ⟨⟨i, j⟩, hp, rfl⟩ := mem_image.mp h2
      exact disjoint_left.mp hdisj_IS ((mem_powersetCard.mp h1).1 (mem_insert_of_mem (mem_singleton_self _)))
        (mem_product.mp hp).2
    have hEIS_card : E_IS.card = 2 * (shat1 N).card := by
      rw [← hI2, ← card_product I (shat1 N)]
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
    have hc := card_le_card (union_subset hEII_sub hEIS_sub)
    rw [card_union_of_disjoint hd_II_IS, card_powersetCard, hI2, show Nat.choose 2 2 = 1 by decide, hEIS_card] at hc
    omega
  -- Now construct `Q4 := insert a (insert b I)`!
  let Q4 := insert a (insert b I)
  have hna_bI : a ∉ insert b I := fun h => (mem_erase.mp (used_member_sub_erase_ps C a (hUM_eq_bI.symm ▸ h))).1 rfl
  have hQ4c : Q4.card = 4 := by rw [card_insert_of_notMem hna_bI, card_insert_of_notMem hnbI, hI2]
  have hQ4U : Q4 ⊆ usedPoints C := insert_subset_iff.mpr
    ⟨pair_subset_shat1 hP0m (mem_insert_self _ _) |> shat1_subset_used C,
      fun y hy => (mem_erase.mp (used_member_sub_erase_ps C a (hUM_eq_bI.symm ▸ hy))).2⟩
  have hbI_in_N : insert b I ∈ N := by
    obtain ⟨A, hAN, hbA⟩ := mem_used.mp (shat1_subset_used N hbN)
    have hsub : insert b I ⊆ A := insert_subset_iff.mpr ⟨hbA, hIN A hAN⟩
    have heq : insert b I = A := eq_of_subset_of_card_le hsub (by
      rw [card_insert_of_notMem hnbI, hI2, hN_all_size3 A hAN])
    exact heq.symm ▸ hAN
  have hQ4_3_sub : Q4.powersetCard 3 ⊆ C := fun T hT => by
    obtain ⟨hTQ4, hTc3⟩ := mem_powersetCard.mp hT
    by_cases haT : a ∈ T
    · have hsub_bI : T.erase a ⊆ usedPoints M := by
        rw [hUM_eq_bI]; intro i hi
        exact (mem_insert.mp (hTQ4 (mem_of_mem_erase hi))).resolve_left (mem_erase.mp hi).1
      have hc2 : (T.erase a).card = 2 := by have := card_erase_add_one haT; omega
      have hmemM : T.erase a ∈ M := hM_layer.symm ▸ mem_powersetCard.mpr ⟨hsub_bI, by omega⟩
      have hmemC := (mem_memberSubfamily.mp hmemM).1
      rwa [insert_erase haT] at hmemC
    · have hsub_bI : T ⊆ insert b I := fun i hi =>
        (mem_insert.mp (hTQ4 hi)).resolve_left (fun h => haT (h ▸ hi))
      have heq : T = insert b I := eq_of_subset_of_card_le hsub_bI (by
        rw [card_insert_of_notMem hnbI, hI2, hTc3])
      exact heq.symm ▸ omit_sub C a hbI_in_N
  -- Finally, `C.card = (shat1 C).card`!
  -- Every vertex in `insert a (I ∪ shat1 N)` belongs to `shat1 C`, and `usedPoints C ⊆ insert a (I ∪ shat1 N)`!
  have hSC_eq : (shat1 C).card = C.card := by
    have hUC_sub : usedPoints C ⊆ insert a (I ∪ shat1 N) := fun i hi => by
      by_cases hia : i = a
      · exact hia ▸ mem_insert_self _ _
      · obtain ⟨A, hAC, hiA⟩ := mem_used.mp hi
        by_cases haA : a ∈ A
        · have hiM : i ∈ usedPoints M := in_used (mem_memberSubfamily.mpr ⟨by rwa [insert_erase haA], notMem_erase a A⟩)
            (mem_erase.mpr ⟨hia, hiA⟩)
          rw [hUM_eq_bI] at hiM
          rcases mem_insert.mp hiM with rfl | hiI
          · exact mem_insert_of_mem (mem_union_right _ hbN)
          · exact mem_insert_of_mem (mem_union_left _ hiI)
        · have hiN : i ∈ usedPoints N := in_used (mem_nonMemberSubfamily.mpr ⟨hAC, haA⟩) hiA
          by_cases hiSN : i ∈ shat1 N
          · exact mem_insert_of_mem (mem_union_right _ hiSN)
          · exact mem_insert_of_mem (mem_union_left _ (mem_sdiff.mpr ⟨hiN, hiSN⟩))
    have hSC_le : (shat1 C).card ≤ C.card := by
      have h1 := (card_le_card ((shat1_subset_used C).trans hUC_sub)).trans (card_insert_le _ _)
      have h2 := card_union_le I (shat1 N)
      omega
    have hSC_ge : C.card ≤ (shat1 C).card := by
      have h1 : insert a (I ∪ shat1 N) ⊆ shat1 C := insert_subset_iff.mpr
        ⟨pair_subset_shat1 hP0m (mem_insert_self _ _), union_subset
          (fun i hiI => (mem_erase.mp (shat1_member_sub_ps C a (hshM_eq_UM.symm ▸ hUM_eq_bI.symm ▸ mem_insert_of_mem hiI))).2)
          (fun i hiN => (mem_erase.mp (shat1_nonmember_sub_ps C a hiN)).2)⟩
      have hna_IN : a ∉ I ∪ shat1 N := fun h => by
        rcases mem_union.mp h with hiI | hiN
        · exact (mem_erase.mp (used_nonmember_sub_erase_ps C a (mem_sdiff.mp hiI).1)).1 rfl
        · exact (mem_erase.mp (shat1_nonmember_sub_ps C a hiN)).1 rfl
      have hc := card_le_card h1
      rw [card_insert_of_notMem hna_IN, card_union_of_disjoint disjoint_sdiff_self_left, hI2, hSN_eq_N] at hc
      omega
    omega
  exact ⟨Q4, hQ4U, hQ4c, insert_subset_iff.mpr ⟨mem_insert_self _ _, singleton_subset_iff.mpr (mem_insert_of_mem (mem_insert_self _ _))⟩,
    hQ4_3_sub, hSC_eq.symm⟩

set_option maxHeartbeats 2600000 in
/-- **Pair-shadow bound for two shattered pairs**
for every VC-2, `Large 2` antichain `C` on an arbitrary finite ground set with
`(shatteredPairs C).card = 2`, `2 * C.card ≤ (shadow 2 C).card + 2`. -/
theorem shat_eq_two_large2_shadow_sharp [Fintype α] {C : Finset (Finset α)}
    (hac : IsAC C) (hv : C.vcDim ≤ 2) (hl : Large 2 C)
    (hsh2 : (shatteredPairs C).card = 2) :
    2 * C.card ≤ (shadow 2 C).card + 2 := by
  obtain ⟨P1, P2, hP12, hPeq⟩ := card_eq_two.mp hsh2
  have hP1m : P1 ∈ shatteredPairs C := hPeq ▸ mem_insert_self P1 {P2}
  have hP2m : P2 ∈ shatteredPairs C := hPeq ▸ mem_insert_of_mem (mem_singleton_self P2)
  have hP1c : P1.card = 2 := (mem_filter.mp hP1m).2
  have hP2c : P2.card = 2 := (mem_filter.mp hP2m).2
  -- Pick `a ∈ P1 \ P2` so `a ∉ P2`!
  obtain ⟨a, haP1, hnaP2⟩ : ∃ a ∈ P1, a ∉ P2 := by
    by_contra! hsub
    exact hP12 (eq_of_subset_of_card_le hsub (by omega))
  obtain ⟨b, hbEq⟩ := card_eq_one.mp (show (P1.erase a).card = 1 by have := card_erase_add_one haP1; omega)
  have hb_in : b ∈ P1.erase a := hbEq ▸ mem_singleton_self b
  have hab : a ≠ b := (mem_erase.mp hb_in).1.symm
  have hP1eq : P1 = {a, b} := by rw [← insert_erase haP1, hbEq]
  rw [hP1eq] at hP1m hPeq
  let M := C.memberSubfamily a
  let N := C.nonMemberSubfamily a
  have hpart : M.card + N.card = C.card := card_memberSubfamily_add_card_nonMemberSubfamily a C
  obtain ⟨hbM, hbN, hM2, hN2⟩ := shat_pair_split_sides_ps hab hP1m
  change b ∈ shat1 M at hbM
  change b ∈ shat1 N at hbN
  change 2 ≤ M.card at hM2
  change 2 ≤ N.card at hN2
  have hMsh_sub : shatteredPairs M ⊆ {P2} := fun P hP => by
    have hm := mem_filter.mp (shat_member_sub_ps C a hP)
    rw [hPeq] at hm
    rcases mem_insert.mp hm.1 with rfl | h2
    · exact (hm.2 (mem_insert_self a {b})).elim
    · exact h2
  have hNsh_sub : shatteredPairs N ⊆ {P2} := fun P hP => by
    have hm := mem_filter.mp (shat_nonmember_sub_ps C a hP)
    rw [hPeq] at hm
    rcases mem_insert.mp hm.1 with rfl | h2
    · exact (hm.2 (mem_insert_self a {b})).elim
    · exact h2
  have hMsh1 : (shatteredPairs M).card ≤ 1 := (card_le_card hMsh_sub).trans_eq (card_singleton P2)
  have hNsh1 : (shatteredPairs N).card ≤ 1 := (card_le_card hNsh_sub).trans_eq (card_singleton P2)
  have hinter : shat1 M ∩ shat1 N ⊆ {b} := fun y hy => by
    obtain ⟨hyM, hyN⟩ := mem_inter.mp hy
    have hya : y ≠ a := (mem_erase.mp (shat1_member_sub_ps C a hyM)).1
    have hay := shat_pair_of_inter_shat1_ps hyM hyN
    rw [hPeq] at hay
    rcases mem_insert.mp hay with h1 | h2
    · have hyab : y ∈ ({a, b} : Finset α) := h1 ▸ mem_insert_of_mem (mem_singleton_self y)
      exact mem_singleton.mpr (mem_singleton.mp ((mem_insert.mp hyab).resolve_left hya))
    · exact (hnaP2 (mem_singleton.mp h2 ▸ mem_insert_self a {y})).elim
  let Q := shat1 M \ usedPoints N
  let I := usedPoints N \ shat1 N
  let stars := (usedPoints M).image fun y => ({a, y} : Finset α)
  let EQ := (shadow 2 M).filter fun e => ¬ Disjoint e Q
  have hstars_card : stars.card = (usedPoints M).card := card_image_of_injOn fun y1 hy1 y2 _ he => by

    have h1a : y1 ≠ a := (mem_erase.mp (used_member_sub_erase_ps C a hy1)).1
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
  have hNsh_sub' : shadow 2 N ⊆ shadow 2 C := shadow_mono (omit_sub C a)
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
    have hc := card_le_card (union_subset (union_subset hstars_sub hEQ_sub) hNsh_sub')
    rw [card_union_of_disjoint (disjoint_union_left.mpr ⟨hd_stars_N, hd_EQ_N⟩),
      card_union_of_disjoint hd_stars_EQ, hstars_card] at hc
    exact hc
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
    · exact vc1_large1_used_add_eq (M := M) M.card Q (link_ac hac a) (vc1_of_shat_zero_ps hM0) (link_min hl a) rfl
    · exact vc2_shat_eq_one_large1_used_add_eq (M := M) Q (link_ac hac a) (link_min hl a) (by omega)
  have hsur := vc2_le2_common_inter_shadow_surplus (N := N) (hac.subfamily (omit_sub C a))
    (subfamily_vc hv (omit_sub C a)) (hl.subfamily (omit_sub C a)) hN2 (by omega)
  change (I.card = 1 → 2 * N.card ≤ (shadow 2 N).card) ∧
    (I.card = 2 → 2 * N.card + 1 ≤ (shadow 2 N).card) ∧
    (3 ≤ I.card → 2 * N.card + I.card + 1 ≤ (shadow 2 N).card) at hsur
  by_cases hI1 : I.card = 1
  · have := hsur.1 hI1; omega
  by_cases hI2 : I.card = 2
  · have := hsur.2.1 hI2; omega
  by_cases hI3 : 3 ≤ I.card
  · have := hsur.2.2 hI3; omega
  have hI0 : I.card = 0 := by omega
  -- Helper: if `Q4^(3) ⊆ N` with `|Q4| = 4`, then for ANY `A ∈ M` and ANY 2-subset `P ⊆ Q4 \ A`, `P ∈ shatteredPairs C`!
  have hQ4_shat : ∀ Q4 : Finset α, Q4.card = 4 → Q4.powersetCard 3 ⊆ N →
      ∀ A ∈ M, ∀ P ⊆ Q4 \ A, P.card = 2 → P ∈ shatteredPairs C := fun Q4 hQ4c hQ4N A hAM P hPsub hPc2 => by
    have hPQ4 : P ⊆ Q4 := hPsub.trans sdiff_subset
    have hnaQ4 : a ∉ Q4 := fun haQ4 => by
      obtain ⟨R, hRsub, hRc⟩ := exists_subset_card_eq (show 2 ≤ (Q4.erase a).card by
        have := card_erase_add_one haQ4; omega)
      have hAN : insert a R ∈ N := hQ4N (mem_powersetCard.mpr
        ⟨insert_subset_iff.mpr ⟨haQ4, hRsub.trans (erase_subset _ _)⟩,
          by rw [card_insert_of_notMem (fun h => (mem_erase.mp (hRsub h)).1 rfl), hRc]⟩)
      exact (mem_nonMemberSubfamily.mp hAN).2 (mem_insert_self _ _)
    refine mem_filter.mpr ⟨mem_shatterer.mpr fun S hSP => ?_, hPc2⟩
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
        have hmem : Q4.erase z ∈ N := hQ4N (mem_powersetCard.mpr ⟨erase_subset _ _, by
          have := card_erase_add_one hzQ4; omega⟩)
        refine ⟨Q4.erase z, omit_sub C a hmem, ?_⟩
        ext i; simp only [mem_inter, mem_erase, and_iff_left_iff_imp]
        intro hiS; exact ⟨fun h => hnzS (h ▸ hiS), hPQ4 hiS⟩
      · have hS1 : S.card = 1 := by have := card_pos.mpr hSne; have := card_le_card hSP; omega
        obtain ⟨u, rfl⟩ := card_eq_one.mp hS1
        obtain ⟨v, hv⟩ := card_pos.mp (show 0 < (P.erase u).card by
          have := card_erase_add_one (singleton_subset_iff.mp hSP); omega)
        obtain ⟨hvu, hvP⟩ := mem_erase.mp hv
        have hmem : Q4.erase v ∈ N := hQ4N (mem_powersetCard.mpr ⟨erase_subset _ _, by
          have := card_erase_add_one (hPQ4 hvP); omega⟩)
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
  -- Helper: if `Q4^(3) ⊆ N` with `|Q4| = 4`, then EVERY `A ∈ M` satisfies `Q4 \ A = P2`,
  -- hence `Q4 \ P2 ⊆ A` for EVERY `A ∈ M` (`2 ≤ (usedPoints M \ shat1 M).card`)!
  have hQ4_forces_IM : ∀ Q4 : Finset α, Q4.card = 4 → Q4.powersetCard 3 ⊆ N →
      1 ≤ (usedPoints M \ shat1 M).card := fun Q4 hQ4c hQ4N => by
    have hnaQ4 : a ∉ Q4 := fun haQ4 => by
      obtain ⟨R, hRsub, hRc⟩ := exists_subset_card_eq (show 2 ≤ (Q4.erase a).card by
        have := card_erase_add_one haQ4; omega)
      have hAN : insert a R ∈ N := hQ4N (mem_powersetCard.mpr
        ⟨insert_subset_iff.mpr ⟨haQ4, hRsub.trans (erase_subset _ _)⟩,
          by rw [card_insert_of_notMem (fun h => (mem_erase.mp (hRsub h)).1 rfl), hRc]⟩)
      exact (mem_nonMemberSubfamily.mp hAN).2 (mem_insert_self _ _)
    have hAQ4_eq : ∀ A ∈ M, Q4 \ A = P2 := fun A hAM => by
      have hle2 : (A ∩ Q4).card ≤ 2 := by
        by_contra! hge3
        obtain ⟨R, hRsub, hRc3⟩ := exists_subset_card_eq hge3
        have hRN : R ∈ N := hQ4N (mem_powersetCard.mpr ⟨hRsub.trans inter_subset_right, hRc3⟩)
        have heq := hac R (omit_sub C a hRN) (insert a A) (mem_memberSubfamily.mp hAM).1
          ((hRsub.trans inter_subset_left).trans (subset_insert _ _))
        exact (mem_nonMemberSubfamily.mp hRN).2 (heq.symm ▸ mem_insert_self a A)
      have hdiff_ge2 : 2 ≤ (Q4 \ A).card := by
        have h1 := card_sdiff_add_card_inter Q4 A; rw [inter_comm] at h1; omega
      have hdiff_eq2 : (Q4 \ A).card = 2 := by
        by_contra hne2
        have hge3 : 3 ≤ (Q4 \ A).card := by omega
        obtain ⟨S3, hS3sub, hS3c⟩ := exists_subset_card_eq hge3
        obtain ⟨x1, x2, x3, h12, h13, h23, hS3eq⟩ := card_eq_three.mp hS3c
        have hp1 : ({x1, x2} : Finset α) ∈ shatteredPairs C := hQ4_shat Q4 hQ4c hQ4N A hAM {x1, x2}
          (fun i hi => hS3sub (by rw [hS3eq]; simp at hi ⊢; tauto)) (card_pair h12)
        have hp2 : ({x1, x3} : Finset α) ∈ shatteredPairs C := hQ4_shat Q4 hQ4c hQ4N A hAM {x1, x3}
          (fun i hi => hS3sub (by rw [hS3eq]; simp at hi ⊢; tauto)) (card_pair h13)
        have hp1_eq : ({x1, x2} : Finset α) = P2 := by
          rw [hPeq] at hp1
          rcases mem_insert.mp hp1 with h1 | h2
          · have hm : a ∈ ({x1, x2} : Finset α) := h1.symm ▸ mem_insert_self a {b}
            exact (hnaQ4 (sdiff_subset (hS3sub (by rw [hS3eq]; simp at hm ⊢; tauto)))).elim
          · exact mem_singleton.mp h2
        have hp2_eq : ({x1, x3} : Finset α) = P2 := by
          rw [hPeq] at hp2
          rcases mem_insert.mp hp2 with h1 | h2
          · have hm : a ∈ ({x1, x3} : Finset α) := h1.symm ▸ mem_insert_self a {b}
            exact (hnaQ4 (sdiff_subset (hS3sub (by rw [hS3eq]; simp at hm ⊢; tauto)))).elim
          · exact mem_singleton.mp h2
        have hx23 : x2 ∈ ({x1, x3} : Finset α) := (hp1_eq.trans hp2_eq.symm) ▸ mem_insert_of_mem (mem_singleton_self x2)
        exact (mem_insert.mp hx23).elim h12.symm (fun h => h23 (mem_singleton.mp h))
      have hPin : Q4 \ A ∈ shatteredPairs C := hQ4_shat Q4 hQ4c hQ4N A hAM (Q4 \ A) Subset.rfl hdiff_eq2
      rw [hPeq] at hPin
      rcases mem_insert.mp hPin with h1 | h2
      · exact (hnaQ4 ((mem_sdiff.mp (h1.symm ▸ mem_insert_self a {b})).1)).elim
      · exact mem_singleton.mp h2
    obtain ⟨A0, hA0M⟩ := card_pos.mp (by omega : 0 < M.card)
    have hP2sub : P2 ⊆ Q4 := hAQ4_eq A0 hA0M ▸ sdiff_subset
    obtain ⟨z0, hz0⟩ := card_pos.mp (show 0 < (Q4 \ P2).card by rw [card_sdiff_of_subset hP2sub, hQ4c, hP2c]; decide)
    obtain ⟨hz0Q4, hnz0P2⟩ := mem_sdiff.mp hz0
    have hz0_all : ∀ A ∈ M, z0 ∈ A := fun A hAM => by
      by_contra hnz0A
      exact hnz0P2 (hAQ4_eq A hAM ▸ mem_sdiff.mpr ⟨hz0Q4, hnz0A⟩)
    have hz0_used : z0 ∈ usedPoints M := in_used hA0M (hz0_all A0 hA0M)
    have hz0_not_sh : z0 ∉ shat1 M := fun hz0S => by
      obtain ⟨A, hAM, hEq⟩ := mem_shat1.mp hz0S (empty_subset _)
      exact notMem_empty z0 (hEq ▸ mem_inter.mpr ⟨mem_singleton_self z0, hz0_all A hAM⟩)
    exact card_pos.mpr ⟨z0, mem_sdiff.mpr ⟨hz0_used, hz0_not_sh⟩⟩
  -- Now finish `I.card = 0` by splitting `sN = 0` vs `sN = 1`!
  by_cases hsN0 : (shatteredPairs N).card = 0
  · have hNvc1 : N.vcDim ≤ 1 := vc1_of_shat_zero_ps hsN0
    by_cases hN4 : N.card = 4
    · rcases vc1_large2_four_max (C := N) (hac.subfamily (omit_sub C a)) hNvc1 (hl.subfamily (omit_sub C a)) hN4 with h8 | ⟨Q4, hQ4c, hNeq, _⟩
      · omega
      · have hIM1 := hQ4_forces_IM Q4 hQ4c (hNeq ▸ Subset.rfl)
        have hM_sur := vc2_le3_common_inter_used_add_eq (M := M) Q (link_ac hac a) (member_vc_ps hv a) hM2 (by omega) hIM1
        change 2 * M.card + (usedPoints M \ shat1 M).card ≤ (usedPoints M).card + EQ.card + (shat1 M \ Q).card at hM_sur
        have hNsh := (vc1_large2_shadow_ge_double N.card (C := N) (hac.subfamily (omit_sub C a)) hNvc1 (hl.subfamily (omit_sub C a)) rfl).1
        omega
    · have hNsh : 2 * N.card ≤ (shadow 2 N).card :=
        (vc1_large2_shadow_ge_double N.card (hac.subfamily (omit_sub C a)) hNvc1 (hl.subfamily (omit_sub C a)) rfl).2 hN4
      omega
  · -- `sN = 1`: `shatteredPairs N = {P2}`! Apply `shat_eq_one_large2_extremal` to `N`!
    have hNsh_eq : shatteredPairs N = {P2} := eq_of_subset_of_card_le hNsh_sub (by rw [card_singleton]; omega)
    obtain ⟨c, d, hcd, hP2cd⟩ := card_eq_two.mp hP2c
    rw [hP2cd] at hNsh_eq
    rcases shat_eq_one_large2_extremal (C := N) (hac.subfamily (omit_sub C a)) (hl.subfamily (omit_sub C a)) hcd hNsh_eq with hN_le1 | ⟨Q4, _, hQ4c, _, hQ4N, _⟩
    · omega
    · have hIM1 := hQ4_forces_IM Q4 hQ4c hQ4N
      have hM_sur := vc2_le3_common_inter_used_add_eq (M := M) Q (link_ac hac a) (member_vc_ps hv a) hM2 (by omega) hIM1
      change 2 * M.card + (usedPoints M \ shat1 M).card ≤ (usedPoints M).card + EQ.card + (shat1 M \ Q).card at hM_sur
      have hN_le2 := shat_eq_one_large2_shadow (C := N) (hac.subfamily (omit_sub C a)) (hl.subfamily (omit_sub C a)) (by omega)
      omega

end VCShadow.Sections

#print axioms VCShadow.Sections.vc1_large1_used_add_eq_of_card_lt_used
#print axioms VCShadow.Sections.shat_eq_one_large2_extremal
#print axioms VCShadow.Sections.shat_eq_two_large2_shadow_sharp
