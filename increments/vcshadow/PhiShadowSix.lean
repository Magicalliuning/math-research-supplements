import PhiShadowTwo
import QuadraticDeficit

/-!
# Universal shadow-two floor up to six shattered pairs (`|shat C| ≤ 6`)

Extending `PhiShadow` and `PhiShadowTwo` to **all** finite VC-2 antichains on **arbitrary**
ground sets with at most six shattered pairs:

1. (`vc2_le10_double_card_le`) For every VC-2 antichain `A` with `2 ≤ A.card` and
   `(shatteredPairs A).card ≤ 10`, `2 * A.card ≤ 2 * (shat1 A).card + (shatteredPairs A).card`
   (and for `(shatteredPairs A).card ≤ 5`, `2 * A.card ≤ 2 * (shat1 A).card + ((shatteredPairs A).card - 2)`).
2. (`vc2_le5_large1_used_add_eq`) For every VC-2 antichain `M` with `Large 1 M`, `2 ≤ M.card`,
   and `(shatteredPairs M).card ≤ 5`, and **every** `Q : Finset α`:
   `2 * M.card + (usedPoints M \ shat1 M).card ≤ (usedPoints M).card + |E_Q M| + |shat1 M \ Q| + ((shatteredPairs M).card - 1)`.
3. (`vc2_le10_common_inter_shadow_surplus`) Common-intersection shadow surplus for every
   VC-2 antichain `N` with `Large 2 N`, `2 ≤ N.card`, and `(shatteredPairs N).card ≤ 10`.
4. (`shat_le_six_large2_shadow`) **Universal `|shat| ≤ 6` shadow floor**:
   For **every** VC-2 antichain `C` with `Large 2 C` (`3 ≤ |A|`) and
   `(shatteredPairs C).card ≤ 6`:
   - `2 * C.card ≤ (shadow 2 C).card + (shatteredPairs C).card + 2`, and
   - whenever `1 ≤ (shatteredPairs C).card` (or `C.card ≠ 4`),
     `2 * C.card ≤ (shadow 2 C).card + (shatteredPairs C).card + 1`.
-/

namespace VCShadow.Sections
open Finset
variable {α : Type*} [DecidableEq α]

private theorem member_vc_p6 [Fintype α] {F : Finset (Finset α)} {d : ℕ}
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

private theorem shat1_member_sub_p6 [Fintype α] (F : Finset (Finset α)) (x : α) :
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

private theorem shat1_nonmember_sub_p6 [Fintype α] (F : Finset (Finset α)) (x : α) :
    shat1 (F.nonMemberSubfamily x) ⊆ (shat1 F).erase x := fun y hy => by
  have hyx : y ≠ x := fun hxy => by
    subst hxy
    obtain ⟨S, hSN, hEq⟩ := mem_shat1.mp hy (Subset.rfl : ({y} : Finset α) ⊆ {y})
    have hyS : y ∈ S := (mem_inter.mp (hEq.symm ▸ mem_singleton_self y)).2
    exact (mem_nonMemberSubfamily.mp hSN).2 hyS
  refine mem_erase.mpr ⟨hyx, mem_shat1.mpr fun S hS => ?_⟩
  obtain ⟨A, hAN, hEq⟩ := mem_shat1.mp hy hS
  exact ⟨A, (mem_nonMemberSubfamily.mp hAN).1, hEq⟩

private theorem used_member_sub_erase_p6 (F : Finset (Finset α)) (x : α) :
    usedPoints (F.memberSubfamily x) ⊆ (usedPoints F).erase x := fun i hi => by
  obtain ⟨A, hA, hiA⟩ := mem_used.mp hi
  obtain ⟨hAF, hnxA⟩ := mem_memberSubfamily.mp hA
  exact mem_erase.mpr ⟨fun h => hnxA (h ▸ hiA), in_used hAF (mem_insert_of_mem hiA)⟩

private theorem used_nonmember_sub_erase_p6 (F : Finset (Finset α)) (x : α) :
    usedPoints (F.nonMemberSubfamily x) ⊆ (usedPoints F).erase x := fun i hi => by
  obtain ⟨A, hA, hiA⟩ := mem_used.mp hi
  obtain ⟨hAF, hnxA⟩ := mem_nonMemberSubfamily.mp hA
  exact mem_erase.mpr ⟨fun h => hnxA (h ▸ hiA), in_used hAF hiA⟩

private theorem shat_pair_of_inter_shat1_p6 [Fintype α] {F : Finset (Finset α)} {a y : α}
    (hyM : y ∈ shat1 (F.memberSubfamily a)) (hyN : y ∈ shat1 (F.nonMemberSubfamily a)) :
    ({a, y} : Finset α) ∈ shatteredPairs F := by
  have hya : y ≠ a := (mem_erase.mp (shat1_member_sub_p6 F a hyM)).1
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

private theorem shat_pair_split_sides_p6 [Fintype α] {F : Finset (Finset α)} {a b : α}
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

private theorem shat_split_p6 [Fintype α] {A : Finset (Finset α)} (hv : A.vcDim ≤ 2) (x : α) :
    (shatteredPairs (A.memberSubfamily x)).card + (shatteredPairs (A.nonMemberSubfamily x)).card +
      (((shat1 A).erase x).filter fun i => ({x, i} : Finset α) ∈ shatteredPairs A).card ≤
      (shatteredPairs A).card := by
  let S1 := shat1 A
  let M := A.memberSubfamily x
  let N := A.nonMemberSubfamily x
  let Dx := ((S1.erase x).filter fun i => ({x, i} : Finset α) ∈ shatteredPairs A).image fun i => ({x, i} : Finset α)
  have hDx_card : Dx.card = ((S1.erase x).filter fun i => ({x, i} : Finset α) ∈ shatteredPairs A).card :=
    card_image_of_injOn fun i hi j _ he => by
      have hne := (mem_erase.mp (mem_filter.mp hi).1).1
      have hm : i ∈ ({x, j} : Finset α) := by rw [← he]; exact mem_insert_of_mem (mem_singleton_self _)
      exact mem_singleton.mp ((mem_insert.mp hm).resolve_left hne)
  have hM_sub : shatteredPairs M ⊆ shatteredPairs A := fun E hE => by
    obtain ⟨hsh, hEc⟩ := mem_filter.mp hE
    have hnxE : x ∉ E := fun hxE => by
      obtain ⟨B, hBM, hEB⟩ := (mem_shatterer.mp hsh).exists_superset
      exact (mem_memberSubfamily.mp hBM).2 (hEB hxE)
    refine mem_filter.mpr ⟨mem_shatterer.mpr fun S hSE => ?_, hEc⟩
    obtain ⟨B, hBM, hEq⟩ := mem_shatterer.mp hsh hSE
    refine ⟨insert x B, (mem_memberSubfamily.mp hBM).1, ?_⟩
    rw [← hEq]; ext i; simp only [mem_inter, mem_insert]
    exact ⟨fun ⟨hiE, hi⟩ => ⟨hiE, hi.resolve_left (fun h => hnxE (h ▸ hiE))⟩, fun ⟨hiE, hi⟩ => ⟨hiE, Or.inr hi⟩⟩
  have hN_sub : shatteredPairs N ⊆ shatteredPairs A := fun E hE => by
    obtain ⟨hsh, hEc⟩ := mem_filter.mp hE
    refine mem_filter.mpr ⟨mem_shatterer.mpr fun S hSE => ?_, hEc⟩
    obtain ⟨B, hBN, hEq⟩ := mem_shatterer.mp hsh hSE
    exact ⟨B, (mem_nonMemberSubfamily.mp hBN).1, hEq⟩
  have hDx_sub : Dx ⊆ shatteredPairs A := fun E hE => by
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hE; exact (mem_filter.mp hi).2
  have hd_MN : Disjoint (shatteredPairs M) (shatteredPairs N) := disjoint_left.mpr fun E h1 h2 =>
    no_common_trace hv (mem_filter.mp h1).2 (mem_shatterer.mp (mem_filter.mp h1).1)
      (mem_shatterer.mp (mem_filter.mp h2).1)
  have hd_MD : Disjoint (shatteredPairs M) Dx := disjoint_left.mpr fun E h1 h2 => by
    obtain ⟨i, _, rfl⟩ := mem_image.mp h2
    obtain ⟨B, hBM, hEB⟩ := (mem_shatterer.mp (mem_filter.mp h1).1).exists_superset
    exact (mem_memberSubfamily.mp hBM).2 (hEB (mem_insert_self _ _))
  have hd_ND : Disjoint (shatteredPairs N) Dx := disjoint_left.mpr fun E h1 h2 => by
    obtain ⟨i, _, rfl⟩ := mem_image.mp h2
    obtain ⟨B, hBN, hEB⟩ := (mem_shatterer.mp (mem_filter.mp h1).1).exists_superset
    exact (mem_nonMemberSubfamily.mp hBN).2 (hEB (mem_insert_self _ _))
  have hc := card_le_card (union_subset (union_subset hM_sub hN_sub) hDx_sub)
  rw [card_union_of_disjoint (disjoint_union_left.mpr ⟨hd_MD, hd_ND⟩),
    card_union_of_disjoint hd_MN, hDx_card] at hc
  exact hc

private theorem sum_deg_shat1_p6 [Fintype α] (A : Finset (Finset α)) :
    ∑ x ∈ shat1 A, (((shat1 A).erase x).filter fun i => ({x, i} : Finset α) ∈ shatteredPairs A).card =
      2 * (shatteredPairs A).card := by
  let S1 := shat1 A
  have hsub : ∀ E ∈ shatteredPairs A, E ⊆ S1 := fun E hE => pair_subset_shat1 hE
  calc ∑ x ∈ S1, ((S1.erase x).filter fun i => ({x, i} : Finset α) ∈ shatteredPairs A).card
      = ∑ x ∈ S1, ((shatteredPairs A).filter fun E => x ∈ E).card := by
        refine sum_congr rfl fun x _ => ?_
        have hi : Set.InjOn (fun i => ({x, i} : Finset α))
            ((S1.erase x).filter fun i => ({x, i} : Finset α) ∈ shatteredPairs A) := fun i hi j _ he => by
          dsimp only at he
          have hne := (mem_erase.mp (mem_filter.mp hi).1).1
          have hm : i ∈ ({x, j} : Finset α) := by rw [← he]; exact mem_insert_of_mem (mem_singleton_self _)
          exact mem_singleton.mp ((mem_insert.mp hm).resolve_left hne)
        rw [← card_image_of_injOn hi]
        congr 1; ext E; simp only [mem_image, mem_filter, mem_erase]
        constructor
        · rintro ⟨i, ⟨⟨_, _⟩, hE⟩, rfl⟩; exact ⟨hE, mem_insert_self _ _⟩
        · rintro ⟨hE, hxE⟩
          obtain ⟨i, hiEq⟩ := card_eq_one.mp (show (E.erase x).card = 1 by
            have := card_erase_add_one hxE; have := (mem_filter.mp hE).2; omega)
          have hmem : i ∈ E.erase x := hiEq ▸ mem_singleton_self i
          refine ⟨i, ⟨⟨(mem_erase.mp hmem).1, hsub E hE (mem_of_mem_erase hmem)⟩, ?_⟩, ?_⟩
          · have hEq : ({x, i} : Finset α) = E := by rw [← insert_erase hxE, hiEq]
            rwa [hEq]
          · rw [← insert_erase hxE, hiEq]
    _ = ∑ E ∈ shatteredPairs A, (S1.filter fun x => x ∈ E).card := by
        simp_rw [card_filter]; exact sum_comm
    _ = ∑ E ∈ shatteredPairs A, 2 := by
        refine sum_congr rfl fun E hE => ?_
        have heq : S1.filter (fun x => x ∈ E) = E := by
          ext x; simp only [mem_filter, and_iff_right_iff_imp]; exact fun hx => hsub E hE hx
        rw [heq]; exact (mem_filter.mp hE).2
    _ = 2 * (shatteredPairs A).card := by rw [sum_const, smul_eq_mul, mul_comm]

private theorem choose_two_ge_self6 {k : ℕ} (hk : 3 ≤ k) : k ≤ k.choose 2 := by
  induction k, hk using Nat.le_induction with
  | base => decide
  | succ m hm ih =>
    rw [Nat.choose_succ_succ, Nat.choose_one_right, show Nat.succ 1 = 2 by rfl]; omega

private theorem vc1_of_shat_zero_p6 [Fintype α] {F : Finset (Finset α)}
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

/-- Every VC-2 antichain `A` with `2 ≤ A.card` and `(shatteredPairs A).card ≤ 10` satisfies
`2 * A.card ≤ 2 * (shat1 A).card + (shatteredPairs A).card`, and when
`(shatteredPairs A).card ≤ 5`, `2 * A.card ≤ 2 * (shat1 A).card + ((shatteredPairs A).card - 2)`. -/
theorem vc2_le10_double_card_le [Fintype α] {A : Finset (Finset α)}
    (hac : IsAC A) (hv : A.vcDim ≤ 2) (h2 : 2 ≤ A.card)
    (hsh10 : (shatteredPairs A).card ≤ 10) :
    2 * A.card ≤ 2 * (shat1 A).card + (shatteredPairs A).card ∧
    ((shatteredPairs A).card ≤ 5 → 2 * A.card ≤ 2 * (shat1 A).card + ((shatteredPairs A).card - 2)) := by
  have hle5 : (shatteredPairs A).card ≤ 5 → 2 * A.card ≤ 2 * (shat1 A).card + ((shatteredPairs A).card - 2) := by
    intro h5
    by_cases h0 : A.card ≤ (shat1 A).card
    · omega
    by_cases h1 : A.card = (shat1 A).card + 1
    · have := vc2_ac_shat_deficit_le (shat1 A).card hac hv rfl h2 (by omega); omega
    · have := vc2_ac_shat_deficit_le_four (shat1 A).card hac hv rfl h2 (by omega); omega
  refine ⟨?_, hle5⟩
  by_cases h0 : A.card ≤ (shat1 A).card
  · omega
  by_cases h1 : A.card = (shat1 A).card + 1
  · have := vc2_ac_shat_deficit_le (shat1 A).card hac hv rfl h2 (by omega); omega
  by_cases h2' : A.card = (shat1 A).card + 2
  · have := vc2_ac_shat_deficit_le_four (shat1 A).card hac hv rfl h2 (by omega); omega
  by_cases h5 : A.card ≤ (shat1 A).card + 5
  · have hch3 : Nat.choose 3 2 = 3 := by decide
    have hq3 := vc2_ac_quadratic_deficit 3 (by decide) (shat1 A).card hac hv rfl (by rw [hch3]; omega)
    omega
  · have hch4 : Nat.choose 4 2 = 6 := by decide
    have hq4 := vc2_ac_quadratic_deficit 4 (by decide) (shat1 A).card hac hv rfl (by rw [hch4]; omega)
    omega

/-- **Universal `|shat| ≤ 5`, `Large 1` edge-charging lemma**:
for every VC-2 antichain `M` with `Large 1 M`, `2 ≤ M.card`, `(shatteredPairs M).card ≤ 5`,
and every `Q : Finset α`:
`2 * M.card + (usedPoints M \ shat1 M).card ≤ (usedPoints M).card + |E_Q M| + |shat1 M \ Q| + ((shatteredPairs M).card - 1)`. -/
theorem vc2_le5_large1_used_add_eq [Fintype α] :
    ∀ s : ℕ, s ≤ 5 → ∀ {M : Finset (Finset α)} (Q : Finset α),
      IsAC M → M.vcDim ≤ 2 → Large 1 M → 2 ≤ M.card → (shatteredPairs M).card = s →
      2 * M.card + (usedPoints M \ shat1 M).card ≤ (usedPoints M).card +
        ((shadow 2 M).filter fun e => ¬ Disjoint e Q).card + (shat1 M \ Q).card + (s - 1) := by
  intro s
  induction s using Nat.strong_induction_on with
  | h s ih =>
    intro hs5 M Q hac hv hl hM2 hMs
    let I := usedPoints M \ shat1 M
    let EQ := (shadow 2 M).filter fun e => ¬ Disjoint e Q
    -- Case 1: `1 ≤ I.card` — handled uniformly in 10 lines for all `s ≤ 5`!
    by_cases hIpos : 1 ≤ I.card
    · obtain ⟨i0, hi0I⟩ := card_pos.mp (by omega : 0 < I.card)
      have hi0nS : i0 ∉ shat1 M := (mem_sdiff.mp hi0I).2
      let stars := (shat1 M ∩ Q).image fun y => ({i0, y} : Finset α)
      have hsc : stars.card = (shat1 M ∩ Q).card := card_image_of_injOn fun y1 hy1 y2 _ he => by
        have hne : y1 ≠ i0 := fun h => hi0nS (h ▸ (mem_inter.mp hy1).1)
        have hm : y1 ∈ ({i0, y2} : Finset α) := by rw [← he]; exact mem_insert_of_mem (mem_singleton_self _)
        exact mem_singleton.mp ((mem_insert.mp hm).resolve_left hne)
      have hss : stars ⊆ EQ := fun e he => by
        obtain ⟨y, hy, rfl⟩ := mem_image.mp he
        obtain ⟨hyS, hyQ⟩ := mem_inter.mp hy
        have hne : i0 ≠ y := fun h => hi0nS (h ▸ hyS)
        obtain ⟨A, hAM, hyA⟩ := mem_used.mp (shat1_subset_used M hyS)
        exact mem_filter.mpr ⟨mem_shadow.mpr ⟨card_pair hne, A, hAM,
          insert_subset_iff.mpr ⟨mem_all_of_used_sdiff_shat1 hi0I hAM, singleton_subset_iff.mpr hyA⟩⟩,
          fun hd => disjoint_left.mp hd (mem_insert_of_mem (mem_singleton_self _)) hyQ⟩
      have hEQ_ge : (shat1 M ∩ Q).card ≤ EQ.card := hsc ▸ card_le_card hss
      have hUeq : I.card + (shat1 M).card = (usedPoints M).card := card_sdiff_add_card_eq_card (shat1_subset_used M)
      have hSsplit : (shat1 M \ Q).card + (shat1 M ∩ Q).card = (shat1 M).card := card_sdiff_add_card_inter (shat1 M) Q
      have hdbl := (vc2_le10_double_card_le hac hv hM2 (by omega)).2 (by omega)
      change 2 * M.card + I.card ≤ (usedPoints M).card + EQ.card + (shat1 M \ Q).card + (s - 1)
      omega
    have hI0 : I.card = 0 := by omega
    -- Case 2: `s = 0` or `s = 1` — already proved in `PhiShadow` and `PhiShadowTwo`!
    by_cases hs0 : s = 0
    · have h := vc1_large1_used_add_eq M.card Q hac (vc1_of_shat_zero_p6 (by omega)) hl rfl
      change 2 * M.card ≤ (usedPoints M).card + EQ.card + (shat1 M \ Q).card at h
      change 2 * M.card + I.card ≤ (usedPoints M).card + EQ.card + (shat1 M \ Q).card + (s - 1)
      omega
    by_cases hs1 : s = 1
    · have h := vc2_shat_eq_one_large1_used_add_eq Q hac hl (by omega)
      change 2 * M.card ≤ (usedPoints M).card + EQ.card + (shat1 M \ Q).card at h
      change 2 * M.card + I.card ≤ (usedPoints M).card + EQ.card + (shat1 M \ Q).card + (s - 1)
      omega
    -- Case 3: `2 ≤ s ≤ 5` and `I.card = 0`! Pick a vertex `c ∈ V` of minimum `deg_shat(c)`!
    let deg (x : α) := (((shat1 M).erase x).filter fun i => ({x, i} : Finset α) ∈ shatteredPairs M).card
    let V := (shat1 M).filter fun x => 1 ≤ deg x
    have hsumV : ∑ x ∈ V, deg x = 2 * s := by
      have htot := sum_deg_shat1_p6 M
      rw [hMs] at htot
      rw [← htot]
      refine sum_subset (filter_subset _ _) fun x hx hnV => ?_
      have : ¬ 1 ≤ deg x := fun h1 => hnV (mem_filter.mpr ⟨hx, h1⟩)
      omega
    have hVne : V.Nonempty := by
      by_contra hVe; rw [not_nonempty_iff_eq_empty.mp hVe, sum_empty] at hsumV; omega
    obtain ⟨c, hcV, hmin⟩ := exists_min_image V deg hVne
    have hcS1 : c ∈ shat1 M := (mem_filter.mp hcV).1
    have hdc_pos : 1 ≤ deg c := (mem_filter.mp hcV).2
    -- Every neighbor of `c` in `shatteredPairs M` lies in `V.erase c`, so `deg c ≤ V.card - 1`!
    have hnbr_sub_V : ((shat1 M).erase c).filter (fun i => ({c, i} : Finset α) ∈ shatteredPairs M) ⊆ V.erase c := fun i hi => by
      obtain ⟨hie, hci⟩ := mem_filter.mp hi
      obtain ⟨hic, hiS1⟩ := mem_erase.mp hie
      have hc_in : c ∈ ((shat1 M).erase i).filter (fun j => ({i, j} : Finset α) ∈ shatteredPairs M) :=
        mem_filter.mpr ⟨mem_erase.mpr ⟨hic.symm, hcS1⟩, by rw [Finset.pair_comm]; exact hci⟩
      exact mem_erase.mpr ⟨hic, mem_filter.mpr ⟨hiS1, card_pos.mpr ⟨c, hc_in⟩⟩⟩
    have hdc_le_V : deg c + 1 ≤ V.card := by
      have h1 : deg c ≤ (V.erase c).card := card_le_card hnbr_sub_V
      have h2 := card_erase_add_one hcV
      omega
    -- Degree bound: `deg c = 1` when `s = 2`, and `deg c ≤ 2` when `s ≤ 5`!
    have hdc_le2 : deg c ≤ 2 ∧ (s = 2 → deg c = 1) := by
      have hmul : V.card * deg c ≤ 2 * s := by
        calc V.card * deg c = ∑ _x ∈ V, deg c := by rw [sum_const, smul_eq_mul]
          _ ≤ ∑ x ∈ V, deg x := sum_le_sum fun x hx => hmin x hx
          _ = 2 * s := hsumV
      refine ⟨?_, fun hs2 => ?_⟩
      · by_contra! h3
        have hV4 : 4 ≤ V.card := by omega
        have : 12 ≤ V.card * deg c := by nlinarith
        omega
      · by_contra hne1
        have h2 : 2 ≤ deg c := by omega
        have hV3 : 3 ≤ V.card := by omega
        have : 6 ≤ V.card * deg c := by nlinarith
        omega
    -- Split `M` at `c`!
    obtain ⟨b, hb⟩ := card_pos.mp (by omega : 0 < deg c)
    have hcb : c ≠ b := (mem_erase.mp (mem_filter.mp hb).1).1.symm
    have hcb_sh : ({c, b} : Finset α) ∈ shatteredPairs M := (mem_filter.mp hb).2
    let M1 := M.memberSubfamily c
    let M0 := M.nonMemberSubfamily c
    have hpart : M1.card + M0.card = M.card := card_memberSubfamily_add_card_nonMemberSubfamily c M
    obtain ⟨_, _, hM1_2, hM0_2⟩ := shat_pair_split_sides_p6 hcb hcb_sh
    change 2 ≤ M1.card at hM1_2
    change 2 ≤ M0.card at hM0_2
    let s1 := (shatteredPairs M1).card
    let s0 := (shatteredPairs M0).card
    have hsp := shat_split_p6 hv c
    change s1 + s0 + deg c ≤ (shatteredPairs M).card at hsp
    have hih0 := ih s0 (by omega) (by omega) (M := M0) Q (hac.subfamily (omit_sub M c))
      (subfamily_vc hv (omit_sub M c)) (hl.subfamily (omit_sub M c)) hM0_2 rfl
    let I0 := usedPoints M0 \ shat1 M0
    let EQ0 := (shadow 2 M0).filter fun e => ¬ Disjoint e Q
    change 2 * M0.card + I0.card ≤ (usedPoints M0).card + EQ0.card + (shat1 M0 \ Q).card + (s0 - 1) at hih0
    have hM1_dbl := (vc2_le10_double_card_le (A := M1) (link_ac hac c) (member_vc_p6 hv c) hM1_2 (show s1 ≤ 10 by omega)).2 (show s1 ≤ 5 by omega)
    change 2 * M1.card ≤ 2 * (shat1 M1).card + (s1 - 2) at hM1_dbl
    -- `D := shat1 M1 ∩ shat1 M0` has `D.card ≤ deg c`!
    let D := shat1 M1 ∩ shat1 M0
    have hD_sub : D ⊆ ((shat1 M).erase c).filter fun i => ({c, i} : Finset α) ∈ shatteredPairs M := fun y hy => by
      obtain ⟨hy1, hy0⟩ := mem_inter.mp hy
      exact mem_filter.mpr ⟨shat1_member_sub_p6 M c hy1, shat_pair_of_inter_shat1_p6 hy1 hy0⟩
    have hD_le : D.card ≤ deg c := card_le_card hD_sub
    -- New used points: `insert c ((shat1 M1 \ D) \ I0)` is disjoint from `usedPoints M0`!
    let newU := insert c ((shat1 M1 \ D) \ I0)
    have hnc_U0 : c ∉ usedPoints M0 := fun hc0 => (mem_erase.mp (used_nonmember_sub_erase_p6 M c hc0)).1 rfl
    have hnc_S1 : c ∉ (shat1 M1 \ D) \ I0 := fun hc1 =>
      (mem_erase.mp (shat1_member_sub_p6 M c (mem_sdiff.mp (mem_sdiff.mp hc1).1).1)).1 rfl
    have hnewU_sub : newU ⊆ usedPoints M := insert_subset_iff.mpr ⟨shat1_subset_used M hcS1, fun y hy =>
      (mem_erase.mp (used_member_sub_erase_p6 M c (shat1_subset_used M1 (mem_sdiff.mp (mem_sdiff.mp hy).1).1))).2⟩
    have hnewU_disj : Disjoint newU (usedPoints M0) := disjoint_left.mpr fun y h1 h0 => by
      rcases mem_insert.mp h1 with hyc | h1'
      · exact hnc_U0 (hyc ▸ h0)
      · obtain ⟨hy1D, hnyI0⟩ := mem_sdiff.mp h1'
        obtain ⟨hy1, hnyD⟩ := mem_sdiff.mp hy1D
        have hy0 : y ∈ shat1 M0 := by by_contra hns; exact hnyI0 (mem_sdiff.mpr ⟨h0, hns⟩)
        exact hnyD (mem_inter.mpr ⟨hy1, hy0⟩)
    have hU_gain : (usedPoints M0).card + 1 + (shat1 M1).card ≤ (usedPoints M).card + D.card + I0.card := by
      have h1 := card_le_card (union_subset hnewU_sub (fun y hy => (mem_erase.mp (used_nonmember_sub_erase_p6 M c hy)).2))
      rw [card_union_of_disjoint hnewU_disj, card_insert_of_notMem hnc_S1] at h1
      have h2 := card_sdiff_add_card_inter (shat1 M1 \ D) I0
      have h3 : ((shat1 M1 \ D) ∩ I0).card ≤ I0.card := card_le_card inter_subset_right
      have h4 : (shat1 M1 \ D).card + D.card = (shat1 M1).card := card_sdiff_add_card_eq_card inter_subset_left
      omega
    have hEQ0_sub : EQ0 ⊆ EQ := fun e he => by
      obtain ⟨heS, hnd⟩ := mem_filter.mp he
      exact mem_filter.mpr ⟨shadow_mono (omit_sub M c) heS, hnd⟩
    have hS0Q_sub : shat1 M0 \ Q ⊆ shat1 M \ Q := fun y hy => by
      obtain ⟨hy0, hnyQ⟩ := mem_sdiff.mp hy
      exact mem_sdiff.mpr ⟨(mem_erase.mp (shat1_nonmember_sub_p6 M c hy0)).2, hnyQ⟩
    have hstar_sh : ∀ y ∈ shat1 M1, ({c, y} : Finset α) ∈ shadow 2 M := fun y hy => by
      obtain ⟨A, hAM1, hyA⟩ := mem_used.mp (shat1_subset_used M1 hy)
      obtain ⟨hcAM, hncA⟩ := mem_memberSubfamily.mp hAM1
      have hyc : y ≠ c := fun h => hncA (h ▸ hyA)
      exact mem_shadow.mpr ⟨card_pair hyc.symm, insert c A, hcAM,
        insert_subset_iff.mpr ⟨mem_insert_self _ _, singleton_subset_iff.mpr (mem_insert_of_mem hyA)⟩⟩
    have hstar_inj : ∀ S : Finset α, S ⊆ shat1 M1 →
        Set.InjOn (fun y => ({c, y} : Finset α)) (S : Set α) := fun S hS y1 hy1 y2 _ he => by
      dsimp only at he
      have h1c : y1 ≠ c := (mem_erase.mp (shat1_member_sub_p6 M c (hS hy1))).1
      have hm : y1 ∈ ({c, y2} : Finset α) := by rw [← he]; exact mem_insert_of_mem (mem_singleton_self _)
      exact mem_singleton.mp ((mem_insert.mp hm).resolve_left h1c)
    change 2 * M.card + I.card ≤ (usedPoints M).card + EQ.card + (shat1 M \ Q).card + (s - 1)
    by_cases hcQ : c ∈ Q
    · let stars := (shat1 M1).image fun y => ({c, y} : Finset α)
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
      have hS0Q_le := card_le_card hS0Q_sub
      omega
    · let starsQ := ((shat1 M1 \ D) ∩ Q).image fun y => ({c, y} : Finset α)
      have hsqc : starsQ.card = ((shat1 M1 \ D) ∩ Q).card :=
        card_image_of_injOn (hstar_inj _ (inter_subset_left.trans sdiff_subset))
      have hsqs : starsQ ⊆ EQ := fun e he => by
        obtain ⟨y, hy, rfl⟩ := mem_image.mp he
        obtain ⟨hy1D, hyQ⟩ := mem_inter.mp hy
        exact mem_filter.mpr ⟨hstar_sh y (mem_sdiff.mp hy1D).1,
          fun hd => disjoint_left.mp hd (mem_insert_of_mem (mem_singleton_self _)) hyQ⟩
      have hsqd : Disjoint starsQ EQ0 := disjoint_left.mpr fun e h1 h2 => by
        obtain ⟨y, _, rfl⟩ := mem_image.mp h1
        obtain ⟨_, A, hAM0, heA⟩ := mem_shadow.mp (mem_filter.mp h2).1
        exact (mem_nonMemberSubfamily.mp hAM0).2 (heA (mem_insert_self _ _))
      have hEQ_gain : EQ0.card + ((shat1 M1 \ D) ∩ Q).card ≤ EQ.card := by
        have := card_le_card (union_subset hsqs hEQ0_sub)
        rw [card_union_of_disjoint hsqd, hsqc] at this; omega
      let newSQ := insert c ((shat1 M1 \ D) \ Q)
      have hnc_nsq : c ∉ (shat1 M1 \ D) \ Q := fun hc1 =>
        (mem_erase.mp (shat1_member_sub_p6 M c (mem_sdiff.mp (mem_sdiff.mp hc1).1).1)).1 rfl
      have hnsq_sub : newSQ ⊆ shat1 M \ Q := insert_subset_iff.mpr ⟨mem_sdiff.mpr ⟨hcS1, hcQ⟩, fun y hy => by
        obtain ⟨hy1D, hnyQ⟩ := mem_sdiff.mp hy
        exact mem_sdiff.mpr ⟨(mem_erase.mp (shat1_member_sub_p6 M c (mem_sdiff.mp hy1D).1)).2, hnyQ⟩⟩
      have hnsq_disj : Disjoint newSQ (shat1 M0 \ Q) := disjoint_left.mpr fun y h1 h2 => by
        have hyS0 : y ∈ shat1 M0 := (mem_sdiff.mp h2).1
        rcases mem_insert.mp h1 with hyc | h1'
        · exact (mem_erase.mp (shat1_nonmember_sub_p6 M c hyS0)).1 hyc
        · obtain ⟨hy1, hnyD⟩ := mem_sdiff.mp (mem_sdiff.mp h1').1
          exact hnyD (mem_inter.mpr ⟨hy1, hyS0⟩)
      have hSQ_gain : (shat1 M0 \ Q).card + 1 + ((shat1 M1 \ D) \ Q).card ≤ (shat1 M \ Q).card := by
        have := card_le_card (union_subset hnsq_sub hS0Q_sub)
        rw [card_union_of_disjoint hnsq_disj, card_insert_of_notMem hnc_nsq] at this; omega
      have hsplit := card_sdiff_add_card_inter (shat1 M1 \ D) Q
      have hDsplit : (shat1 M1 \ D).card + D.card = (shat1 M1).card := card_sdiff_add_card_eq_card inter_subset_left
      -- Split `deg c = 1` vs `deg c = 2` (and `s1 ≤ 3` gives `M1.card ≤ (shat1 M1).card`)!
      by_cases hd1 : deg c = 1
      · omega
      · have hd2 : deg c = 2 := by omega
        have hs3 : 3 ≤ s := by
          by_contra! hle2; exact hd1 (hdc_le2.2 (by omega))
        have hM1_le : M1.card ≤ (shat1 M1).card := vc2_le3_card_le_shat1 (A := M1) (link_ac hac c) (member_vc_p6 hv c) hM1_2 (show s1 ≤ 3 by omega)
        omega

/-- Common-intersection shadow surplus for any VC-2 antichain `N` with `Large 2 N`,
`2 ≤ N.card`, and `(shatteredPairs N).card ≤ 10`. -/
theorem vc2_le10_common_inter_shadow_surplus [Fintype α] {N : Finset (Finset α)}
    (hac : IsAC N) (hv : N.vcDim ≤ 2) (hl : Large 2 N) (h2 : 2 ≤ N.card)
    (hsh10 : (shatteredPairs N).card ≤ 10) :
    let r := (usedPoints N \ shat1 N).card
    (r = 1 → 2 * N.card ≤ (shadow 2 N).card + (shatteredPairs N).card) ∧
    (r = 2 → 2 * N.card + 1 ≤ (shadow 2 N).card + (shatteredPairs N).card) ∧
    (3 ≤ r → 2 * N.card + r + 1 ≤ (shadow 2 N).card + (shatteredPairs N).card) := by
  intro r
  let I := usedPoints N \ shat1 N
  let S := shat1 N
  have hdisj_IS : Disjoint I S := disjoint_sdiff_self_left
  have hIN : ∀ A ∈ N, I ⊆ A := fun A hA i hi => mem_all_of_used_sdiff_shat1 hi hA
  have hS_ge2 : 2 ≤ S.card := by
    obtain ⟨A, hA, B, hB, hAB⟩ := one_lt_card.mp (by omega : 1 < N.card)
    have hnot1 : ¬ A ⊆ B := fun hs => hAB (hac A hA B hB hs)
    have hnot2 : ¬ B ⊆ A := fun hs => hAB (hac B hB A hA hs).symm
    obtain ⟨x, hxA, hnxB⟩ := Finset.not_subset.mp hnot1
    obtain ⟨y, hyB, hnyA⟩ := Finset.not_subset.mp hnot2
    have hxy : x ≠ y := fun h => hnyA (h ▸ hxA)
    have hxS : x ∈ S := mem_shat1.mpr fun T hT => by
      rcases T.eq_empty_or_nonempty with rfl | hTne
      · exact ⟨B, hB, by ext i; simp only [mem_inter, mem_singleton, notMem_empty, iff_false, not_and]; rintro rfl; exact hnxB⟩
      · have hTx : T = {x} := eq_of_subset_of_card_le hT (by rw [card_singleton]; exact card_pos.mpr hTne)
        subst hTx; exact ⟨A, hA, by ext i; simp only [mem_inter, mem_singleton, and_iff_left_iff_imp]; rintro rfl; exact hxA⟩
    have hyS : y ∈ S := mem_shat1.mpr fun T hT => by
      rcases T.eq_empty_or_nonempty with rfl | hTne
      · exact ⟨A, hA, by ext i; simp only [mem_inter, mem_singleton, notMem_empty, iff_false, not_and]; rintro rfl; exact hnyA⟩
      · have hTy : T = {y} := eq_of_subset_of_card_le hT (by rw [card_singleton]; exact card_pos.mpr hTne)
        subst hTy; exact ⟨B, hB, by ext i; simp only [mem_inter, mem_singleton, and_iff_left_iff_imp]; rintro rfl; exact hyB⟩
    have := card_le_card (insert_subset_iff.mpr ⟨hxS, singleton_subset_iff.mpr hyS⟩)
    rw [card_pair hxy] at this; exact this
  have hdbl := (vc2_le10_double_card_le hac hv h2 hsh10).1
  change 2 * N.card ≤ 2 * S.card + (shatteredPairs N).card at hdbl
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
      have hA3 := hl A hA; rw [card_sdiff_of_subset (hIN A hA)]; omega
    have hE_ge := shadow_two_ge_card_of_large_one (A := N') hN'ac hN'vc hN'l1
    change N'.card ≤ E_SS.card at hE_ge
    have hN_le : N.card ≤ S.card + (shatteredPairs N).card := by
      by_cases hle : N.card ≤ S.card
      · omega
      · have := vc2_ac_shat_deficit_le S.card hac hv rfl h2 (by omega); omega
    rw [hr1, one_mul] at htot; omega
  · rw [hr2, show Nat.choose 2 2 = 1 by decide] at htot; omega
  · have hch_ge : r ≤ r.choose 2 := choose_two_ge_self6 hr3
    have hmul : 2 * S.card + 2 * (r - 2) ≤ r * S.card := by
      have h1 : 2 * S.card + 2 * (r - 2) ≤ 2 * S.card + (r - 2) * S.card := by nlinarith
      have h2 : 2 * S.card + (r - 2) * S.card = r * S.card := by
        rw [← add_mul, show 2 + (r - 2) = r by omega]
      omega
    omega

/-- **Universal `|shat| ≤ 6` shadow-two floor** (arbitrary finite ground set, arbitrary `|C|`):
every VC-2 antichain `C` with `Large 2 C` (`3 ≤ |A|`) and `1 ≤ (shatteredPairs C).card ≤ 6`
satisfies `2 * C.card ≤ (shadow 2 C).card + (shatteredPairs C).card + 1`. -/
theorem shat_pos_le_six_large2_shadow [Fintype α] :
    ∀ s : ℕ, 1 ≤ s → s ≤ 6 → ∀ {C : Finset (Finset α)},
      IsAC C → C.vcDim ≤ 2 → Large 2 C → (shatteredPairs C).card = s →
      2 * C.card ≤ (shadow 2 C).card + s + 1 := by
  intro s
  induction s using Nat.strong_induction_on with
  | h s ih =>
    intro hs1 hs6 C hac hv hl hCs
    by_cases hs1' : s = 1
    · have := shat_eq_one_large2_shadow hac hl (by omega); omega
    by_cases hs2' : s = 2
    · have := shat_eq_two_large2_shadow hac hv hl (by omega); omega
    -- `3 ≤ s ≤ 6`: pick any shattered pair `P0 = {a, b} ∈ shatteredPairs C` and split at `a`!
    obtain ⟨P0, hP0m⟩ := card_pos.mp (by omega : 0 < (shatteredPairs C).card)
    obtain ⟨a, b, hab, rfl⟩ := card_eq_two.mp (mem_filter.mp hP0m).2
    let M := C.memberSubfamily a
    let N := C.nonMemberSubfamily a
    have hpart : M.card + N.card = C.card := card_memberSubfamily_add_card_nonMemberSubfamily a C
    obtain ⟨hbM, hbN, hM2, hN2⟩ := shat_pair_split_sides_p6 hab hP0m
    change b ∈ shat1 M at hbM
    change b ∈ shat1 N at hbN
    change 2 ≤ M.card at hM2
    change 2 ≤ N.card at hN2
    let da := (((shat1 C).erase a).filter fun i => ({a, i} : Finset α) ∈ shatteredPairs C).card
    have hda_pos : 1 ≤ da := card_pos.mpr ⟨b, mem_filter.mpr ⟨mem_erase.mpr ⟨hab.symm,
      pair_subset_shat1 hP0m (mem_insert_of_mem (mem_singleton_self b))⟩, hP0m⟩⟩
    let sM := (shatteredPairs M).card
    let sN := (shatteredPairs N).card
    have hsp := shat_split_p6 hv a
    change sM + sN + da ≤ (shatteredPairs C).card at hsp
    -- Split `shadow 2 C` into stars at `a`, `E_Q M`, and `shadow 2 N`!
    let Q := shat1 M \ usedPoints N
    let I := usedPoints N \ shat1 N
    let stars := (usedPoints M).image fun y => ({a, y} : Finset α)
    let EQ := (shadow 2 M).filter fun e => ¬ Disjoint e Q
    have hstars_card : stars.card = (usedPoints M).card := card_image_of_injOn fun y1 hy1 y2 _ he => by
      have h1a : y1 ≠ a := (mem_erase.mp (used_member_sub_erase_p6 C a hy1)).1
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
    -- `shat1 M \ Q ⊆ N_shat(a) ∪ I`, so `(shat1 M \ Q).card ≤ da + I.card`!
    have hs1Q_le : (shat1 M \ Q).card ≤ da + I.card := by
      have hsub : shat1 M \ Q ⊆ (((shat1 C).erase a).filter fun i => ({a, i} : Finset α) ∈ shatteredPairs C) ∪ I := fun y hy => by
        obtain ⟨hyM, hnyQ⟩ := mem_sdiff.mp hy
        have hyUN : y ∈ usedPoints N := by by_contra hnu; exact hnyQ (mem_sdiff.mpr ⟨hyM, hnu⟩)
        by_cases hySN : y ∈ shat1 N
        · exact mem_union_left _ (mem_filter.mpr ⟨shat1_member_sub_p6 C a hyM, shat_pair_of_inter_shat1_p6 hyM hySN⟩)
        · exact mem_union_right _ (mem_sdiff.mpr ⟨hyUN, hySN⟩)
      exact (card_le_card hsub).trans (card_union_le _ _)
    -- Apply `vc2_le5_large1_used_add_eq` to `M` (`sM ≤ 5`)!
    have hM_bound := vc2_le5_large1_used_add_eq sM (by omega) (M := M) Q (link_ac hac a) (member_vc_p6 hv a) (link_min hl a) hM2 rfl
    change 2 * M.card + (usedPoints M \ shat1 M).card ≤ (usedPoints M).card + EQ.card + (shat1 M \ Q).card + (sM - 1) at hM_bound
    -- Apply `vc2_le10_common_inter_shadow_surplus` to `N`!
    have hsur := vc2_le10_common_inter_shadow_surplus (N := N) (hac.subfamily (omit_sub C a))
      (subfamily_vc hv (omit_sub C a)) (hl.subfamily (omit_sub C a)) hN2 (by omega)
    change (I.card = 1 → 2 * N.card ≤ (shadow 2 N).card + sN) ∧
      (I.card = 2 → 2 * N.card + 1 ≤ (shadow 2 N).card + sN) ∧
      (3 ≤ I.card → 2 * N.card + I.card + 1 ≤ (shadow 2 N).card + sN) at hsur
    by_cases hI1 : I.card = 1
    · have := hsur.1 hI1; omega
    by_cases hI2 : I.card = 2
    · have := hsur.2.1 hI2; omega
    by_cases hI3 : 3 ≤ I.card
    · have := hsur.2.2 hI3; omega
    have hI0 : I.card = 0 := by omega
    -- `I.card = 0`: split `sN ≥ 1` vs `sN = 0`!
    by_cases hsN_pos : 1 ≤ sN
    · have hihN := ih sN (by omega) hsN_pos (by omega) (C := N) (hac.subfamily (omit_sub C a))
        (subfamily_vc hv (omit_sub C a)) (hl.subfamily (omit_sub C a)) rfl
      omega
    have hsN0 : sN = 0 := by omega
    have hNvc1 : N.vcDim ≤ 1 := vc1_of_shat_zero_p6 hsN0
    by_cases hN4 : N.card = 4
    · rcases vc1_large2_four_max (C := N) (hac.subfamily (omit_sub C a)) hNvc1 (hl.subfamily (omit_sub C a)) hN4 with h8 | ⟨Q4, hQ4c, hNeq, _⟩
      · omega
      · -- `N = Q4^(3)`: if `1 ≤ sM`, `(sM - 1) + 2 = sM + 1` closes immediately!
        by_cases hsM1 : 1 ≤ sM
        · have hNsh : 2 * N.card ≤ (shadow 2 N).card + 2 :=
            (vc1_large2_shadow_ge_double N.card (hac.subfamily (omit_sub C a)) hNvc1 (hl.subfamily (omit_sub C a)) rfl).1
          omega
        -- Otherwise `sM = 0`: `Q4` supplies a shattered pair `P ⊆ Q4` avoiding `a` (disjoint from `N_shat(a)`), giving `da + 1 ≤ s`!
        have hsM0 : sM = 0 := by omega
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
        let Da := (((shat1 C).erase a).filter fun i => ({a, i} : Finset α) ∈ shatteredPairs C).image fun i => ({a, i} : Finset α)
        have hDac : Da.card = da := card_image_of_injOn fun i hi j _ he => by
          have hne := (mem_erase.mp (mem_filter.mp hi).1).1
          have hm : i ∈ ({a, j} : Finset α) := by rw [← he]; exact mem_insert_of_mem (mem_singleton_self _)
          exact mem_singleton.mp ((mem_insert.mp hm).resolve_left hne)
        have hPnotDa : P ∉ Da := fun hm => by
          obtain ⟨i, _, he⟩ := mem_image.mp hm
          exact hnaQ4 (hPQ4 (he ▸ mem_insert_self a {i}))
        have hda_lt : da + 1 ≤ s := by
          have hsub : insert P Da ⊆ shatteredPairs C := insert_subset_iff.mpr ⟨hPin, fun E hE => by
            obtain ⟨i, hi, rfl⟩ := mem_image.mp hE; exact (mem_filter.mp hi).2⟩
          have hc := card_le_card hsub
          rw [card_insert_of_notMem hPnotDa, hDac, hCs] at hc; exact hc
        have hNsh : 2 * N.card ≤ (shadow 2 N).card + 2 :=
          (vc1_large2_shadow_ge_double N.card (hac.subfamily (omit_sub C a)) hNvc1 (hl.subfamily (omit_sub C a)) rfl).1
        omega
    · have hNsh : 2 * N.card ≤ (shadow 2 N).card :=
        (vc1_large2_shadow_ge_double N.card (hac.subfamily (omit_sub C a)) hNvc1 (hl.subfamily (omit_sub C a)) rfl).2 hN4
      omega

/-- Combined universal `|shat| ≤ 6` shadow-two floor for arbitrary finite VC-2 antichains:
`2 * C.card ≤ (shadow 2 C).card + (shatteredPairs C).card + 2`, and `+ 1` whenever
`1 ≤ (shatteredPairs C).card` or `C.card ≠ 4`. -/
theorem shat_le_six_large2_shadow [Fintype α] {C : Finset (Finset α)}
    (hac : IsAC C) (hv : C.vcDim ≤ 2) (hl : Large 2 C)
    (hsh6 : (shatteredPairs C).card ≤ 6) :
    2 * C.card ≤ (shadow 2 C).card + (shatteredPairs C).card + 2 ∧
    ((1 ≤ (shatteredPairs C).card ∨ C.card ≠ 4) →
      2 * C.card ≤ (shadow 2 C).card + (shatteredPairs C).card + 1) := by
  by_cases h0 : (shatteredPairs C).card = 0
  · have h := vc1_large2_shadow_ge_double C.card hac (vc1_of_shat_zero_p6 h0) hl rfl
    refine ⟨by omega, fun hcond => ?_⟩
    rcases hcond with h1 | hne4
    · omega
    · have := h.2 hne4; omega
  · have h := shat_pos_le_six_large2_shadow (shatteredPairs C).card (by omega) hsh6 hac hv hl rfl
    exact ⟨by omega, fun _ => h⟩

end VCShadow.Sections

#print axioms VCShadow.Sections.vc2_le10_double_card_le
#print axioms VCShadow.Sections.vc2_le5_large1_used_add_eq
#print axioms VCShadow.Sections.vc2_le10_common_inter_shadow_surplus
#print axioms VCShadow.Sections.shat_pos_le_six_large2_shadow
#print axioms VCShadow.Sections.shat_le_six_large2_shadow
