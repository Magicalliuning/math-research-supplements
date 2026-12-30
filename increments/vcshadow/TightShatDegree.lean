import QuadraticDeficit

/-!
# Universal shattered-graph minimum-degree rigidity for quadratic-tight VC-2 antichains

On **arbitrary** finite ground sets (no `Large` or support-size restriction), every VC-2
antichain `A` at the quadratic shattered-pair boundary reduces via leaf/co-leaf peeling
(`vc2_shat_no_leaf_core`) to a leafless core `A'` with `shat1 A' ⊆ shat1 A` and
`shatteredPairs A' ⊆ shatteredPairs A`, yielding six sharp universal graph-rigidity laws:

1. (`vc2_shat_no_leaf_core`) Any VC-2 antichain `A` with `(shat1 A).card + 1 ≤ A.card`
   contains a leafless VC-2 antichain core `A'` (`2 ≤ (A'.memberSubfamily x).card` and
   `2 ≤ (A'.nonMemberSubfamily x).card` for every `x ∈ shat1 A'`) preserving or increasing
   excess `A.card - (shat1 A).card ≤ A'.card - (shat1 A').card`, with
   `shat1 A' ⊆ shat1 A` and `shatteredPairs A' ⊆ shatteredPairs A`.
2. (`vc2_excess_four_shat_nine_deg3`) Excess `≥ 4`, `|shat A| = 9` forces `≥ 5` vertices
   of `shat1 A` to have shattered degree `≥ 3`.
3. (`vc2_excess_five_shat_ten_k5`) Excess `≥ 5`, `|shat A| = 10` forces
   `shatteredPairs A = V.powersetCard 2` (`K_5`) for some 5-subset `V ⊆ shat1 A`.
4. (`vc2_excess_six_shat_twelve_struct`) Excess `≥ 6`, `|shat A| = 12` forces either
   `K_5 ⊆ shatteredPairs A` or `≥ 6` vertices of `shat1 A` of shattered degree `≥ 3`.
5. (`vc2_excess_seven_shat_thirteen_deg3`) Excess `≥ 7`, `|shat A| = 13` forces `≥ 6`
   vertices of `shat1 A` of shattered degree `≥ 3`.
6. (`vc2_excess_eight_shat_fourteen_deg4`) Excess `≥ 8`, `|shat A| = 14` forces `≥ 6`
   vertices of `shat1 A` of shattered degree `≥ 4`.
7. (`vc2_excess_nine_shat_fifteen_k6`) Excess `≥ 9`, `|shat A| = 15` forces
   `shatteredPairs A = V.powersetCard 2` (`K_6`) for some 6-subset `V ⊆ shat1 A`.
-/

namespace VCShadow.Sections
open Finset
variable {α : Type*} [DecidableEq α]

private theorem member_vc_tsd [Fintype α] {F : Finset (Finset α)} {d : ℕ}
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

private theorem shat1_member_sub_tsd [Fintype α] (F : Finset (Finset α)) (x : α) :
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

private theorem shat1_nonmember_sub_tsd [Fintype α] (F : Finset (Finset α)) (x : α) :
    shat1 (F.nonMemberSubfamily x) ⊆ (shat1 F).erase x := fun y hy => by
  have hyx : y ≠ x := fun hxy => by
    subst hxy
    obtain ⟨S, hSN, hEq⟩ := mem_shat1.mp hy (Subset.rfl : ({y} : Finset α) ⊆ {y})
    have hyS : y ∈ S := (mem_inter.mp (hEq.symm ▸ mem_singleton_self y)).2
    exact (mem_nonMemberSubfamily.mp hSN).2 hyS
  refine mem_erase.mpr ⟨hyx, mem_shat1.mpr fun S hS => ?_⟩
  obtain ⟨A, hAN, hEq⟩ := mem_shat1.mp hy hS
  exact ⟨A, (mem_nonMemberSubfamily.mp hAN).1, hEq⟩

private theorem shat_member_sub_tsd [Fintype α] (F : Finset (Finset α)) (x : α) :
    shatteredPairs (F.memberSubfamily x) ⊆ shatteredPairs F := fun E hE => by
  obtain ⟨hsh, hEc⟩ := mem_filter.mp hE
  have hnxE : x ∉ E := fun hxE => by
    obtain ⟨B, hBM, hEB⟩ := (mem_shatterer.mp hsh).exists_superset
    exact (mem_memberSubfamily.mp hBM).2 (hEB hxE)
  refine mem_filter.mpr ⟨mem_shatterer.mpr fun S hSE => ?_, hEc⟩
  obtain ⟨B, hBM, hEq⟩ := mem_shatterer.mp hsh hSE
  refine ⟨insert x B, (mem_memberSubfamily.mp hBM).1, ?_⟩
  rw [← hEq]; ext i; simp only [mem_inter, mem_insert]
  exact ⟨fun ⟨hiE, hi⟩ => ⟨hiE, hi.resolve_left (fun h => hnxE (h ▸ hiE))⟩, fun ⟨hiE, hi⟩ => ⟨hiE, Or.inr hi⟩⟩

private theorem shat_nonmember_sub_tsd [Fintype α] (F : Finset (Finset α)) (x : α) :
    shatteredPairs (F.nonMemberSubfamily x) ⊆ shatteredPairs F := fun E hE => by
  obtain ⟨hsh, hEc⟩ := mem_filter.mp hE
  refine mem_filter.mpr ⟨mem_shatterer.mpr fun S hSE => ?_, hEc⟩
  obtain ⟨B, hBN, hEq⟩ := mem_shatterer.mp hsh hSE
  exact ⟨B, (mem_nonMemberSubfamily.mp hBN).1, hEq⟩

private theorem shat_pair_of_inter_shat1_tsd [Fintype α] {F : Finset (Finset α)} {a y : α}
    (hyM : y ∈ shat1 (F.memberSubfamily a)) (hyN : y ∈ shat1 (F.nonMemberSubfamily a)) :
    ({a, y} : Finset α) ∈ shatteredPairs F := by
  have hya : y ≠ a := (mem_erase.mp (shat1_member_sub_tsd F a hyM)).1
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

private theorem shat_deg_eq_filter_tsd [Fintype α] (A : Finset (Finset α)) (x : α) :
    (((shat1 A).erase x).filter fun i => ({x, i} : Finset α) ∈ shatteredPairs A).card =
      ((shatteredPairs A).filter fun E => x ∈ E).card := by
  let S1 := shat1 A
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
    refine ⟨i, ⟨⟨(mem_erase.mp hmem).1, pair_subset_shat1 hE (mem_of_mem_erase hmem)⟩, ?_⟩, ?_⟩
    · have hEq : ({x, i} : Finset α) = E := by rw [← insert_erase hxE, hiEq]
      rwa [hEq]
    · rw [← insert_erase hxE, hiEq]

private theorem sum_shat_deg_tsd [Fintype α] (A : Finset (Finset α)) :
    ∑ x ∈ shat1 A, ((shatteredPairs A).filter fun E => x ∈ E).card =
      2 * (shatteredPairs A).card := by
  calc ∑ x ∈ shat1 A, ((shatteredPairs A).filter fun E => x ∈ E).card
      = ∑ E ∈ shatteredPairs A, ((shat1 A).filter fun x => x ∈ E).card := by
          simp_rw [card_filter]; exact sum_comm
    _ = ∑ E ∈ shatteredPairs A, 2 := by
          refine sum_congr rfl fun E hE => ?_
          have heq : (shat1 A).filter (fun x => x ∈ E) = E := by
            ext x; simp only [mem_filter, and_iff_right_iff_imp]
            exact fun hx => pair_subset_shat1 hE hx
          rw [heq]; exact (mem_filter.mp hE).2
    _ = 2 * (shatteredPairs A).card := by rw [sum_const, smul_eq_mul, mul_comm]

private theorem shat_split_tsd [Fintype α] {A : Finset (Finset α)} (hv : A.vcDim ≤ 2) (x : α) :
    let deg := ((shatteredPairs A).filter fun E => x ∈ E).card
    (shatteredPairs (A.memberSubfamily x)).card + (shatteredPairs (A.nonMemberSubfamily x)).card + deg ≤
      (shatteredPairs A).card ∧
    (x ∈ shat1 A →
      (shat1 (A.memberSubfamily x)).card + (shat1 (A.nonMemberSubfamily x)).card + 1 ≤
        (shat1 A).card + deg) := by
  intro deg
  let M := A.memberSubfamily x
  let N := A.nonMemberSubfamily x
  let Dx := (shatteredPairs A).filter fun E => x ∈ E
  have hd_MN : Disjoint (shatteredPairs M) (shatteredPairs N) := disjoint_left.mpr fun E h1 h2 =>
    no_common_trace hv (mem_filter.mp h1).2 (mem_shatterer.mp (mem_filter.mp h1).1)
      (mem_shatterer.mp (mem_filter.mp h2).1)
  have hd_MD : Disjoint (shatteredPairs M) Dx := disjoint_left.mpr fun E h1 h2 => by
    obtain ⟨B, hBM, hEB⟩ := (mem_shatterer.mp (mem_filter.mp h1).1).exists_superset
    exact (mem_memberSubfamily.mp hBM).2 (hEB (mem_filter.mp h2).2)
  have hd_ND : Disjoint (shatteredPairs N) Dx := disjoint_left.mpr fun E h1 h2 => by
    obtain ⟨B, hBN, hEB⟩ := (mem_shatterer.mp (mem_filter.mp h1).1).exists_superset
    exact (mem_nonMemberSubfamily.mp hBN).2 (hEB (mem_filter.mp h2).2)
  have h1 : (shatteredPairs M).card + (shatteredPairs N).card + deg ≤ (shatteredPairs A).card := by
    have hc := card_le_card (union_subset (union_subset (shat_member_sub_tsd A x) (shat_nonmember_sub_tsd A x))
      (filter_subset (fun E => x ∈ E) (shatteredPairs A)))
    rw [card_union_of_disjoint (disjoint_union_left.mpr ⟨hd_MD, hd_ND⟩),
      card_union_of_disjoint hd_MN] at hc
    exact hc
  refine ⟨h1, fun hxS1 => ?_⟩
  have hunion : shat1 M ∪ shat1 N ⊆ (shat1 A).erase x :=
    union_subset (shat1_member_sub_tsd A x) (shat1_nonmember_sub_tsd A x)
  have hinter : shat1 M ∩ shat1 N ⊆ ((shat1 A).erase x).filter fun i => ({x, i} : Finset α) ∈ shatteredPairs A := fun y hy => by
    obtain ⟨hyM, hyN⟩ := mem_inter.mp hy
    exact mem_filter.mpr ⟨shat1_member_sub_tsd A x hyM, shat_pair_of_inter_shat1_tsd hyM hyN⟩
  have hc1 := card_union_add_card_inter (shat1 M) (shat1 N)
  have hc2 := card_le_card hunion
  have hc3 := (card_le_card hinter).trans_eq (shat_deg_eq_filter_tsd A x)
  have hc4 := card_erase_add_one hxS1
  change (shat1 M).card + (shat1 N).card + 1 ≤ (shat1 A).card + deg
  omega

private theorem shat_excess_table [Fintype α] {A : Finset (Finset α)}
    (hac : IsAC A) (hv : A.vcDim ≤ 2) (h2 : 2 ≤ A.card) :
    let d := A.card - (shat1 A).card
    let s := (shatteredPairs A).card
    (1 ≤ d → d + 3 ≤ s) ∧
    (2 ≤ d → d + 4 ≤ s) ∧
    (3 ≤ d → d + 5 ≤ s) ∧
    (6 ≤ d → d + 6 ≤ s) ∧
    (10 ≤ d → d + 7 ≤ s) := by
  intro d s
  have h1 : 1 ≤ d → d + 3 ≤ s := fun h => by
    have := vc2_ac_shat_deficit_le (shat1 A).card hac hv rfl h2 (by omega); omega
  have h2' : 2 ≤ d → d + 4 ≤ s := fun h => by
    have := vc2_ac_shat_deficit_le_four (shat1 A).card hac hv rfl h2 (by omega); omega
  have h3 : 3 ≤ d → d + 5 ≤ s := fun h => by
    have hch : Nat.choose 3 2 = 3 := by decide
    have := vc2_ac_quadratic_deficit 3 (by decide) (shat1 A).card hac hv rfl (by rw [hch]; omega); omega
  have h6 : 6 ≤ d → d + 6 ≤ s := fun h => by
    have hch : Nat.choose 4 2 = 6 := by decide
    have := vc2_ac_quadratic_deficit 4 (by decide) (shat1 A).card hac hv rfl (by rw [hch]; omega); omega
  have h10 : 10 ≤ d → d + 7 ≤ s := fun h => by
    have hch : Nat.choose 5 2 = 10 := by decide
    have := vc2_ac_quadratic_deficit 5 (by decide) (shat1 A).card hac hv rfl (by rw [hch]; omega); omega
  exact ⟨h1, h2', h3, h6, h10⟩

/-- **Leafless core extraction**: any VC-2 antichain `A` with positive excess
`1 ≤ A.card - (shat1 A).card` contains a leafless VC-2 antichain core `A'`
preserving or increasing excess, with `shat1 A' ⊆ shat1 A` and
`shatteredPairs A' ⊆ shatteredPairs A`. -/
theorem vc2_shat_no_leaf_core [Fintype α] :
    ∀ k : ℕ, ∀ {A : Finset (Finset α)},
      IsAC A → A.vcDim ≤ 2 → (shat1 A).card = k → 2 ≤ A.card →
      1 ≤ A.card - (shat1 A).card →
      ∃ A' : Finset (Finset α),
        IsAC A' ∧ A'.vcDim ≤ 2 ∧ 2 ≤ A'.card ∧
        shat1 A' ⊆ shat1 A ∧ shatteredPairs A' ⊆ shatteredPairs A ∧
        A.card - (shat1 A).card ≤ A'.card - (shat1 A').card ∧
        (∀ x ∈ shat1 A', 2 ≤ (A'.memberSubfamily x).card ∧ 2 ≤ (A'.nonMemberSubfamily x).card) := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro A hac hv hk hA2 he1
    by_cases hall : ∀ x ∈ shat1 A, 2 ≤ (A.memberSubfamily x).card ∧ 2 ≤ (A.nonMemberSubfamily x).card
    · exact ⟨A, hac, hv, hA2, Subset.rfl, Subset.rfl, le_rfl, hall⟩
    push Not at hall
    obtain ⟨x, hxS1, hbad⟩ := hall
    have hMpos : 1 ≤ (A.memberSubfamily x).card := by
      obtain ⟨X, hXA, hEq⟩ := mem_shat1.mp hxS1 (Subset.rfl : ({x} : Finset α) ⊆ {x})
      have hxX : x ∈ X := (mem_inter.mp (hEq.symm ▸ mem_singleton_self x)).2
      exact card_pos.mpr ⟨X.erase x, mem_memberSubfamily.mpr ⟨by rwa [insert_erase hxX], notMem_erase x X⟩⟩
    have hNpos : 1 ≤ (A.nonMemberSubfamily x).card := by
      obtain ⟨X, hXA, hEq⟩ := mem_shat1.mp hxS1 (empty_subset _)
      have hnxX : x ∉ X := fun hxX => notMem_empty x (hEq ▸ mem_inter.mpr ⟨mem_singleton_self x, hxX⟩)
      exact card_pos.mpr ⟨X, mem_nonMemberSubfamily.mpr ⟨hXA, hnxX⟩⟩
    have hpart := card_memberSubfamily_add_card_nonMemberSubfamily x A
    have hk_ge2 : 2 ≤ k := by
      obtain ⟨X, hXA, Y, hYA, hXY⟩ := one_lt_card.mp (by omega : 1 < A.card)
      obtain ⟨x, hxX, hnxY⟩ := Finset.not_subset.mp (fun hs => hXY (hac X hXA Y hYA hs))
      obtain ⟨y, hyY, hnyX⟩ := Finset.not_subset.mp (fun hs => hXY (hac Y hYA X hXA hs).symm)
      have hxy : x ≠ y := fun h => hnyX (h ▸ hxX)
      have hxS : x ∈ shat1 A := mem_shat1.mpr fun S hS => by
        rcases S.eq_empty_or_nonempty with rfl | hSne
        · exact ⟨Y, hYA, by ext i; simp only [mem_inter, mem_singleton, notMem_empty, iff_false, not_and]; rintro rfl; exact hnxY⟩
        · have hSx : S = {x} := eq_of_subset_of_card_le hS (by rw [card_singleton]; exact card_pos.mpr hSne)
          subst hSx; exact ⟨X, hXA, by ext i; simp only [mem_inter, mem_singleton, and_iff_left_iff_imp]; rintro rfl; exact hxX⟩
      have hyS : y ∈ shat1 A := mem_shat1.mpr fun S hS => by
        rcases S.eq_empty_or_nonempty with rfl | hSne
        · exact ⟨X, hXA, by ext i; simp only [mem_inter, mem_singleton, notMem_empty, iff_false, not_and]; rintro rfl; exact hnyX⟩
        · have hSy : S = {y} := eq_of_subset_of_card_le hS (by rw [card_singleton]; exact card_pos.mpr hSne)
          subst hSy; exact ⟨Y, hYA, by ext i; simp only [mem_inter, mem_singleton, and_iff_left_iff_imp]; rintro rfl; exact hyY⟩
      have := card_le_card (insert_subset_iff.mpr ⟨hxS, singleton_subset_iff.mpr hyS⟩)
      rw [card_pair hxy, hk] at this; exact this
    have he_card : ((shat1 A).erase x).card + 1 = k := by rw [← hk]; exact card_erase_add_one hxS1
    by_cases hM1 : (A.memberSubfamily x).card = 1
    · let N := A.nonMemberSubfamily x
      have hNsub : shat1 N ⊆ (shat1 A).erase x := shat1_nonmember_sub_tsd A x
      have hNlt : (shat1 N).card < k := by have := card_le_card hNsub; omega
      have hN2 : 2 ≤ N.card := by change (A.memberSubfamily x).card + N.card = A.card at hpart; omega
      have hNe : A.card - (shat1 A).card ≤ N.card - (shat1 N).card := by
        have := card_le_card hNsub
        change (A.memberSubfamily x).card + N.card = A.card at hpart; omega
      have hNe1 : 1 ≤ N.card - (shat1 N).card := by omega
      obtain ⟨A', h1, h2, h3, h4, h5, h6, h7⟩ := ih (shat1 N).card hNlt
        (hac.subfamily (omit_sub A x)) (subfamily_vc hv (omit_sub A x)) rfl hN2 hNe1
      exact ⟨A', h1, h2, h3, h4.trans (hNsub.trans (erase_subset _ _)),
        h5.trans (shat_nonmember_sub_tsd A x), hNe.trans h6, h7⟩
    · have hN1 : (A.nonMemberSubfamily x).card = 1 := by
        have := hbad (by omega); omega
      let M := A.memberSubfamily x
      have hMsub : shat1 M ⊆ (shat1 A).erase x := shat1_member_sub_tsd A x
      have hMlt : (shat1 M).card < k := by have := card_le_card hMsub; omega
      have hM2 : 2 ≤ M.card := by change M.card + (A.nonMemberSubfamily x).card = A.card at hpart; omega
      have hMe : A.card - (shat1 A).card ≤ M.card - (shat1 M).card := by
        have := card_le_card hMsub
        change M.card + (A.nonMemberSubfamily x).card = A.card at hpart; omega
      have hMe1 : 1 ≤ M.card - (shat1 M).card := by omega
      obtain ⟨A', h1, h2, h3, h4, h5, h6, h7⟩ := ih (shat1 M).card hMlt
        (link_ac hac x) (member_vc_tsd hv x) rfl hM2 hMe1
      exact ⟨A', h1, h2, h3, h4.trans (hMsub.trans (erase_subset _ _)),
        h5.trans (shat_member_sub_tsd A x), hMe.trans h6, h7⟩

private theorem shat_le_choose_two_tsd [Fintype α] (A : Finset (Finset α)) :
    (shatteredPairs A).card ≤ (shat1 A).card.choose 2 := by
  have hsub : shatteredPairs A ⊆ (shat1 A).powersetCard 2 := fun E hE =>
    mem_powersetCard.mpr ⟨pair_subset_shat1 hE, (mem_filter.mp hE).2⟩
  exact (card_le_card hsub).trans_eq (card_powersetCard _ _)

/-- Plain-`ℕ` arithmetic lower bound for splitting excess `e` with shattered degree `deg`:
given `dM + dN + deg ≥ e + 1` and the excess-to-shattering floors on `sM` and `sN`,
immediately produces sharp lower bounds on `sM + sN + deg` without unfolding `Finset` terms. -/
private theorem shat_split_arith (e deg dM dN sM sN : ℕ)
    (hsum : e + 1 ≤ dM + dN + deg)
    (hM1 : 1 ≤ dM → dM + 3 ≤ sM)
    (hM3 : 3 ≤ dM → dM + 5 ≤ sM) (hM6 : 6 ≤ dM → dM + 6 ≤ sM)
    (hN1 : 1 ≤ dN → dN + 3 ≤ sN)
    (hN3 : 3 ≤ dN → dN + 5 ≤ sN) (hN6 : 6 ≤ dN → dN + 6 ≤ sN) :
    (4 ≤ e → deg ≤ 2 → 10 ≤ sM + sN + deg) ∧
    (5 ≤ e → deg ≤ 3 → 11 ≤ sM + sN + deg) ∧
    (6 ≤ e → deg ≤ 2 → sM + sN + deg ≤ 12 → (5 ≤ dM ∧ sM ≤ 10) ∨ (5 ≤ dN ∧ sN ≤ 10)) ∧
    (7 ≤ e → deg ≤ 2 → 14 ≤ sM + sN + deg) ∧
    (8 ≤ e → deg ≤ 3 → 15 ≤ sM + sN + deg) ∧
    (9 ≤ e → deg ≤ 4 → 16 ≤ sM + sN + deg) := by
  refine ⟨fun he4 hd2 => ?_, fun he5 hd3 => ?_, fun he6 hd2 hle12 => ?_,
      fun he7 hd2 => ?_, fun he8 hd3 => ?_, fun he9 hd4 => ?_⟩
  · by_cases hM0 : dM = 0
    · have := hN3 (by omega); omega
    · by_cases hN0 : dN = 0
      · have := hM3 (by omega); omega
      · have := hM1 (by omega); have := hN1 (by omega); omega
  · by_cases hM0 : dM = 0
    · have := hN3 (by omega); omega
    · by_cases hN0 : dN = 0
      · have := hM3 (by omega); omega
      · have := hM1 (by omega); have := hN1 (by omega); omega
  · by_cases hM0 : dM = 0
    · by_cases hd6 : 6 ≤ dN
      · have := hN6 hd6; omega
      · right; omega
    · by_cases hN0 : dN = 0
      · by_cases hd6 : 6 ≤ dM
        · have := hM6 hd6; omega
        · left; omega
      · have := hM1 (by omega); have := hN1 (by omega); omega
  · by_cases hM0 : dM = 0
    · have := hN6 (by omega); omega
    · by_cases hN0 : dN = 0
      · have := hM6 (by omega); omega
      · have := hM1 (by omega); have := hN1 (by omega); omega
  · by_cases hM0 : dM = 0
    · have := hN6 (by omega); omega
    · by_cases hN0 : dN = 0
      · have := hM6 (by omega); omega
      · have := hM1 (by omega); have := hN1 (by omega); omega
  · by_cases hM0 : dM = 0
    · have := hN6 (by omega); omega
    · by_cases hN0 : dN = 0
      · have := hM6 (by omega); omega
      · have := hM1 (by omega); have := hN1 (by omega); omega

private theorem split_excess_counts (a b m n sm sn p q deg e : ℕ)
    (hex : b + 1 ≤ a) (hpart : m + n = a) (h1 : sm + sn + 1 ≤ b + deg)
    (h2 : p + q + deg ≤ e)
    (hM1 : 1 ≤ m - sm → m - sm + 3 ≤ p)
    (hM3 : 3 ≤ m - sm → m - sm + 5 ≤ p)
    (hM6 : 6 ≤ m - sm → m - sm + 6 ≤ p)
    (hN1 : 1 ≤ n - sn → n - sn + 3 ≤ q)
    (hN3 : 3 ≤ n - sn → n - sn + 5 ≤ q)
    (hN6 : 6 ≤ n - sn → n - sn + 6 ≤ q) :
    (b + 4 ≤ a → deg ≤ 2 → 10 ≤ e) ∧
    (b + 5 ≤ a → deg ≤ 3 → 11 ≤ e) ∧
    (b + 6 ≤ a → deg ≤ 2 → e ≤ 12 → (sm + 5 ≤ m ∧ p ≤ 10) ∨ (sn + 5 ≤ n ∧ q ≤ 10)) ∧
    (b + 7 ≤ a → deg ≤ 2 → 14 ≤ e) ∧
    (b + 8 ≤ a → deg ≤ 3 → 15 ≤ e) ∧
    (b + 9 ≤ a → deg ≤ 4 → 16 ≤ e) := by
  obtain ⟨h4,h5,h6,h7,h8,h9⟩ := shat_split_arith (a-b) deg (m-sm) (n-sn) p q
    (by omega) hM1 hM3 hM6 hN1 hN3 hN6
  refine ⟨fun ha hd => (h4 (by omega) hd).trans h2,
    fun ha hd => (h5 (by omega) hd).trans h2, ?_,
    fun ha hd => (h7 (by omega) hd).trans h2,
    fun ha hd => (h8 (by omega) hd).trans h2,
    fun ha hd => (h9 (by omega) hd).trans h2⟩
  intro ha hd he
  rcases h6 (by omega) hd (h2.trans he) with h | h
  · left; omega
  · right; omega

private theorem shat_split_bounds [Fintype α] {A : Finset (Finset α)}
    (hac : IsAC A) (hv : A.vcDim ≤ 2) {x : α} (hxS1 : x ∈ shat1 A)
    (he1 : (shat1 A).card + 1 ≤ A.card)
    (hM2 : 2 ≤ (A.memberSubfamily x).card) (hN2 : 2 ≤ (A.nonMemberSubfamily x).card) :
    ((shat1 A).card + 4 ≤ A.card → ((shatteredPairs A).filter fun E => x ∈ E).card ≤ 2 →
      10 ≤ (shatteredPairs A).card) ∧
    ((shat1 A).card + 5 ≤ A.card → ((shatteredPairs A).filter fun E => x ∈ E).card ≤ 3 →
      11 ≤ (shatteredPairs A).card) ∧
    ((shat1 A).card + 6 ≤ A.card → ((shatteredPairs A).filter fun E => x ∈ E).card ≤ 2 →
      (shatteredPairs A).card ≤ 12 →
      ((shat1 (A.memberSubfamily x)).card + 5 ≤ (A.memberSubfamily x).card ∧
        (shatteredPairs (A.memberSubfamily x)).card ≤ 10) ∨
      ((shat1 (A.nonMemberSubfamily x)).card + 5 ≤ (A.nonMemberSubfamily x).card ∧
        (shatteredPairs (A.nonMemberSubfamily x)).card ≤ 10)) ∧
    ((shat1 A).card + 7 ≤ A.card → ((shatteredPairs A).filter fun E => x ∈ E).card ≤ 2 →
      14 ≤ (shatteredPairs A).card) ∧
    ((shat1 A).card + 8 ≤ A.card → ((shatteredPairs A).filter fun E => x ∈ E).card ≤ 3 →
      15 ≤ (shatteredPairs A).card) ∧
    ((shat1 A).card + 9 ≤ A.card → ((shatteredPairs A).filter fun E => x ∈ E).card ≤ 4 →
      16 ≤ (shatteredPairs A).card) := by
  have hs := shat_split_tsd hv x
  have hM := shat_excess_table (link_ac hac x) (member_vc_tsd hv x) hM2
  have hN := shat_excess_table (hac.subfamily (omit_sub A x)) (subfamily_vc hv (omit_sub A x)) hN2
  exact split_excess_counts A.card (shat1 A).card (A.memberSubfamily x).card
    (A.nonMemberSubfamily x).card (shat1 (A.memberSubfamily x)).card
    (shat1 (A.nonMemberSubfamily x)).card (shatteredPairs (A.memberSubfamily x)).card
    (shatteredPairs (A.nonMemberSubfamily x)).card
    ((shatteredPairs A).filter fun E => x ∈ E).card (shatteredPairs A).card
    he1 (card_memberSubfamily_add_card_nonMemberSubfamily x A) (hs.2 hxS1) hs.1
    hM.1 hM.2.2.1 hM.2.2.2.1 hN.1 hN.2.2.1 hN.2.2.2.1

/-- Universal `e ≥ 4, |shat A| = 9` rigidity: at least `5` vertices of `shat1 A` have
shattered degree `≥ 3`. -/
theorem vc2_excess_four_shat_nine_deg3 [Fintype α] {A : Finset (Finset α)}
    (hac : IsAC A) (hv : A.vcDim ≤ 2) (h2 : 2 ≤ A.card)
    (he4 : (shat1 A).card + 4 ≤ A.card) (hs9 : (shatteredPairs A).card = 9) :
    5 ≤ ((shat1 A).filter fun x => 3 ≤ ((shatteredPairs A).filter fun E => x ∈ E).card).card := by
  obtain ⟨A', hac', hv', h2', hs1', hsh', he', hcore⟩ :=
    vc2_shat_no_leaf_core (shat1 A).card hac hv rfl h2 (by omega)
  have hsh'_le9 : (shatteredPairs A').card ≤ 9 := (card_le_card hsh').trans (by omega)
  have hsh'_ge9 : 9 ≤ (shatteredPairs A').card := by
    have hch : Nat.choose 3 2 = 3 := by decide
    have := vc2_ac_quadratic_deficit 3 (by decide) (shat1 A').card hac' hv' rfl (by rw [hch]; omega); omega
  have hsh'_eq9 : (shatteredPairs A').card = 9 := by omega
  have hk5 : 5 ≤ (shat1 A').card := by
    by_contra! hlt
    have h1 := shat_le_choose_two_tsd A'
    have h2' : (shat1 A').card.choose 2 ≤ Nat.choose 4 2 := Nat.choose_le_choose 2 (by omega)
    have hch : Nat.choose 4 2 = 6 := by decide
    omega
  have hdeg3 : ∀ x ∈ shat1 A', 3 ≤ ((shatteredPairs A').filter fun E => x ∈ E).card := fun x hx => by
    by_contra! hlt
    obtain ⟨hM2, hN2⟩ := hcore x hx
    have h10 := (shat_split_bounds hac' hv' hx (by omega) hM2 hN2).1 (by omega) (by omega)
    omega
  have hsub : shat1 A' ⊆ (shat1 A).filter fun x => 3 ≤ ((shatteredPairs A).filter fun E => x ∈ E).card := fun x hx =>
    mem_filter.mpr ⟨hs1' hx, (hdeg3 x hx).trans (card_le_card (filter_subset_filter _ hsh'))⟩
  exact hk5.trans (card_le_card hsub)

/-- Universal `e ≥ 5, |shat A| = 10` rigidity: `shatteredPairs A = V.powersetCard 2` (`K_5`)
for some 5-subset `V ⊆ shat1 A`. -/
theorem vc2_excess_five_shat_ten_k5 [Fintype α] {A : Finset (Finset α)}
    (hac : IsAC A) (hv : A.vcDim ≤ 2) (h2 : 2 ≤ A.card)
    (he5 : (shat1 A).card + 5 ≤ A.card) (hs10 : (shatteredPairs A).card = 10) :
    ∃ V ⊆ shat1 A, V.card = 5 ∧ shatteredPairs A = V.powersetCard 2 := by
  obtain ⟨A', hac', hv', h2', hs1', hsh', he', hcore⟩ :=
    vc2_shat_no_leaf_core (shat1 A).card hac hv rfl h2 (by omega)
  have hsh'_le10 : (shatteredPairs A').card ≤ 10 := (card_le_card hsh').trans (by omega)
  have hsh'_ge10 : 10 ≤ (shatteredPairs A').card := by
    have hch : Nat.choose 3 2 = 3 := by decide
    have := vc2_ac_quadratic_deficit 3 (by decide) (shat1 A').card hac' hv' rfl (by rw [hch]; omega); omega
  have hsh'_eq10 : (shatteredPairs A').card = 10 := by omega
  have hdeg4 : ∀ x ∈ shat1 A', 4 ≤ ((shatteredPairs A').filter fun E => x ∈ E).card := fun x hx => by
    by_contra! hlt
    obtain ⟨hM2, hN2⟩ := hcore x hx
    have h11 := (shat_split_bounds hac' hv' hx (by omega) hM2 hN2).2.1 (by omega) (by omega)
    omega
  have hk_le5 : (shat1 A').card ≤ 5 := by
    have hsum := sum_shat_deg_tsd A'
    have hlb : 4 * (shat1 A').card ≤ ∑ x ∈ shat1 A', ((shatteredPairs A').filter fun E => x ∈ E).card := by
      calc 4 * (shat1 A').card = ∑ _x ∈ shat1 A', 4 := by rw [sum_const, smul_eq_mul, mul_comm]
        _ ≤ _ := sum_le_sum fun x hx => hdeg4 x hx
    omega
  have hk_ge5 : 5 ≤ (shat1 A').card := by
    by_contra! hlt
    have h1 := shat_le_choose_two_tsd A'
    have h2' : (shat1 A').card.choose 2 ≤ Nat.choose 4 2 := Nat.choose_le_choose 2 (by omega)
    have hch : Nat.choose 4 2 = 6 := by decide
    omega
  have hk5 : (shat1 A').card = 5 := by omega
  have hA'_eq : shatteredPairs A' = (shat1 A').powersetCard 2 :=
    eq_of_subset_of_card_le (fun E hE => mem_powersetCard.mpr ⟨pair_subset_shat1 hE, (mem_filter.mp hE).2⟩)
      (by rw [card_powersetCard, hk5, show Nat.choose 5 2 = 10 by decide]; omega)
  have hA_eq : shatteredPairs A = (shat1 A').powersetCard 2 :=
    (eq_of_subset_of_card_le hsh' (by omega)).symm.trans hA'_eq
  exact ⟨shat1 A', hs1', hk5, hA_eq⟩

/-- Universal `e ≥ 6, |shat A| = 12` rigidity: either `shatteredPairs A` contains `K_5`
(`V.powersetCard 2` for some 5-subset `V ⊆ shat1 A`), or at least `6` vertices of `shat1 A`
have shattered degree `≥ 3`. -/
theorem vc2_excess_six_shat_twelve_struct [Fintype α] {A : Finset (Finset α)}
    (hac : IsAC A) (hv : A.vcDim ≤ 2) (h2 : 2 ≤ A.card)
    (he6 : (shat1 A).card + 6 ≤ A.card) (hs12 : (shatteredPairs A).card = 12) :
    (∃ V ⊆ shat1 A, V.card = 5 ∧ V.powersetCard 2 ⊆ shatteredPairs A) ∨
    6 ≤ ((shat1 A).filter fun x => 3 ≤ ((shatteredPairs A).filter fun E => x ∈ E).card).card := by
  obtain ⟨A', hac', hv', h2', hs1', hsh', he', hcore⟩ :=
    vc2_shat_no_leaf_core (shat1 A).card hac hv rfl h2 (by omega)
  have hsh'_le12 : (shatteredPairs A').card ≤ 12 := (card_le_card hsh').trans (by omega)
  have hsh'_ge12 : 12 ≤ (shatteredPairs A').card := by
    have hch : Nat.choose 4 2 = 6 := by decide
    have := vc2_ac_quadratic_deficit 4 (by decide) (shat1 A').card hac' hv' rfl (by rw [hch]; omega); omega
  have hsh'_eq12 : (shatteredPairs A').card = 12 := by omega
  by_cases hall3 : ∀ x ∈ shat1 A', 3 ≤ ((shatteredPairs A').filter fun E => x ∈ E).card
  · right
    have hk6 : 6 ≤ (shat1 A').card := by
      by_contra! hlt
      have h1 := shat_le_choose_two_tsd A'
      have h2' : (shat1 A').card.choose 2 ≤ Nat.choose 5 2 := Nat.choose_le_choose 2 (by omega)
      have hch : Nat.choose 5 2 = 10 := by decide
      omega
    have hsub : shat1 A' ⊆ (shat1 A).filter fun x => 3 ≤ ((shatteredPairs A).filter fun E => x ∈ E).card := fun x hx =>
      mem_filter.mpr ⟨hs1' hx, (hall3 x hx).trans (card_le_card (filter_subset_filter _ hsh'))⟩
    exact hk6.trans (card_le_card hsub)
  · left
    push Not at hall3
    obtain ⟨x, hx, hlt3⟩ := hall3
    obtain ⟨hM2, hN2⟩ := hcore x hx
    rcases (shat_split_bounds hac' hv' hx (by omega) hM2 hN2).2.2.1 (by omega) (by omega) hsh'_le12 with ⟨hM5, hsM10⟩ | ⟨hN5, hsN10⟩
    · have hsM_ge10 : 10 ≤ (shatteredPairs (A'.memberSubfamily x)).card := by
        have hch : Nat.choose 3 2 = 3 := by decide
        have := vc2_ac_quadratic_deficit 3 (by decide) (shat1 (A'.memberSubfamily x)).card
          (link_ac hac' x) (member_vc_tsd hv' x) rfl (by rw [hch]; omega); omega
      obtain ⟨V, hVs, hV5, hVeq⟩ := vc2_excess_five_shat_ten_k5 (link_ac hac' x) (member_vc_tsd hv' x) hM2 hM5 (by omega)
      exact ⟨V, hVs.trans ((shat1_member_sub_tsd A' x).trans ((erase_subset _ _).trans hs1')), hV5,
        hVeq ▸ (shat_member_sub_tsd A' x).trans hsh'⟩
    · have hsN_ge10 : 10 ≤ (shatteredPairs (A'.nonMemberSubfamily x)).card := by
        have hch : Nat.choose 3 2 = 3 := by decide
        have := vc2_ac_quadratic_deficit 3 (by decide) (shat1 (A'.nonMemberSubfamily x)).card
          (hac'.subfamily (omit_sub A' x)) (subfamily_vc hv' (omit_sub A' x)) rfl (by rw [hch]; omega); omega
      obtain ⟨V, hVs, hV5, hVeq⟩ := vc2_excess_five_shat_ten_k5 (hac'.subfamily (omit_sub A' x))
        (subfamily_vc hv' (omit_sub A' x)) hN2 hN5 (by omega)
      exact ⟨V, hVs.trans ((shat1_nonmember_sub_tsd A' x).trans ((erase_subset _ _).trans hs1')), hV5,
        hVeq ▸ (shat_nonmember_sub_tsd A' x).trans hsh'⟩

/-- Universal `e ≥ 7, |shat A| = 13` rigidity: at least `6` vertices of `shat1 A` have
shattered degree `≥ 3`. -/
theorem vc2_excess_seven_shat_thirteen_deg3 [Fintype α] {A : Finset (Finset α)}
    (hac : IsAC A) (hv : A.vcDim ≤ 2) (h2 : 2 ≤ A.card)
    (he7 : (shat1 A).card + 7 ≤ A.card) (hs13 : (shatteredPairs A).card = 13) :
    6 ≤ ((shat1 A).filter fun x => 3 ≤ ((shatteredPairs A).filter fun E => x ∈ E).card).card := by
  obtain ⟨A', hac', hv', h2', hs1', hsh', he', hcore⟩ :=
    vc2_shat_no_leaf_core (shat1 A).card hac hv rfl h2 (by omega)
  have hsh'_le13 : (shatteredPairs A').card ≤ 13 := (card_le_card hsh').trans (by omega)
  have hsh'_ge13 : 13 ≤ (shatteredPairs A').card := by
    have hch : Nat.choose 4 2 = 6 := by decide
    have := vc2_ac_quadratic_deficit 4 (by decide) (shat1 A').card hac' hv' rfl (by rw [hch]; omega); omega
  have hsh'_eq13 : (shatteredPairs A').card = 13 := by omega
  have hk6 : 6 ≤ (shat1 A').card := by
    by_contra! hlt
    have h1 := shat_le_choose_two_tsd A'
    have h2' : (shat1 A').card.choose 2 ≤ Nat.choose 5 2 := Nat.choose_le_choose 2 (by omega)
    have hch : Nat.choose 5 2 = 10 := by decide
    omega
  have hdeg3 : ∀ x ∈ shat1 A', 3 ≤ ((shatteredPairs A').filter fun E => x ∈ E).card := fun x hx => by
    by_contra! hlt
    obtain ⟨hM2, hN2⟩ := hcore x hx
    have h14 := (shat_split_bounds hac' hv' hx (by omega) hM2 hN2).2.2.2.1 (by omega) (by omega)
    omega
  have hsub : shat1 A' ⊆ (shat1 A).filter fun x => 3 ≤ ((shatteredPairs A).filter fun E => x ∈ E).card := fun x hx =>
    mem_filter.mpr ⟨hs1' hx, (hdeg3 x hx).trans (card_le_card (filter_subset_filter _ hsh'))⟩
  exact hk6.trans (card_le_card hsub)

/-- Universal `e ≥ 8, |shat A| = 14` rigidity: at least `6` vertices of `shat1 A` have
shattered degree `≥ 4`. -/
theorem vc2_excess_eight_shat_fourteen_deg4 [Fintype α] {A : Finset (Finset α)}
    (hac : IsAC A) (hv : A.vcDim ≤ 2) (h2 : 2 ≤ A.card)
    (he8 : (shat1 A).card + 8 ≤ A.card) (hs14 : (shatteredPairs A).card = 14) :
    6 ≤ ((shat1 A).filter fun x => 4 ≤ ((shatteredPairs A).filter fun E => x ∈ E).card).card := by
  obtain ⟨A', hac', hv', h2', hs1', hsh', he', hcore⟩ :=
    vc2_shat_no_leaf_core (shat1 A).card hac hv rfl h2 (by omega)
  have hsh'_le14 : (shatteredPairs A').card ≤ 14 := (card_le_card hsh').trans (by omega)
  have hsh'_ge14 : 14 ≤ (shatteredPairs A').card := by
    have hch : Nat.choose 4 2 = 6 := by decide
    have := vc2_ac_quadratic_deficit 4 (by decide) (shat1 A').card hac' hv' rfl (by rw [hch]; omega); omega
  have hsh'_eq14 : (shatteredPairs A').card = 14 := by omega
  have hk6 : 6 ≤ (shat1 A').card := by
    by_contra! hlt
    have h1 := shat_le_choose_two_tsd A'
    have h2' : (shat1 A').card.choose 2 ≤ Nat.choose 5 2 := Nat.choose_le_choose 2 (by omega)
    have hch : Nat.choose 5 2 = 10 := by decide
    omega
  have hdeg4 : ∀ x ∈ shat1 A', 4 ≤ ((shatteredPairs A').filter fun E => x ∈ E).card := fun x hx => by
    by_contra! hlt
    obtain ⟨hM2, hN2⟩ := hcore x hx
    have h15 := (shat_split_bounds hac' hv' hx (by omega) hM2 hN2).2.2.2.2.1 (by omega) (by omega)
    omega
  have hsub : shat1 A' ⊆ (shat1 A).filter fun x => 4 ≤ ((shatteredPairs A).filter fun E => x ∈ E).card := fun x hx =>
    mem_filter.mpr ⟨hs1' hx, (hdeg4 x hx).trans (card_le_card (filter_subset_filter _ hsh'))⟩
  exact hk6.trans (card_le_card hsub)

/-- Universal `e ≥ 9, |shat A| = 15` rigidity: `shatteredPairs A = V.powersetCard 2` (`K_6`)
for some 6-subset `V ⊆ shat1 A`. -/
theorem vc2_excess_nine_shat_fifteen_k6 [Fintype α] {A : Finset (Finset α)}
    (hac : IsAC A) (hv : A.vcDim ≤ 2) (h2 : 2 ≤ A.card)
    (he9 : (shat1 A).card + 9 ≤ A.card) (hs15 : (shatteredPairs A).card = 15) :
    ∃ V ⊆ shat1 A, V.card = 6 ∧ shatteredPairs A = V.powersetCard 2 := by
  obtain ⟨A', hac', hv', h2', hs1', hsh', he', hcore⟩ :=
    vc2_shat_no_leaf_core (shat1 A).card hac hv rfl h2 (by omega)
  have hsh'_le15 : (shatteredPairs A').card ≤ 15 := (card_le_card hsh').trans (by omega)
  have hsh'_ge15 : 15 ≤ (shatteredPairs A').card := by
    have hch : Nat.choose 4 2 = 6 := by decide
    have := vc2_ac_quadratic_deficit 4 (by decide) (shat1 A').card hac' hv' rfl (by rw [hch]; omega); omega
  have hsh'_eq15 : (shatteredPairs A').card = 15 := by omega
  have hdeg5 : ∀ x ∈ shat1 A', 5 ≤ ((shatteredPairs A').filter fun E => x ∈ E).card := fun x hx => by
    by_contra! hlt
    obtain ⟨hM2, hN2⟩ := hcore x hx
    have h16 := (shat_split_bounds hac' hv' hx (by omega) hM2 hN2).2.2.2.2.2 (by omega) (by omega)
    omega
  have hk_le6 : (shat1 A').card ≤ 6 := by
    have hsum := sum_shat_deg_tsd A'
    have hlb : 5 * (shat1 A').card ≤ ∑ x ∈ shat1 A', ((shatteredPairs A').filter fun E => x ∈ E).card := by
      calc 5 * (shat1 A').card = ∑ _x ∈ shat1 A', 5 := by rw [sum_const, smul_eq_mul, mul_comm]
        _ ≤ _ := sum_le_sum fun x hx => hdeg5 x hx
    omega
  have hk_ge6 : 6 ≤ (shat1 A').card := by
    by_contra! hlt
    have h1 := shat_le_choose_two_tsd A'
    have h2' : (shat1 A').card.choose 2 ≤ Nat.choose 5 2 := Nat.choose_le_choose 2 (by omega)
    have hch : Nat.choose 5 2 = 10 := by decide
    omega
  have hk6 : (shat1 A').card = 6 := by omega
  have hA'_eq : shatteredPairs A' = (shat1 A').powersetCard 2 :=
    eq_of_subset_of_card_le (fun E hE => mem_powersetCard.mpr ⟨pair_subset_shat1 hE, (mem_filter.mp hE).2⟩)
      (by rw [card_powersetCard, hk6, show Nat.choose 6 2 = 15 by decide]; omega)
  have hA_eq : shatteredPairs A = (shat1 A').powersetCard 2 :=
    (eq_of_subset_of_card_le hsh' (by omega)).symm.trans hA'_eq
  exact ⟨shat1 A', hs1', hk6, hA_eq⟩

end VCShadow.Sections

#print axioms VCShadow.Sections.vc2_shat_no_leaf_core
#print axioms VCShadow.Sections.vc2_excess_four_shat_nine_deg3
#print axioms VCShadow.Sections.vc2_excess_five_shat_ten_k5
#print axioms VCShadow.Sections.vc2_excess_six_shat_twelve_struct
#print axioms VCShadow.Sections.vc2_excess_seven_shat_thirteen_deg3
#print axioms VCShadow.Sections.vc2_excess_eight_shat_fourteen_deg4
#print axioms VCShadow.Sections.vc2_excess_nine_shat_fifteen_k6
