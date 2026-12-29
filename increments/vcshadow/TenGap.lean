import NineClassify
import VC1Shadow

/-!
# Gap-one pair shadow completeness on at most ten used points

Combining `NineClassify.nine_gap_one_classify`, `QuadraticDeficit.vc2_ac_quadratic_deficit`,
`UniversalDeficit`, and `VC1Shadow.vc1_large2_shadow_ge_double`, we prove `ten_complete`:
every VC-2 antichain `F` with `Large 2 F` (`3 ≤ |A|`), `(shadow 2 F).card ≤ F.card + 1`,
and `(usedPoints F).card ≤ 10` has complete pair shadow on `usedPoints F`.

Key ingredients:
1. (`exists_min_deg_le_two`, `shat_le_one_shadow_floors`) Min-degree leaf stripping and
   `deg_shat = 0` leaf/co-leaf dichotomy yield exact shadow floors for `|shatteredPairs C| ≤ 1`
   at sizes `|C| ∈ {6, 7, 8}`, as well as `13 ≤ |shadow 2 C|` for `|C| = 8, |shat| ≤ 2`
   and `|C| = 9, |shat| ≤ 4` on `≤ 8` points.
2. (`six_pt_near_zero_shat`, `four_pt_five_ac_c4`) Structural characterization of the tight
   endpoint links (`|A| ∈ {10, 11}` on `≤ 6` points with `|shat A| = |A| - 1`, and `|B| = 5`
   on 4 points whose shattered pairs form a triangle-free `C_4`).
3. (`eight_one_shat_leaf_deg`, `vc1_k5_union_kill`) Leaf-degree counting rules out all
   `(|C|, |shat C|) = (8, 1)` tight configurations (`e_A ∈ {4, 5}, e_B = 1`), and the
   VC-1 chain obstruction on `V_A' \ V_B` rules out the tight `K_5 ⊔ K_4` and `K_5 ⊔ C_4`
   configurations (`e_A = 5, e_B ∈ {1, 2}`).
-/
namespace VCShadow.Sections
open Finset
variable {α : Type*} [DecidableEq α]

private theorem member_vc_t {A : Finset (Finset α)} {d : ℕ} (hv : A.vcDim ≤ d) (x : α) :
    (A.memberSubfamily x).vcDim ≤ d :=
  subfamily_vc (project_vc hv x) fun _ hS =>
    mem_project.mpr ⟨(mem_memberSubfamily.mp hS).2, Or.inr (mem_memberSubfamily.mp hS).1⟩

private theorem member_used_sub_erase_t (A : Finset (Finset α)) (x : α) :
    usedPoints (A.memberSubfamily x) ⊆ (usedPoints A).erase x := fun i hi => by
  obtain ⟨S, hS, hiS⟩ := mem_used.mp hi
  obtain ⟨hxSA, hnxS⟩ := mem_memberSubfamily.mp hS
  exact mem_erase.mpr ⟨fun e => hnxS (e ▸ hiS), in_used hxSA (mem_insert_of_mem hiS)⟩

private theorem shatteredPairs_mono [Fintype α] {F G : Finset (Finset α)} (h : F ⊆ G) :
    shatteredPairs F ⊆ shatteredPairs G := fun E hE => by
  obtain ⟨hsh, hEc⟩ := mem_filter.mp hE
  refine mem_filter.mpr ⟨mem_shatterer.mpr fun S hSE => ?_, hEc⟩
  obtain ⟨A, hAF, hEq⟩ := mem_shatterer.mp hsh hSE
  exact ⟨A, h hAF, hEq⟩

private theorem vc1_of_shat_zero [Fintype α] {C : Finset (Finset α)}
    (h0 : (shatteredPairs C).card = 0) : C.vcDim ≤ 1 := by
  refine vc_iff.mpr fun E hE => ?_
  by_contra! h2
  obtain ⟨P, hPE, hPc2⟩ := exists_subset_card_eq h2
  have hPsh : C.Shatters P := fun S hSP => by
    obtain ⟨A, hAC, hEq⟩ := hE (hSP.trans hPE)
    refine ⟨A, hAC, ?_⟩
    ext i; simp only [mem_inter]
    constructor
    · rintro ⟨hiP, hiA⟩
      have : i ∈ E ∩ A := mem_inter.mpr ⟨hPE hiP, hiA⟩
      rwa [hEq] at this
    · intro hiS
      have : i ∈ E ∩ A := hEq.symm ▸ hiS
      exact ⟨hSP hiS, (mem_inter.mp this).2⟩
  have hP_in : P ∈ shatteredPairs C := mem_filter.mpr ⟨mem_shatterer.mpr hPsh, hPc2⟩
  have := card_pos.mpr ⟨P, hP_in⟩
  omega

private theorem sum_deg_shadow_t (C : Finset (Finset α)) :
    ∑ y ∈ usedPoints C, (nbr y C).card = 2 * (shadow 2 C).card := by
  let U := usedPoints C
  have hsub : ∀ E ∈ shadow 2 C, E ⊆ U := fun E hE => by
    obtain ⟨_, A, hA, hEA⟩ := mem_shadow.mp hE; exact hEA.trans (in_used hA)
  calc ∑ y ∈ U, (nbr y C).card
      = ∑ y ∈ U, ((shadow 2 C).filter fun E => y ∈ E).card := by
        refine sum_congr rfl fun y _ => ?_
        have hi : Set.InjOn (fun i => ({y, i} : Finset α)) (nbr y C) := by
          intro i hi j _ he
          have hiy := (mem_nbr.mp hi).1
          have h1 : i ∈ ({y, j} : Finset α) := by dsimp only at he; rw [← he]; exact mem_insert_of_mem (mem_singleton_self _)
          exact mem_singleton.mp ((mem_insert.mp h1).resolve_left hiy)
        rw [← card_image_of_injOn hi]
        congr 1; ext E; simp only [mem_image, mem_filter]
        constructor
        · rintro ⟨i, hi, rfl⟩
          obtain ⟨hiy, A, hAC, hyA, hiA⟩ := mem_nbr.mp hi
          exact ⟨mem_shadow.mpr ⟨card_pair hiy.symm, A, hAC,
            insert_subset_iff.mpr ⟨hyA, singleton_subset_iff.mpr hiA⟩⟩, mem_insert_self _ _⟩
        · rintro ⟨hE, hyE⟩
          obtain ⟨hEc, A, hAC, hEA⟩ := mem_shadow.mp hE
          obtain ⟨i, hiEq⟩ := card_eq_one.mp (show (E.erase y).card = 1 by
            have := card_erase_add_one hyE; omega)
          have him : i ∈ E.erase y := hiEq ▸ mem_singleton_self i
          have hiy : i ≠ y := (mem_erase.mp him).1
          have hiE : i ∈ E := mem_of_mem_erase him
          exact ⟨i, mem_nbr.mpr ⟨hiy, A, hAC, hEA hyE, hEA hiE⟩, by rw [← insert_erase hyE, hiEq]⟩
    _ = ∑ E ∈ shadow 2 C, (U.filter fun y => y ∈ E).card :=
        sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow _
    _ = ∑ E ∈ shadow 2 C, 2 := sum_congr rfl fun E hE => by
        rw [filter_mem_eq_inter, inter_eq_right.mpr (hsub E hE), (mem_shadow.mp hE).1]
    _ = 2 * (shadow 2 C).card := by rw [sum_const, smul_eq_mul, mul_comm]

private theorem sum_deg_shat1_t (A : Finset (Finset α)) :
    ∑ x ∈ shat1 A, (((shat1 A).erase x).filter fun i => ({x, i} : Finset α) ∈ shatteredPairs A).card =
      2 * (shatteredPairs A).card := by
  let S1 := shat1 A
  have hsub : ∀ E ∈ shatteredPairs A, E ⊆ S1 := fun E hE => pair_subset_shat1 hE
  calc ∑ x ∈ S1, ((S1.erase x).filter fun i => ({x, i} : Finset α) ∈ shatteredPairs A).card
      = ∑ x ∈ S1, ((shatteredPairs A).filter fun E => x ∈ E).card := by
        refine sum_congr rfl fun x _ => ?_
        have hi : Set.InjOn (fun i => ({x, i} : Finset α))
            ((S1.erase x).filter fun i => ({x, i} : Finset α) ∈ shatteredPairs A) := by
          intro i hi j _ he
          have hne := (mem_erase.mp (mem_filter.mp hi).1).1
          have hm : i ∈ ({x, j} : Finset α) := by dsimp only at he; rw [← he]; exact mem_insert_of_mem (mem_singleton_self _)
          exact mem_singleton.mp ((mem_insert.mp hm).resolve_left hne)
        rw [← card_image_of_injOn hi]
        congr 1; ext E; simp only [mem_image, mem_filter, mem_erase]
        constructor
        · rintro ⟨i, ⟨_, hE⟩, rfl⟩; exact ⟨hE, mem_insert_self _ _⟩
        · rintro ⟨hE, hxE⟩
          obtain ⟨i, hiEq⟩ := card_eq_one.mp (show (E.erase x).card = 1 by
            have := card_erase_add_one hxE; have := (mem_filter.mp hE).2; omega)
          have hmem : i ∈ E.erase x := hiEq ▸ mem_singleton_self i
          have hix : i ≠ x := (mem_erase.mp hmem).1
          have hiE : i ∈ E := mem_of_mem_erase hmem
          have hEq : ({x, i} : Finset α) = E := by rw [← insert_erase hxE, hiEq]
          exact ⟨i, ⟨⟨hix, hsub E hE hiE⟩, hEq ▸ hE⟩, hEq⟩
    _ = ∑ E ∈ shatteredPairs A, (S1.filter fun x => x ∈ E).card :=
        sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow _
    _ = ∑ E ∈ shatteredPairs A, 2 := sum_congr rfl fun E hE => by
        rw [filter_mem_eq_inter, inter_eq_right.mpr (hsub E hE), (mem_filter.mp hE).2]
    _ = 2 * (shatteredPairs A).card := by rw [sum_const, smul_eq_mul, mul_comm]

private theorem split_shat1_t {A : Finset (Finset α)} (hv : A.vcDim ≤ 2)
    {x : α} (hx : x ∈ shat1 A) :
    let M := A.memberSubfamily x
    let N := A.nonMemberSubfamily x
    let S1 := shat1 A
    let dx := ((S1.erase x).filter fun i => ({x, i} : Finset α) ∈ shatteredPairs A).card
    shat1 M ⊆ S1.erase x ∧ shat1 N ⊆ S1.erase x ∧
    (shat1 M).card + (shat1 N).card ≤ (S1.erase x).card + dx ∧
    (shatteredPairs M).card + (shatteredPairs N).card + dx ≤ (shatteredPairs A).card ∧
    M.card + N.card = A.card ∧ 1 ≤ M.card ∧ 1 ≤ N.card ∧
    (M.card = 1 → dx = 0) ∧ (N.card = 1 → dx = 0) := by
  intro M N S1 dx
  have hM_sub : shat1 M ⊆ S1.erase x := fun y hy => by
    have hsh := mem_shat1.mp hy
    have hynx : y ≠ x := fun e => by
      subst e
      obtain ⟨B, hBM, hEq⟩ := hsh (Subset.rfl : ({y} : Finset α) ⊆ {y})
      exact (mem_memberSubfamily.mp hBM).2 (mem_inter.mp (hEq.symm ▸ mem_singleton_self y)).2
    refine mem_erase.mpr ⟨hynx, mem_shat1.mpr fun S hS => ?_⟩
    obtain ⟨B, hBM, hEq⟩ := hsh hS
    refine ⟨insert x B, (mem_memberSubfamily.mp hBM).1, ?_⟩
    rw [← hEq]; ext z; simp only [mem_inter, mem_insert, mem_singleton]
    exact ⟨fun ⟨hzy, hz⟩ => ⟨hzy, hz.resolve_left (fun h => hynx (hzy.symm.trans h))⟩,
      fun ⟨hzy, hz⟩ => ⟨hzy, Or.inr hz⟩⟩
  have hN_sub : shat1 N ⊆ S1.erase x := fun y hy => by
    have hsh := mem_shat1.mp hy
    have hynx : y ≠ x := fun e => by
      subst e
      obtain ⟨B, hBN, hEq⟩ := hsh (Subset.rfl : ({y} : Finset α) ⊆ {y})
      exact (mem_nonMemberSubfamily.mp hBN).2 (mem_inter.mp (hEq.symm ▸ mem_singleton_self y)).2
    exact mem_erase.mpr ⟨hynx, mem_shat1.mpr fun S hS => by
      obtain ⟨B, hBN, hEq⟩ := hsh hS
      exact ⟨B, (mem_nonMemberSubfamily.mp hBN).1, hEq⟩⟩
  have hinter_sub : shat1 M ∩ shat1 N ⊆ (S1.erase x).filter fun i => ({x, i} : Finset α) ∈ shatteredPairs A := by
    intro y hy
    obtain ⟨hyM, hyN⟩ := mem_inter.mp hy
    have hyer := hM_sub hyM
    have hynx : y ≠ x := (mem_erase.mp hyer).1
    refine mem_filter.mpr ⟨hyer, mem_filter.mpr ⟨mem_shatterer.mpr fun S hS => ?_, card_pair hynx.symm⟩⟩
    by_cases hxS : x ∈ S
    · obtain ⟨B, hBM, hEq⟩ := mem_shat1.mp hyM (show S.erase x ⊆ {y} from fun z hz => by
        rcases mem_insert.mp (hS (mem_of_mem_erase hz)) with rfl | h'
        · exact ((mem_erase.mp hz).1 rfl).elim
        · exact h')
      refine ⟨insert x B, (mem_memberSubfamily.mp hBM).1, ?_⟩
      ext z; simp only [mem_inter, mem_insert, mem_singleton]
      constructor
      · rintro ⟨rfl | rfl, hz⟩
        · exact hxS
        · have : z ∈ ({z} : Finset α) ∩ B := mem_inter.mpr ⟨mem_singleton_self _, hz.resolve_left hynx⟩
          rw [hEq] at this; exact mem_of_mem_erase this
      · intro hzS
        by_cases hzx : z = x
        · exact ⟨Or.inl hzx, Or.inl hzx⟩
        · have hzy : z = y := mem_singleton.mp ((mem_insert.mp (hS hzS)).resolve_left hzx)
          have hzm : z ∈ S.erase x := mem_erase.mpr ⟨hzx, hzS⟩
          rw [← hEq] at hzm
          exact ⟨Or.inr hzy, Or.inr (mem_inter.mp hzm).2⟩
    · obtain ⟨B, hBN, hEq⟩ := mem_shat1.mp hyN (show S ⊆ {y} from fun z hz =>
        (mem_insert.mp (hS hz)).resolve_left (fun h => hxS (h ▸ hz)))
      refine ⟨B, (mem_nonMemberSubfamily.mp hBN).1, ?_⟩
      ext z; simp only [mem_inter, mem_insert, mem_singleton]
      constructor
      · rintro ⟨rfl | rfl, hzB⟩
        · exact ((mem_nonMemberSubfamily.mp hBN).2 hzB).elim
        · have : z ∈ ({z} : Finset α) ∩ B := mem_inter.mpr ⟨mem_singleton_self _, hzB⟩
          rwa [hEq] at this
      · intro hzS
        have hzx : z ≠ x := fun h => hxS (h ▸ hzS)
        have hzy : z = y := mem_singleton.mp ((mem_insert.mp (hS hzS)).resolve_left hzx)
        rw [← hEq] at hzS
        exact ⟨Or.inr hzy, (mem_inter.mp hzS).2⟩
  have hs1_sum : (shat1 M).card + (shat1 N).card ≤ (S1.erase x).card + dx := by
    have h1 := card_union_add_card_inter (shat1 M) (shat1 N)
    have h2 := card_le_card (union_subset hM_sub hN_sub)
    have h3 := card_le_card hinter_sub
    omega
  let xpairs := ((S1.erase x).filter fun i => ({x, i} : Finset α) ∈ shatteredPairs A).image
    fun i => ({x, i} : Finset α)
  have hxp_card : xpairs.card = dx := card_image_of_injOn fun i hi j _ he => by
    have hne := (mem_erase.mp (mem_filter.mp hi).1).1
    have h1 : i ∈ ({x, j} : Finset α) := by rw [← he]; exact mem_insert_of_mem (mem_singleton_self _)
    exact mem_singleton.mp ((mem_insert.mp h1).resolve_left hne)
  have hM_sh : shatteredPairs M ⊆ shatteredPairs A := fun E hE => by
    obtain ⟨hsh, hEc⟩ := mem_filter.mp hE
    have hnxE : x ∉ E := fun hxE => by
      obtain ⟨B, hBM, hEB⟩ := (mem_shatterer.mp hsh).exists_superset
      exact (mem_memberSubfamily.mp hBM).2 (hEB hxE)
    refine mem_filter.mpr ⟨mem_shatterer.mpr fun S hSE => ?_, hEc⟩
    obtain ⟨B, hBM, hEq⟩ := mem_shatterer.mp hsh hSE
    refine ⟨insert x B, (mem_memberSubfamily.mp hBM).1, ?_⟩
    rw [← hEq]; ext z; simp only [mem_inter, mem_insert]
    exact ⟨fun ⟨hzE, hz⟩ => ⟨hzE, hz.resolve_left (fun h => hnxE (h ▸ hzE))⟩,
      fun ⟨hzE, hz⟩ => ⟨hzE, Or.inr hz⟩⟩
  have hN_sh : shatteredPairs N ⊆ shatteredPairs A := fun E hE => by
    obtain ⟨hsh, hEc⟩ := mem_filter.mp hE
    refine mem_filter.mpr ⟨mem_shatterer.mpr fun S hSE => ?_, hEc⟩
    obtain ⟨B, hBN, hEq⟩ := mem_shatterer.mp hsh hSE
    exact ⟨B, (mem_nonMemberSubfamily.mp hBN).1, hEq⟩
  have hxp_sub : xpairs ⊆ shatteredPairs A := fun E hE => by
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hE; exact (mem_filter.mp hi).2
  have hdisj_MN : Disjoint (shatteredPairs M) (shatteredPairs N) :=
    disjoint_left.mpr fun E h1 h2 =>
      no_common_trace hv (mem_filter.mp h1).2 (mem_shatterer.mp (mem_filter.mp h1).1)
        (mem_shatterer.mp (mem_filter.mp h2).1)
  have hdisj_xp : Disjoint (shatteredPairs M ∪ shatteredPairs N) xpairs :=
    disjoint_left.mpr fun E h1 h2 => by
      obtain ⟨i, _, rfl⟩ := mem_image.mp h2
      rcases mem_union.mp h1 with hM | hN
      · obtain ⟨B, hBM, hEB⟩ := (mem_shatterer.mp (mem_filter.mp hM).1).exists_superset
        exact (mem_memberSubfamily.mp hBM).2 (hEB (mem_insert_self _ _))
      · obtain ⟨B, hBN, hEB⟩ := (mem_shatterer.mp (mem_filter.mp hN).1).exists_superset
        exact (mem_nonMemberSubfamily.mp hBN).2 (hEB (mem_insert_self _ _))
  have hsh_sum : (shatteredPairs M).card + (shatteredPairs N).card + dx ≤ (shatteredPairs A).card := by
    have hu := card_le_card (union_subset (union_subset hM_sh hN_sh) hxp_sub)
    rw [card_union_of_disjoint hdisj_xp, card_union_of_disjoint hdisj_MN, hxp_card] at hu
    exact hu
  have hpart : M.card + N.card = A.card := card_memberSubfamily_add_card_nonMemberSubfamily x A
  have hMpos : 1 ≤ M.card := by
    obtain ⟨B, hBA, hEq⟩ := mem_shat1.mp hx (Subset.rfl : ({x} : Finset α) ⊆ {x})
    have hxB : x ∈ B := (mem_inter.mp (hEq.symm ▸ mem_singleton_self x)).2
    exact card_pos.mpr ⟨B.erase x, mem_memberSubfamily.mpr ⟨by rwa [insert_erase hxB], notMem_erase x B⟩⟩
  have hNpos : 1 ≤ N.card := by
    obtain ⟨B, hBA, hEq⟩ := mem_shat1.mp hx (empty_subset {x})
    have hnxB : x ∉ B := fun hxB => notMem_empty x (hEq ▸ mem_inter.mpr ⟨mem_singleton_self x, hxB⟩)
    exact card_pos.mpr ⟨B, mem_nonMemberSubfamily.mpr ⟨hBA, hnxB⟩⟩
  have hM1dx : M.card = 1 → dx = 0 := fun hM1 => by
    obtain ⟨B0, hB0⟩ := card_eq_one.mp hM1
    refine card_eq_zero.mpr (eq_empty_iff_forall_notMem.mpr fun i hi => ?_)
    have hsh := mem_shatterer.mp (mem_filter.mp (mem_filter.mp hi).2).1
    have hix : i ≠ x := (mem_erase.mp (mem_filter.mp hi).1).1
    obtain ⟨A1, hA1, hEq1⟩ := hsh (show ({x} : Finset α) ⊆ {x, i} from singleton_subset_iff.mpr (mem_insert_self _ _))
    obtain ⟨A2, hA2, hEq2⟩ := hsh (Subset.rfl : ({x, i} : Finset α) ⊆ {x, i})
    have hx1 : x ∈ A1 := (mem_inter.mp (hEq1.symm ▸ mem_singleton_self x)).2
    have hni1 : i ∉ A1 := fun hi1 => hix (mem_singleton.mp (hEq1 ▸ mem_inter.mpr ⟨mem_insert_of_mem (mem_singleton_self _), hi1⟩))
    have hx2 : x ∈ A2 := (mem_inter.mp (hEq2.symm ▸ mem_insert_self _ _)).2
    have hi2 : i ∈ A2 := (mem_inter.mp (hEq2.symm ▸ mem_insert_of_mem (mem_singleton_self _))).2
    have hm1 : A1.erase x ∈ M := mem_memberSubfamily.mpr ⟨by rwa [insert_erase hx1], notMem_erase x A1⟩
    have hm2 : A2.erase x ∈ M := mem_memberSubfamily.mpr ⟨by rwa [insert_erase hx2], notMem_erase x A2⟩
    rw [hB0, mem_singleton] at hm1 hm2
    exact hni1 (mem_of_mem_erase (hm1.trans hm2.symm ▸ mem_erase.mpr ⟨hix, hi2⟩))
  have hN1dx : N.card = 1 → dx = 0 := fun hN1 => by
    obtain ⟨B0, hB0⟩ := card_eq_one.mp hN1
    refine card_eq_zero.mpr (eq_empty_iff_forall_notMem.mpr fun i hi => ?_)
    have hsh := mem_shatterer.mp (mem_filter.mp (mem_filter.mp hi).2).1
    have hix : i ≠ x := (mem_erase.mp (mem_filter.mp hi).1).1
    obtain ⟨A1, hA1, hEq1⟩ := hsh (empty_subset ({x, i} : Finset α))
    obtain ⟨A2, hA2, hEq2⟩ := hsh (show ({i} : Finset α) ⊆ {x, i} from singleton_subset_iff.mpr (mem_insert_of_mem (mem_singleton_self _)))
    have hnx1 : x ∉ A1 := fun hx1 => notMem_empty x (hEq1 ▸ mem_inter.mpr ⟨mem_insert_self _ _, hx1⟩)
    have hni1 : i ∉ A1 := fun hi1 => notMem_empty i (hEq1 ▸ mem_inter.mpr ⟨mem_insert_of_mem (mem_singleton_self _), hi1⟩)
    have hnx2 : x ∉ A2 := fun hx2 => hix.symm (mem_singleton.mp (hEq2 ▸ mem_inter.mpr ⟨mem_insert_self _ _, hx2⟩))
    have hi2 : i ∈ A2 := (mem_inter.mp (hEq2.symm ▸ mem_singleton_self i)).2
    have hn1 : A1 ∈ N := mem_nonMemberSubfamily.mpr ⟨hA1, hnx1⟩
    have hn2 : A2 ∈ N := mem_nonMemberSubfamily.mpr ⟨hA2, hnx2⟩
    rw [hB0, mem_singleton] at hn1 hn2
    exact hni1 (hn1.trans hn2.symm ▸ hi2)
  exact ⟨hM_sub, hN_sub, hs1_sum, hsh_sum, hpart, hMpos, hNpos, hM1dx, hN1dx⟩

/-- Helper: splitting `shadow 2 C` at any `x`: stars at `x` plus pairs avoiding `x`. -/
private theorem shadow_two_split_t (C : Finset (Finset α)) (x : α) :
    (nbr x C).card + (shadow 2 (C.memberSubfamily x) ∪ shadow 2 (C.nonMemberSubfamily x)).card ≤
      (shadow 2 C).card := by
  let stars := (nbr x C).image fun y => ({x, y} : Finset α)
  have hstars_sub : stars ⊆ shadow 2 C := fun E hE => by
    obtain ⟨y, hy, rfl⟩ := mem_image.mp hE
    obtain ⟨hyx, A, hAC, hxA, hyA⟩ := mem_nbr.mp hy
    exact mem_shadow.mpr ⟨card_pair hyx.symm, A, hAC,
      insert_subset_iff.mpr ⟨hxA, singleton_subset_iff.mpr hyA⟩⟩
  have hstars_card : stars.card = (nbr x C).card :=
    card_image_of_injOn fun y1 hy1 y2 _ he => by
      have h1 : y1 ∈ ({x, y2} : Finset α) := by rw [← he]; exact mem_insert_of_mem (mem_singleton_self _)
      exact mem_singleton.mp ((mem_insert.mp h1).resolve_left (mem_nbr.mp hy1).1)
  have hrest_sub : shadow 2 (C.memberSubfamily x) ∪ shadow 2 (C.nonMemberSubfamily x) ⊆ shadow 2 C :=
    union_subset
      (fun E hE => by
        obtain ⟨hEc, S, hS, hES⟩ := mem_shadow.mp hE
        exact mem_shadow.mpr ⟨hEc, insert x S, (mem_memberSubfamily.mp hS).1, hES.trans (subset_insert x S)⟩)
      (shadow_mono (omit_sub C x))
  have hdisj : Disjoint stars (shadow 2 (C.memberSubfamily x) ∪ shadow 2 (C.nonMemberSubfamily x)) :=
    disjoint_left.mpr fun E h1 h2 => by
      obtain ⟨_, _, rfl⟩ := mem_image.mp h1
      rcases mem_union.mp h2 with hM | hN
      · obtain ⟨_, S, hS, hES⟩ := mem_shadow.mp hM
        exact (mem_memberSubfamily.mp hS).2 (hES (mem_insert_self _ _))
      · obtain ⟨_, A, hA, hEA⟩ := mem_shadow.mp hN
        exact (mem_nonMemberSubfamily.mp hA).2 (hEA (mem_insert_self _ _))
  have hu := card_le_card (union_subset hstars_sub hrest_sub)
  rwa [card_union_of_disjoint hdisj, hstars_card] at hu

/-- Min-degree leaf stripping: if `Large 2 C` and `2 * |shadow 2 C| < 3 * |usedPoints C|`,
some `y ∈ usedPoints C` has `(nbr y C).card = 2` and `(C.memberSubfamily y).card = 1`. -/
private theorem exists_min_deg_le_two {C : Finset (Finset α)} (hl : Large 2 C)
    (hlt : 2 * (shadow 2 C).card < 3 * (usedPoints C).card) :
    ∃ y ∈ usedPoints C, (nbr y C).card = 2 ∧ (C.memberSubfamily y).card = 1 := by
  have hex : ∃ y ∈ usedPoints C, (nbr y C).card ≤ 2 := by
    by_contra! hall
    have hsum : 3 * (usedPoints C).card ≤ ∑ y ∈ usedPoints C, (nbr y C).card := by
      calc 3 * (usedPoints C).card = ∑ _y ∈ usedPoints C, 3 := by rw [sum_const, smul_eq_mul, mul_comm]
        _ ≤ ∑ y ∈ usedPoints C, (nbr y C).card := sum_le_sum fun y hy => hall y hy
    rw [sum_deg_shadow_t] at hsum; omega
  obtain ⟨y, hyU, hdy2⟩ := hex
  obtain ⟨A0, hA0C, hyA0⟩ := mem_used.mp hyU
  have hA03 : 3 ≤ A0.card := hl A0 hA0C
  have hsub0 : A0.erase y ⊆ nbr y C := fun i hi =>
    mem_nbr.mpr ⟨(mem_erase.mp hi).1, A0, hA0C, hyA0, mem_of_mem_erase hi⟩
  have hAer2 : 2 ≤ (A0.erase y).card := by have := card_erase_add_one hyA0; omega
  have hdy_eq : (nbr y C).card = 2 := le_antisymm hdy2 (hAer2.trans (card_le_card hsub0))
  have hMsub : C.memberSubfamily y ⊆ {nbr y C} := fun S hS => by
    obtain ⟨hySC, hnyS⟩ := mem_memberSubfamily.mp hS
    have hS2 : 2 ≤ S.card := by have := hl (insert y S) hySC; rw [card_insert_of_notMem hnyS] at this; omega
    have hSnbr : S ⊆ nbr y C := fun i hi =>
      mem_nbr.mpr ⟨fun e => hnyS (e ▸ hi), insert y S, hySC, mem_insert_self _ _, mem_insert_of_mem hi⟩
    exact mem_singleton.mpr (eq_of_subset_of_card_le hSnbr (by omega))
  have hMpos : 1 ≤ (C.memberSubfamily y).card :=
    card_pos.mpr ⟨A0.erase y, mem_memberSubfamily.mpr ⟨by rwa [insert_erase hyA0], notMem_erase y A0⟩⟩
  have hMle1 : (C.memberSubfamily y).card ≤ 1 := (card_le_card hMsub).trans_eq (card_singleton _)
  exact ⟨y, hyU, hdy_eq, by omega⟩

/-- At any `x ∈ shat1 C` with `deg_shat(x) = 0`, if `|shat C| ≤ 1` and `|shat1 C| ≤ |C|`,
then `x` splits off a leaf (`|C_x| = 1`) or co-leaf (`|C_{-x}| = 1`). -/
private theorem shat_le_one_leaf [Fintype α] {C : Finset (Finset α)}
    (hac : IsAC C) (hv : C.vcDim ≤ 2) (hsh1 : (shatteredPairs C).card ≤ 1)
    (hs1le : (shat1 C).card ≤ C.card) {x : α} (hx : x ∈ shat1 C)
    (hd0 : (((shat1 C).erase x).filter fun i => ({x, i} : Finset α) ∈ shatteredPairs C).card = 0) :
    (C.memberSubfamily x).card = 1 ∨ (C.nonMemberSubfamily x).card = 1 := by
  obtain ⟨_, _, hs1_sum, hsh_sum, hpart, hMpos, hNpos, _, _⟩ := split_shat1_t hv hx
  have her : ((shat1 C).erase x).card + 1 = (shat1 C).card := card_erase_add_one hx
  by_contra hneither
  push Not at hneither
  have hM2 : 2 ≤ (C.memberSubfamily x).card := by omega
  have hN2 : 2 ≤ (C.nonMemberSubfamily x).card := by omega
  by_cases hMgt : (shat1 (C.memberSubfamily x)).card + 1 ≤ (C.memberSubfamily x).card
  · have := vc2_ac_shat_deficit_le _ (link_ac hac x) (member_vc_t hv x) rfl hM2 hMgt
    omega
  · have hNgt : (shat1 (C.nonMemberSubfamily x)).card + 1 ≤ (C.nonMemberSubfamily x).card := by omega
    have := vc2_ac_shat_deficit_le _ (hac.subfamily (omit_sub C x)) (subfamily_vc hv (omit_sub C x)) rfl hN2 hNgt
    omega

/-- Exact shadow-two floors for `|shatteredPairs C| ≤ 1` at `|C| = 6, 7, 8` (arbitrary ground set). -/
private theorem shat_le_one_six_ge_ten [Fintype α] {C : Finset (Finset α)}
    (hac : IsAC C) (hv : C.vcDim ≤ 2) (hl : Large 2 C)
    (hC6 : C.card = 6) (hsh1 : (shatteredPairs C).card ≤ 1) :
    10 ≤ (shadow 2 C).card := by
  by_contra! hlt
  by_cases hsh0 : (shatteredPairs C).card = 0
  · have hv1 : C.vcDim ≤ 1 := vc1_of_shat_zero hsh0
    have := (vc1_large2_shadow_ge_double 6 hac hv1 hl hC6).2 (by omega)
    omega
  by_cases hU7 : 7 ≤ (usedPoints C).card
  · obtain ⟨y, _, hdy2, hMy1⟩ := exists_min_deg_le_two hl (by omega)
    set N := C.nonMemberSubfamily y
    have hsp := shadow_two_split_t C y
    change (nbr y C).card + (shadow 2 (C.memberSubfamily y) ∪ shadow 2 N).card ≤ (shadow 2 C).card at hsp
    have hp : (C.memberSubfamily y).card + N.card = 6 := by
      have h := card_memberSubfamily_add_card_nonMemberSubfamily y C
      change (C.memberSubfamily y).card + N.card = C.card at h
      omega
    have hNsh_le : (shadow 2 N).card ≤ 7 := by
      have := card_le_card (subset_union_right : shadow 2 N ⊆ shadow 2 (C.memberSubfamily y) ∪ shadow 2 N)
      omega
    have hNs1 : (shatteredPairs N).card ≤ 1 :=
      (card_le_card (shatteredPairs_mono (omit_sub C y))).trans hsh1
    have hhs := (low_shat_handshaking (C := N) (hac.subfamily (omit_sub C y)) (subfamily_vc hv (omit_sub C y))
      (hl.subfamily (omit_sub C y)) (by omega)).2.1
    omega
  · have hs1_le6 : (shat1 C).card ≤ 6 := (card_le_card (shat1_subset_used C)).trans (by omega)
    have hs1_eq6 : (shat1 C).card = 6 := by
      by_contra hne
      have := vc2_ac_shat_deficit_le _ hac hv rfl (by omega) (by omega)
      omega
    have hex0 : ∃ x ∈ shat1 C,
        (((shat1 C).erase x).filter fun i => ({x, i} : Finset α) ∈ shatteredPairs C).card = 0 := by
      by_contra! hall
      have hsum : (shat1 C).card ≤ 2 * (shatteredPairs C).card := by
        calc (shat1 C).card = ∑ _x ∈ shat1 C, 1 := by rw [sum_const, smul_eq_mul, mul_one]
          _ ≤ ∑ x ∈ shat1 C, (((shat1 C).erase x).filter fun i => ({x, i} : Finset α) ∈ shatteredPairs C).card :=
              sum_le_sum fun x hx => Nat.pos_of_ne_zero (hall x hx)
          _ = 2 * (shatteredPairs C).card := sum_deg_shat1_t C
      omega
    obtain ⟨x, hx, hd0⟩ := hex0
    have hsp := shadow_two_split_t C x
    have hp := card_memberSubfamily_add_card_nonMemberSubfamily x C
    rcases shat_le_one_leaf hac hv hsh1 (by omega) hx hd0 with hM1 | hN1
    · set N := C.nonMemberSubfamily x
      change (nbr x C).card + (shadow 2 (C.memberSubfamily x) ∪ shadow 2 N).card ≤ (shadow 2 C).card at hsp
      have hdx2 : 2 ≤ (nbr x C).card := by
        obtain ⟨S, hSeq⟩ := card_eq_one.mp hM1
        have hSm := hSeq ▸ mem_singleton_self S
        have hS2 : 2 ≤ S.card := link_min hl x S hSm
        rw [← link_support C x]; exact hS2.trans (card_le_card (in_used hSm))
      have hNsh_le : (shadow 2 N).card ≤ 7 := by
        have := card_le_card (subset_union_right : shadow 2 N ⊆ shadow 2 (C.memberSubfamily x) ∪ shadow 2 N)
        omega
      have hNs1 : (shatteredPairs N).card ≤ 1 :=
        (card_le_card (shatteredPairs_mono (omit_sub C x))).trans hsh1
      have hhs := (low_shat_handshaking (C := N) (hac.subfamily (omit_sub C x)) (subfamily_vc hv (omit_sub C x))
        (hl.subfamily (omit_sub C x)) (by omega)).2.1
      omega
    · set M := C.memberSubfamily x
      change (nbr x C).card + (shadow 2 M ∪ shadow 2 (C.nonMemberSubfamily x)).card ≤ (shadow 2 C).card at hsp
      have hM5 : M.card = 5 := by omega
      have hMsh1 : (shatteredPairs M).card ≤ 1 := by
        have h := (split_shat1_t hv hx).2.2.2.1
        change (shatteredPairs M).card + (shatteredPairs (C.nonMemberSubfamily x)).card + _ ≤ (shatteredPairs C).card at h
        omega
      have hMU5 : 5 ≤ (nbr x C).card := by
        rw [← link_support C x]
        change 5 ≤ (usedPoints M).card
        by_contra! hlt5
        have := vc2_ac_shat_deficit_le_on (A := M) (link_ac hac x) (member_vc_t hv x) Subset.rfl (by omega) (by omega)
        omega
      have hMsh5 : 5 ≤ (shadow 2 M).card := by
        have h := shadow_two_ge_card_of_large_one (A := M) (link_ac hac x) (member_vc_t hv x) (link_min hl x)
        omega
      have := card_le_card (subset_union_left : shadow 2 M ⊆ shadow 2 M ∪ shadow 2 (C.nonMemberSubfamily x))
      omega

private theorem shat_le_one_seven_ge_twelve [Fintype α] {C : Finset (Finset α)}
    (hac : IsAC C) (hv : C.vcDim ≤ 2) (hl : Large 2 C)
    (hC7 : C.card = 7) (hsh1 : (shatteredPairs C).card ≤ 1) :
    12 ≤ (shadow 2 C).card := by
  by_contra! hlt
  by_cases hsh0 : (shatteredPairs C).card = 0
  · have hv1 : C.vcDim ≤ 1 := vc1_of_shat_zero hsh0
    have := (vc1_large2_shadow_ge_double 7 hac hv1 hl hC7).2 (by omega)
    omega
  by_cases hU8 : 8 ≤ (usedPoints C).card
  · obtain ⟨y, _, hdy2, hMy1⟩ := exists_min_deg_le_two hl (by omega)
    set N := C.nonMemberSubfamily y
    have hsp := shadow_two_split_t C y
    change (nbr y C).card + (shadow 2 (C.memberSubfamily y) ∪ shadow 2 N).card ≤ (shadow 2 C).card at hsp
    have hp : (C.memberSubfamily y).card + N.card = 7 := by
      have h := card_memberSubfamily_add_card_nonMemberSubfamily y C
      change (C.memberSubfamily y).card + N.card = C.card at h
      omega
    have hNsh_le : (shadow 2 N).card ≤ 9 := by
      have := card_le_card (subset_union_right : shadow 2 N ⊆ shadow 2 (C.memberSubfamily y) ∪ shadow 2 N)
      omega
    have hNs1 : (shatteredPairs N).card ≤ 1 :=
      (card_le_card (shatteredPairs_mono (omit_sub C y))).trans hsh1
    have := shat_le_one_six_ge_ten (C := N) (hac.subfamily (omit_sub C y)) (subfamily_vc hv (omit_sub C y))
      (hl.subfamily (omit_sub C y)) (by omega) hNs1
    omega
  · have hs1_le7 : (shat1 C).card ≤ 7 := (card_le_card (shat1_subset_used C)).trans (by omega)
    have hs1_eq7 : (shat1 C).card = 7 := by
      by_contra hne
      have := vc2_ac_shat_deficit_le _ hac hv rfl (by omega) (by omega); omega
    have hex0 : ∃ x ∈ shat1 C,
        (((shat1 C).erase x).filter fun i => ({x, i} : Finset α) ∈ shatteredPairs C).card = 0 := by
      by_contra! hall
      have hsum : (shat1 C).card ≤ 2 * (shatteredPairs C).card := by
        calc (shat1 C).card = ∑ _x ∈ shat1 C, 1 := by rw [sum_const, smul_eq_mul, mul_one]
          _ ≤ ∑ x ∈ shat1 C, (((shat1 C).erase x).filter fun i => ({x, i} : Finset α) ∈ shatteredPairs C).card :=
              sum_le_sum fun x hx => Nat.pos_of_ne_zero (hall x hx)
          _ = 2 * (shatteredPairs C).card := sum_deg_shat1_t C
      omega
    obtain ⟨x, hx, hd0⟩ := hex0
    have hsp := shadow_two_split_t C x
    have hp := card_memberSubfamily_add_card_nonMemberSubfamily x C
    rcases shat_le_one_leaf hac hv hsh1 (by omega) hx hd0 with hM1 | hN1
    · set N := C.nonMemberSubfamily x
      change (nbr x C).card + (shadow 2 (C.memberSubfamily x) ∪ shadow 2 N).card ≤ (shadow 2 C).card at hsp
      have hdx2 : 2 ≤ (nbr x C).card := by
        obtain ⟨S, hSeq⟩ := card_eq_one.mp hM1
        have hSm := hSeq ▸ mem_singleton_self S
        have hS2 : 2 ≤ S.card := link_min hl x S hSm
        rw [← link_support C x]; exact hS2.trans (card_le_card (in_used hSm))
      have hNsh_le : (shadow 2 N).card ≤ 9 := by
        have := card_le_card (subset_union_right : shadow 2 N ⊆ shadow 2 (C.memberSubfamily x) ∪ shadow 2 N)
        omega
      have hNs1 : (shatteredPairs N).card ≤ 1 :=
        (card_le_card (shatteredPairs_mono (omit_sub C x))).trans hsh1
      have := shat_le_one_six_ge_ten (C := N) (hac.subfamily (omit_sub C x)) (subfamily_vc hv (omit_sub C x))
        (hl.subfamily (omit_sub C x)) (by omega) hNs1
      omega
    · set M := C.memberSubfamily x
      change (nbr x C).card + (shadow 2 M ∪ shadow 2 (C.nonMemberSubfamily x)).card ≤ (shadow 2 C).card at hsp
      have hM6 : M.card = 6 := by omega
      have hMsh1 : (shatteredPairs M).card ≤ 1 := by
        have h := (split_shat1_t hv hx).2.2.2.1
        change (shatteredPairs M).card + (shatteredPairs (C.nonMemberSubfamily x)).card + _ ≤ (shatteredPairs C).card at h
        omega
      have hMU6 : 6 ≤ (nbr x C).card := by
        rw [← link_support C x]
        change 6 ≤ (usedPoints M).card
        by_contra! hlt6
        have := vc2_ac_shat_deficit_le_on (A := M) (link_ac hac x) (member_vc_t hv x) Subset.rfl (by omega) (by omega)
        omega
      have hMsh6 : 6 ≤ (shadow 2 M).card := by
        have h := shadow_two_ge_card_of_large_one (A := M) (link_ac hac x) (member_vc_t hv x) (link_min hl x)
        omega
      have := card_le_card (subset_union_left : shadow 2 M ⊆ shadow 2 M ∪ shadow 2 (C.nonMemberSubfamily x))
      omega

private theorem shat_le_one_eight_ge_fourteen [Fintype α] {C : Finset (Finset α)}
    (hac : IsAC C) (hv : C.vcDim ≤ 2) (hl : Large 2 C)
    (hC8 : C.card = 8) (hsh1 : (shatteredPairs C).card ≤ 1) :
    14 ≤ (shadow 2 C).card := by
  by_contra! hlt
  by_cases hsh0 : (shatteredPairs C).card = 0
  · have hv1 : C.vcDim ≤ 1 := vc1_of_shat_zero hsh0
    have := (vc1_large2_shadow_ge_double 8 hac hv1 hl hC8).2 (by omega)
    omega
  by_cases hU9 : 9 ≤ (usedPoints C).card
  · obtain ⟨y, _, hdy2, hMy1⟩ := exists_min_deg_le_two hl (by omega)
    set N := C.nonMemberSubfamily y
    have hsp := shadow_two_split_t C y
    change (nbr y C).card + (shadow 2 (C.memberSubfamily y) ∪ shadow 2 N).card ≤ (shadow 2 C).card at hsp
    have hp : (C.memberSubfamily y).card + N.card = 8 := by
      have h := card_memberSubfamily_add_card_nonMemberSubfamily y C
      change (C.memberSubfamily y).card + N.card = C.card at h
      omega
    have hNsh_le : (shadow 2 N).card ≤ 11 := by
      have := card_le_card (subset_union_right : shadow 2 N ⊆ shadow 2 (C.memberSubfamily y) ∪ shadow 2 N)
      omega
    have hNs1 : (shatteredPairs N).card ≤ 1 :=
      (card_le_card (shatteredPairs_mono (omit_sub C y))).trans hsh1
    have := shat_le_one_seven_ge_twelve (C := N) (hac.subfamily (omit_sub C y)) (subfamily_vc hv (omit_sub C y))
      (hl.subfamily (omit_sub C y)) (by omega) hNs1
    omega
  · have hs1_le8 : (shat1 C).card ≤ 8 := (card_le_card (shat1_subset_used C)).trans (by omega)
    have hs1_eq8 : (shat1 C).card = 8 := by
      by_contra hne
      have := vc2_ac_shat_deficit_le _ hac hv rfl (by omega) (by omega); omega
    have hex0 : ∃ x ∈ shat1 C,
        (((shat1 C).erase x).filter fun i => ({x, i} : Finset α) ∈ shatteredPairs C).card = 0 := by
      by_contra! hall
      have hsum : (shat1 C).card ≤ 2 * (shatteredPairs C).card := by
        calc (shat1 C).card = ∑ _x ∈ shat1 C, 1 := by rw [sum_const, smul_eq_mul, mul_one]
          _ ≤ ∑ x ∈ shat1 C, (((shat1 C).erase x).filter fun i => ({x, i} : Finset α) ∈ shatteredPairs C).card :=
              sum_le_sum fun x hx => Nat.pos_of_ne_zero (hall x hx)
          _ = 2 * (shatteredPairs C).card := sum_deg_shat1_t C
      omega
    obtain ⟨x, hx, hd0⟩ := hex0
    have hsp := shadow_two_split_t C x
    have hp := card_memberSubfamily_add_card_nonMemberSubfamily x C
    rcases shat_le_one_leaf hac hv hsh1 (by omega) hx hd0 with hM1 | hN1
    · set N := C.nonMemberSubfamily x
      change (nbr x C).card + (shadow 2 (C.memberSubfamily x) ∪ shadow 2 N).card ≤ (shadow 2 C).card at hsp
      have hdx2 : 2 ≤ (nbr x C).card := by
        obtain ⟨S, hSeq⟩ := card_eq_one.mp hM1
        have hSm := hSeq ▸ mem_singleton_self S
        have hS2 : 2 ≤ S.card := link_min hl x S hSm
        rw [← link_support C x]; exact hS2.trans (card_le_card (in_used hSm))
      have hNsh_le : (shadow 2 N).card ≤ 11 := by
        have := card_le_card (subset_union_right : shadow 2 N ⊆ shadow 2 (C.memberSubfamily x) ∪ shadow 2 N)
        omega
      have hNs1 : (shatteredPairs N).card ≤ 1 :=
        (card_le_card (shatteredPairs_mono (omit_sub C x))).trans hsh1
      have := shat_le_one_seven_ge_twelve (C := N) (hac.subfamily (omit_sub C x)) (subfamily_vc hv (omit_sub C x))
        (hl.subfamily (omit_sub C x)) (by omega) hNs1
      omega
    · set M := C.memberSubfamily x
      change (nbr x C).card + (shadow 2 M ∪ shadow 2 (C.nonMemberSubfamily x)).card ≤ (shadow 2 C).card at hsp
      have hM7 : M.card = 7 := by omega
      have hMsh1 : (shatteredPairs M).card ≤ 1 := by
        have h := (split_shat1_t hv hx).2.2.2.1
        change (shatteredPairs M).card + (shatteredPairs (C.nonMemberSubfamily x)).card + _ ≤ (shatteredPairs C).card at h
        omega
      have hMU7 : 7 ≤ (nbr x C).card := by
        rw [← link_support C x]
        change 7 ≤ (usedPoints M).card
        by_contra! hlt7
        have := vc2_ac_shat_deficit_le_on (A := M) (link_ac hac x) (member_vc_t hv x) Subset.rfl (by omega) (by omega)
        omega
      have hMsh7 : 7 ≤ (shadow 2 M).card := by
        have h := shadow_two_ge_card_of_large_one (A := M) (link_ac hac x) (member_vc_t hv x) (link_min hl x)
        omega
      have := card_le_card (subset_union_left : shadow 2 M ⊆ shadow 2 M ∪ shadow 2 (C.nonMemberSubfamily x))
      omega

/-- Shadow floor for `|C| = 8, |shat C| ≤ 2` on `≤ 8` points: `13 ≤ |shadow 2 C|`. -/
private theorem shat_le_two_eight_ge_thirteen [Fintype α] {C : Finset (Finset α)}
    (hac : IsAC C) (hv : C.vcDim ≤ 2) (hl : Large 2 C)
    (hC8 : C.card = 8) (hsh2 : (shatteredPairs C).card ≤ 2) (hU8 : (usedPoints C).card ≤ 8) :
    13 ≤ (shadow 2 C).card := by
  by_contra! hlt
  have hs1_le8 : (shat1 C).card ≤ 8 := (card_le_card (shat1_subset_used C)).trans hU8
  have hs1_eq8 : (shat1 C).card = 8 := by
    by_contra hne
    have := vc2_ac_shat_deficit_le _ hac hv rfl (by omega) (by omega); omega
  have hU_eq8 : (usedPoints C).card = 8 := by
    have := card_le_card (shat1_subset_used C); omega
  by_cases hdeg2 : ∃ y ∈ usedPoints C, (nbr y C).card ≤ 2
  · obtain ⟨y, hyU, hdy2⟩ := hdeg2
    obtain ⟨A0, hA0C, hyA0⟩ := mem_used.mp hyU
    have hA03 := hl A0 hA0C
    have hsub0 : A0.erase y ⊆ nbr y C := fun i hi =>
      mem_nbr.mpr ⟨(mem_erase.mp hi).1, A0, hA0C, hyA0, mem_of_mem_erase hi⟩
    have hAer2 : 2 ≤ (A0.erase y).card := by have := card_erase_add_one hyA0; omega
    have hdy_eq : (nbr y C).card = 2 := le_antisymm hdy2 (hAer2.trans (card_le_card hsub0))
    have hMsub : C.memberSubfamily y ⊆ {nbr y C} := fun S hS => by
      obtain ⟨hySC, hnyS⟩ := mem_memberSubfamily.mp hS
      have hS2 : 2 ≤ S.card := by have := hl (insert y S) hySC; rw [card_insert_of_notMem hnyS] at this; omega
      have hSnbr : S ⊆ nbr y C := fun i hi =>
        mem_nbr.mpr ⟨fun e => hnyS (e ▸ hi), insert y S, hySC, mem_insert_self _ _, mem_insert_of_mem hi⟩
      exact mem_singleton.mpr (eq_of_subset_of_card_le hSnbr (by omega))
    have hMpos : 1 ≤ (C.memberSubfamily y).card :=
      card_pos.mpr ⟨A0.erase y, mem_memberSubfamily.mpr ⟨by rwa [insert_erase hyA0], notMem_erase y A0⟩⟩
    have hM1 : (C.memberSubfamily y).card = 1 :=
      le_antisymm ((card_le_card hMsub).trans_eq (card_singleton _)) hMpos
    set N := C.nonMemberSubfamily y
    have hp : (C.memberSubfamily y).card + N.card = 8 := by
      have h := card_memberSubfamily_add_card_nonMemberSubfamily y C
      change (C.memberSubfamily y).card + N.card = C.card at h
      omega
    have hsp := shadow_two_split_t C y
    change (nbr y C).card + (shadow 2 (C.memberSubfamily y) ∪ shadow 2 N).card ≤ (shadow 2 C).card at hsp
    have hNsh : (shadow 2 N).card ≤ 10 := by
      have := card_le_card (subset_union_right : shadow 2 N ⊆ shadow 2 (C.memberSubfamily y) ∪ shadow 2 N)
      omega
    have hNs2 : (shatteredPairs N).card ≤ 2 := (card_le_card (shatteredPairs_mono (omit_sub C y))).trans hsh2
    have hhs := (low_shat_handshaking (C := N) (hac.subfamily (omit_sub C y)) (subfamily_vc hv (omit_sub C y))
      (hl.subfamily (omit_sub C y)) (by omega)).2.1
    omega
  · push Not at hdeg2
    have hall3 : ∀ y ∈ usedPoints C, (nbr y C).card = 3 := fun y hy => by
      by_contra hne3
      have hge4 : 4 ≤ (nbr y C).card := by have := hdeg2 y hy; omega
      have hsum : 3 * 8 + 1 ≤ ∑ z ∈ usedPoints C, (nbr z C).card := by
        have h1 : ∑ z ∈ (usedPoints C).erase y, 3 ≤ ∑ z ∈ (usedPoints C).erase y, (nbr z C).card :=
          sum_le_sum fun z hz => hdeg2 z (mem_of_mem_erase hz)
        rw [sum_const, smul_eq_mul, show ((usedPoints C).erase y).card = 7 by
          have := card_erase_add_one hy; omega] at h1
        have h2 := add_sum_erase (usedPoints C) (fun z => (nbr z C).card) hy
        omega
      rw [sum_deg_shadow_t] at hsum; omega
    have hex0 : ∃ y ∈ shat1 C,
        (((shat1 C).erase y).filter fun i => ({y, i} : Finset α) ∈ shatteredPairs C).card = 0 := by
      by_contra! hall
      have hsum : (shat1 C).card ≤ 2 * (shatteredPairs C).card := by
        calc (shat1 C).card = ∑ _x ∈ shat1 C, 1 := by rw [sum_const, smul_eq_mul, mul_one]
          _ ≤ ∑ x ∈ shat1 C, (((shat1 C).erase x).filter fun i => ({x, i} : Finset α) ∈ shatteredPairs C).card :=
              sum_le_sum fun x hx => Nat.pos_of_ne_zero (hall x hx)
          _ = 2 * (shatteredPairs C).card := sum_deg_shat1_t C
      omega
    obtain ⟨y, hy1, hd0⟩ := hex0
    have hyU : y ∈ usedPoints C := shat1_subset_used C hy1
    have hdy3 : (nbr y C).card = 3 := hall3 y hyU
    obtain ⟨_, _, hs1_sum, hsh_sum, hpart, hMpos, _, _, _⟩ := split_shat1_t hv hy1
    set M := C.memberSubfamily y
    set N := C.nonMemberSubfamily y
    have her : ((shat1 C).erase y).card = 7 := by have := card_erase_add_one hy1; omega
    have hMle3 : M.card ≤ 3 := by
      have h := (small_link (link_ac hac y) (link_min hl y) (by rw [link_support, hdy3])).1
      rw [link_support, hdy3] at h
      exact h
    by_cases hM1 : M.card = 1
    · have hsp := shadow_two_split_t C y
      change (nbr y C).card + (shadow 2 M ∪ shadow 2 N).card ≤ (shadow 2 C).card at hsp
      have hNsh : (shadow 2 N).card ≤ 9 := by
        have := card_le_card (subset_union_right : shadow 2 N ⊆ shadow 2 M ∪ shadow 2 N)
        omega
      have hNs2 : (shatteredPairs N).card ≤ 2 := (card_le_card (shatteredPairs_mono (omit_sub C y))).trans hsh2
      have hhs := (low_shat_handshaking (C := N) (hac.subfamily (omit_sub C y)) (subfamily_vc hv (omit_sub C y))
        (hl.subfamily (omit_sub C y)) (by omega)).2.1
      omega
    · have hMs1_ge : M.card ≤ (shat1 M).card := by
        by_cases hM2 : M.card = 2
        · obtain ⟨S1, S2, h12, hMeq⟩ := card_eq_two.mp hM2
          have hS1M : S1 ∈ M := hMeq.symm ▸ mem_insert_self _ _
          have hS2M : S2 ∈ M := hMeq.symm ▸ mem_insert_of_mem (mem_singleton_self _)
          have hMac := link_ac hac y
          obtain ⟨a, ha⟩ := (nonempty_of_ne_empty fun he => by
            have hsub : S1 ⊆ S2 := fun i hi => by
              by_contra hni; exact notMem_empty i (he ▸ mem_sdiff.mpr ⟨hi, hni⟩)
            exact h12 (hMac S1 hS1M S2 hS2M hsub))
          obtain ⟨b, hb⟩ := (nonempty_of_ne_empty fun he => by
            have hsub : S2 ⊆ S1 := fun i hi => by
              by_contra hni; exact notMem_empty i (he ▸ mem_sdiff.mpr ⟨hi, hni⟩)
            exact h12.symm (hMac S2 hS2M S1 hS1M hsub))
          obtain ⟨ha1, hna2⟩ := mem_sdiff.mp ha
          obtain ⟨hb2, hnb1⟩ := mem_sdiff.mp hb
          have hab : a ≠ b := fun e => hnb1 (e ▸ ha1)
          have ha_sh : a ∈ shat1 M := mem_shat1.mpr fun S hS => by
            rcases S.eq_empty_or_nonempty with rfl | hSne
            · exact ⟨S2, hS2M, by ext z; simp [hna2]⟩
            · have hSa : S = {a} := eq_of_subset_of_card_le hS (by rw [card_singleton]; exact card_pos.mpr hSne)
              exact ⟨S1, hS1M, by rw [hSa]; ext z; simp [ha1]⟩
          have hb_sh : b ∈ shat1 M := mem_shat1.mpr fun S hS => by
            rcases S.eq_empty_or_nonempty with rfl | hSne
            · exact ⟨S1, hS1M, by ext z; simp [hnb1]⟩
            · have hSb : S = {b} := eq_of_subset_of_card_le hS (by rw [card_singleton]; exact card_pos.mpr hSne)
              exact ⟨S2, hS2M, by rw [hSb]; ext z; simp [hb2]⟩
          have := card_le_card (insert_subset_iff.mpr ⟨ha_sh, singleton_subset_iff.mpr hb_sh⟩)
          rw [card_pair hab] at this; omega
        · have hM3 : M.card = 3 := by omega
          have hMU3 : (usedPoints M).card = 3 := by rw [link_support C y, hdy3]
          have hMeq : M = (usedPoints M).powersetCard 2 :=
            (vc1_large1_card_three_max (link_ac hac y) (link_min hl y) hM3 hMU3).1
          have hUsub : usedPoints M ⊆ shat1 M := fun z hz => mem_shat1.mpr fun S hS => by
            rcases S.eq_empty_or_nonempty with rfl | hSne
            · have h2 : ((usedPoints M).erase z).card = 2 := by have := card_erase_add_one hz; omega
              have hmem : (usedPoints M).erase z ∈ M := by
                have hm : (usedPoints M).erase z ∈ (usedPoints M).powersetCard 2 :=
                  mem_powersetCard.mpr ⟨erase_subset _ _, h2⟩
                rwa [← hMeq] at hm
              exact ⟨(usedPoints M).erase z, hmem, by ext i; simp⟩
            · have hSz : S = {z} := eq_of_subset_of_card_le hS (by rw [card_singleton]; exact card_pos.mpr hSne)
              obtain ⟨w, hw⟩ := card_pos.mp (show 0 < ((usedPoints M).erase z).card by
                have := card_erase_add_one hz; omega)
              have hmem : ({z, w} : Finset α) ∈ M := hMeq.symm ▸ mem_powersetCard.mpr
                ⟨insert_subset_iff.mpr ⟨hz, singleton_subset_iff.mpr (mem_of_mem_erase hw)⟩,
                  card_pair (mem_erase.mp hw).1.symm⟩
              refine ⟨{z, w}, hmem, ?_⟩
              rw [hSz]; ext i; simp only [mem_inter, mem_singleton, mem_insert]
              exact ⟨fun ⟨h1, _⟩ => h1, fun h1 => ⟨h1, Or.inl h1⟩⟩
          have := card_le_card hUsub; omega
      have hNgt : (shat1 N).card + 1 ≤ N.card := by omega
      have := vc2_ac_shat_deficit_le _ (A := N) (hac.subfamily (omit_sub C y)) (subfamily_vc hv (omit_sub C y))
        rfl (by omega) hNgt
      omega

/-- Shadow floor for `|C| = 9, |shat C| ≤ 4` on `≤ 8` points: `13 ≤ |shadow 2 C|`. -/
private theorem nine_four_shat_shadow_ge_thirteen [Fintype α] {C : Finset (Finset α)}
    (hac : IsAC C) (hv : C.vcDim ≤ 2) (hl : Large 2 C)
    (hC9 : C.card = 9) (hsh4 : (shatteredPairs C).card ≤ 4) (hU8 : (usedPoints C).card ≤ 8) :
    13 ≤ (shadow 2 C).card := by
  by_contra! hlt
  have hs1_le8 : (shat1 C).card ≤ 8 := (card_le_card (shat1_subset_used C)).trans hU8
  have hs1_eq8 : (shat1 C).card = 8 := by
    by_contra hne
    have := vc2_ac_shat_deficit_le_four _ hac hv rfl (by omega) (by omega); omega
  have hsh_eq4 : (shatteredPairs C).card = 4 := by
    have := vc2_ac_shat_deficit_le _ hac hv rfl (by omega) (by omega); omega
  have hex0 : ∃ x ∈ shat1 C,
      (((shat1 C).erase x).filter fun i => ({x, i} : Finset α) ∈ shatteredPairs C).card = 0 := by
    by_contra! hall
    -- Sum of degrees is `8 = |shat1 C|`, so every vertex has degree 1!
    have hall1 : ∀ x ∈ shat1 C,
        (((shat1 C).erase x).filter fun i => ({x, i} : Finset α) ∈ shatteredPairs C).card = 1 := fun x hx => by
      by_contra hne1
      have hge2 : 2 ≤ (((shat1 C).erase x).filter fun i => ({x, i} : Finset α) ∈ shatteredPairs C).card := by
        have := hall x hx; omega
      have hsum : 9 ≤ ∑ z ∈ shat1 C, (((shat1 C).erase z).filter fun i => ({z, i} : Finset α) ∈ shatteredPairs C).card := by
        have h1 : ∑ z ∈ (shat1 C).erase x, 1 ≤
            ∑ z ∈ (shat1 C).erase x, (((shat1 C).erase z).filter fun i => ({z, i} : Finset α) ∈ shatteredPairs C).card :=
          sum_le_sum fun z hz => Nat.pos_of_ne_zero (hall z (mem_of_mem_erase hz))
        rw [sum_const, smul_eq_mul, mul_one, show ((shat1 C).erase x).card = 7 by
          have := card_erase_add_one hx; omega] at h1
        have h2 := add_sum_erase (shat1 C)
          (fun z => (((shat1 C).erase z).filter fun i => ({z, i} : Finset α) ∈ shatteredPairs C).card) hx
        omega
      rw [sum_deg_shat1_t] at hsum; omega
    obtain ⟨x, hx⟩ := card_pos.mp (by omega : 0 < (shat1 C).card)
    have hdx1 := hall1 x hx
    obtain ⟨_, _, hs1_sum, hsh_sum, hpart, hMpos, hNpos, hM1dx, hN1dx⟩ := split_shat1_t hv hx
    have her : ((shat1 C).erase x).card = 7 := by have := card_erase_add_one hx; omega
    set M := C.memberSubfamily x
    set N := C.nonMemberSubfamily x
    have hM2 : 2 ≤ M.card := by by_contra! h1; exact (by omega : (1 : ℕ) ≠ 0) (hdx1 ▸ hM1dx (by omega))
    have hN2 : 2 ≤ N.card := by by_contra! h1; exact (by omega : (1 : ℕ) ≠ 0) (hdx1 ▸ hN1dx (by omega))
    have hbound : ∀ (B : Finset (Finset α)), IsAC B → B.vcDim ≤ 2 → 2 ≤ B.card →
        B.card ≤ (shat1 B).card + (shatteredPairs B).card := fun B hBac hBvc hB2 => by
      by_cases hgt : (shat1 B).card + 1 ≤ B.card
      · have := vc2_ac_shat_deficit_le _ hBac hBvc rfl hB2 hgt; omega
      · omega
    by_cases hMgt : (shat1 M).card + 1 ≤ M.card
    · have h1 := vc2_ac_shat_deficit_le _ (A := M) (link_ac hac x) (member_vc_t hv x) rfl hM2 hMgt
      have h2 := hbound N (hac.subfamily (omit_sub C x)) (subfamily_vc hv (omit_sub C x)) hN2
      omega
    · have hNgt : (shat1 N).card + 1 ≤ N.card := by omega
      have h1 := vc2_ac_shat_deficit_le _ (A := N) (hac.subfamily (omit_sub C x)) (subfamily_vc hv (omit_sub C x)) rfl hN2 hNgt
      have h2 := hbound M (link_ac hac x) (member_vc_t hv x) hM2
      omega
  obtain ⟨x, hx, hd0⟩ := hex0
  obtain ⟨_, _, hs1_sum, hsh_sum, hpart, hMpos, hNpos, _, _⟩ := split_shat1_t hv hx
  have her : ((shat1 C).erase x).card = 7 := by have := card_erase_add_one hx; omega
  set M := C.memberSubfamily x
  set N := C.nonMemberSubfamily x
  have hsp := shadow_two_split_t C x
  change (nbr x C).card + (shadow 2 M ∪ shadow 2 N).card ≤ (shadow 2 C).card at hsp
  by_cases hM1 : M.card = 1
  · have hdx2 : 2 ≤ (nbr x C).card := by
      obtain ⟨S, hSeq⟩ := card_eq_one.mp hM1
      have hSm := hSeq ▸ mem_singleton_self S
      have hS2 : 2 ≤ S.card := link_min hl x S hSm
      rw [← link_support C x]; exact hS2.trans (card_le_card (in_used hSm))
    have hN8 : N.card = 8 := by omega
    have hNsh10 : (shadow 2 N).card ≤ 10 := by
      have := card_le_card (subset_union_right : shadow 2 N ⊆ shadow 2 M ∪ shadow 2 N); omega
    have hNU_le7 : (usedPoints N).card ≤ 7 := by
      have h1 := card_le_card (omit_used C x)
      have h2 := card_erase_add_one (shat1_subset_used C hx)
      change (usedPoints N).card ≤ ((usedPoints C).erase x).card at h1
      omega
    have hNU_eq7 : (usedPoints N).card = 7 := by
      by_contra hne
      have hle6 : (usedPoints N).card ≤ 6 := by omega
      have := vc2_ac_shat_deficit_le_four_on (A := N) (hac.subfamily (omit_sub C x))
        (subfamily_vc hv (omit_sub C x)) Subset.rfl (by omega) (by omega)
      omega
    obtain ⟨y, hyN, hdy2, hMy1⟩ := exists_min_deg_le_two (C := N) (hl.subfamily (omit_sub C x)) (by omega)
    set N' := N.nonMemberSubfamily y
    have hN'7 : N'.card = 7 := by
      have h := card_memberSubfamily_add_card_nonMemberSubfamily y N
      change (N.memberSubfamily y).card + N'.card = N.card at h
      omega
    have hN'sh8 : (shadow 2 N').card ≤ 8 := by
      have hsp' := shadow_two_split_t N y
      change (nbr y N).card + (shadow 2 (N.memberSubfamily y) ∪ shadow 2 N').card ≤ (shadow 2 N).card at hsp'
      have := card_le_card (subset_union_right : shadow 2 N' ⊆ shadow 2 (N.memberSubfamily y) ∪ shadow 2 N')
      omega
    have hN'U6 : (usedPoints N').card ≤ 6 := by
      have h1 := card_le_card (omit_used N y)
      have h2 := card_erase_add_one hyN
      change (usedPoints N').card ≤ ((usedPoints N).erase y).card at h1
      omega
    have hN'ne : N'.Nonempty := card_pos.mp (by omega)
    have hcls := nine_gap_one_classify hN'ne ((hac.subfamily (omit_sub C x)).subfamily (omit_sub N y))
      (subfamily_vc (subfamily_vc hv (omit_sub C x)) (omit_sub N y))
      ((hl.subfamily (omit_sub C x)).subfamily (omit_sub N y)) (by omega) (by omega)
    rcases hcls with ⟨r, V, hr, hvr, hEq⟩ | ⟨r, X, hr, hUr, hXp, hEq⟩
    · have hVle6 : V.card ≤ 6 := by
        have hVsub : V ⊆ usedPoints N' := fun i hi => by
          obtain ⟨R, hR⟩ := card_pos.mp (show 0 < ((V.erase i).powersetCard (r - 1)).card by
            rw [card_powersetCard, show (V.erase i).card = r + 1 by have := card_erase_add_one hi; omega]
            exact Nat.choose_pos (by omega))
          have hRp := mem_powersetCard.mp hR
          exact in_used (hEq.symm ▸ mem_powersetCard.mpr ⟨insert_subset_iff.mpr ⟨hi, hRp.1.trans (erase_subset _ _)⟩,
            by rw [card_insert_of_notMem (fun h => (mem_erase.mp (hRp.1 h)).1 rfl), hRp.2]; omega⟩)
            (mem_insert_self _ _)
        exact (card_le_card hVsub).trans hN'U6
      have hN'c : N'.card = V.card.choose 2 := by
        rw [hEq, card_powersetCard, hvr, show (r + 2).choose r = (r + 2).choose 2 by
          simpa using Nat.choose_symm (n := r + 2) (k := 2) (by omega)]
      have hge10 : 10 ≤ V.card.choose 2 := (show 10 = Nat.choose 5 2 by decide).trans_le (Nat.choose_le_choose 2 (by omega))
      omega
    · have hN'c : N'.card = (r + 2).choose 2 - 1 := by
        rw [hEq, card_sdiff_of_subset (singleton_subset_iff.mpr hXp), card_singleton, card_powersetCard, hUr,
          show (r + 2).choose r = (r + 2).choose 2 by simpa using Nat.choose_symm (n := r + 2) (k := 2) (by omega)]
      have hge10 : 10 ≤ (r + 2).choose 2 :=
        (show 10 = Nat.choose 5 2 by decide).trans_le (Nat.choose_le_choose 2 (by omega))
      omega
  · by_cases hN1 : N.card = 1
    · have hM8 : M.card = 8 := by omega
      have hMU7 : 7 ≤ (nbr x C).card := by
        rw [← link_support C x]
        change 7 ≤ (usedPoints M).card
        by_contra! hlt7
        have := vc2_ac_shat_deficit_le_four_on (A := M) (link_ac hac x) (member_vc_t hv x) Subset.rfl (by omega) (by omega)
        omega
      have hMsh8 : 8 ≤ (shadow 2 M).card := by
        have h := shadow_two_ge_card_of_large_one (A := M) (link_ac hac x) (member_vc_t hv x) (link_min hl x)
        omega
      have := card_le_card (subset_union_left : shadow 2 M ⊆ shadow 2 M ∪ shadow 2 N)
      omega
    · have hM2 : 2 ≤ M.card := by omega
      have hN2 : 2 ≤ N.card := by omega
      by_cases hMgt2 : (shat1 M).card + 2 ≤ M.card
      · have h1 := vc2_ac_shat_deficit_le_four _ (A := M) (link_ac hac x) (member_vc_t hv x) rfl hM2 hMgt2
        have h2 := pajor_vc2 (A := N) (subfamily_vc hv (omit_sub C x))
        omega
      · by_cases hNgt2 : (shat1 N).card + 2 ≤ N.card
        · have h1 := vc2_ac_shat_deficit_le_four _ (A := N) (hac.subfamily (omit_sub C x)) (subfamily_vc hv (omit_sub C x)) rfl hN2 hNgt2
          have h2 := pajor_vc2 (A := M) (member_vc_t hv x)
          omega
        · have hMgt1 : (shat1 M).card + 1 ≤ M.card := by omega
          have hNgt1 : (shat1 N).card + 1 ≤ N.card := by omega
          have h1 := vc2_ac_shat_deficit_le _ (A := M) (link_ac hac x) (member_vc_t hv x) rfl hM2 hMgt1
          have h2 := vc2_ac_shat_deficit_le _ (A := N) (hac.subfamily (omit_sub C x)) (subfamily_vc hv (omit_sub C x)) rfl hN2 hNgt1
          omega

/-- Tight 6-point link structure:
- if `|A| = 11` and `|shat A| ≤ 10` on `|shat1 A| ≤ 6`, then `shat A = V.powersetCard 2` for some 5-set `V ⊆ shat1 A`;
- if `|A| = 10` and `|shat A| ≤ 9` on `|shat1 A| ≤ 6`, then either `∃ V ⊆ shat1 A, |V| = 5 ∧ shat A ⊆ V.powersetCard 2`
  (with `|shat A| = 9`) or `|shat1 A| = 6` and every `x ∈ shat1 A` has `deg_shat(x) = 3`. -/
private theorem six_pt_near_zero_shat [Fintype α] {A : Finset (Finset α)}
    (hac : IsAC A) (hv : A.vcDim ≤ 2) (hs1 : (shat1 A).card ≤ 6) :
    (A.card = 11 → (shatteredPairs A).card ≤ 10 →
      ∃ V ⊆ shat1 A, V.card = 5 ∧ shatteredPairs A = V.powersetCard 2) ∧
    (A.card = 10 → (shatteredPairs A).card ≤ 9 →
      (shatteredPairs A).card = 9 ∧
      ((∃ V ⊆ shat1 A, V.card = 5 ∧ shatteredPairs A ⊆ V.powersetCard 2) ∨
        ((shat1 A).card = 6 ∧
          ∀ x ∈ shat1 A, (((shat1 A).erase x).filter fun i => ({x, i} : Finset α) ∈ shatteredPairs A).card = 3))) := by
  have hsh_sub_s1 : ∀ E ∈ shatteredPairs A, E ⊆ shat1 A := fun E hE => pair_subset_shat1 hE
  have hbound : ∀ (B : Finset (Finset α)), IsAC B → B.vcDim ≤ 2 → 2 ≤ B.card →
      B.card ≤ (shat1 B).card + (shatteredPairs B).card := fun B hBac hBvc hB2 => by
    by_cases hgt : (shat1 B).card + 1 ≤ B.card
    · have := vc2_ac_shat_deficit_le _ hBac hBvc rfl hB2 hgt; omega
    · omega
  constructor
  · intro hA11 hsh10
    have hch3 : Nat.choose 3 2 = 3 := by decide
    have hs1_ge5 : 5 ≤ (shat1 A).card := by
      by_contra! hle4
      have := vc2_ac_card_le_choose_two_on hac hv (Subset.rfl : usedPoints A ⊆ usedPoints A)
      have hsp := ac_card_le_shatter_sperner hac Subset.rfl
      change A.card ≤ (shat1 A).card.choose ((shat1 A).card / 2) at hsp
      interval_cases h : (shat1 A).card <;> norm_num [Nat.choose] at hsp <;> omega
    have hsh_ge10 : 10 ≤ (shatteredPairs A).card := by
      have := vc2_ac_quadratic_deficit 3 (by decide) _ hac hv rfl (by omega); omega
    by_cases hs5 : (shat1 A).card = 5
    · refine ⟨shat1 A, Subset.rfl, hs5, eq_of_subset_of_card_le (fun E hE =>
        mem_powersetCard.mpr ⟨hsh_sub_s1 E hE, (mem_filter.mp hE).2⟩) ?_⟩
      rw [card_powersetCard, hs5, show Nat.choose 5 2 = 10 by decide]; omega
    · have hs6 : (shat1 A).card = 6 := by omega
      have hex0 : ∃ x ∈ shat1 A,
          (((shat1 A).erase x).filter fun i => ({x, i} : Finset α) ∈ shatteredPairs A).card = 0 := by
        by_contra! hpos
        have hex3 : ∃ x ∈ shat1 A,
            (((shat1 A).erase x).filter fun i => ({x, i} : Finset α) ∈ shatteredPairs A).card ≤ 3 := by
          by_contra! hall4
          have hsum : 24 ≤ ∑ x ∈ shat1 A, (((shat1 A).erase x).filter fun i => ({x, i} : Finset α) ∈ shatteredPairs A).card := by
            calc 24 = ∑ _x ∈ shat1 A, 4 := by rw [sum_const, hs6]; decide
              _ ≤ _ := sum_le_sum fun x hx => hall4 x hx
          rw [sum_deg_shat1_t] at hsum; omega
        obtain ⟨x, hx, hdx3⟩ := hex3
        have hdx_pos := hpos x hx
        obtain ⟨_, _, hs1_sum, hsh_sum, hpart, hMpos, hNpos, hM1dx, hN1dx⟩ := split_shat1_t hv hx
        have her : ((shat1 A).erase x).card = 5 := by have := card_erase_add_one hx; omega
        set M := A.memberSubfamily x
        set N := A.nonMemberSubfamily x
        have hM2 : 2 ≤ M.card := by by_contra! h1; exact hdx_pos (hM1dx (by omega))
        have hN2 : 2 ≤ N.card := by by_contra! h1; exact hdx_pos (hN1dx (by omega))
        by_cases hM3 : (shat1 M).card + 3 ≤ M.card
        · have h1 := vc2_ac_quadratic_deficit 3 (by decide) _ (A := M) (link_ac hac x) (member_vc_t hv x) rfl (by omega)
          have h2 := hbound N (hac.subfamily (omit_sub A x)) (subfamily_vc hv (omit_sub A x)) hN2
          omega
        · by_cases hN3 : (shat1 N).card + 3 ≤ N.card
          · have h1 := vc2_ac_quadratic_deficit 3 (by decide) _ (A := N) (hac.subfamily (omit_sub A x))
              (subfamily_vc hv (omit_sub A x)) rfl (by omega)
            have h2 := hbound M (link_ac hac x) (member_vc_t hv x) hM2
            omega
          · by_cases hM2' : (shat1 M).card + 2 ≤ M.card
            · have hN1' : (shat1 N).card + 1 ≤ N.card := by omega
              have h1 := vc2_ac_shat_deficit_le_four _ (A := M) (link_ac hac x) (member_vc_t hv x) rfl hM2 hM2'
              have h2 := vc2_ac_shat_deficit_le _ (A := N) (hac.subfamily (omit_sub A x)) (subfamily_vc hv (omit_sub A x)) rfl hN2 hN1'
              omega
            · have hN2' : (shat1 N).card + 2 ≤ N.card := by omega
              have hM1' : (shat1 M).card + 1 ≤ M.card := by omega
              have h1 := vc2_ac_shat_deficit_le _ (A := M) (link_ac hac x) (member_vc_t hv x) rfl hM2 hM1'
              have h2 := vc2_ac_shat_deficit_le_four _ (A := N) (hac.subfamily (omit_sub A x)) (subfamily_vc hv (omit_sub A x)) rfl hN2 hN2'
              omega
      obtain ⟨x, hx, hd0⟩ := hex0
      have hsubV : shatteredPairs A ⊆ ((shat1 A).erase x).powersetCard 2 := fun E hE => by
        refine mem_powersetCard.mpr ⟨fun i hi => mem_erase.mpr ⟨fun e => ?_, hsh_sub_s1 E hE hi⟩, (mem_filter.mp hE).2⟩
        subst e
        obtain ⟨j, hjEq⟩ := card_eq_one.mp (show (E.erase i).card = 1 by
          have := card_erase_add_one hi; have := (mem_filter.mp hE).2; omega)
        have hjm : j ∈ E.erase i := hjEq ▸ mem_singleton_self j
        have hjE : j ∈ E := mem_of_mem_erase hjm
        have hEq : ({i, j} : Finset α) = E := by rw [← insert_erase hi, hjEq]
        have hmem : j ∈ ((shat1 A).erase i).filter fun k => ({i, k} : Finset α) ∈ shatteredPairs A :=
          mem_filter.mpr ⟨mem_erase.mpr ⟨(mem_erase.mp hjm).1, hsh_sub_s1 E hE hjE⟩, hEq ▸ hE⟩
        have := card_pos.mpr ⟨j, hmem⟩; omega
      have hV5 : ((shat1 A).erase x).card = 5 := by have := card_erase_add_one hx; omega
      refine ⟨(shat1 A).erase x, erase_subset _ _, hV5, eq_of_subset_of_card_le hsubV ?_⟩
      rw [card_powersetCard, hV5, show Nat.choose 5 2 = 10 by decide]; omega
  · intro hA10 hsh9
    have hch3 : Nat.choose 3 2 = 3 := by decide
    have hs1_ge5 : 5 ≤ (shat1 A).card := by
      by_contra! hle4
      have hsp := ac_card_le_shatter_sperner hac Subset.rfl
      change A.card ≤ (shat1 A).card.choose ((shat1 A).card / 2) at hsp
      interval_cases h : (shat1 A).card <;> norm_num [Nat.choose] at hsp <;> omega
    have hsh_ge9 : 9 ≤ (shatteredPairs A).card := by
      have := vc2_ac_quadratic_deficit 3 (by decide) _ hac hv rfl (by omega); omega
    refine ⟨by omega, ?_⟩
    by_cases hs5 : (shat1 A).card = 5
    · left
      exact ⟨shat1 A, Subset.rfl, hs5, fun E hE => mem_powersetCard.mpr ⟨hsh_sub_s1 E hE, (mem_filter.mp hE).2⟩⟩
    · have hs6 : (shat1 A).card = 6 := by omega
      by_cases hex0 : ∃ x ∈ shat1 A,
          (((shat1 A).erase x).filter fun i => ({x, i} : Finset α) ∈ shatteredPairs A).card = 0
      · left
        obtain ⟨x, hx, hd0⟩ := hex0
        have hV5 : ((shat1 A).erase x).card = 5 := by have := card_erase_add_one hx; omega
        refine ⟨(shat1 A).erase x, erase_subset _ _, hV5, fun E hE => mem_powersetCard.mpr ⟨fun i hi =>
          mem_erase.mpr ⟨fun e => ?_, hsh_sub_s1 E hE hi⟩, (mem_filter.mp hE).2⟩⟩
        subst e
        obtain ⟨j, hjEq⟩ := card_eq_one.mp (show (E.erase i).card = 1 by
          have := card_erase_add_one hi; have := (mem_filter.mp hE).2; omega)
        have hjm : j ∈ E.erase i := hjEq ▸ mem_singleton_self j
        have hEq : ({i, j} : Finset α) = E := by rw [← insert_erase hi, hjEq]
        have hmem : j ∈ ((shat1 A).erase i).filter fun k => ({i, k} : Finset α) ∈ shatteredPairs A :=
          mem_filter.mpr ⟨mem_erase.mpr ⟨(mem_erase.mp hjm).1, hsh_sub_s1 E hE (mem_of_mem_erase hjm)⟩, hEq ▸ hE⟩
        have := card_pos.mpr ⟨j, hmem⟩; omega
      · right
        push Not at hex0
        -- Show every `x ∈ shat1 A` has `deg_shat(x) ≥ 3`; since sum is `18 = 6 * 3`, all equal `3`!
        have hge3 : ∀ x ∈ shat1 A,
            3 ≤ (((shat1 A).erase x).filter fun i => ({x, i} : Finset α) ∈ shatteredPairs A).card := fun x hx => by
          by_contra! hle2
          have hdx_pos := hex0 x hx
          obtain ⟨_, _, hs1_sum, hsh_sum, hpart, hMpos, hNpos, hM1dx, hN1dx⟩ := split_shat1_t hv hx
          have her : ((shat1 A).erase x).card = 5 := by have := card_erase_add_one hx; omega
          set M := A.memberSubfamily x
          set N := A.nonMemberSubfamily x
          have hM2 : 2 ≤ M.card := by by_contra! h1; exact hdx_pos (hM1dx (by omega))
          have hN2 : 2 ≤ N.card := by by_contra! h1; exact hdx_pos (hN1dx (by omega))
          by_cases hM3 : (shat1 M).card + 3 ≤ M.card
          · have h1 := vc2_ac_quadratic_deficit 3 (by decide) _ (A := M) (link_ac hac x) (member_vc_t hv x) rfl (by omega)
            have h2 := hbound N (hac.subfamily (omit_sub A x)) (subfamily_vc hv (omit_sub A x)) hN2
            omega
          · by_cases hN3 : (shat1 N).card + 3 ≤ N.card
            · have h1 := vc2_ac_quadratic_deficit 3 (by decide) _ (A := N) (hac.subfamily (omit_sub A x))
                (subfamily_vc hv (omit_sub A x)) rfl (by omega)
              have h2 := hbound M (link_ac hac x) (member_vc_t hv x) hM2
              omega
            · by_cases hM2' : (shat1 M).card + 2 ≤ M.card
              · have hN1' : (shat1 N).card + 1 ≤ N.card := by omega
                have h1 := vc2_ac_shat_deficit_le_four _ (A := M) (link_ac hac x) (member_vc_t hv x) rfl hM2 hM2'
                have h2 := vc2_ac_shat_deficit_le _ (A := N) (hac.subfamily (omit_sub A x)) (subfamily_vc hv (omit_sub A x)) rfl hN2 hN1'
                omega
              · have hN2' : (shat1 N).card + 2 ≤ N.card := by omega
                have hM1' : (shat1 M).card + 1 ≤ M.card := by omega
                have h1 := vc2_ac_shat_deficit_le _ (A := M) (link_ac hac x) (member_vc_t hv x) rfl hM2 hM1'
                have h2 := vc2_ac_shat_deficit_le_four _ (A := N) (hac.subfamily (omit_sub A x)) (subfamily_vc hv (omit_sub A x)) rfl hN2 hN2'
                omega
        refine ⟨hs6, fun x hx => ?_⟩
        by_contra hne3
        have hge4 : 4 ≤ (((shat1 A).erase x).filter fun i => ({x, i} : Finset α) ∈ shatteredPairs A).card := by
          have := hge3 x hx; omega
        have hsum : 19 ≤ ∑ z ∈ shat1 A, (((shat1 A).erase z).filter fun i => ({z, i} : Finset α) ∈ shatteredPairs A).card := by
          have h1 : ∑ z ∈ (shat1 A).erase x, 3 ≤
              ∑ z ∈ (shat1 A).erase x, (((shat1 A).erase z).filter fun i => ({z, i} : Finset α) ∈ shatteredPairs A).card :=
            sum_le_sum fun z hz => hge3 z (mem_of_mem_erase hz)
          rw [sum_const, smul_eq_mul, show ((shat1 A).erase x).card = 5 by
            have := card_erase_add_one hx; omega] at h1
          have h2 := add_sum_erase (shat1 A)
            (fun z => (((shat1 A).erase z).filter fun i => ({z, i} : Finset α) ∈ shatteredPairs A).card) hx
          omega
        rw [sum_deg_shat1_t] at hsum; omega

/-- Degree obstruction for `(|C|, |shat C|) = (8, 1)` on 8 points with `|shadow 2 C| ≤ 15`:
at least 4 vertices of `W` are leaves of `C`, so:
- if `H = shadow 2 C` has size 14, at most 4 vertices have `deg_H ≥ 3`;
- if `shadow 2 C ⊆ H` and `|H| = 15`, at most 4 vertices have `deg_H ≥ 4`. -/
private theorem eight_one_shat_leaf_deg [Fintype α] {C : Finset (Finset α)} {W : Finset α}
    (hac : IsAC C) (hv : C.vcDim ≤ 2) (hl : Large 2 C)
    (hCW : usedPoints C ⊆ W) (hW8 : W.card = 8)
    (hC8 : C.card = 8) (hsh1 : (shatteredPairs C).card = 1)
    {H : Finset (Finset α)} (hCH : shadow 2 C ⊆ H)
    (_hH_sub : H ⊆ W.powersetCard 2) :
    (H.card = 14 → (W.filter fun y => 3 ≤ (H.filter fun E => y ∈ E).card).card ≤ 4) ∧
    (H.card = 15 → (W.filter fun y => 4 ≤ (H.filter fun E => y ∈ E).card).card ≤ 4) := by
  have hshC_ge14 : 14 ≤ (shadow 2 C).card := shat_le_one_eight_ge_fourteen hac hv hl hC8 (by omega)
  have hs1_le8 : (shat1 C).card ≤ 8 := hW8 ▸ card_le_card ((shat1_subset_used C).trans hCW)
  have hs1_eq8 : (shat1 C).card = 8 := by
    by_contra hne
    have := vc2_ac_shat_deficit_le _ hac hv rfl (by omega) (by omega); omega
  have hs1_eqW : shat1 C = W := eq_of_subset_of_card_le ((shat1_subset_used C).trans hCW) (by omega)
  obtain ⟨E0, hE0_eq⟩ := card_eq_one.mp hsh1
  have hE0m : E0 ∈ shatteredPairs C := hE0_eq ▸ mem_singleton_self E0
  have hE0_sub : E0 ⊆ W := hs1_eqW ▸ pair_subset_shat1 hE0m
  have hE0_c : E0.card = 2 := (mem_filter.mp hE0m).2
  let Z := W \ E0
  have hZc : Z.card = 6 := by rw [card_sdiff_of_subset hE0_sub, hW8, hE0_c]
  have hZ_leaf : ∀ y ∈ Z, (C.memberSubfamily y).card = 1 ∨ (C.nonMemberSubfamily y).card = 1 := fun y hy => by
    have hy1 : y ∈ shat1 C := hs1_eqW.symm ▸ (mem_sdiff.mp hy).1
    have hnyE0 : y ∉ E0 := (mem_sdiff.mp hy).2
    have hd0 : (((shat1 C).erase y).filter fun i => ({y, i} : Finset α) ∈ shatteredPairs C).card = 0 := by
      refine card_eq_zero.mpr (eq_empty_iff_forall_notMem.mpr fun i hi => ?_)
      have hm := (mem_filter.mp hi).2
      rw [hE0_eq, mem_singleton] at hm
      exact hnyE0 (hm ▸ mem_insert_self _ _)
    exact shat_le_one_leaf hac hv (by omega) (by omega) hy1 hd0
  let L0 := Z.filter fun y => (C.memberSubfamily y).card = 1
  let R0 := Z.filter fun y => (C.memberSubfamily y).card ≠ 1
  have hLR_part : L0.card + R0.card = 6 := by
    rw [card_filter_add_card_filter_not, hZc]
  have hR0_co : ∀ r ∈ R0, (C.nonMemberSubfamily r).card = 1 := fun r hr =>
    (hZ_leaf r (mem_filter.mp hr).1).resolve_left (mem_filter.mp hr).2
  -- Helper: every pair inside `R0 ∪ E0` belongs to `shadow 2 C`!
  have hRE_pairs : (R0 ∪ E0).powersetCard 2 ⊆ shadow 2 C := fun E hE => by
    obtain ⟨hEsub, hEc2⟩ := mem_powersetCard.mp hE
    obtain ⟨p, q, hpq, rfl⟩ := card_eq_two.mp hEc2
    have hp : p ∈ R0 ∪ E0 := hEsub (mem_insert_self _ _)
    have hq : q ∈ R0 ∪ E0 := hEsub (mem_insert_of_mem (mem_singleton_self _))
    by_cases hpqE0 : p ∈ E0 ∧ q ∈ E0
    · have hEq : ({p, q} : Finset α) = E0 := eq_of_subset_of_card_le
        (insert_subset_iff.mpr ⟨hpqE0.1, singleton_subset_iff.mpr hpqE0.2⟩) (by rw [card_pair hpq, hE0_c])
      obtain ⟨A, hAC, hEA⟩ := (mem_shatterer.mp (mem_filter.mp hE0m).1).exists_superset
      exact mem_shadow.mpr ⟨card_pair hpq, A, hAC, hEq.symm ▸ hEA⟩
    · -- At least one of `p, q` is in `R0` (misses only 1 set of `C`), and the other is in `≥ 2` sets of `C`!
      have hge2 : ∀ u ∈ R0 ∪ E0, 2 ≤ (C.filter fun A => u ∈ A).card := fun u hu => by
        rcases mem_union.mp hu with huR | huE0
        · have h1 := hR0_co u huR
          have h2 := card_memberSubfamily_add_card_nonMemberSubfamily u C
          have heq : (C.filter fun A => u ∈ A).card = (C.memberSubfamily u).card := by
            refine card_bij (fun A _ => A.erase u)
              (fun A hA => mem_memberSubfamily.mpr ⟨by rw [insert_erase (mem_filter.mp hA).2]; exact (mem_filter.mp hA).1, notMem_erase u A⟩)
              (fun A1 h1 A2 h2 he => by rw [← insert_erase (mem_filter.mp h1).2, ← insert_erase (mem_filter.mp h2).2, he])
              (fun S hS => ⟨insert u S, mem_filter.mpr ⟨(mem_memberSubfamily.mp hS).1, mem_insert_self _ _⟩,
                erase_insert (mem_memberSubfamily.mp hS).2⟩)
          omega
        · obtain ⟨A1, hA1, hEq1⟩ := mem_shatterer.mp (mem_filter.mp hE0m).1 (singleton_subset_iff.mpr huE0)
          obtain ⟨A2, hA2, hEq2⟩ := mem_shatterer.mp (mem_filter.mp hE0m).1 (Subset.rfl : E0 ⊆ E0)
          have hu1 : u ∈ A1 := (mem_inter.mp (hEq1.symm ▸ mem_singleton_self u)).2
          have hu2 : u ∈ A2 := (mem_inter.mp (hEq2.symm ▸ huE0)).2
          have h12 : A1 ≠ A2 := fun h => by
            have : ({u} : Finset α) = E0 := hEq1.symm.trans (h ▸ hEq2)
            have := congrArg card this; rw [card_singleton, hE0_c] at this; omega
          have hsub : ({A1, A2} : Finset (Finset α)) ⊆ C.filter fun A => u ∈ A :=
            insert_subset_iff.mpr ⟨mem_filter.mpr ⟨hA1, hu1⟩, singleton_subset_iff.mpr (mem_filter.mpr ⟨hA2, hu2⟩)⟩
          exact (card_pair h12) ▸ card_le_card hsub
      have hge7 : ∀ r ∈ R0, 7 ≤ (C.filter fun A => r ∈ A).card := fun r hr => by
        have h1 := hR0_co r hr
        have h2 := card_memberSubfamily_add_card_nonMemberSubfamily r C
        have heq : (C.filter fun A => r ∈ A).card = (C.memberSubfamily r).card := by
          refine card_bij (fun A _ => A.erase r)
            (fun A hA => mem_memberSubfamily.mpr ⟨by rw [insert_erase (mem_filter.mp hA).2]; exact (mem_filter.mp hA).1, notMem_erase r A⟩)
            (fun A1 h1 A2 h2 he => by rw [← insert_erase (mem_filter.mp h1).2, ← insert_erase (mem_filter.mp h2).2, he])
            (fun S hS => ⟨insert r S, mem_filter.mpr ⟨(mem_memberSubfamily.mp hS).1, mem_insert_self _ _⟩,
              erase_insert (mem_memberSubfamily.mp hS).2⟩)
        omega
      have hinter_pos : 0 < ((C.filter fun A => p ∈ A) ∩ (C.filter fun A => q ∈ A)).card := by
        have hu := card_union_add_card_inter (C.filter fun A => p ∈ A) (C.filter fun A => q ∈ A)
        have hle8 : ((C.filter fun A => p ∈ A) ∪ (C.filter fun A => q ∈ A)).card ≤ 8 :=
          (card_le_card (union_subset (filter_subset _ _) (filter_subset _ _))).trans (by omega)
        rcases mem_union.mp hp with hpR | hpE0
        · have := hge7 p hpR; have := hge2 q hq; omega
        · have hqR : q ∈ R0 := (mem_union.mp hq).resolve_right fun hqE0 => hpqE0 ⟨hpE0, hqE0⟩
          have := hge2 p hp; have := hge7 q hqR; omega
      obtain ⟨A, hA⟩ := card_pos.mp hinter_pos
      obtain ⟨hAp, hAq⟩ := mem_inter.mp hA
      exact mem_shadow.mpr ⟨card_pair hpq, A, (mem_filter.mp hAp).1,
        insert_subset_iff.mpr ⟨(mem_filter.mp hAp).2, singleton_subset_iff.mpr (mem_filter.mp hAq).2⟩⟩
  have hdisj_RE : Disjoint R0 E0 := disjoint_left.mpr fun i hi1 hi2 =>
    (mem_sdiff.mp (mem_filter.mp hi1).1).2 hi2
  -- Show `4 ≤ L0.card` whenever `(shadow 2 C).card ≤ 15`!
  have hL0_ge4 : (shadow 2 C).card ≤ 15 → 4 ≤ L0.card := fun hsh15 => by
    by_contra! hLlt4
    have hRge3 : 3 ≤ R0.card := by omega
    by_cases hRge4 : 4 ≤ R0.card
    · -- `|R0 ∪ E0| ≥ 6`, so `(R0 ∪ E0).powersetCard 2` has `≥ 15` pairs; plus any leaf in `L0` adds `≥ 2` pairs!
      have hRE6 : 6 ≤ (R0 ∪ E0).card := by rw [card_union_of_disjoint hdisj_RE, hE0_c]; omega
      have h15 : 15 ≤ ((R0 ∪ E0).powersetCard 2).card := by
        rw [card_powersetCard]
        exact (show 15 = Nat.choose 6 2 by decide).trans_le (Nat.choose_le_choose 2 hRE6)
      by_cases hRge5 : 5 ≤ R0.card
      · have hRE7 : 7 ≤ (R0 ∪ E0).card := by rw [card_union_of_disjoint hdisj_RE, hE0_c]; omega
        have h21 : 21 ≤ ((R0 ∪ E0).powersetCard 2).card := by
          rw [card_powersetCard]
          exact (show 21 = Nat.choose 7 2 by decide).trans_le (Nat.choose_le_choose 2 hRE7)
        have := card_le_card hRE_pairs; omega
      · have hL2 : L0.card = 2 := by omega
        obtain ⟨l, hl0⟩ := card_pos.mp (by omega : 0 < L0.card)
        have hlU : l ∈ usedPoints C := shat1_subset_used C (hs1_eqW.symm ▸ (mem_sdiff.mp (mem_filter.mp hl0).1).1)
        obtain ⟨A, hAC, hlA⟩ := mem_used.mp hlU
        have hA3 := hl A hAC
        obtain ⟨v, hv⟩ := card_pos.mp (show 0 < (A.erase l).card by have := card_erase_add_one hlA; omega)
        have hlv_sh : ({l, v} : Finset α) ∈ shadow 2 C := mem_shadow.mpr
          ⟨card_pair (mem_erase.mp hv).1.symm, A, hAC,
            insert_subset_iff.mpr ⟨hlA, singleton_subset_iff.mpr (mem_of_mem_erase hv)⟩⟩
        have hlv_not : ({l, v} : Finset α) ∉ (R0 ∪ E0).powersetCard 2 := fun hm => by
          have hlRE : l ∈ R0 ∪ E0 := (mem_powersetCard.mp hm).1 (mem_insert_self _ _)
          rcases mem_union.mp hlRE with h1 | h2
          · exact (mem_filter.mp h1).2 (mem_filter.mp hl0).2
          · exact (mem_sdiff.mp (mem_filter.mp hl0).1).2 h2
        have hc := card_le_card (insert_subset_iff.mpr ⟨hlv_sh, hRE_pairs⟩)
        rw [card_insert_of_notMem hlv_not] at hc; omega
    · -- `R0.card = 3`, `L0.card = 3`: `(R0 ∪ E0).powersetCard 2` has `10` pairs!
      have hR3 : R0.card = 3 := by omega
      have hL3 : L0.card = 3 := by omega
      have hRE5 : (R0 ∪ E0).card = 5 := by rw [card_union_of_disjoint hdisj_RE, hR3, hE0_c]
      have h10 : ((R0 ∪ E0).powersetCard 2).card = 10 := by
        rw [card_powersetCard, hRE5]; decide
      -- For each `l ∈ L0`, there is a unique `A_l ∈ C` containing `l`.
      -- If all 3 leaves live in distinct sets, each contributes `≥ 2` pairs touching `l` (no pair shared between two leaves!),
      -- giving `≥ 10 + 6 = 16 > 15` pairs!
      -- If two leaves share a set `A_0`, then at most 2 sets of `C` meet `L0`, leaving `≥ 6` sets of `C` inside `R0 ∪ E0` (5 pts),
      -- forcing `|shat C| ≥ 4 > 1`!
      let C_avoid := C.filter fun A => Disjoint A L0
      have hCa_sub : usedPoints C_avoid ⊆ R0 ∪ E0 := fun i hi => by
        obtain ⟨A, hA, hiA⟩ := mem_used.mp hi
        obtain ⟨hAC, hdisjA⟩ := mem_filter.mp hA
        have hiW : i ∈ W := hCW (in_used hAC hiA)
        by_cases hiE0 : i ∈ E0
        · exact mem_union_right _ hiE0
        · have hiZ : i ∈ Z := mem_sdiff.mpr ⟨hiW, hiE0⟩
          refine mem_union_left _ (mem_filter.mpr ⟨hiZ, fun hM1 => ?_⟩)
          exact disjoint_left.mp hdisjA hiA (mem_filter.mpr ⟨hiZ, hM1⟩)
      have hCa_le5 : C_avoid.card ≤ 5 := by
        by_contra! hge6
        have hdef := vc2_ac_shat_deficit_le_on (A := C_avoid) (hac.subfamily (filter_subset _ _))
          (subfamily_vc hv (filter_subset _ _)) hCa_sub (by omega) (by omega)
        have hsh_le := card_le_card (shatteredPairs_mono (filter_subset (fun A => Disjoint A L0) C))
        change (shatteredPairs C_avoid).card ≤ (shatteredPairs C).card at hsh_le
        omega
      -- Every `l ∈ L0` has a unique set `A_l ∈ C \ C_avoid`; since `|C \ C_avoid| ≥ 3 = |L0|`,
      -- no two leaves in `L0` can share the same set `A ∈ C`!
      have hno_share : ∀ l1 ∈ L0, ∀ l2 ∈ L0, l1 ≠ l2 → ∀ A ∈ C, l1 ∈ A → l2 ∉ A := by
        intro l1 hl1 l2 hl2 h12 A0 hA0C hl1A0 hl2A0
        -- Every `A ∈ C` meeting `L0` contains some `l ∈ L0`, and for each `l` there is only 1 such `A`!
        let C_hit := C.filter fun A => ¬ Disjoint A L0
        have hpart_hit : C_avoid.card + C_hit.card = 8 := by
          rw [card_filter_add_card_filter_not, hC8]
        have hhit_ge3 : 3 ≤ C_hit.card := by omega
        -- Map each `A ∈ C_hit \ {A0}` to a leaf `l ∈ L0 \ {l1, l2}` it contains; wait:
        -- `|L0 \ {l1, l2}| = 1`, while `|C_hit \ {A0}| ≥ 2`, so some leaf `l3 ∈ L0` lies in TWO distinct sets of `C`,
        -- contradicting `|C.memberSubfamily l3| = 1`!
        have hA0_hit : A0 ∈ C_hit := mem_filter.mpr ⟨hA0C, fun hd => disjoint_left.mp hd hl1A0 hl1⟩
        have hch_er : 2 ≤ (C_hit.erase A0).card := by have := card_erase_add_one hA0_hit; omega
        obtain ⟨A1, hA1m, A2, hA2m, hA12⟩ := one_lt_card.mp (by omega : 1 < (C_hit.erase A0).card)
        have hget_leaf : ∀ A ∈ C_hit.erase A0, ∃ l ∈ L0.erase l1 |>.erase l2, l ∈ A := fun A hAm => by
          have hAne0 : A ≠ A0 := (mem_erase.mp hAm).1
          obtain ⟨hAC, hnd⟩ := mem_filter.mp (mem_of_mem_erase hAm)
          rw [Finset.not_disjoint_iff] at hnd
          obtain ⟨l, hlA, hlL0⟩ := hnd
          have hne_l1 : l ≠ l1 := fun e => by
            subst e
            have hM1 := (mem_filter.mp hl1).2
            obtain ⟨S0, hS0⟩ := card_eq_one.mp hM1
            have h1 : A.erase l ∈ C.memberSubfamily l := mem_memberSubfamily.mpr ⟨by rwa [insert_erase hlA], notMem_erase l A⟩
            have h2 : A0.erase l ∈ C.memberSubfamily l := mem_memberSubfamily.mpr ⟨by rwa [insert_erase hl1A0], notMem_erase l A0⟩
            rw [hS0, mem_singleton] at h1 h2
            exact hAne0 (by rw [← insert_erase hlA, ← insert_erase hl1A0, h1, h2])
          have hne_l2 : l ≠ l2 := fun e => by
            subst e
            have hM1 := (mem_filter.mp hl2).2
            obtain ⟨S0, hS0⟩ := card_eq_one.mp hM1
            have h1 : A.erase l ∈ C.memberSubfamily l := mem_memberSubfamily.mpr ⟨by rwa [insert_erase hlA], notMem_erase l A⟩
            have h2 : A0.erase l ∈ C.memberSubfamily l := mem_memberSubfamily.mpr ⟨by rwa [insert_erase hl2A0], notMem_erase l A0⟩
            rw [hS0, mem_singleton] at h1 h2
            exact hAne0 (by rw [← insert_erase hlA, ← insert_erase hl2A0, h1, h2])
          exact ⟨l, mem_erase.mpr ⟨hne_l2, mem_erase.mpr ⟨hne_l1, hlL0⟩⟩, hlA⟩
        obtain ⟨x1, hx1m, hx1A1⟩ := hget_leaf A1 hA1m
        obtain ⟨x2, hx2m, hx2A2⟩ := hget_leaf A2 hA2m
        have hrem1 : ((L0.erase l1).erase l2).card = 1 := by
          have h1 := card_erase_add_one hl1
          have h2 := card_erase_add_one (mem_erase.mpr ⟨h12.symm, hl2⟩)
          omega
        obtain ⟨l3, hl3eq⟩ := card_eq_one.mp hrem1
        have hx13 : x1 = l3 := mem_singleton.mp (hl3eq ▸ hx1m)
        have hx23 : x2 = l3 := mem_singleton.mp (hl3eq ▸ hx2m)
        rw [hx13] at hx1m hx1A1
        rw [hx23] at hx2m hx2A2
        have hl3L0 : l3 ∈ L0 := mem_of_mem_erase (mem_of_mem_erase hx1m)
        obtain ⟨S0, hS0⟩ := card_eq_one.mp (mem_filter.mp hl3L0).2
        have hm1 : A1.erase l3 ∈ C.memberSubfamily l3 :=
          mem_memberSubfamily.mpr ⟨by rw [insert_erase hx1A1]; exact (mem_filter.mp (mem_of_mem_erase hA1m)).1, notMem_erase l3 A1⟩
        have hm2 : A2.erase l3 ∈ C.memberSubfamily l3 :=
          mem_memberSubfamily.mpr ⟨by rw [insert_erase hx2A2]; exact (mem_filter.mp (mem_of_mem_erase hA2m)).1, notMem_erase l3 A2⟩
        rw [hS0, mem_singleton] at hm1 hm2
        exact hA12 (by rw [← insert_erase hx1A1, ← insert_erase hx2A2, hm1, hm2])
      -- Now each `l ∈ L0` has `≥ 2` incident pairs in `shadow 2 C`, all disjoint from `(R0 ∪ E0).powersetCard 2`
      -- and pairwise disjoint across distinct `l ∈ L0` (by `hno_share`)!
      let leafPairs (l : α) := (nbr l C).image fun v => ({l, v} : Finset α)
      have hlp_ge2 : ∀ l ∈ L0, 2 ≤ (leafPairs l).card := fun l hl0 => by
        have hlU : l ∈ usedPoints C := shat1_subset_used C (hs1_eqW.symm ▸ (mem_sdiff.mp (mem_filter.mp hl0).1).1)
        obtain ⟨A, hAC, hlA⟩ := mem_used.mp hlU
        have hA3 := hl A hAC
        have hnbr2 : 2 ≤ (nbr l C).card := by
          have hsub : A.erase l ⊆ nbr l C := fun i hi =>
            mem_nbr.mpr ⟨(mem_erase.mp hi).1, A, hAC, hlA, mem_of_mem_erase hi⟩
          have := card_erase_add_one hlA; exact (by omega : 2 ≤ (A.erase l).card).trans (card_le_card hsub)
        rw [card_image_of_injOn fun v1 hv1 v2 _ he => by
          have h1 : v1 ∈ ({l, v2} : Finset α) := by rw [← he]; exact mem_insert_of_mem (mem_singleton_self _)
          exact mem_singleton.mp ((mem_insert.mp h1).resolve_left (mem_nbr.mp hv1).1)]
        exact hnbr2
      have hlp_sub : ∀ l ∈ L0, leafPairs l ⊆ shadow 2 C := fun l _ E hE => by
        obtain ⟨v, hv, rfl⟩ := mem_image.mp hE
        obtain ⟨hvl, A, hAC, hlA, hvA⟩ := mem_nbr.mp hv
        exact mem_shadow.mpr ⟨card_pair hvl.symm, A, hAC,
          insert_subset_iff.mpr ⟨hlA, singleton_subset_iff.mpr hvA⟩⟩
      have hlp_disj_RE : Disjoint (L0.biUnion leafPairs) ((R0 ∪ E0).powersetCard 2) :=
        disjoint_left.mpr fun E h1 h2 => by
          obtain ⟨l, hl0, hEl⟩ := mem_biUnion.mp h1
          obtain ⟨v, _, rfl⟩ := mem_image.mp hEl
          have hlRE : l ∈ R0 ∪ E0 := (mem_powersetCard.mp h2).1 (mem_insert_self _ _)
          rcases mem_union.mp hlRE with hR | hE
          · exact (mem_filter.mp hR).2 (mem_filter.mp hl0).2
          · exact (mem_sdiff.mp (mem_filter.mp hl0).1).2 hE
      have hlp_pw : (L0 : Set α).PairwiseDisjoint leafPairs := fun l1 hl1 l2 hl2 h12 =>
        disjoint_left.mpr fun E hE1 hE2 => by
          obtain ⟨v1, hv1, rfl⟩ := mem_image.mp hE1
          obtain ⟨v2, _, hEq⟩ := mem_image.mp hE2
          have hl2in : l2 ∈ ({l1, v1} : Finset α) := hEq ▸ mem_insert_self _ _
          have hv1_eq : v1 = l2 := (mem_singleton.mp ((mem_insert.mp hl2in).resolve_left h12.symm)).symm
          obtain ⟨_, A, hAC, hl1A, hv1A⟩ := mem_nbr.mp hv1
          exact hno_share l1 hl1 l2 hl2 h12 A hAC hl1A (hv1_eq ▸ hv1A)
      have hbi_ge6 : 6 ≤ (L0.biUnion leafPairs).card := by
        rw [card_biUnion hlp_pw]
        calc 6 = ∑ _l ∈ L0, 2 := by rw [sum_const, hL3]; decide
          _ ≤ ∑ l ∈ L0, (leafPairs l).card := sum_le_sum hlp_ge2
      have htot := card_le_card (union_subset (biUnion_subset.mpr hlp_sub) hRE_pairs)
      rw [card_union_of_disjoint hlp_disj_RE, h10] at htot
      omega
  -- Helper: for any leaf `y ∈ L0`, `(nbr y C).card + 12 ≤ (shadow 2 C).card`!
  have hleaf_deg_ub : ∀ y ∈ L0, (nbr y C).card + 12 ≤ (shadow 2 C).card := fun y hy => by
    have hMy1 : (C.memberSubfamily y).card = 1 := (mem_filter.mp hy).2
    set N := C.nonMemberSubfamily y
    have hN7 : N.card = 7 := by
      have h := card_memberSubfamily_add_card_nonMemberSubfamily y C
      change (C.memberSubfamily y).card + N.card = C.card at h
      omega
    have hNs1 : (shatteredPairs N).card ≤ 1 := by
      have h := card_le_card (shatteredPairs_mono (omit_sub C y))
      change (shatteredPairs N).card ≤ (shatteredPairs C).card at h
      omega
    have hN12 := shat_le_one_seven_ge_twelve (C := N) (hac.subfamily (omit_sub C y)) (subfamily_vc hv (omit_sub C y))
      (hl.subfamily (omit_sub C y)) hN7 hNs1
    have hsp := shadow_two_split_t C y
    change (nbr y C).card + (shadow 2 (C.memberSubfamily y) ∪ shadow 2 N).card ≤ (shadow 2 C).card at hsp
    have := card_le_card (subset_union_right : shadow 2 N ⊆ shadow 2 (C.memberSubfamily y) ∪ shadow 2 N)
    omega
  -- Note: for every `y ∈ usedPoints C`, `(shadow 2 C |>.filter (y ∈ ·)).card = (nbr y C).card`.
  have hdeg_sh_eq : ∀ y ∈ W, ((shadow 2 C).filter fun E => y ∈ E).card = (nbr y C).card := fun y _ => by
    have hi : Set.InjOn (fun i => ({y, i} : Finset α)) (nbr y C) := fun i hi j _ he => by
      have h1 : i ∈ ({y, j} : Finset α) := by dsimp only at he; rw [← he]; exact mem_insert_of_mem (mem_singleton_self _)
      exact mem_singleton.mp ((mem_insert.mp h1).resolve_left (mem_nbr.mp hi).1)
    rw [← card_image_of_injOn hi]
    congr 1; ext E; simp only [mem_filter, mem_image]
    constructor
    · rintro ⟨hE, hyE⟩
      obtain ⟨hEc, A, hAC, hEA⟩ := mem_shadow.mp hE
      obtain ⟨i, hiEq⟩ := card_eq_one.mp (show (E.erase y).card = 1 by have := card_erase_add_one hyE; omega)
      have him : i ∈ E.erase y := hiEq ▸ mem_singleton_self i
      exact ⟨i, mem_nbr.mpr ⟨(mem_erase.mp him).1, A, hAC, hEA hyE, hEA (mem_of_mem_erase him)⟩,
        by rw [← insert_erase hyE, hiEq]⟩
    · rintro ⟨i, hi, rfl⟩
      obtain ⟨hiy, A, hAC, hyA, hiA⟩ := mem_nbr.mp hi
      exact ⟨mem_shadow.mpr ⟨card_pair hiy.symm, A, hAC,
        insert_subset_iff.mpr ⟨hyA, singleton_subset_iff.mpr hiA⟩⟩, mem_insert_self _ _⟩
  constructor
  · intro hH14
    have hsh_le14 : (shadow 2 C).card ≤ 14 := (card_le_card hCH).trans (by omega)
    have hHeq : H = shadow 2 C := eq_of_subset_of_card_le hCH (by omega) |>.symm
    have hL4 : 4 ≤ L0.card := hL0_ge4 (by omega)
    have hsub : W.filter (fun y => 3 ≤ (H.filter fun E => y ∈ E).card) ⊆ W \ L0 := fun y hy => by
      obtain ⟨hyW, hd3⟩ := mem_filter.mp hy
      refine mem_sdiff.mpr ⟨hyW, fun hyL0 => ?_⟩
      have hle2 := hleaf_deg_ub y hyL0
      rw [hHeq, hdeg_sh_eq y hyW] at hd3
      omega
    have hLsubW : L0 ⊆ W := fun y hy => (mem_sdiff.mp (mem_filter.mp hy).1).1
    have hc := card_le_card hsub
    rw [card_sdiff_of_subset hLsubW, hW8] at hc
    omega
  · intro hH15
    have hsh_le15 : (shadow 2 C).card ≤ 15 := (card_le_card hCH).trans (by omega)
    have hL4 : 4 ≤ L0.card := hL0_ge4 hsh_le15
    have hsub : W.filter (fun y => 4 ≤ (H.filter fun E => y ∈ E).card) ⊆ W \ L0 := fun y hy => by
      obtain ⟨hyW, hd4⟩ := mem_filter.mp hy
      refine mem_sdiff.mpr ⟨hyW, fun hyL0 => ?_⟩
      have hdegC : (nbr y C).card + 12 ≤ (shadow 2 C).card := hleaf_deg_ub y hyL0
      have hdiff_le : (H \ shadow 2 C).card = 15 - (shadow 2 C).card := by
        have := card_sdiff_add_card_eq_card hCH; omega
      have hHdeg_le : (H.filter fun E => y ∈ E).card ≤
          ((shadow 2 C).filter fun E => y ∈ E).card + (H \ shadow 2 C).card := by
        have hpart_y : H.filter (fun E => y ∈ E) ⊆ ((shadow 2 C).filter fun E => y ∈ E) ∪ (H \ shadow 2 C) :=
          fun E hE => by
            obtain ⟨hEH, hyE⟩ := mem_filter.mp hE
            by_cases hEC : E ∈ shadow 2 C
            · exact mem_union_left _ (mem_filter.mpr ⟨hEC, hyE⟩)
            · exact mem_union_right _ (mem_sdiff.mpr ⟨hEH, hEC⟩)
        exact (card_le_card hpart_y).trans (card_union_le _ _)
      rw [hdeg_sh_eq y hyW] at hHdeg_le
      omega
    have hLsubW : L0 ⊆ W := fun y hy => (mem_sdiff.mp (mem_filter.mp hy).1).1
    have hc := card_le_card hsub
    rw [card_sdiff_of_subset hLsubW, hW8] at hc
    omega

/-- On 4 points `V`, any 5-set antichain `B` equals `V.powersetCard 2 \ {e0}` for some pair `e0`,
so its 4 shattered pairs form a triangle-free `C_4` (missing `e0` and `V \ e0`). -/
private theorem four_pt_five_ac_c4 [Fintype α] {B : Finset (Finset α)} {V : Finset α}
    (hac : IsAC B) (hsub : usedPoints B ⊆ V) (hV4 : V.card = 4) (hB5 : B.card = 5)
    (hsh4 : (shatteredPairs B).card = 4) :
    ∃ e0 ∈ V.powersetCard 2, shatteredPairs B = V.powersetCard 2 \ {e0, V \ e0} := by
  have hB2 : B ⊆ V.powersetCard 2 := fun S hS => by
    have hSV : S ⊆ V := (in_used hS).trans hsub
    have hSle4 : S.card ≤ 4 := hV4 ▸ card_le_card hSV
    by_cases hS2 : S.card = 2
    · exact mem_powersetCard.mpr ⟨hSV, hS2⟩
    · exfalso
      by_cases hS0 : S.card = 0
      · have hSe : S = ∅ := card_eq_zero.mp hS0
        have hB1 : B ⊆ {S} := fun T hT => mem_singleton.mpr (hac S hS T hT (by rw [hSe]; exact empty_subset _)).symm
        have := (card_le_card hB1).trans_eq (card_singleton S); omega
      by_cases hS4 : S.card = 4
      · have hSVeq : S = V := eq_of_subset_of_card_le hSV (by omega)
        have hB1 : B ⊆ {S} := fun T hT => mem_singleton.mpr (hac T hT S hS (hSVeq ▸ (in_used hT).trans hsub))
        have := (card_le_card hB1).trans_eq (card_singleton S); omega
      by_cases hS1 : S.card = 1
      · obtain ⟨p, rfl⟩ := card_eq_one.mp hS1
        have hrest : B.erase {p} ⊆ (V.erase p).powerset := fun T hT => by
          obtain ⟨hTne, hTB⟩ := mem_erase.mp hT
          refine mem_powerset.mpr fun i hi => mem_erase.mpr ⟨fun e => ?_, hsub (in_used hTB hi)⟩
          exact hTne (hac {p} hS T hTB (singleton_subset_iff.mpr (e ▸ hi))).symm
        have hsp := ac_sperner (hac.subfamily (erase_subset {p} B))
        have hU3 : (usedPoints (B.erase {p})).card ≤ 3 := by
          have h1 : usedPoints (B.erase {p}) ⊆ V.erase p := fun i hi => by
            obtain ⟨T, hT, hiT⟩ := mem_used.mp hi
            exact mem_powerset.mp (hrest hT) hiT
          have h2 := card_erase_add_one (hSV (mem_singleton_self p))
          exact (card_le_card h1).trans (by omega)
        have hch : (usedPoints (B.erase {p})).card.choose ((usedPoints (B.erase {p})).card / 2) ≤ 3 := by
          interval_cases h : (usedPoints (B.erase {p})).card <;> decide
        have := card_erase_add_one hS; omega
      · have hS3 : S.card = 3 := by omega
        obtain ⟨q, hqEq⟩ := card_eq_one.mp (show (V \ S).card = 1 by rw [card_sdiff_of_subset hSV, hV4, hS3])
        have hqVS : q ∈ V \ S := hqEq ▸ mem_singleton_self q
        have hrest_in : ∀ T ∈ B.erase S, q ∈ T := fun T hT => by
          obtain ⟨hTne, hTB⟩ := mem_erase.mp hT
          by_contra hnqT
          have hTS : T ⊆ S := fun i hi => by
            by_contra hniS
            have : i ∈ V \ S := mem_sdiff.mpr ⟨hsub (in_used hTB hi), hniS⟩
            rw [hqEq, mem_singleton] at this; exact hnqT (this ▸ hi)
          exact hTne (hac T hTB S hS hTS)
        have hsp := ac_sperner (link_ac hac q)
        have hU3 : (usedPoints (B.memberSubfamily q)).card ≤ 3 := by
          have hsub3 : usedPoints (B.memberSubfamily q) ⊆ V.erase q :=
            (member_used_sub_erase_t B q).trans (erase_subset_erase q hsub)
          have h2 := card_erase_add_one (mem_sdiff.mp hqVS).1
          exact (card_le_card hsub3).trans (by omega)
        have hch : (usedPoints (B.memberSubfamily q)).card.choose ((usedPoints (B.memberSubfamily q)).card / 2) ≤ 3 := by
          interval_cases h : (usedPoints (B.memberSubfamily q)).card <;> decide
        have hle_m : (B.erase S).card ≤ (B.memberSubfamily q).card := by
          refine card_le_card_of_injOn (·.erase q)
            (fun T hT => mem_memberSubfamily.mpr ⟨by rw [insert_erase (hrest_in T hT)]; exact mem_of_mem_erase hT, notMem_erase q T⟩)
            (fun T1 h1 T2 h2 he => by dsimp only at he; rw [← insert_erase (hrest_in T1 h1), ← insert_erase (hrest_in T2 h2), he])
        have := card_erase_add_one hS; omega
  have hmiss1 : (V.powersetCard 2 \ B).card = 1 := by
    have := card_sdiff_add_card_eq_card hB2
    rw [card_powersetCard, hV4, show Nat.choose 4 2 = 6 by decide, hB5] at this; omega
  obtain ⟨e0, he0_eq⟩ := card_eq_one.mp hmiss1
  have he0_m : e0 ∈ V.powersetCard 2 \ B := he0_eq ▸ mem_singleton_self e0
  obtain ⟨he0_p, he0_nB⟩ := mem_sdiff.mp he0_m
  obtain ⟨he0V, he0c⟩ := mem_powersetCard.mp he0_p
  have he'_p : V \ e0 ∈ V.powersetCard 2 := mem_powersetCard.mpr ⟨sdiff_subset, by rw [card_sdiff_of_subset he0V, hV4, he0c]⟩
  have hne_ee : e0 ≠ V \ e0 := fun h => by
    obtain ⟨a, ha⟩ := card_pos.mp (by omega : 0 < e0.card)
    exact (mem_sdiff.mp (h ▸ ha)).2 ha
  have hsh_sub : shatteredPairs B ⊆ V.powersetCard 2 \ {e0, V \ e0} := fun E hE => by
    obtain ⟨hsh, hEc⟩ := mem_filter.mp hE
    obtain ⟨S, hSB, hES⟩ := (mem_shatterer.mp hsh).exists_superset
    have hSp := mem_powersetCard.mp (hB2 hSB)
    have hESeq : E = S := eq_of_subset_of_card_le hES (by omega)
    refine mem_sdiff.mpr ⟨hESeq ▸ hB2 hSB, fun hm => ?_⟩
    rcases mem_insert.mp hm with rfl | hm'
    · exact he0_nB (hESeq ▸ hSB)
    · have hEeq : E = V \ e0 := mem_singleton.mp hm'
      obtain ⟨T, hTB, hTEq⟩ := mem_shatterer.mp hsh (empty_subset E)
      have hTp := mem_powersetCard.mp (hB2 hTB)
      have hT_sub : T ⊆ e0 := fun i hi => by
        by_contra hnie0
        have hiE : i ∈ E := hEeq.symm ▸ mem_sdiff.mpr ⟨hTp.1 hi, hnie0⟩
        exact notMem_empty i (hTEq ▸ mem_inter.mpr ⟨hiE, hi⟩)
      have hTeq : T = e0 := eq_of_subset_of_card_le hT_sub (by omega)
      exact he0_nB (hTeq ▸ hTB)
  have hcard4 : (V.powersetCard 2 \ {e0, V \ e0}).card = 4 := by
    have hsub2 : ({e0, V \ e0} : Finset (Finset α)) ⊆ V.powersetCard 2 :=
      insert_subset_iff.mpr ⟨he0_p, singleton_subset_iff.mpr he'_p⟩
    rw [card_sdiff_of_subset hsub2, card_powersetCard, hV4, show Nat.choose 4 2 = 6 by decide, card_pair hne_ee]
  exact ⟨e0, he0_p, eq_of_subset_of_card_le hsh_sub (by omega)⟩

/-- VC-1 `K_5 ⊔ K_4` and `K_5 ⊔ C_4` obstruction: no VC-1 antichain `C` (`Large 2 C`) can have
- `|C| = 8` with `shadow 2 C = V1.powersetCard 2 ∪ V2.powersetCard 2` (`|V1| = 5, |V2| = 4`, disjoint pair sets);
- `|C| = 7` with `shadow 2 C = V1.powersetCard 2 ∪ (V2.powersetCard 2 \ {e0, V2 \ e0})` (`|V1| = 5, |V2| = 4`, disjoint pair sets). -/
private theorem vc1_k5_union_kill [Fintype α] {C : Finset (Finset α)} {W V1 V2 : Finset α}
    (hac : IsAC C) (hv1 : C.vcDim ≤ 1) (hl : Large 2 C)
    (hV1W : V1 ⊆ W) (hV2W : V2 ⊆ W) (hW8 : W.card = 8) (hV1 : V1.card = 5) (hV2 : V2.card = 4) :
    (C.card = 8 → Disjoint (V1.powersetCard 2) (V2.powersetCard 2) →
      shadow 2 C ⊆ V1.powersetCard 2 ∪ V2.powersetCard 2 → False) ∧
    (∀ e0 ∈ V2.powersetCard 2, C.card = 7 →
      Disjoint (V1.powersetCard 2) (V2.powersetCard 2 \ {e0, V2 \ e0}) →
      shadow 2 C ⊆ V1.powersetCard 2 ∪ (V2.powersetCard 2 \ {e0, V2 \ e0}) → False) := by
  -- Helper: if `CA ⊆ C` has `|CA| = 5`, all sets `⊆ V1`, and some `S0 ∈ C` is disjoint from `U ⊆ V1` (`|U| ≥ 3`),
  -- then `{S ∩ U : S ∈ CA}` is a chain, forcing `|CA| ≤ 4`, contradiction!
  have hchain_kill : ∀ (CA : Finset (Finset α)) (U : Finset α) (S0 : Finset α),
      CA ⊆ C → (∀ S ∈ CA, S ⊆ V1) → CA.card = 5 → U ⊆ V1 → 3 ≤ U.card →
      S0 ∈ C → Disjoint S0 U → False := by
    intro CA U S0 hCAC hCAV1 hCA5 hUV1 hU3 hS0C hdisjS0
    -- By `vc1_large2_shadow_ge_double`, `|shadow 2 CA| ≥ 10`, so `shadow 2 CA = V1.powersetCard 2`!
    have hsh10 := (vc1_large2_shadow_ge_double 5 (hac.subfamily hCAC) (subfamily_vc hv1 hCAC)
      (hl.subfamily hCAC) hCA5).2 (by omega)
    have hsh_sub : shadow 2 CA ⊆ V1.powersetCard 2 := fun E hE => by
      obtain ⟨hEc, S, hS, hES⟩ := mem_shadow.mp hE
      exact mem_powersetCard.mpr ⟨hES.trans (hCAV1 S hS), hEc⟩
    have hsh_eq : shadow 2 CA = V1.powersetCard 2 := eq_of_subset_of_card_le hsh_sub (by
      rw [card_powersetCard, hV1, show Nat.choose 5 2 = 10 by decide]; omega)
    -- Therefore for any `A, B ∈ CA`, `A ∩ U` and `B ∩ U` are comparable!
    have hcomp : ∀ A ∈ CA, ∀ B ∈ CA, A ∩ U ⊆ B ∩ U ∨ B ∩ U ⊆ A ∩ U := fun A hA B hB => by
      by_contra hnc; push Not at hnc
      obtain ⟨a, haA, haU, hnaB⟩ : ∃ a, a ∈ A ∧ a ∈ U ∧ a ∉ B := by
        obtain ⟨a, ha⟩ := Finset.not_subset.mp hnc.1
        exact ⟨a, (mem_inter.mp ha.1).1, (mem_inter.mp ha.1).2, fun h => ha.2 (mem_inter.mpr ⟨h, (mem_inter.mp ha.1).2⟩)⟩
      obtain ⟨b, hbB, hbU, hnbA⟩ : ∃ b, b ∈ B ∧ b ∈ U ∧ b ∉ A := by
        obtain ⟨b, hb⟩ := Finset.not_subset.mp hnc.2
        exact ⟨b, (mem_inter.mp hb.1).1, (mem_inter.mp hb.1).2, fun h => hb.2 (mem_inter.mpr ⟨h, (mem_inter.mp hb.1).2⟩)⟩
      have hab : a ≠ b := fun e => hnbA (e ▸ haA)
      have hab_sh : ({a, b} : Finset α) ∈ shadow 2 CA := hsh_eq.symm ▸ mem_powersetCard.mpr
        ⟨insert_subset_iff.mpr ⟨hUV1 haU, singleton_subset_iff.mpr (hUV1 hbU)⟩, card_pair hab⟩
      obtain ⟨_, D, hDCA, habD⟩ := mem_shadow.mp hab_sh
      have hsh : C.Shatters {a, b} := fun T hT => by
        by_cases haT : a ∈ T <;> by_cases hbT : b ∈ T
        · refine ⟨D, hCAC hDCA, ?_⟩
          ext i; simp only [mem_inter, mem_insert, mem_singleton]
          exact ⟨fun ⟨hi, _⟩ => by rcases hi with rfl | rfl; exact haT; exact hbT,
            fun hiT => by
              have hia := hT hiT; simp only [mem_insert, mem_singleton] at hia
              exact ⟨hia, habD (hT hiT)⟩⟩
        · refine ⟨A, hCAC hA, ?_⟩
          ext i; simp only [mem_inter, mem_insert, mem_singleton]
          constructor
          · rintro ⟨rfl | rfl, hiA⟩; exact haT; exact (hnbA hiA).elim
          · intro hiT
            rcases mem_insert.mp (hT hiT) with rfl | hi'
            · exact ⟨Or.inl rfl, haA⟩
            · exact (hbT (mem_singleton.mp hi' ▸ hiT)).elim
        · refine ⟨B, hCAC hB, ?_⟩
          ext i; simp only [mem_inter, mem_insert, mem_singleton]
          constructor
          · rintro ⟨rfl | rfl, hiB⟩; exact (hnaB hiB).elim; exact hbT
          · intro hiT
            rcases mem_insert.mp (hT hiT) with rfl | hi'
            · exact (haT hiT).elim
            · exact ⟨Or.inr (mem_singleton.mp hi'), mem_singleton.mp hi' ▸ hbB⟩
        · refine ⟨S0, hS0C, ?_⟩
          ext i; simp only [mem_inter, mem_insert, mem_singleton]
          constructor
          · rintro ⟨rfl | rfl, hiS0⟩
            · exact (disjoint_left.mp hdisjS0 hiS0 haU).elim
            · exact (disjoint_left.mp hdisjS0 hiS0 hbU).elim
          · intro hiT
            rcases mem_insert.mp (hT hiT) with rfl | hi'
            · exact (haT hiT).elim
            · exact (hbT (mem_singleton.mp hi' ▸ hiT)).elim
      have := hsh.card_le_vcDim.trans hv1; rw [card_pair hab] at this; omega
    -- Now count `CA` by fiber over `S ↦ S ∩ U`!
    -- Wait: the image `I = CA.image (· ∩ U)` is a chain of subsets of `U`, and every `S ∈ CA` has `3 ≤ |S|` and `S \ U ⊆ V1 \ U` (`|V1 \ U| ≤ 2`)!
    -- Even cleaner: split `U.card = 4` vs `U.card = 3`!
    have hV1U : (V1 \ U).card = 5 - U.card := by rw [card_sdiff_of_subset hUV1, hV1]
    by_cases hU4 : 4 ≤ U.card
    · -- `|V1 \ U| ≤ 1`: if `A ∩ U = B ∩ U`, then `A \ U` and `B \ U` are subsets of a `≤ 1`-set, so comparable -> `A ⊆ B` or `B ⊆ A` -> `A = B`!
      have hinj : Set.InjOn (fun S => S ∩ U) (CA : Set (Finset α)) := fun A hA B hB heq => by
        dsimp only at heq
        have hcomp_sdiff : A \ U ⊆ B \ U ∨ B \ U ⊆ A \ U := by
          have hA_sub : A \ U ⊆ V1 \ U := sdiff_subset_sdiff (hCAV1 A hA) Subset.rfl
          have hB_sub : B \ U ⊆ V1 \ U := sdiff_subset_sdiff (hCAV1 B hB) Subset.rfl
          by_cases hAe : A \ U = ∅
          · left; rw [hAe]; exact empty_subset _
          · right
            have h1 : (A \ U).card = 1 := le_antisymm ((card_le_card hA_sub).trans (by omega))
              (card_pos.mpr (nonempty_iff_ne_empty.mpr hAe))
            have hEq : A \ U = V1 \ U := eq_of_subset_of_card_le hA_sub (by omega)
            exact hEq.symm ▸ hB_sub
        rcases hcomp_sdiff with h | h
        · refine hac A (hCAC hA) B (hCAC hB) fun i hi => ?_
          by_cases hiU : i ∈ U
          · exact (mem_inter.mp (heq ▸ mem_inter.mpr ⟨hi, hiU⟩)).1
          · exact (mem_sdiff.mp (h (mem_sdiff.mpr ⟨hi, hiU⟩))).1
        · refine (hac B (hCAC hB) A (hCAC hA) fun i hi => ?_).symm
          by_cases hiU : i ∈ U
          · exact (mem_inter.mp (heq.symm ▸ mem_inter.mpr ⟨hi, hiU⟩)).1
          · exact (mem_sdiff.mp (h (mem_sdiff.mpr ⟨hi, hiU⟩))).1
      -- And every `S ∩ U` has size `≥ 2` (`|S| ≥ 3, |S \ U| ≤ 1`), so `S ↦ (S ∩ U).card` is ALSO injective on the chain `CA` (values in `{2, 3, 4}` if `|U| = 4`, `{3, 4, 5}` if `|U| = 5`, at most 3 values!)!
      have hcard_inj : Set.InjOn (fun S => (S ∩ U).card) (CA : Set (Finset α)) := fun A hA B hB heq => by
        dsimp only at heq
        rcases hcomp A hA B hB with h | h
        · have hAB : A ∩ U = B ∩ U := eq_of_subset_of_card_le h (by omega)
          exact hinj hA hB hAB
        · have hBA : B ∩ U = A ∩ U := eq_of_subset_of_card_le h (by omega)
          exact hinj hA hB hBA.symm
      have hUle5 : U.card ≤ 5 := hV1 ▸ card_le_card hUV1
      have himg_sub : CA.image (fun S => (S ∩ U).card) ⊆ Icc (U.card - 2) U.card := fun k hk => by
        obtain ⟨S, hS, rfl⟩ := mem_image.mp hk
        have hS3 := hl S (hCAC hS)
        have hSD : (S \ U).card ≤ 5 - U.card := (card_le_card (sdiff_subset_sdiff (hCAV1 S hS) Subset.rfl)).trans (by omega)
        have hu := card_sdiff_add_card_inter S U
        have hle := card_le_card (inter_subset_right : S ∩ U ⊆ U)
        exact mem_Icc.mpr ⟨by omega, hle⟩
      have hc1 := card_image_of_injOn hcard_inj
      have hc2 := card_le_card himg_sub
      rw [Nat.card_Icc] at hc2
      omega
    · -- `U.card = 3`, `|V1 \ U| = 2`: every `S ∈ CA` has `1 ≤ (S ∩ U).card ≤ 3`!
      have hU3eq : U.card = 3 := by omega
      have hVU2 : (V1 \ U).card = 2 := by omega
      -- Group `CA` by `(S ∩ U).card ∈ {1, 2, 3}` (since it's a chain, all sets with the same `(S ∩ U).card` have the SAME `S ∩ U`!).
      let F1 := CA.filter fun S => (S ∩ U).card = 1
      let F2 := CA.filter fun S => (S ∩ U).card = 2
      let F3 := CA.filter fun S => (S ∩ U).card = 3
      have hCA_part : CA ⊆ F1 ∪ (F2 ∪ F3) := fun S hS => by
        have hS3 := hl S (hCAC hS)
        have hSD : (S \ U).card ≤ 2 := (card_le_card (sdiff_subset_sdiff (hCAV1 S hS) Subset.rfl)).trans (by omega)
        have hu := card_sdiff_add_card_inter S U
        have hle : (S ∩ U).card ≤ 3 := hU3eq ▸ card_le_card inter_subset_right
        have hge : 1 ≤ (S ∩ U).card := by omega
        by_cases h1 : (S ∩ U).card = 1
        · exact mem_union_left _ (mem_filter.mpr ⟨hS, h1⟩)
        by_cases h2 : (S ∩ U).card = 2
        · exact mem_union_right _ (mem_union_left _ (mem_filter.mpr ⟨hS, h2⟩))
        · exact mem_union_right _ (mem_union_right _ (mem_filter.mpr ⟨hS, by omega⟩))
      -- Helper: any two sets in `Fk` have the SAME `S ∩ U`, so their `S \ U` form an antichain on `V1 \ U` (size 2)!
      have hsame_inter : ∀ A ∈ CA, ∀ B ∈ CA, (A ∩ U).card = (B ∩ U).card → A ∩ U = B ∩ U := fun A hA B hB hc => by
        rcases hcomp A hA B hB with h | h
        · exact eq_of_subset_of_card_le h (by omega)
        · exact (eq_of_subset_of_card_le h (by omega)).symm
      have hF1_le1 : F1.card ≤ 1 := by
        refine card_le_one.mpr fun A hA B hB => ?_
        obtain ⟨hACA, hAc1⟩ := mem_filter.mp hA
        obtain ⟨hBCA, hBc1⟩ := mem_filter.mp hB
        have hA3 := hl A (hCAC hACA); have hB3 := hl B (hCAC hBCA)
        have hAD : (A \ U) = V1 \ U := eq_of_subset_of_card_le (sdiff_subset_sdiff (hCAV1 A hACA) Subset.rfl) (by
          have := card_sdiff_add_card_inter A U; omega)
        have hBD : (B \ U) = V1 \ U := eq_of_subset_of_card_le (sdiff_subset_sdiff (hCAV1 B hBCA) Subset.rfl) (by
          have := card_sdiff_add_card_inter B U; omega)
        have hI := hsame_inter A hACA B hBCA (hAc1.trans hBc1.symm)
        rw [← sdiff_union_inter A U, ← sdiff_union_inter B U, hAD, hBD, hI]
      have hF2_le2 : F2.card ≤ 2 := by
        -- All `S ∈ F2` have the same `S ∩ U`, so `S \ U` is an antichain on `V1 \ U` (2 pts), hence `|F2| ≤ C(2, 1) = 2`!
        let D2 := F2.image (· \ U)
        have hinj2 : Set.InjOn (· \ U) (F2 : Set (Finset α)) := fun A hA B hB heq => by
          dsimp only at heq
          have hI := hsame_inter A (mem_filter.mp hA).1 B (mem_filter.mp hB).1
            ((mem_filter.mp hA).2.trans (mem_filter.mp hB).2.symm)
          rw [← sdiff_union_inter A U, ← sdiff_union_inter B U, heq, hI]
        have hD2_ac : IsAC D2 := fun X hX Y hY hXY => by
          obtain ⟨A, hA, rfl⟩ := mem_image.mp hX
          obtain ⟨B, hB, rfl⟩ := mem_image.mp hY
          have hI := hsame_inter A (mem_filter.mp hA).1 B (mem_filter.mp hB).1
            ((mem_filter.mp hA).2.trans (mem_filter.mp hB).2.symm)
          have hAB : A ⊆ B := by
            rw [← sdiff_union_inter A U, ← sdiff_union_inter B U, hI]
            exact union_subset_union hXY Subset.rfl
          rw [hac A (hCAC (mem_filter.mp hA).1) B (hCAC (mem_filter.mp hB).1) hAB]
        have hD2_sub : usedPoints D2 ⊆ V1 \ U := fun i hi => by
          obtain ⟨X, hX, hiX⟩ := mem_used.mp hi
          obtain ⟨A, hA, rfl⟩ := mem_image.mp hX
          exact sdiff_subset_sdiff (hCAV1 A (mem_filter.mp hA).1) Subset.rfl hiX
        have hsp := ac_sperner hD2_ac
        have hUle2 : (usedPoints D2).card ≤ 2 := hVU2 ▸ card_le_card hD2_sub
        have hch : (usedPoints D2).card.choose ((usedPoints D2).card / 2) ≤ 2 := by
          interval_cases h : (usedPoints D2).card <;> decide
        rw [card_image_of_injOn hinj2] at hsp; omega
      have hF3_le2 : F3.card ≤ 2 := by
        let D3 := F3.image (· \ U)
        have hinj3 : Set.InjOn (· \ U) (F3 : Set (Finset α)) := fun A hA B hB heq => by
          dsimp only at heq
          have hI := hsame_inter A (mem_filter.mp hA).1 B (mem_filter.mp hB).1
            ((mem_filter.mp hA).2.trans (mem_filter.mp hB).2.symm)
          rw [← sdiff_union_inter A U, ← sdiff_union_inter B U, heq, hI]
        have hD3_ac : IsAC D3 := fun X hX Y hY hXY => by
          obtain ⟨A, hA, rfl⟩ := mem_image.mp hX
          obtain ⟨B, hB, rfl⟩ := mem_image.mp hY
          have hI := hsame_inter A (mem_filter.mp hA).1 B (mem_filter.mp hB).1
            ((mem_filter.mp hA).2.trans (mem_filter.mp hB).2.symm)
          have hAB : A ⊆ B := by
            rw [← sdiff_union_inter A U, ← sdiff_union_inter B U, hI]
            exact union_subset_union hXY Subset.rfl
          rw [hac A (hCAC (mem_filter.mp hA).1) B (hCAC (mem_filter.mp hB).1) hAB]
        have hD3_sub : usedPoints D3 ⊆ V1 \ U := fun i hi => by
          obtain ⟨X, hX, hiX⟩ := mem_used.mp hi
          obtain ⟨A, hA, rfl⟩ := mem_image.mp hX
          exact sdiff_subset_sdiff (hCAV1 A (mem_filter.mp hA).1) Subset.rfl hiX
        have hsp := ac_sperner hD3_ac
        have hUle2 : (usedPoints D3).card ≤ 2 := hVU2 ▸ card_le_card hD3_sub
        have hch : (usedPoints D3).card.choose ((usedPoints D3).card / 2) ≤ 2 := by
          interval_cases h : (usedPoints D3).card <;> decide
        rw [card_image_of_injOn hinj3] at hsp; omega
      -- Since `|CA| = 5 ≤ |F1| + |F2| + |F3| ≤ 1 + 2 + 2 = 5`, we MUST have `|F1| = 1, |F2| = 2, |F3| = 2`!
      -- Wait: if `A1 ∈ F1` (`A1 \ U = V1 \ U`), then for EVERY `A2 ∈ F2` (`A1 ∩ U ⊂ A2 ∩ U`),
      -- `A2 \ U` CANNOT be `V1 \ U` (else `A1 ⊂ A2`!), so `|A2 \ U| = 1` (since `|A2| ≥ 3, |A2 ∩ U| = 2`),
      -- hence the 2 sets in `F2` are `{u1, u2, p}` and `{u1, u2, q}` (where `V1 \ U = {p, q}`)!
      -- Then ANY `A3 ∈ F3` (`U ⊆ A3`) CANNOT contain `p` (else `{u1, u2, p} ⊂ A3`!) and CANNOT contain `q` (else `{u1, u2, q} ⊂ A3`!),
      -- so `A3 = U`, forcing `|F3| ≤ 1 < 2`, CONTRADICTION!!
      have htot5 : 5 ≤ F1.card + F2.card + F3.card := by
        have h1 := card_le_card hCA_part
        have h2 := card_union_le F1 (F2 ∪ F3)
        have h3 := card_union_le F2 F3
        omega
      have hF1_eq1 : F1.card = 1 := by omega
      have hF2_eq2 : F2.card = 2 := by omega
      have hF3_eq2 : F3.card = 2 := by omega
      obtain ⟨A1, hA1m⟩ := card_pos.mp (by omega : 0 < F1.card)
      obtain ⟨B1, hB1m, B2, hB2m, hB12⟩ := one_lt_card.mp (by omega : 1 < F2.card)
      obtain ⟨C1, hC1m, C2, hC2m, hC12⟩ := one_lt_card.mp (by omega : 1 < F3.card)
      have hA1_sub_B : ∀ B ∈ F2, (A1 ∩ U) ⊆ (B ∩ U) := fun B hB =>
        (hcomp A1 (mem_filter.mp hA1m).1 B (mem_filter.mp hB).1).resolve_right fun h => by
          have := card_le_card h; have := (mem_filter.mp hA1m).2; have := (mem_filter.mp hB).2; omega
      have hA1D : A1 \ U = V1 \ U := eq_of_subset_of_card_le
        (sdiff_subset_sdiff (hCAV1 A1 (mem_filter.mp hA1m).1) Subset.rfl) (by
          have := hl A1 (hCAC (mem_filter.mp hA1m).1); have := (mem_filter.mp hA1m).2
          have := card_sdiff_add_card_inter A1 U; omega)
      have hBD_card1 : ∀ B ∈ F2, (B \ U).card = 1 := fun B hB => by
        have hB3 := hl B (hCAC (mem_filter.mp hB).1)
        have hBc2 := (mem_filter.mp hB).2
        have hBsd_le : (B \ U).card ≤ 2 := hVU2 ▸ card_le_card (sdiff_subset_sdiff (hCAV1 B (mem_filter.mp hB).1) Subset.rfl)
        have hu := card_sdiff_add_card_inter B U
        by_contra hne1
        have h2 : (B \ U).card = 2 := by omega
        have hBeqVU : B \ U = V1 \ U := eq_of_subset_of_card_le
          (sdiff_subset_sdiff (hCAV1 B (mem_filter.mp hB).1) Subset.rfl) (by omega)
        have hA1B : A1 ⊆ B := by
          rw [← sdiff_union_inter A1 U, ← sdiff_union_inter B U, hA1D, hBeqVU]
          exact union_subset_union Subset.rfl (hA1_sub_B B hB)
        have heq := hac A1 (hCAC (mem_filter.mp hA1m).1) B (hCAC (mem_filter.mp hB).1) hA1B
        have := (mem_filter.mp hA1m).2; rw [heq] at this; omega
      obtain ⟨p1, hp1eq⟩ := card_eq_one.mp (hBD_card1 B1 hB1m)
      obtain ⟨p2, hp2eq⟩ := card_eq_one.mp (hBD_card1 B2 hB2m)
      have hp12 : p1 ≠ p2 := fun e => by
        have hI := hsame_inter B1 (mem_filter.mp hB1m).1 B2 (mem_filter.mp hB2m).1
          ((mem_filter.mp hB1m).2.trans (mem_filter.mp hB2m).2.symm)
        exact hB12 (by rw [← sdiff_union_inter B1 U, ← sdiff_union_inter B2 U, hp1eq, hp2eq, e, hI])
      have hVU_eq : V1 \ U = {p1, p2} := eq_of_subset_of_card_le
        (insert_subset_iff.mpr ⟨sdiff_subset_sdiff (hCAV1 B1 (mem_filter.mp hB1m).1) Subset.rfl (hp1eq.symm ▸ mem_singleton_self p1),
          singleton_subset_iff.mpr (sdiff_subset_sdiff (hCAV1 B2 (mem_filter.mp hB2m).1) Subset.rfl (hp2eq.symm ▸ mem_singleton_self p2))⟩)
        (by rw [card_pair hp12, hVU2]) |>.symm
      have hC_eq_U : ∀ D ∈ F3, D = U := fun D hD => by
        have hDI : D ∩ U = U := eq_of_subset_of_card_le inter_subset_right (by rw [(mem_filter.mp hD).2, hU3eq])
        have hUD : U ⊆ D := hDI ▸ inter_subset_left
        have hnp1 : p1 ∉ D := fun hp1D => by
          have hB1D : B1 ⊆ D := by
            rw [← sdiff_union_inter B1 U, hp1eq]
            exact union_subset (singleton_subset_iff.mpr hp1D) (inter_subset_right.trans hUD)
          have heq := hac B1 (hCAC (mem_filter.mp hB1m).1) D (hCAC (mem_filter.mp hD).1) hB1D
          have := (mem_filter.mp hB1m).2; rw [heq, (mem_filter.mp hD).2] at this; omega
        have hnp2 : p2 ∉ D := fun hp2D => by
          have hB2D : B2 ⊆ D := by
            rw [← sdiff_union_inter B2 U, hp2eq]
            exact union_subset (singleton_subset_iff.mpr hp2D) (inter_subset_right.trans hUD)
          have heq := hac B2 (hCAC (mem_filter.mp hB2m).1) D (hCAC (mem_filter.mp hD).1) hB2D
          have := (mem_filter.mp hB2m).2; rw [heq, (mem_filter.mp hD).2] at this; omega
        refine eq_of_subset_of_card_le (fun i hiD => ?_) (card_le_card hUD)
        by_contra hniU
        have : i ∈ V1 \ U := mem_sdiff.mpr ⟨hCAV1 D (mem_filter.mp hD).1 hiD, hniU⟩
        rw [hVU_eq] at this
        rcases mem_insert.mp this with rfl | h'
        · exact hnp1 hiD
        · exact hnp2 (mem_singleton.mp h' ▸ hiD)
      exact hC12 ((hC_eq_U C1 hC1m).trans (hC_eq_U C2 hC2m).symm)
  -- Now prove the two clauses!
  constructor
  · -- Clause 1: `|C| = 8`, `shadow 2 C ⊆ V1^(2) ∪ V2^(2)` (disjoint)
    intro hC8 hdisj hsh_sub
    have hinter_le1 : (V1 ∩ V2).card ≤ 1 := by
      by_contra! hge2
      obtain ⟨E, hEsub, hEc2⟩ := exists_subset_card_eq hge2
      exact disjoint_left.mp hdisj
        (mem_powersetCard.mpr ⟨hEsub.trans inter_subset_left, hEc2⟩)
        (mem_powersetCard.mpr ⟨hEsub.trans inter_subset_right, hEc2⟩)
    have hinter_ge1 : 1 ≤ (V1 ∩ V2).card := by
      have hu := card_union_add_card_inter V1 V2
      have hle8 : (V1 ∪ V2).card ≤ 8 := hW8 ▸ card_le_card (union_subset hV1W hV2W)
      omega
    have hinter1 : (V1 ∩ V2).card = 1 := by omega
    -- Every `S ∈ C` lies inside `V1` or `V2`!
    have hsplit_S : ∀ S ∈ C, S ⊆ V1 ∨ S ⊆ V2 := fun S hS => by
      by_contra hne; push Not at hne
      obtain ⟨a, haS, hnaV1⟩ := Finset.not_subset.mp hne.1
      obtain ⟨b, hbS, hnbV2⟩ := Finset.not_subset.mp hne.2
      have hab : a ≠ b := fun e => by
        have haV2 : a ∈ V2 := by
          by_contra hnaV2
          obtain ⟨c, hc⟩ := card_pos.mp (show 0 < (S.erase a).card by have := hl S hS; have := card_erase_add_one haS; omega)
          have hm := hsh_sub (mem_shadow.mpr ⟨card_pair (mem_erase.mp hc).1.symm, S, hS,
            insert_subset_iff.mpr ⟨haS, singleton_subset_iff.mpr (mem_of_mem_erase hc)⟩⟩)
          rcases mem_union.mp hm with h1 | h2
          · exact hnaV1 ((mem_powersetCard.mp h1).1 (mem_insert_self _ _))
          · exact hnaV2 ((mem_powersetCard.mp h2).1 (mem_insert_self _ _))
        exact hnbV2 (e ▸ haV2)
      have hm := hsh_sub (mem_shadow.mpr ⟨card_pair hab, S, hS,
        insert_subset_iff.mpr ⟨haS, singleton_subset_iff.mpr hbS⟩⟩)
      rcases mem_union.mp hm with h1 | h2
      · exact hnaV1 ((mem_powersetCard.mp h1).1 (mem_insert_self _ _))
      · exact hnbV2 ((mem_powersetCard.mp h2).1 (mem_insert_of_mem (mem_singleton_self _)))
    let CA := C.filter fun S => S ⊆ V1
    let CB := C.filter fun S => ¬ S ⊆ V1
    have hAB_part : CA.card + CB.card = 8 := by rw [card_filter_add_card_filter_not, hC8]
    have hCB_V2 : ∀ S ∈ CB, S ⊆ V2 := fun S hS => (hsplit_S S (mem_filter.mp hS).1).resolve_left (mem_filter.mp hS).2
    have hCA_le5 : CA.card ≤ 5 := by
      have h1 := vc1_nonempty_sets_card_le_used CA.card (hac.subfamily (filter_subset _ _))
        (subfamily_vc hv1 (filter_subset _ _)) (fun S hS => by have := hl S (mem_filter.mp hS).1; omega) rfl
      change CA.card ≤ (usedPoints CA).card at h1
      have h2 : (usedPoints CA).card ≤ 5 := hV1 ▸ card_le_card fun i hi => by
        obtain ⟨S, hS, hiS⟩ := mem_used.mp hi; exact (mem_filter.mp hS).2 hiS
      omega
    have hCB_le3 : CB.card ≤ 3 := by
      have h1 := vc1_nonempty_sets_card_le_used CB.card (hac.subfamily (filter_subset _ _))
        (subfamily_vc hv1 (filter_subset _ _)) (fun S hS => by have := hl S (mem_filter.mp hS).1; omega) rfl
      change CB.card ≤ (usedPoints CB).card at h1
      have h2 : (usedPoints CB).card ≤ 4 := hV2 ▸ card_le_card fun i hi => by
        obtain ⟨S, hS, hiS⟩ := mem_used.mp hi; exact hCB_V2 S hS hiS
      by_contra! hge4
      have hCB4 : CB.card = 4 := by omega
      have hsh6 : (shadow 2 CB).card ≤ 6 := by
        have hsub : shadow 2 CB ⊆ V2.powersetCard 2 := fun E hE => by
          obtain ⟨hEc, S, hS, hES⟩ := mem_shadow.mp hE
          exact mem_powersetCard.mpr ⟨hES.trans (hCB_V2 S hS), hEc⟩
        exact (card_le_card hsub).trans (by rw [card_powersetCard, hV2]; decide)
      rcases vc1_large2_four_max (hac.subfamily (filter_subset _ _)) (subfamily_vc hv1 (filter_subset _ _))
          (hl.subfamily (filter_subset _ _)) hCB4 with h8 | ⟨_, _, _, hmax⟩
      · change 8 ≤ (shadow 2 CB).card at h8; omega
      · obtain ⟨S0, hS0⟩ := card_pos.mp (by omega : 0 < CA.card)
        have hS0nCB : S0 ∉ CB := fun hm => (mem_filter.mp hm).2 (mem_filter.mp hS0).2
        have hins_sub : insert S0 CB ⊆ C := insert_subset_iff.mpr ⟨(mem_filter.mp hS0).1, filter_subset _ _⟩
        exact hmax S0 hS0nCB (hac.subfamily hins_sub) (subfamily_vc hv1 hins_sub)
    have hCA5 : CA.card = 5 := by omega
    obtain ⟨S0, hS0m⟩ := card_pos.mp (by omega : 0 < CB.card)
    have hU4 : (V1 \ V2).card = 4 := by
      have hsd : V1 \ V2 = V1 \ (V1 ∩ V2) := by ext i; simp
      rw [hsd, card_sdiff_of_subset inter_subset_left, hV1, hinter1]
    exact hchain_kill CA (V1 \ V2) S0 (filter_subset _ _) (fun S hS => (mem_filter.mp hS).2) hCA5
      sdiff_subset (by omega) (mem_filter.mp hS0m).1
      (disjoint_left.mpr fun i hiS0 hi => (mem_sdiff.mp hi).2 (hCB_V2 S0 hS0m hiS0))
  · -- Clause 2: `|C| = 7`, `shadow 2 C ⊆ V1^(2) ∪ (V2^(2) \ {e0, V2 \ e0})` (disjoint)
    intro e0 he0p hC7 hdisj hsh_sub
    obtain ⟨he0V2, he0c⟩ := mem_powersetCard.mp he0p
    let C4 := V2.powersetCard 2 \ {e0, V2 \ e0}
    -- Note `C4` is triangle-free: no 3-subset of `V2` has all 3 pairs in `C4` (since any 3-subset of `V2` contains `e0` or `V2 \ e0`!)
    have hC4_tf : ∀ S : Finset α, 3 ≤ S.card → S ⊆ V2 → ¬ S.powersetCard 2 ⊆ C4 := fun S hS3 hSV2 hsub => by
      by_cases he0S : e0 ⊆ S
      · have hm : e0 ∈ C4 := hsub (mem_powersetCard.mpr ⟨he0S, he0c⟩)
        exact (mem_sdiff.mp hm).2 (mem_insert_self _ _)
      · obtain ⟨a, hae0, hnaS⟩ := Finset.not_subset.mp he0S
        have hS3eq : S.card = 3 := le_antisymm (by
          have hsub' : S ⊆ V2.erase a := fun i hi => mem_erase.mpr ⟨fun e => hnaS (e ▸ hi), hSV2 hi⟩
          have := card_erase_add_one (he0V2 hae0)
          exact (card_le_card hsub').trans (by omega)) hS3
        have hSeq : S = V2.erase a := eq_of_subset_of_card_le (fun i hi =>
          mem_erase.mpr ⟨fun e => hnaS (e ▸ hi), hSV2 hi⟩) (by have := card_erase_add_one (he0V2 hae0); omega)
        have he'S : V2 \ e0 ⊆ S := fun i hi => hSeq.symm ▸ mem_erase.mpr
          ⟨fun e => (mem_sdiff.mp hi).2 (e ▸ hae0), (mem_sdiff.mp hi).1⟩
        have hm : V2 \ e0 ∈ C4 := hsub (mem_powersetCard.mpr ⟨he'S, by rw [card_sdiff_of_subset he0V2, hV2, he0c]⟩)
        exact (mem_sdiff.mp hm).2 (mem_insert_of_mem (mem_singleton_self _))
    -- Also `|V1 ∩ V2| ∈ {1, 2}`:
    have hinter_ge1 : 1 ≤ (V1 ∩ V2).card := by
      have hu := card_union_add_card_inter V1 V2
      have hle8 : (V1 ∪ V2).card ≤ 8 := hW8 ▸ card_le_card (union_subset hV1W hV2W)
      omega
    have hinter_le2 : (V1 ∩ V2).card ≤ 2 := by
      by_contra! hge3
      have hC4_sub : C4 ⊆ V2.powersetCard 2 \ (V1 ∩ V2).powersetCard 2 := fun E hE =>
        mem_sdiff.mpr ⟨(mem_sdiff.mp hE).1, fun hm =>
          disjoint_left.mp hdisj (mem_powersetCard.mpr ⟨(mem_powersetCard.mp hm).1.trans inter_subset_left,
            (mem_powersetCard.mp hm).2⟩) hE⟩
      have h3 : 3 ≤ ((V1 ∩ V2).powersetCard 2).card := by
        rw [card_powersetCard]; exact (show 3 = Nat.choose 3 2 by decide).trans_le (Nat.choose_le_choose 2 hge3)
      have hC4_card : C4.card = 4 := by
        have hne_ee : e0 ≠ V2 \ e0 := fun h => by
          obtain ⟨a, ha⟩ := card_pos.mp (by omega : 0 < e0.card)
          exact (mem_sdiff.mp (h ▸ ha)).2 ha
        have hsub2 : ({e0, V2 \ e0} : Finset (Finset α)) ⊆ V2.powersetCard 2 :=
          insert_subset_iff.mpr ⟨he0p, singleton_subset_iff.mpr (mem_powersetCard.mpr
            ⟨sdiff_subset, by rw [card_sdiff_of_subset he0V2, hV2, he0c]⟩)⟩
        rw [card_sdiff_of_subset hsub2, card_powersetCard, hV2, show Nat.choose 4 2 = 6 by decide, card_pair hne_ee]
      have h1 := card_le_card hC4_sub
      rw [card_sdiff_of_subset (powersetCard_mono (n := 2) inter_subset_right), card_powersetCard, hV2,
        show Nat.choose 4 2 = 6 by decide] at h1
      omega
    -- Every `S ∈ C` has `S ⊆ V1 ∪ V2`; let `CA := C.filter (· ⊆ V1)`, `CB := C.filter (¬ · ⊆ V1)`.
    let CA := C.filter fun S => S ⊆ V1
    let CB := C.filter fun S => ¬ S ⊆ V1
    have hAB_part : CA.card + CB.card = 7 := by rw [card_filter_add_card_filter_not, hC7]
    have hCA_le5 : CA.card ≤ 5 := by
      have h1 := vc1_nonempty_sets_card_le_used CA.card (hac.subfamily (filter_subset _ _))
        (subfamily_vc hv1 (filter_subset _ _)) (fun S hS => by have := hl S (mem_filter.mp hS).1; omega) rfl
      change CA.card ≤ (usedPoints CA).card at h1
      have h2 : (usedPoints CA).card ≤ 5 := hV1 ▸ card_le_card fun i hi => by
        obtain ⟨S, hS, hiS⟩ := mem_used.mp hi; exact (mem_filter.mp hS).2 hiS
      omega
    have hS_in_union : ∀ S ∈ C, S ⊆ V1 ∪ V2 := fun S hS i hi => by
      obtain ⟨j, hj⟩ := card_pos.mp (show 0 < (S.erase i).card by have := hl S hS; have := card_erase_add_one hi; omega)
      have hm := hsh_sub (mem_shadow.mpr ⟨card_pair (mem_erase.mp hj).1.symm, S, hS,
        insert_subset_iff.mpr ⟨hi, singleton_subset_iff.mpr (mem_of_mem_erase hj)⟩⟩)
      rcases mem_union.mp hm with h1 | h2
      · exact mem_union_left _ ((mem_powersetCard.mp h1).1 (mem_insert_self _ _))
      · exact mem_union_right _ ((mem_powersetCard.mp (mem_sdiff.mp h2).1).1 (mem_insert_self _ _))
    -- Every `S ∈ CB` has `S ⊆ V2` (since any `b ∈ S \ V1` can ONLY form pairs in `C4`, so every `x ∈ S` must lie in `V2`!)
    have hCB_V2 : ∀ S ∈ CB, S ⊆ V2 := fun S hS => by
      obtain ⟨hSC, hnotV1⟩ := mem_filter.mp hS
      obtain ⟨b, hbS, hnbV1⟩ := Finset.not_subset.mp hnotV1
      intro x hxS
      by_cases hxb : x = b
      · subst hxb; exact (mem_union.mp (hS_in_union S hSC hxS)).resolve_left hnbV1
      · have hm := hsh_sub (mem_shadow.mpr ⟨card_pair hxb, S, hSC,
          insert_subset_iff.mpr ⟨hxS, singleton_subset_iff.mpr hbS⟩⟩)
        rcases mem_union.mp hm with h1 | h2
        · exact (hnbV1 ((mem_powersetCard.mp h1).1 (mem_insert_of_mem (mem_singleton_self _)))).elim
        · exact (mem_powersetCard.mp (mem_sdiff.mp h2).1).1 (mem_insert_self _ _)
    by_cases hI1 : (V1 ∩ V2).card = 1
    · -- No pair in `V2` lies in `V1.powersetCard 2`, so for any `S ∈ CB`, `S.powersetCard 2 ⊆ C4`, contradicting `hC4_tf`!
      obtain ⟨S, hS⟩ := card_pos.mp (by omega : 0 < CB.card)
      refine hC4_tf S (hl S (mem_filter.mp hS).1) (hCB_V2 S hS) fun E hE => ?_
      obtain ⟨hES, hEc2⟩ := mem_powersetCard.mp hE
      have hm := hsh_sub (mem_shadow.mpr ⟨hEc2, S, (mem_filter.mp hS).1, hES⟩)
      refine (mem_union.mp hm).resolve_left fun h1 => ?_
      have hsubI : E ⊆ V1 ∩ V2 := fun i hi => mem_inter.mpr ⟨(mem_powersetCard.mp h1).1 hi, hCB_V2 S hS (hES hi)⟩
      have := card_le_card hsubI; omega
    · -- `(V1 ∩ V2).card = 2`: `V1 ∩ V2` MUST be `e0` or `V2 \ e0` (disjoint from `C4`!), so `V2 \ V1` is the OTHER non-edge of `C4`!
      have hI2 : (V1 ∩ V2).card = 2 := by omega
      have hI_non : V1 ∩ V2 = e0 ∨ V1 ∩ V2 = V2 \ e0 := by
        have hm : V1 ∩ V2 ∈ V1.powersetCard 2 := mem_powersetCard.mpr ⟨inter_subset_left, hI2⟩
        have hnotC4 : V1 ∩ V2 ∉ C4 := disjoint_left.mp hdisj hm
        have hinV2 : V1 ∩ V2 ∈ V2.powersetCard 2 := mem_powersetCard.mpr ⟨inter_subset_right, hI2⟩
        have hmem : V1 ∩ V2 ∈ ({e0, V2 \ e0} : Finset (Finset α)) := by
          by_contra hnm; exact hnotC4 (mem_sdiff.mpr ⟨hinV2, hnm⟩)
        exact (mem_insert.mp hmem).imp id mem_singleton.mp
      -- Therefore `V2 \ V1` is NOT in `C4` (and NOT in `V1.powersetCard 2`)!
      have hV21_card : (V2 \ V1).card = 2 := by
        have hsd : V2 \ V1 = V2 \ (V1 ∩ V2) := by ext i; simp
        rw [hsd, card_sdiff_of_subset inter_subset_right, hV2, hI2]
      have hV21_not : V2 \ V1 ∉ V1.powersetCard 2 ∪ C4 := by
        have hV21_eq : V2 \ V1 = V2 \ e0 ∨ V2 \ V1 = e0 := by
          have hsd : V2 \ V1 = V2 \ (V1 ∩ V2) := by ext i; simp
          rw [hsd]
          rcases hI_non with h | h
          · left; rw [h]
          · right; rw [h, Finset.sdiff_sdiff_eq_self he0V2]
        intro hm
        rcases mem_union.mp hm with h1 | h2
        · have hsub1 : V2 \ V1 ⊆ V1 := (mem_powersetCard.mp h1).1
          obtain ⟨b, hb⟩ := card_pos.mp (by omega : 0 < (V2 \ V1).card)
          exact (mem_sdiff.mp hb).2 (hsub1 hb)
        · rcases hV21_eq with h | h
          · exact (mem_sdiff.mp h2).2 (h ▸ mem_insert_of_mem (mem_singleton_self _))
          · exact (mem_sdiff.mp h2).2 (h ▸ mem_insert_self _ _)
      -- So every `S ∈ CB` contains ONLY ONE element of `V2 \ V1` (`|V2 \ V1| = 2`), hence `S = insert b (V1 ∩ V2)` for `b ∈ V2 \ V1`!
      have hCB_sub : CB ⊆ (V2 \ V1).image fun b => insert b (V1 ∩ V2) := fun S hS => by
        obtain ⟨hSC, hnotV1⟩ := mem_filter.mp hS
        have hSV2 := hCB_V2 S hS
        obtain ⟨b, hbS, hnbV1⟩ := Finset.not_subset.mp hnotV1
        have hbV21 : b ∈ V2 \ V1 := mem_sdiff.mpr ⟨hSV2 hbS, hnbV1⟩
        have hno_both : ¬ (V2 \ V1 ⊆ S) := fun hsub =>
          hV21_not (hsh_sub (mem_shadow.mpr ⟨hV21_card, S, hSC, hsub⟩))
        have hS_sub : S ⊆ insert b (V1 ∩ V2) := fun x hxS => by
          by_cases hxV1 : x ∈ V1
          · exact mem_insert_of_mem (mem_inter.mpr ⟨hxV1, hSV2 hxS⟩)
          · by_cases hxb : x = b
            · exact hxb ▸ mem_insert_self _ _
            · exfalso
              have hpair : ({b, x} : Finset α) = V2 \ V1 := eq_of_subset_of_card_le
                (insert_subset_iff.mpr ⟨hbV21, singleton_subset_iff.mpr (mem_sdiff.mpr ⟨hSV2 hxS, hxV1⟩)⟩)
                (by rw [card_pair (Ne.symm hxb), hV21_card])
              exact hno_both (hpair ▸ insert_subset_iff.mpr ⟨hbS, singleton_subset_iff.mpr hxS⟩)
        have hSeq : S = insert b (V1 ∩ V2) := eq_of_subset_of_card_le hS_sub (by
          rw [card_insert_of_notMem (fun h => hnbV1 (mem_inter.mp h).1), hI2]; exact hl S hSC)
        exact mem_image.mpr ⟨b, hbV21, hSeq.symm⟩
      have hCB_le2 : CB.card ≤ 2 := (card_le_card hCB_sub).trans (card_image_le.trans (by omega))
      have hCA5 : CA.card = 5 := by omega
      obtain ⟨S0, hS0m⟩ := card_pos.mp (by omega : 0 < CB.card)
      have hU3 : (V1 \ V2).card = 3 := by
        have hsd : V1 \ V2 = V1 \ (V1 ∩ V2) := by ext i; simp
        rw [hsd, card_sdiff_of_subset inter_subset_left, hV1, hI2]
      exact hchain_kill CA (V1 \ V2) S0 (filter_subset _ _) (fun S hS => (mem_filter.mp hS).2) hCA5
        sdiff_subset (by omega) (mem_filter.mp hS0m).1
        (disjoint_left.mpr fun i hiS0 hi => (mem_sdiff.mp hi).2 (hCB_V2 S0 hS0m hiS0))

/-- Gap-one pair shadow completeness on at most ten used points:
every VC-2 antichain `F` with `Large 2 F`, `|shadow 2 F| ≤ |F| + 1`, and
`|(usedPoints F)| ≤ 10` has complete pair shadow on `usedPoints F`. -/
theorem ten_complete [Fintype α] {F : Finset (Finset α)}
    (hac : IsAC F) (hv : F.vcDim ≤ 2) (hl : Large 2 F)
    (hgap : (shadow 2 F).card ≤ F.card + 1) (hsize : (usedPoints F).card ≤ 10) :
    ∀ u ∈ usedPoints F, ∀ v ∈ usedPoints F, u ≠ v → v ∈ nbr u F := by
  by_cases h9 : (usedPoints F).card ≤ 9
  · exact nine_complete hac hv hl hgap h9
  have hQ10 : (usedPoints F).card = 10 := by omega
  intro u hu v hv' hne
  by_contra hn
  have hn' : u ∉ nbr v F := fun h => hn (nbr_symm.mp h)
  -- Step 1: Neither `u` nor `v` is deletable (via `nine_gap_one_classify` + `nondeletable_of_layer_minus_one_classify`).
  have hnon_del : ∀ (a b : α), a ∈ usedPoints F → b ∈ usedPoints F → a ≠ b → b ∉ nbr a F →
      (nbr a F).card + 1 ≤ (F.memberSubfamily a).card := by
    intro a b ha hb hab hnab
    by_contra! hdel
    have hdel' : (F.memberSubfamily a).card ≤ (nbr a F).card := by omega
    have hGne : (F.nonMemberSubfamily a).Nonempty := by
      obtain ⟨S, hSF, hbS⟩ := mem_used.mp hb
      exact ⟨S, mem_nonMemberSubfamily.mpr ⟨hSF, fun haS =>
        hnab (mem_nbr.mpr ⟨hab.symm, S, hSF, haS, hbS⟩)⟩⟩
    have hGgap : (shadow 2 (F.nonMemberSubfamily a)).card ≤ (F.nonMemberSubfamily a).card + 1 :=
      near_delete hgap hdel'
    have hGu9 : (usedPoints (F.nonMemberSubfamily a)).card ≤ 9 := by
      have h1 := card_le_card (omit_used F a)
      have h2 := card_erase_add_one ha
      omega
    have hcls := nine_gap_one_classify hGne (hac.subfamily (omit_sub F a))
      (subfamily_vc hv (omit_sub F a)) (hl.subfamily (omit_sub F a)) hGgap hGu9
    have hcls' : Layer 2 (F.nonMemberSubfamily a) ∨
        ∃ (r : ℕ) (Q X : Finset α), 3 ≤ r ∧ Q.card = r + 2 ∧ X ∈ Q.powersetCard r ∧
          F.nonMemberSubfamily a = Q.powersetCard r \ {X} :=
      hcls.imp id fun ⟨r, X, hr, hq, hX, he⟩ => ⟨r, usedPoints (F.nonMemberSubfamily a), X, hr, hq, hX, he⟩
    have hge := nondeletable_of_layer_minus_one_classify hac hv hl hgap ha hcls'
    omega
  -- Symmetric core: assume `e_A ≥ e_B`, prove `False`!
  have hsym : ∀ (u v : α), u ∈ usedPoints F → v ∈ usedPoints F → u ≠ v → v ∉ nbr u F →
      (F.memberSubfamily v).card - (nbr v F).card ≤ (F.memberSubfamily u).card - (nbr u F).card →
      False := by
    intro u v hu hv' hne hn he_ord
    have hn' : u ∉ nbr v F := fun h => hn (nbr_symm.mp h)
    have hAu : (nbr u F).card + 1 ≤ (F.memberSubfamily u).card := hnon_del u v hu hv' hne hn
    have hBv : (nbr v F).card + 1 ≤ (F.memberSubfamily v).card := hnon_del v u hv' hu hne.symm hn'
    set A := F.memberSubfamily u
    set B := F.memberSubfamily v
    set C := (F.nonMemberSubfamily u).nonMemberSubfamily v
    set W := ((usedPoints F).erase u).erase v
    change (nbr u F).card + 1 ≤ A.card at hAu
    change (nbr v F).card + 1 ≤ B.card at hBv
    have hW8 : W.card = 8 := by
      have h1 := card_erase_add_one hu
      have h2 := card_erase_add_one (mem_erase.mpr ⟨hne.symm, hv'⟩)
      change W.card + 1 = ((usedPoints F).erase u).card at h2
      omega
    have hdu4 : 4 ≤ (nbr u F).card := by
      by_contra! h3
      have hsm := (small_link (link_ac hac u) (link_min hl u) (by rw [link_support]; omega)).1
      rw [link_support] at hsm; change A.card ≤ (nbr u F).card at hsm; omega
    have hdv4 : 4 ≤ (nbr v F).card := by
      by_contra! h3
      have hsm := (small_link (link_ac hac v) (link_min hl v) (by rw [link_support]; omega)).1
      rw [link_support] at hsm; change B.card ≤ (nbr v F).card at hsm; omega
    -- `nonedge_shattered_deficit` in both directions: `d_v + (d_u + s_A - |A|) ≤ 9` and `d_u + (d_v + s_B - |B|) ≤ 9`!
    have hbud_u : (shatteredPairs A).card + (nbr u F).card + (nbr v F).card ≤ A.card + 9 := by
      rcases nonedge_shattered_deficit hac hv hl hgap hne hn with hdel | ⟨_, hsh⟩
      · change B.card ≤ (nbr v F).card at hdel; omega
      · change (shatteredPairs A).card + (nbr u F).card + (nbr v F).card ≤ A.card + W.card + 1 at hsh
        omega
    have hbud_v : (shatteredPairs B).card + (nbr v F).card + (nbr u F).card ≤ B.card + 9 := by
      rcases nonedge_shattered_deficit hac hv hl hgap hne.symm hn' with hdel | ⟨_, hsh⟩
      · change A.card ≤ (nbr u F).card at hdel; omega
      · have hWv : (((usedPoints F).erase v).erase u).card = 8 := by
          have h1 := card_erase_add_one hv'
          have h2 := card_erase_add_one (mem_erase.mpr ⟨hne, hu⟩)
          omega
        change (shatteredPairs B).card + (nbr v F).card + (nbr u F).card ≤
          B.card + (((usedPoints F).erase v).erase u).card + 1 at hsh
        omega
    have hA_ac : IsAC A := link_ac hac u
    have hA_vc : A.vcDim ≤ 2 := member_vc_t hv u
    have hB_ac : IsAC B := link_ac hac v
    have hB_vc : B.vcDim ≤ 2 := member_vc_t hv v
    have hC_sub_F : C ⊆ F := (omit_sub (F.nonMemberSubfamily u) v).trans (omit_sub F u)
    have hC_ac : IsAC C := hac.subfamily hC_sub_F
    have hC_vc : C.vcDim ≤ 2 := subfamily_vc hv hC_sub_F
    have hC_l2 : Large 2 C := hl.subfamily hC_sub_F
    have hC_W : usedPoints C ⊆ W := fun i hi => by
      obtain ⟨S, hS, hiS⟩ := mem_used.mp hi
      obtain ⟨hSu, hnvS⟩ := mem_nonMemberSubfamily.mp hS
      obtain ⟨hSF, hnuS⟩ := mem_nonMemberSubfamily.mp hSu
      exact mem_erase.mpr ⟨fun e => hnvS (e ▸ hiS), mem_erase.mpr ⟨fun e => hnuS (e ▸ hiS), in_used hSF hiS⟩⟩
    have hA_W : usedPoints A ⊆ W := fun i hi => by
      obtain ⟨S, hS, hiS⟩ := mem_used.mp hi
      obtain ⟨huSF, hnuS⟩ := mem_memberSubfamily.mp hS
      have hnv : i ≠ v := fun e => hn (mem_nbr.mpr ⟨hne.symm, insert u S, huSF, mem_insert_self _ _,
        mem_insert_of_mem (e ▸ hiS)⟩)
      exact mem_erase.mpr ⟨hnv, mem_erase.mpr ⟨fun e => hnuS (e ▸ hiS), in_used huSF (mem_insert_of_mem hiS)⟩⟩
    have hB_W : usedPoints B ⊆ W := fun i hi => by
      obtain ⟨S, hS, hiS⟩ := mem_used.mp hi
      obtain ⟨hvSF, hnvS⟩ := mem_memberSubfamily.mp hS
      have hnu : i ≠ u := fun e => hn' (mem_nbr.mpr ⟨hne, insert v S, hvSF, mem_insert_self _ _,
        mem_insert_of_mem (e ▸ hiS)⟩)
      exact mem_erase.mpr ⟨fun e => hnvS (e ▸ hiS), mem_erase.mpr ⟨hnu, in_used hvSF (mem_insert_of_mem hiS)⟩⟩
    -- Quadratic deficit bounds on `A` and `B`:
    have hA_def3 : A.card + 3 ≤ (nbr u F).card + (shatteredPairs A).card := by
      have := vc2_ac_shat_deficit_le_on (A := A) hA_ac hA_vc (link_support F u).subset (by omega) (by omega)
      omega
    have hB_def3 : B.card + 3 ≤ (nbr v F).card + (shatteredPairs B).card := by
      have := vc2_ac_shat_deficit_le_on (A := B) hB_ac hB_vc (link_support F v).subset (by omega) (by omega)
      omega
    set eA := A.card - (nbr u F).card
    set eB := B.card - (nbr v F).card
    have heA1 : 1 ≤ eA := by omega
    have heB1 : 1 ≤ eB := by omega
    have hch4 : Nat.choose 4 2 = 6 := by decide
    have hch3 : Nat.choose 3 2 = 3 := by decide
    have heA_le5 : eA ≤ 5 := by
      by_contra! hge6
      have := vc2_ac_quadratic_deficit_on (A := A) (s := 4) (by decide) hA_ac hA_vc (link_support F u).subset (by omega)
      omega
    have hA_def4 : 2 ≤ eA → A.card + 4 ≤ (nbr u F).card + (shatteredPairs A).card := fun h2 => by
      have := vc2_ac_shat_deficit_le_four_on (A := A) hA_ac hA_vc (link_support F u).subset (by omega) (by omega)
      omega
    have hA_def5 : 3 ≤ eA → A.card + 5 ≤ (nbr u F).card + (shatteredPairs A).card := fun h3 => by
      have := vc2_ac_quadratic_deficit_on (A := A) (s := 3) (by decide) hA_ac hA_vc (link_support F u).subset (by omega)
      omega
    have hB_def4 : 2 ≤ eB → B.card + 4 ≤ (nbr v F).card + (shatteredPairs B).card := fun h2 => by
      have := vc2_ac_shat_deficit_le_four_on (A := B) hB_ac hB_vc (link_support F v).subset (by omega) (by omega)
      omega
    -- Triple-disjoint budget AND shadow-of-cut budget:
    have htri := nonedge_triple_disjoint_deficit hv hgap hne hn
    change (nbr u F).card + (nbr v F).card + (shatteredPairs A).card + (shatteredPairs B).card +
      (shatteredPairs C).card ≤ A.card + B.card + C.card + 1 at htri
    let Hcut := shadow 2 (cut u v F)
    have hF_part : A.card + B.card + C.card = F.card := by
      have hG_part : (F.nonMemberSubfamily u).memberSubfamily v = B := by
        ext S; simp only [B, mem_memberSubfamily, mem_nonMemberSubfamily]
        constructor
        · rintro ⟨⟨hSF, _⟩, hnv⟩; exact ⟨hSF, hnv⟩
        · rintro ⟨hSF, hnv⟩
          refine ⟨⟨hSF, fun huS => ?_⟩, hnv⟩
          rcases mem_insert.mp huS with rfl | huS'
          · exact hne rfl
          · exact hn (mem_nbr.mpr ⟨hne.symm, insert v S, hSF, mem_insert_of_mem huS', mem_insert_self _ _⟩)
      have h1 := card_memberSubfamily_add_card_nonMemberSubfamily u F
      have h2 := card_memberSubfamily_add_card_nonMemberSubfamily v (F.nonMemberSubfamily u)
      rw [hG_part] at h2
      change A.card + (F.nonMemberSubfamily u).card = F.card at h1
      change B.card + C.card = (F.nonMemberSubfamily u).card at h2
      omega
    have hHcut_ub : Hcut.card ≤ C.card + eA + eB + 1 := by
      have hcnt := nonedge_pair_count hne hn
      change (nbr u F).card + (nbr v F).card + Hcut.card = (shadow 2 F).card at hcnt
      omega
    have hC_cut : C ⊆ cut u v F := fun S hS => by
      obtain ⟨hGu, hnv⟩ := mem_nonMemberSubfamily.mp hS
      obtain ⟨hSF, hnu⟩ := mem_nonMemberSubfamily.mp hGu
      exact mem_project.mpr ⟨hnv, Or.inl (mem_project.mpr ⟨hnu, Or.inl hSF⟩)⟩
    have hCsh_sub : shadow 2 C ⊆ Hcut := shadow_mono hC_cut
    have hCsh_le_H : (shadow 2 C).card ≤ Hcut.card := card_le_card hCsh_sub
    have hCsh_ub : (shadow 2 C).card ≤ C.card + eA + eB + 1 := hCsh_le_H.trans hHcut_ub
    have hHcut_W : Hcut ⊆ W.powersetCard 2 := fun E hE => by
      obtain ⟨hEc, S, hS, hES⟩ := mem_shadow.mp hE
      obtain ⟨T, hTF, rfl⟩ := in_cut.mp hS
      refine mem_powersetCard.mpr ⟨fun i hi => ?_, hEc⟩
      have hiT := hES hi
      exact mem_erase.mpr ⟨(mem_erase.mp hiT).1, mem_erase.mpr ⟨(mem_erase.mp (mem_of_mem_erase hiT)).1,
        in_used hTF (mem_of_mem_erase (mem_of_mem_erase hiT))⟩⟩
    -- Shattered pairs of `A`, `B`, `C` are pairwise disjoint inside `Hcut`:
    have hshA_H : shatteredPairs A ⊆ Hcut := fun E hE => by
      obtain ⟨hsh, hEc⟩ := mem_filter.mp hE
      obtain ⟨S, hS, hSE⟩ := (mem_shatterer.mp hsh).exists_superset
      exact shadow_mono (nonedge_section hne hn) (mem_shadow.mpr ⟨hEc, S, hS, hSE⟩)
    have hcut_symm : cut v u F = cut u v F := by
      ext S; simp only [cut, mem_project, mem_insert, not_or]
      constructor
      · rintro ⟨hnu, ⟨hnv, hS | hvS⟩ | ⟨⟨_, hnv⟩, huS | hvuS⟩⟩
        · exact ⟨hnv, Or.inl ⟨hnu, Or.inl hS⟩⟩
        · exact ⟨hnv, Or.inr ⟨⟨hne, hnu⟩, Or.inl hvS⟩⟩
        · exact ⟨hnv, Or.inl ⟨hnu, Or.inr huS⟩⟩
        · exact ⟨hnv, Or.inr ⟨⟨hne, hnu⟩, Or.inr (by rwa [insert_comm])⟩⟩
      · rintro ⟨hnv, ⟨hnu, hS | huS⟩ | ⟨⟨_, hnu⟩, hvS | huvS⟩⟩
        · exact ⟨hnu, Or.inl ⟨hnv, Or.inl hS⟩⟩
        · exact ⟨hnu, Or.inr ⟨⟨hne.symm, hnv⟩, Or.inl huS⟩⟩
        · exact ⟨hnu, Or.inl ⟨hnv, Or.inr hvS⟩⟩
        · exact ⟨hnu, Or.inr ⟨⟨hne.symm, hnv⟩, Or.inr (by rwa [insert_comm])⟩⟩
    have hshB_H : shatteredPairs B ⊆ Hcut := fun E hE => by
      obtain ⟨hsh, hEc⟩ := mem_filter.mp hE
      obtain ⟨S, hS, hSE⟩ := (mem_shatterer.mp hsh).exists_superset
      exact shadow_mono (hcut_symm ▸ nonedge_section hne.symm hn') (mem_shadow.mpr ⟨hEc, S, hS, hSE⟩)
    have hdisj_AB : Disjoint (shatteredPairs A) (shatteredPairs B) :=
      disjoint_left.mpr fun E hEA hEB => by
        have hshA := mem_shatterer.mp (mem_filter.mp hEA).1
        have hshB := mem_shatterer.mp (mem_filter.mp hEB).1
        have hEc := (mem_filter.mp hEA).2
        have hnvE : v ∉ E := fun hvE => by
          obtain ⟨S, hSB, hES⟩ := hshB.exists_superset
          exact (mem_memberSubfamily.mp hSB).2 (hES hvE)
        have hshGu : (F.nonMemberSubfamily u).Shatters E := fun T hTE => by
          obtain ⟨S, hSB, hEq⟩ := hshB hTE
          have hSF := (mem_memberSubfamily.mp hSB).1
          have hnuS : u ∉ insert v S := fun huS => by
            rcases mem_insert.mp huS with rfl | huS'
            · exact hne rfl
            · exact hn (mem_nbr.mpr ⟨hne.symm, insert v S, hSF, mem_insert_of_mem huS', mem_insert_self _ _⟩)
          refine ⟨insert v S, mem_nonMemberSubfamily.mpr ⟨hSF, hnuS⟩, ?_⟩
          rw [← hEq]; ext z; simp only [mem_inter, mem_insert]
          exact ⟨fun ⟨hzE, hz⟩ => ⟨hzE, hz.resolve_left (fun h => hnvE (h ▸ hzE))⟩,
            fun ⟨hzE, hz⟩ => ⟨hzE, Or.inr hz⟩⟩
        exact no_common_trace hv hEc hshA hshGu
    -- Upper bound `C.card ≤ 9` (since `|C| ≥ 10` gives `|C| - s_C ≤ 4 < 5`).
    have hC_le9 : C.card ≤ 9 := by
      by_contra! hge10
      have := vc2_ac_shat_deficit_le_four_on (A := C) hC_ac hC_vc hC_W (by omega) (by omega)
      omega
    -- Helper: if `|shatteredPairs C| = 0`, then `C.vcDim ≤ 1`!
    have hC_vc1_of_0 : (shatteredPairs C).card = 0 → C.vcDim ≤ 1 := vc1_of_shat_zero
    -- Now split by `eA ∈ {1, 2, 3, 4, 5}` (with `eB ≤ eA`)!
    by_cases heA1_eq : eA = 1
    · -- Cell (1, 1): `eA = 1, eB = 1`, `s_C + 5 ≤ |C|`, `|H_2(C)| ≤ |C| + 3`!
      have heB1_eq : eB = 1 := by omega
      by_cases hC9 : C.card = 9
      · have := nine_four_shat_shadow_ge_thirteen hC_ac hC_vc hC_l2 hC9 (by omega) (hW8 ▸ card_le_card hC_W)
        omega
      · have hC_le8 : C.card ≤ 8 := by omega
        have hhs := (low_shat_handshaking hC_ac hC_vc hC_l2 (by omega)).2.1
        have hC_le6 : C.card ≤ 6 := by omega
        by_cases hC5 : C.card = 5
        · have hv1 := hC_vc1_of_0 (by omega)
          have := (vc1_large2_shadow_ge_double 5 hC_ac hv1 hC_l2 hC5).2 (by omega)
          omega
        · have hC6 : C.card = 6 := by omega
          have := shat_le_one_six_ge_ten hC_ac hC_vc hC_l2 hC6 (by omega)
          omega
    · have heA_ge2 : 2 ≤ eA := by omega
      have hA4 := hA_def4 heA_ge2
      have hC_le8 : C.card ≤ 8 := by
        by_contra! h9
        have := vc2_ac_shat_deficit_le_on (A := C) hC_ac hC_vc hC_W (by omega) (by omega)
        omega
      by_cases heA2_eq : eA = 2
      · by_cases heB1_eq : eB = 1
        · -- Cell (2, 1): `s_C + 6 ≤ |C|`, `|H_2(C)| ≤ |C| + 4`!
          by_cases hC6 : C.card = 6
          · have hv1 := hC_vc1_of_0 (by omega)
            have := (vc1_large2_shadow_ge_double 6 hC_ac hv1 hC_l2 hC6).2 (by omega)
            omega
          · by_cases hC7 : C.card = 7
            · have := shat_le_one_seven_ge_twelve hC_ac hC_vc hC_l2 hC7 (by omega)
              omega
            · have hC8 : C.card = 8 := by omega
              have := shat_le_two_eight_ge_thirteen hC_ac hC_vc hC_l2 hC8 (by omega) (hW8 ▸ card_le_card hC_W)
              omega
        · -- Cell (2, 2): `eA = 2, eB = 2`, `s_C + 7 ≤ |C|`, `|H_2(C)| ≤ |C| + 5`!
          have heB2_eq : eB = 2 := by omega
          have hB4 := hB_def4 (by omega)
          by_cases hC7 : C.card = 7
          · have hv1 := hC_vc1_of_0 (by omega)
            have := (vc1_large2_shadow_ge_double 7 hC_ac hv1 hC_l2 hC7).2 (by omega)
            omega
          · have hC8 : C.card = 8 := by omega
            have := shat_le_one_eight_ge_fourteen hC_ac hC_vc hC_l2 hC8 (by omega)
            omega
      · -- `eA ∈ {3, 4, 5}`: `b_A = 5`, so `d_v = 4`, so `B.card ≤ 6`, so `eB ∈ {1, 2}`!
        have heA_ge3 : 3 ≤ eA := by omega
        have hA5 := hA_def5 heA_ge3
        have hdv_eq4 : (nbr v F).card = 4 := by omega
        have hBle6 : B.card ≤ 6 := by
          have h1 := vc2_ac_card_le_choose_two_on (A := B) hB_ac hB_vc (link_support F v).subset (by omega)
          rw [hdv_eq4, show Nat.choose 4 2 = 6 by decide] at h1; exact h1
        have heB_le2 : eB ≤ 2 := by omega
        by_cases heB2_eq : eB = 2
        · -- Cells (3, 2), (4, 2), (5, 2): `b_B = 4`, `d_u = 5`, `|C| = 8, s_C = 0`, `|H_2(C)| ≥ 16`!
          have hB4 := hB_def4 (by omega)
          have hC8 : C.card = 8 := by omega
          have hCsh0 : (shatteredPairs C).card = 0 := by omega
          have hv1 := hC_vc1_of_0 hCsh0
          have hCsh16 := (vc1_large2_shadow_ge_double 8 hC_ac hv1 hC_l2 hC8).2 (by omega)
          -- Forces `eA = 5`, `Hcut.card = 16`, `s_A = 10`, `s_B = 6`, `Hcut = shat(A) ⊔ shat(B)`!
          have heA5_eq : eA = 5 := by omega
          have hHcut16 : Hcut.card = 16 := by omega
          have hAB_le_H : (shatteredPairs A).card + (shatteredPairs B).card ≤ Hcut.card := by
            rw [← card_union_of_disjoint hdisj_AB]
            exact card_le_card (union_subset hshA_H hshB_H)
          have hAsh10 : (shatteredPairs A).card = 10 := by omega
          have hBsh6 : (shatteredPairs B).card = 6 := by omega
          have hdu_le6 : (nbr u F).card ≤ 6 := by omega
          have hdu_ge5 : 5 ≤ (nbr u F).card := by
            by_contra! hdu4'
            have h1 := vc2_ac_card_le_choose_two_on (A := A) hA_ac hA_vc (link_support F u).subset (by omega)
            have h4 : (nbr u F).card = 4 := by omega
            rw [h4, show Nat.choose 4 2 = 6 by decide] at h1; omega
          have hs1A_le6 : (shat1 A).card ≤ 6 :=
            (card_le_card ((shat1_subset_used A).trans (link_support F u).subset)).trans hdu_le6
          obtain ⟨V1, hV1s1, hV1c, hAsh_eq⟩ : ∃ V1 ⊆ nbr u F, V1.card = 5 ∧ shatteredPairs A = V1.powersetCard 2 := by
            by_cases hdu5 : (nbr u F).card = 5
            · refine ⟨nbr u F, Subset.rfl, hdu5, eq_of_subset_of_card_le (fun E hE =>
                mem_powersetCard.mpr ⟨(pair_subset_shat1 hE).trans ((shat1_subset_used A).trans (link_support F u).subset),
                  (mem_filter.mp hE).2⟩) (by rw [card_powersetCard, hdu5, show Nat.choose 5 2 = 10 by decide]; omega)⟩
            · have hA11 : A.card = 11 := by omega
              obtain ⟨V1, hV1s, hV1c, hEq⟩ := (six_pt_near_zero_shat hA_ac hA_vc hs1A_le6).1 hA11 (by omega)
              exact ⟨V1, hV1s.trans ((shat1_subset_used A).trans (link_support F u).subset), hV1c, hEq⟩
          have hBsh_eq : shatteredPairs B = (nbr v F).powersetCard 2 := eq_of_subset_of_card_le
            (fun E hE => mem_powersetCard.mpr ⟨(pair_subset_shat1 hE).trans ((shat1_subset_used B).trans (link_support F v).subset),
              (mem_filter.mp hE).2⟩) (by rw [card_powersetCard, hdv_eq4, show Nat.choose 4 2 = 6 by decide]; omega)
          have hHcut_eq : shatteredPairs A ∪ shatteredPairs B = Hcut := eq_of_subset_of_card_le
            (union_subset hshA_H hshB_H) (by rw [card_union_of_disjoint hdisj_AB]; omega)
          have hV1W : V1 ⊆ W := hV1s1.trans ((link_support F u).symm.subset.trans hA_W)
          have hV2W : nbr v F ⊆ W := (link_support F v).symm.subset.trans hB_W
          exact (vc1_k5_union_kill hC_ac hv1 hC_l2 hV1W hV2W hW8 hV1c hdv_eq4).1 hC8
            (hAsh_eq ▸ hBsh_eq ▸ hdisj_AB) (hAsh_eq ▸ hBsh_eq ▸ hHcut_eq.symm ▸ hCsh_sub)
        · -- Cells (3, 1), (4, 1), (5, 1): `eB = 1`, `d_v = 4`, `|B| = 5`, `s_C + 7 ≤ |C|`!
          have heB1_eq : eB = 1 := by omega
          have hB5 : B.card = 5 := by omega
          by_cases heA3_eq : eA = 3
          · -- Cell (3, 1): `|H_2(C)| ≤ |C| + 5`!
            by_cases hC7 : C.card = 7
            · have hv1 := hC_vc1_of_0 (by omega)
              have := (vc1_large2_shadow_ge_double 7 hC_ac hv1 hC_l2 hC7).2 (by omega)
              omega
            · have hC8 : C.card = 8 := by omega
              have := shat_le_one_eight_ge_fourteen hC_ac hC_vc hC_l2 hC8 (by omega)
              omega
          · -- `eA ∈ {4, 5}`, `d_u ∈ {5, 6}`!
            have hdu_le6 : (nbr u F).card ≤ 6 := by omega
            have hdu_ge5 : 5 ≤ (nbr u F).card := by
              by_contra! hdu4'
              have h1 := vc2_ac_card_le_choose_two_on (A := A) hA_ac hA_vc (link_support F u).subset (by omega)
              have h4 : (nbr u F).card = 4 := by omega
              rw [h4, show Nat.choose 4 2 = 6 by decide] at h1; omega
            have hs1A_le6 : (shat1 A).card ≤ 6 :=
              (card_le_card ((shat1_subset_used A).trans (link_support F u).subset)).trans hdu_le6
            by_cases hC7 : C.card = 7
            · -- Subcase `(7, 0)`: only possible at `eA = 5` (since `14 ≤ |H_2(C)| ≤ 7 + eA + 2`)!
              have hCsh0 : (shatteredPairs C).card = 0 := by omega
              have hv1 := hC_vc1_of_0 hCsh0
              have hCsh14 := (vc1_large2_shadow_ge_double 7 hC_ac hv1 hC_l2 hC7).2 (by omega)
              have heA5_eq : eA = 5 := by omega
              have hAsh10 : (shatteredPairs A).card = 10 := by omega
              have hBsh4 : (shatteredPairs B).card = 4 := by omega
              have hHcut14 : Hcut.card = 14 := by omega
              have hHcut_eq : shatteredPairs A ∪ shatteredPairs B = Hcut := eq_of_subset_of_card_le
                (union_subset hshA_H hshB_H) (by rw [card_union_of_disjoint hdisj_AB]; omega)
              obtain ⟨V1, hV1s1, hV1c, hAsh_eq⟩ : ∃ V1 ⊆ nbr u F, V1.card = 5 ∧ shatteredPairs A = V1.powersetCard 2 := by
                by_cases hdu5 : (nbr u F).card = 5
                · refine ⟨nbr u F, Subset.rfl, hdu5, eq_of_subset_of_card_le (fun E hE =>
                    mem_powersetCard.mpr ⟨(pair_subset_shat1 hE).trans ((shat1_subset_used A).trans (link_support F u).subset),
                      (mem_filter.mp hE).2⟩) (by rw [card_powersetCard, hdu5, show Nat.choose 5 2 = 10 by decide]; omega)⟩
                · have hA11 : A.card = 11 := by omega
                  obtain ⟨V1, hV1s, hV1c, hEq⟩ := (six_pt_near_zero_shat hA_ac hA_vc hs1A_le6).1 hA11 (by omega)
                  exact ⟨V1, hV1s.trans ((shat1_subset_used A).trans (link_support F u).subset), hV1c, hEq⟩
              obtain ⟨e0, he0p, hBsh_eq⟩ := four_pt_five_ac_c4 hB_ac (link_support F v).subset hdv_eq4 hB5 hBsh4
              have hV1W : V1 ⊆ W := hV1s1.trans ((link_support F u).symm.subset.trans hA_W)
              have hV2W : nbr v F ⊆ W := (link_support F v).symm.subset.trans hB_W
              exact (vc1_k5_union_kill hC_ac hv1 hC_l2 hV1W hV2W hW8 hV1c hdv_eq4).2 e0 he0p hC7
                (hAsh_eq ▸ hBsh_eq ▸ hdisj_AB) (hAsh_eq ▸ hBsh_eq ▸ hHcut_eq.symm ▸ hCsh_sub)
            · -- Subcase `C.card = 8`: `s_C ≤ 1` (`s_C = 0` gives `16 ≤ |H_2(C)| ≤ 15`, dead; so `s_C = 1`!)
              have hC8 : C.card = 8 := by omega
              by_cases hCsh0 : (shatteredPairs C).card = 0
              · have hv1 := hC_vc1_of_0 hCsh0
                have := (vc1_large2_shadow_ge_double 8 hC_ac hv1 hC_l2 hC8).2 (by omega)
                omega
              · have hCsh1 : (shatteredPairs C).card = 1 := by omega
                have hdeg_bds := eight_one_shat_leaf_deg hC_ac hC_vc hC_l2 hC_W hW8 hC8 hCsh1 hCsh_sub hHcut_W
                by_cases heA4_eq : eA = 4
                · -- Cell (4, 1): `|Hcut| = 14`, `s_A = 9`! `Hcut` has `≤ 4` vertices of degree `≥ 3`,
                  -- while `shat A ⊆ Hcut` has `≥ 5` vertices of degree `≥ 3`!
                  have hH14 : Hcut.card = 14 := by
                    have := shat_le_one_eight_ge_fourteen hC_ac hC_vc hC_l2 hC8 (by omega)
                    have := card_le_card hCsh_sub; omega
                  have hAsh9 : (shatteredPairs A).card = 9 := by omega
                  have hle4 := hdeg_bds.1 hH14
                  -- Show `(W.filter (3 ≤ deg_Hcut)).card ≥ 5`!
                  have hshA_sub_H : ∀ y ∈ W,
                      ((shatteredPairs A).filter fun E => y ∈ E).card ≤ (Hcut.filter fun E => y ∈ E).card :=
                    fun y _ => card_le_card (filter_subset_filter _ hshA_H)
                  by_cases hdu5 : (nbr u F).card = 5
                  · -- `shat A ⊆ (nbr u F)^(2)` has 9 of the 10 edges of `K_5`, so EVERY `y ∈ nbr u F` has `deg_{shat A}(y) ≥ 3`!
                    have hV1W : nbr u F ⊆ W := (link_support F u).symm.subset.trans hA_W
                    have hsub : nbr u F ⊆ W.filter fun y => 3 ≤ (Hcut.filter fun E => y ∈ E).card := fun y hy => by
                      refine mem_filter.mpr ⟨hV1W hy, ?_⟩
                      have hshA_sub : shatteredPairs A ⊆ (nbr u F).powersetCard 2 := fun E hE =>
                        mem_powersetCard.mpr ⟨(pair_subset_shat1 hE).trans ((shat1_subset_used A).trans (link_support F u).subset),
                          (mem_filter.mp hE).2⟩
                      have hmiss : ((nbr u F).powersetCard 2 \ shatteredPairs A).card = 1 := by
                        have := card_sdiff_add_card_eq_card hshA_sub
                        rw [card_powersetCard, hdu5, show Nat.choose 5 2 = 10 by decide, hAsh9] at this; omega
                      have hy_all : (((nbr u F).powersetCard 2).filter fun E => y ∈ E).card = 4 := by
                        have hi : Set.InjOn (fun i => ({y, i} : Finset α)) ((nbr u F).erase y) := fun i hi j _ he => by
                          have h1 : i ∈ ({y, j} : Finset α) := by dsimp only at he; rw [← he]; exact mem_insert_of_mem (mem_singleton_self _)
                          exact mem_singleton.mp ((mem_insert.mp h1).resolve_left (mem_erase.mp hi).1)
                        have hEq : ((nbr u F).powersetCard 2).filter (fun E => y ∈ E) =
                            ((nbr u F).erase y).image fun i => ({y, i} : Finset α) := by
                          ext E; simp only [mem_filter, mem_powersetCard, mem_image, mem_erase]
                          constructor
                          · rintro ⟨⟨hEsub, hEc2⟩, hyE⟩
                            obtain ⟨i, hiEq⟩ := card_eq_one.mp (show (E.erase y).card = 1 by have := card_erase_add_one hyE; omega)
                            have him := hiEq ▸ mem_singleton_self i
                            exact ⟨i, ⟨(mem_erase.mp him).1, hEsub (mem_of_mem_erase him)⟩, by rw [← insert_erase hyE, hiEq]⟩
                          · rintro ⟨i, ⟨hiy, hiV⟩, rfl⟩
                            exact ⟨⟨insert_subset_iff.mpr ⟨hy, singleton_subset_iff.mpr hiV⟩, card_pair hiy.symm⟩, mem_insert_self _ _⟩
                        rw [hEq, card_image_of_injOn hi]
                        have := card_erase_add_one hy; omega
                      have hdiff_le1 : ((((nbr u F).powersetCard 2).filter fun E => y ∈ E) \
                          ((shatteredPairs A).filter fun E => y ∈ E)).card ≤ 1 :=
                        (card_le_card fun E hE => mem_sdiff.mpr ⟨(mem_filter.mp (mem_sdiff.mp hE).1).1,
                          fun hm => (mem_sdiff.mp hE).2 (mem_filter.mpr ⟨hm, (mem_filter.mp (mem_sdiff.mp hE).1).2⟩)⟩).trans (by omega)
                      have h1 := card_sdiff_add_card_eq_card (filter_subset_filter (fun E => y ∈ E) hshA_sub)
                      have h2 := hshA_sub_H y (hV1W hy)
                      omega
                    have := card_le_card hsub; omega
                  · have hA10 : A.card = 10 := by omega
                    rcases (six_pt_near_zero_shat hA_ac hA_vc hs1A_le6).2 hA10 (by omega) with ⟨_, hV5 | ⟨hs6, hreg3⟩⟩
                    · obtain ⟨V1, hV1s, hV1c, hshA_sub⟩ := hV5
                      have hV1W : V1 ⊆ W := hV1s.trans ((shat1_subset_used A).trans hA_W)
                      have hsub : V1 ⊆ W.filter fun y => 3 ≤ (Hcut.filter fun E => y ∈ E).card := fun y hy => by
                        refine mem_filter.mpr ⟨hV1W hy, ?_⟩
                        have hmiss : (V1.powersetCard 2 \ shatteredPairs A).card = 1 := by
                          have := card_sdiff_add_card_eq_card hshA_sub
                          rw [card_powersetCard, hV1c, show Nat.choose 5 2 = 10 by decide, hAsh9] at this; omega
                        have hy_all : ((V1.powersetCard 2).filter fun E => y ∈ E).card = 4 := by
                          have hi : Set.InjOn (fun i => ({y, i} : Finset α)) (V1.erase y) := fun i hi j _ he => by
                            have h1 : i ∈ ({y, j} : Finset α) := by dsimp only at he; rw [← he]; exact mem_insert_of_mem (mem_singleton_self _)
                            exact mem_singleton.mp ((mem_insert.mp h1).resolve_left (mem_erase.mp hi).1)
                          have hEq : (V1.powersetCard 2).filter (fun E => y ∈ E) =
                              (V1.erase y).image fun i => ({y, i} : Finset α) := by
                            ext E; simp only [mem_filter, mem_powersetCard, mem_image, mem_erase]
                            constructor
                            · rintro ⟨⟨hEsub, hEc2⟩, hyE⟩
                              obtain ⟨i, hiEq⟩ := card_eq_one.mp (show (E.erase y).card = 1 by have := card_erase_add_one hyE; omega)
                              have him := hiEq ▸ mem_singleton_self i
                              exact ⟨i, ⟨(mem_erase.mp him).1, hEsub (mem_of_mem_erase him)⟩, by rw [← insert_erase hyE, hiEq]⟩
                            · rintro ⟨i, ⟨hiy, hiV⟩, rfl⟩
                              exact ⟨⟨insert_subset_iff.mpr ⟨hy, singleton_subset_iff.mpr hiV⟩, card_pair hiy.symm⟩, mem_insert_self _ _⟩
                          rw [hEq, card_image_of_injOn hi]
                          have := card_erase_add_one hy; omega
                        have hdiff_le1 : (((V1.powersetCard 2).filter fun E => y ∈ E) \
                            ((shatteredPairs A).filter fun E => y ∈ E)).card ≤ 1 :=
                          (card_le_card fun E hE => mem_sdiff.mpr ⟨(mem_filter.mp (mem_sdiff.mp hE).1).1,
                            fun hm => (mem_sdiff.mp hE).2 (mem_filter.mpr ⟨hm, (mem_filter.mp (mem_sdiff.mp hE).1).2⟩)⟩).trans (by omega)
                        have h1 := card_sdiff_add_card_eq_card (filter_subset_filter (fun E => y ∈ E) hshA_sub)
                        have h2 := hshA_sub_H y (hV1W hy)
                        omega
                      have := card_le_card hsub; omega
                    · have hs1W : shat1 A ⊆ W := (shat1_subset_used A).trans hA_W
                      have hsub : shat1 A ⊆ W.filter fun y => 3 ≤ (Hcut.filter fun E => y ∈ E).card := fun y hy => by
                        refine mem_filter.mpr ⟨hs1W hy, ?_⟩
                        have hdeg3 : 3 ≤ ((shatteredPairs A).filter fun E => y ∈ E).card := by
                          have h1 := hreg3 y hy
                          have hi : Set.InjOn (fun i => ({y, i} : Finset α))
                              (((shat1 A).erase y).filter fun i => ({y, i} : Finset α) ∈ shatteredPairs A) := fun i hi j _ he => by
                            have h2 : i ∈ ({y, j} : Finset α) := by dsimp only at he; rw [← he]; exact mem_insert_of_mem (mem_singleton_self _)
                            exact mem_singleton.mp ((mem_insert.mp h2).resolve_left (mem_erase.mp (mem_filter.mp hi).1).1)
                          have hsub_img : (((shat1 A).erase y).filter fun i => ({y, i} : Finset α) ∈ shatteredPairs A).image
                              (fun i => ({y, i} : Finset α)) ⊆ (shatteredPairs A).filter fun E => y ∈ E := fun E hE => by
                            obtain ⟨i, hi, rfl⟩ := mem_image.mp hE
                            exact mem_filter.mpr ⟨(mem_filter.mp hi).2, mem_insert_self _ _⟩
                          have hc := card_le_card hsub_img
                          rw [card_image_of_injOn hi, h1] at hc; exact hc
                        exact hdeg3.trans (hshA_sub_H y (hs1W hy))
                      have := card_le_card hsub; omega
                · -- Cell (5, 1) `(8, 1)`: `|Hcut| = 15`, `s_A = 10`, `shat A = V1.powersetCard 2` (`|V1| = 5`)!
                  -- Every `y ∈ V1` has `deg_Hcut(y) ≥ 4`, contradicting `eight_one_shat_leaf_deg.2` (`≤ 4` vertices of deg `≥ 4`)!
                  have heA5_eq : eA = 5 := by omega
                  have hAsh10 : (shatteredPairs A).card = 10 := by omega
                  have hH15 : Hcut.card = 15 := by
                    have hdisj_AC : Disjoint (shatteredPairs A) (shatteredPairs C) :=
                      disjoint_left.mpr fun E hEA hEC => by
                        have hshGu : (F.nonMemberSubfamily u).Shatters E := fun T hTE => by
                          obtain ⟨S, hSC, hEq⟩ := mem_shatterer.mp (mem_filter.mp hEC).1 hTE
                          exact ⟨S, (mem_nonMemberSubfamily.mp hSC).1, hEq⟩
                        exact no_common_trace hv (mem_filter.mp hEA).2 (mem_shatterer.mp (mem_filter.mp hEA).1) hshGu
                    have hdisj_BC : Disjoint (shatteredPairs B) (shatteredPairs C) :=
                      disjoint_left.mpr fun E hEB hEC => by
                        have hshGv : (F.nonMemberSubfamily v).Shatters E := fun T hTE => by
                          obtain ⟨S, hSC, hEq⟩ := mem_shatterer.mp (mem_filter.mp hEC).1 hTE
                          exact ⟨S, mem_nonMemberSubfamily.mpr ⟨(mem_nonMemberSubfamily.mp (mem_nonMemberSubfamily.mp hSC).1).1,
                            (mem_nonMemberSubfamily.mp hSC).2⟩, hEq⟩
                        exact no_common_trace hv (mem_filter.mp hEB).2 (mem_shatterer.mp (mem_filter.mp hEB).1) hshGv
                    have hshC_H : shatteredPairs C ⊆ Hcut := fun E hE => by
                      obtain ⟨hsh, hEc⟩ := mem_filter.mp hE
                      obtain ⟨S, hS, hSE⟩ := (mem_shatterer.mp hsh).exists_superset
                      exact shadow_mono hC_cut (mem_shadow.mpr ⟨hEc, S, hS, hSE⟩)
                    have hu := card_le_card (union_subset (union_subset hshA_H hshB_H) hshC_H)
                    rw [card_union_of_disjoint (disjoint_union_left.mpr ⟨hdisj_AC, hdisj_BC⟩),
                      card_union_of_disjoint hdisj_AB] at hu
                    omega
                  have hle4 := hdeg_bds.2 hH15
                  obtain ⟨V1, hV1s, hV1c, hAsh_eq⟩ : ∃ V1 ⊆ nbr u F, V1.card = 5 ∧ shatteredPairs A = V1.powersetCard 2 := by
                    by_cases hdu5 : (nbr u F).card = 5
                    · refine ⟨nbr u F, Subset.rfl, hdu5, eq_of_subset_of_card_le (fun E hE =>
                        mem_powersetCard.mpr ⟨(pair_subset_shat1 hE).trans ((shat1_subset_used A).trans (link_support F u).subset),
                          (mem_filter.mp hE).2⟩) (by rw [card_powersetCard, hdu5, show Nat.choose 5 2 = 10 by decide]; omega)⟩
                    · have hA11 : A.card = 11 := by omega
                      obtain ⟨V1, hV1s, hV1c, hEq⟩ := (six_pt_near_zero_shat hA_ac hA_vc hs1A_le6).1 hA11 (by omega)
                      exact ⟨V1, hV1s.trans ((shat1_subset_used A).trans (link_support F u).subset), hV1c, hEq⟩
                  have hV1W : V1 ⊆ W := hV1s.trans ((link_support F u).symm.subset.trans hA_W)
                  have hsub : V1 ⊆ W.filter fun y => 4 ≤ (Hcut.filter fun E => y ∈ E).card := fun y hy => by
                    refine mem_filter.mpr ⟨hV1W hy, ?_⟩
                    have hy_all : ((V1.powersetCard 2).filter fun E => y ∈ E).card = 4 := by
                      have hi : Set.InjOn (fun i => ({y, i} : Finset α)) (V1.erase y) := fun i hi j _ he => by
                        have h1 : i ∈ ({y, j} : Finset α) := by dsimp only at he; rw [← he]; exact mem_insert_of_mem (mem_singleton_self _)
                        exact mem_singleton.mp ((mem_insert.mp h1).resolve_left (mem_erase.mp hi).1)
                      have hEq : (V1.powersetCard 2).filter (fun E => y ∈ E) =
                          (V1.erase y).image fun i => ({y, i} : Finset α) := by
                        ext E; simp only [mem_filter, mem_powersetCard, mem_image, mem_erase]
                        constructor
                        · rintro ⟨⟨hEsub, hEc2⟩, hyE⟩
                          obtain ⟨i, hiEq⟩ := card_eq_one.mp (show (E.erase y).card = 1 by have := card_erase_add_one hyE; omega)
                          have him := hiEq ▸ mem_singleton_self i
                          exact ⟨i, ⟨(mem_erase.mp him).1, hEsub (mem_of_mem_erase him)⟩, by rw [← insert_erase hyE, hiEq]⟩
                        · rintro ⟨i, ⟨hiy, hiV⟩, rfl⟩
                          exact ⟨⟨insert_subset_iff.mpr ⟨hy, singleton_subset_iff.mpr hiV⟩, card_pair hiy.symm⟩, mem_insert_self _ _⟩
                      rw [hEq, card_image_of_injOn hi]
                      have := card_erase_add_one hy; omega
                    have hsub_y : (V1.powersetCard 2).filter (fun E => y ∈ E) ⊆ Hcut.filter fun E => y ∈ E :=
                      filter_subset_filter _ (hAsh_eq.symm ▸ hshA_H)
                    exact hy_all ▸ card_le_card hsub_y
                  have := card_le_card hsub; omega
  -- Apply `hsym` in whichever direction has `e_B ≤ e_A`!
  by_cases hord : (F.memberSubfamily v).card - (nbr v F).card ≤ (F.memberSubfamily u).card - (nbr u F).card
  · exact hsym u v hu hv' hne hn hord
  · exact hsym v u hv' hu hne.symm hn' (by omega)

end VCShadow.Sections
#print axioms VCShadow.Sections.ten_complete
