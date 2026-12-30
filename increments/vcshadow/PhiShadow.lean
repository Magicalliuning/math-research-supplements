import VC1Shadow
import NineGap
import UniversalDeficit

/-!
# Universal shadow-two floors for low-shattering VC-2 antichains (`|shat C| ≤ 1`)

All theorems in this file hold on **arbitrary finite ground sets** with **no bound**
on `|(usedPoints C)|` or `|C|`.

1. (`vc1_card_le_shat1`) Every VC-1 antichain `A` with `2 ≤ A.card` satisfies
   `A.card ≤ (shat1 A).card`.
2. (`vc1_large1_used_add_eq`) For every VC-1 antichain `M` with `Large 1 M` (`2 ≤ |S|`)
   and **every** subset `Q : Finset α`:
   `2 * M.card ≤ (usedPoints M).card + ((shadow 2 M).filter (fun e => ¬ Disjoint e Q)).card + (shat1 M \ Q).card`.
3. (`vc1_common_inter_shadow_surplus`) For every VC-1 antichain `N` with `Large 2 N`
   (`3 ≤ |S|`) and `2 ≤ N.card`, writing `r = (usedPoints N \ shat1 N).card`:
   - if `r = 1`: `2 * N.card ≤ (shadow 2 N).card`;
   - if `r = 2`: `2 * N.card + 1 ≤ (shadow 2 N).card`;
   - if `3 ≤ r`: `2 * N.card + r + 1 ≤ (shadow 2 N).card`.
4. (`shat_eq_one_large2_shadow`) **Universal sharp `|shat| = 1` shadow floor**:
   For **every** VC-2 antichain `C` with `Large 2 C` (`3 ≤ |S|`) and
   `(shatteredPairs C).card = 1`:
   `2 * C.card ≤ (shadow 2 C).card + 2` (sharp for all `|C| ≥ 5`, attained by
   `[4]^(3) ∪ {{0,1,v_1}, ..., {0,1,v_t}}`).
5. (`shat_le_one_large2_shadow`) Combining (4) with `VC1Shadow.vc1_large2_shadow_ge_double`,
   every VC-2 antichain `C` with `Large 2 C` and `(shatteredPairs C).card ≤ 1`
   satisfies `2 * C.card ≤ (shadow 2 C).card + 2`.
-/

namespace VCShadow.Sections
open Finset
variable {α : Type*} [DecidableEq α]

private theorem member_vc_p [Fintype α] {F : Finset (Finset α)} {d : ℕ}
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

private theorem shat1_mono_p [Fintype α] {A B : Finset (Finset α)} (h : A ⊆ B) :
    shat1 A ⊆ shat1 B := fun x hx =>
  mem_shat1.mpr fun S hS => by
    obtain ⟨T, hTA, hEq⟩ := mem_shat1.mp hx hS
    exact ⟨T, h hTA, hEq⟩

private theorem shat1_member_sub_p [Fintype α] (F : Finset (Finset α)) (x : α) :
    shat1 (F.memberSubfamily x) ⊆ (shat1 F).erase x := fun y hy => by
  have hyx : y ≠ x := fun hxy => by
    subst hxy
    obtain ⟨S, hSM, hEq⟩ := mem_shat1.mp hy (Subset.rfl : ({y} : Finset α) ⊆ {y})
    have hyS : y ∈ S := by
      have : y ∈ ({y} : Finset α) ∩ S := hEq.symm ▸ mem_singleton_self y
      exact (mem_inter.mp this).2
    exact (mem_memberSubfamily.mp hSM).2 hyS
  refine mem_erase.mpr ⟨hyx, mem_shat1.mpr fun S hS => ?_⟩
  obtain ⟨A, hAM, hEq⟩ := mem_shat1.mp hy hS
  refine ⟨insert x A, (mem_memberSubfamily.mp hAM).1, ?_⟩
  rw [← hEq]; ext i; simp only [mem_inter, mem_insert]
  exact ⟨fun ⟨hiy, hi⟩ => ⟨hiy, hi.resolve_left (fun h => hyx ((mem_singleton.mp hiy).symm ▸ h))⟩,
    fun ⟨hiy, hi⟩ => ⟨hiy, Or.inr hi⟩⟩

private theorem shatters_mono_p {F : Finset (Finset α)} {P E : Finset α}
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

private theorem choose_two_ge_self {k : ℕ} (hk : 3 ≤ k) : k ≤ k.choose 2 := by
  induction k, hk using Nat.le_induction with
  | base => decide
  | succ m hm ih =>
    rw [Nat.choose_succ_succ, Nat.choose_one_right, show Nat.succ 1 = 2 by rfl]
    omega

private theorem shat1_nonmember_sub_p [Fintype α] (F : Finset (Finset α)) (x : α) :
    shat1 (F.nonMemberSubfamily x) ⊆ (shat1 F).erase x := fun y hy => by
  have hyx : y ≠ x := fun hxy => by
    subst hxy
    obtain ⟨S, hSN, hEq⟩ := mem_shat1.mp hy (Subset.rfl : ({y} : Finset α) ⊆ {y})
    have hyS : y ∈ S := by
      have : y ∈ ({y} : Finset α) ∩ S := hEq.symm ▸ mem_singleton_self y
      exact (mem_inter.mp this).2
    exact (mem_nonMemberSubfamily.mp hSN).2 hyS
  exact mem_erase.mpr ⟨hyx, shat1_mono_p (omit_sub F x) hy⟩

private theorem mem_used_erase_of_nonmember_p (F : Finset (Finset α)) (x : α) :
    usedPoints (F.nonMemberSubfamily x) ⊆ (usedPoints F).erase x := fun i hi => by
  obtain ⟨A, hA, hiA⟩ := mem_used.mp hi
  obtain ⟨hAF, hnxA⟩ := mem_nonMemberSubfamily.mp hA
  exact mem_erase.mpr ⟨fun h => hnxA (h ▸ hiA), in_used hAF hiA⟩

private theorem mem_used_erase_of_member_p (F : Finset (Finset α)) (x : α) :
    usedPoints (F.memberSubfamily x) ⊆ (usedPoints F).erase x := fun i hi => by
  obtain ⟨A, hA, hiA⟩ := mem_used.mp hi
  obtain ⟨hAF, hnxA⟩ := mem_memberSubfamily.mp hA
  exact mem_erase.mpr ⟨fun h => hnxA (h ▸ hiA), in_used hAF (mem_insert_of_mem hiA)⟩

/-- Every vertex in `usedPoints N \ shat1 N` belongs to every set in `N`. -/
theorem mem_all_of_used_sdiff_shat1 [Fintype α] {N : Finset (Finset α)}
    {i : α} (hi : i ∈ usedPoints N \ shat1 N) {A : Finset α} (hA : A ∈ N) :
    i ∈ A := by
  obtain ⟨hiU, hniS⟩ := mem_sdiff.mp hi
  obtain ⟨B, hBN, hiB⟩ := mem_used.mp hiU
  by_contra hniA
  apply hniS
  refine mem_shat1.mpr fun S hS => ?_
  rcases S.eq_empty_or_nonempty with rfl | hSne
  · exact ⟨A, hA, by ext j; simp only [mem_inter, mem_singleton, notMem_empty, iff_false, not_and]; rintro rfl; exact hniA⟩
  · have hSe : S = {i} := eq_of_subset_of_card_le hS (by rw [card_singleton]; exact card_pos.mpr hSne)
    subst hSe
    exact ⟨B, hBN, by ext j; simp only [mem_inter, mem_singleton, and_iff_left_iff_imp]; rintro rfl; exact hiB⟩

/-- Every VC-1 antichain `A` of cardinality at least `2` has at most `(shat1 A).card` sets. -/
theorem vc1_card_le_shat1 [Fintype α] {A : Finset (Finset α)}
    (hac : IsAC A) (hv : A.vcDim ≤ 1) (h2 : 2 ≤ A.card) :
    A.card ≤ (shat1 A).card := by
  let I := usedPoints A \ shat1 A
  have hIA : ∀ S ∈ A, I ⊆ S := fun S hS i hi => mem_all_of_used_sdiff_shat1 hi hS
  let A' := A.image (· \ I)
  have hinj : Set.InjOn (· \ I) (A : Set (Finset α)) := fun S hS T hT heq => by
    dsimp only at heq
    rw [← sdiff_union_of_subset (hIA S hS), ← sdiff_union_of_subset (hIA T hT), heq]
  have hcard : A'.card = A.card := card_image_of_injOn hinj
  have hac' : IsAC A' := fun X hX Y hY hXY => by
    obtain ⟨S, hS, rfl⟩ := mem_image.mp hX
    obtain ⟨T, hT, rfl⟩ := mem_image.mp hY
    have hST : S ⊆ T := by
      rw [← sdiff_union_of_subset (hIA S hS), ← sdiff_union_of_subset (hIA T hT)]
      exact union_subset_union hXY Subset.rfl
    rw [hac S hS T hT hST]
  have hv' : A'.vcDim ≤ 1 := by
    refine vc_iff.mpr fun E hE => ?_
    have hdisj : Disjoint E I := disjoint_left.mpr fun x hxE hxI => by
      obtain ⟨X, hXA', hEq⟩ := hE (singleton_subset_iff.mpr hxE)
      obtain ⟨S, _, rfl⟩ := mem_image.mp hXA'
      have hxS : x ∈ E ∩ (S \ I) := hEq.symm ▸ mem_singleton_self x
      exact (mem_sdiff.mp (mem_inter.mp hxS).2).2 hxI
    have hEA : A.Shatters E := fun P hPE => by
      obtain ⟨X, hXA', hEq⟩ := hE hPE
      obtain ⟨S, hSA, rfl⟩ := mem_image.mp hXA'
      refine ⟨S, hSA, ?_⟩
      rw [← hEq]; ext x; simp only [mem_inter, mem_sdiff]
      exact ⟨fun ⟨hxE, hxS⟩ => ⟨hxE, hxS, disjoint_left.mp hdisj hxE⟩, fun ⟨hxE, hxS, _⟩ => ⟨hxE, hxS⟩⟩
    exact hEA.card_le_vcDim.trans hv
  have hne' : ∀ X ∈ A', 1 ≤ X.card := fun X hX => by
    obtain ⟨S, hS, rfl⟩ := mem_image.mp hX
    by_contra! h0
    have hSe : S \ I = ∅ := card_eq_zero.mp (by omega)
    have hSI : S = I := Subset.antisymm (sdiff_eq_empty_iff_subset.mp hSe) (hIA S hS)
    obtain ⟨T, hT⟩ := card_pos.mp (show 0 < (A.erase S).card by have := card_erase_add_one hS; omega)
    obtain ⟨hTS, hTA⟩ := mem_erase.mp hT
    exact hTS (hac S hS T hTA (hSI ▸ hIA T hTA)).symm
  have hU_sub : usedPoints A' ⊆ shat1 A := fun x hx => by
    obtain ⟨X, hXA', hxX⟩ := mem_used.mp hx
    obtain ⟨S, hSA, rfl⟩ := mem_image.mp hXA'
    obtain ⟨hxS, hnxI⟩ := mem_sdiff.mp hxX
    by_contra hnx
    exact hnxI (mem_sdiff.mpr ⟨in_used hSA hxS, hnx⟩)
  have hle := vc1_nonempty_sets_card_le_used A'.card hac' hv' hne' rfl
  exact hcard ▸ hle.trans (card_le_card hU_sub)

/-- Universal VC-1 `Large 1` edge-charging lemma against an arbitrary target set `Q`:
`2 * |M| ≤ |usedPoints M| + |{e ∈ shadow 2 M | ¬ Disjoint e Q}| + |shat1 M \ Q|`. -/
theorem vc1_large1_used_add_eq [Fintype α] :
    ∀ n : ℕ, ∀ {M : Finset (Finset α)} (Q : Finset α),
      IsAC M → M.vcDim ≤ 1 → Large 1 M → M.card = n →
      2 * M.card ≤ (usedPoints M).card +
        ((shadow 2 M).filter fun e => ¬ Disjoint e Q).card + (shat1 M \ Q).card := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro M Q hac hv hl hMn
    by_cases h0 : n = 0
    · omega
    by_cases h1 : n = 1
    · obtain ⟨A, hAeq⟩ := card_eq_one.mp (by omega : M.card = 1)
      have hA2 : 2 ≤ A.card := hl A (hAeq ▸ mem_singleton_self A)
      have hAU : A ⊆ usedPoints M := fun i hi => in_used (hAeq ▸ mem_singleton_self A) hi
      have := card_le_card hAU
      omega
    have h2 : 2 ≤ M.card := by omega
    obtain ⟨x, hxsh, hleaf⟩ := vc1_exists_leaf hv h2
    have hxU : x ∈ usedPoints M := shat1_subset_used M hxsh
    have hpart := card_memberSubfamily_add_card_nonMemberSubfamily x M
    rcases hleaf with hM1 | hN1
    · -- Branch 1: `x` is a leaf (`|M_x| = 1`), delete `x` to `M' = M_{-x}`!
      let M' := M.nonMemberSubfamily x
      have hM'c : M'.card = n - 1 := by change (M.memberSubfamily x).card + M'.card = M.card at hpart; omega
      have hih := ih (n - 1) (by omega) Q (hac.subfamily (omit_sub M x))
        (subfamily_vc hv (omit_sub M x)) (hl.subfamily (omit_sub M x)) hM'c
      change 2 * M'.card ≤ (usedPoints M').card +
        ((shadow 2 M').filter fun e => ¬ Disjoint e Q).card + (shat1 M' \ Q).card at hih
      have hU_lt : (usedPoints M').card + 1 ≤ (usedPoints M).card := by
        have h1 := card_le_card (mem_used_erase_of_nonmember_p M x)
        change (usedPoints M').card ≤ ((usedPoints M).erase x).card at h1
        have h2 := card_erase_add_one hxU
        omega
      have hEQ_mono : (shadow 2 M').filter (fun e => ¬ Disjoint e Q) ⊆
          (shadow 2 M).filter (fun e => ¬ Disjoint e Q) := fun e he => by
        obtain ⟨heS, hnd⟩ := mem_filter.mp he
        exact mem_filter.mpr ⟨shadow_mono (omit_sub M x) heS, hnd⟩
      have hs1_sub : shat1 M' \ Q ⊆ (shat1 M \ Q).erase x := fun y hy => by
        obtain ⟨hy1, hnyQ⟩ := mem_sdiff.mp hy
        have hye := shat1_nonmember_sub_p M x hy1
        exact mem_erase.mpr ⟨(mem_erase.mp hye).1, mem_sdiff.mpr ⟨(mem_erase.mp hye).2, hnyQ⟩⟩
      by_cases hxQ : x ∈ Q
      · -- `x ∈ Q`: unique `A ∈ M` with `x ∈ A` (`|A| ≥ 2`) gives a new edge `{x, y} ∈ E_Q(M) \ E_Q(M')`!
        obtain ⟨B, hBeq⟩ := card_eq_one.mp hM1
        have hBM : B ∈ M.memberSubfamily x := hBeq ▸ mem_singleton_self B
        obtain ⟨hxBM, hnxB⟩ := mem_memberSubfamily.mp hBM
        have hBpos : 1 ≤ B.card := by
          have := hl _ hxBM; rw [card_insert_of_notMem hnxB] at this; omega
        obtain ⟨y, hyB⟩ := card_pos.mp hBpos
        have hyx : y ≠ x := fun h => hnxB (h ▸ hyB)
        have hxy_in : ({x, y} : Finset α) ∈ (shadow 2 M).filter (fun e => ¬ Disjoint e Q) := by
          refine mem_filter.mpr ⟨mem_shadow.mpr ⟨card_pair hyx.symm, insert x B, hxBM,
            insert_subset_iff.mpr ⟨mem_insert_self _ _, singleton_subset_iff.mpr (mem_insert_of_mem hyB)⟩⟩,
            fun hd => disjoint_left.mp hd (mem_insert_self _ _) hxQ⟩
        have hxy_not : ({x, y} : Finset α) ∉ (shadow 2 M').filter (fun e => ¬ Disjoint e Q) := fun hm => by
          obtain ⟨_, S, hSM', hsub⟩ := mem_shadow.mp (mem_filter.mp hm).1
          exact (mem_nonMemberSubfamily.mp hSM').2 (hsub (mem_insert_self _ _))
        have hEQ_lt : ((shadow 2 M').filter fun e => ¬ Disjoint e Q).card + 1 ≤
            ((shadow 2 M).filter fun e => ¬ Disjoint e Q).card := by
          have hsub : (shadow 2 M').filter (fun e => ¬ Disjoint e Q) ⊆
              ((shadow 2 M).filter fun e => ¬ Disjoint e Q).erase {x, y} := fun e he =>
            mem_erase.mpr ⟨fun h => hxy_not (h ▸ he), hEQ_mono he⟩
          have h1 := card_le_card hsub
          have h2 := card_erase_add_one hxy_in
          omega
        have hs1_le : (shat1 M' \ Q).card ≤ (shat1 M \ Q).card :=
          card_le_card (hs1_sub.trans (erase_subset _ _))
        omega
      · -- `x ∉ Q`: `x ∈ shat1 M \ Q` drops out!
        have hx_in : x ∈ shat1 M \ Q := mem_sdiff.mpr ⟨hxsh, hxQ⟩
        have hs1_lt : (shat1 M' \ Q).card + 1 ≤ (shat1 M \ Q).card := by
          have h1 := card_le_card hs1_sub
          have h2 := card_erase_add_one hx_in
          omega
        have hEQ_le := card_le_card hEQ_mono
        omega
    · -- Branch 2: `x` is a co-leaf (`|M_{-x}| = 1`, `M_1 = M_x` has size `n - 1`)!
      let M1 := M.memberSubfamily x
      obtain ⟨A0, hA0eq⟩ := card_eq_one.mp hN1
      have hA0N : A0 ∈ M.nonMemberSubfamily x := hA0eq ▸ mem_singleton_self A0
      obtain ⟨hA0M, hnxA0⟩ := mem_nonMemberSubfamily.mp hA0N
      have hA02 : 2 ≤ A0.card := hl A0 hA0M
      have hM1c : M1.card = n - 1 := by change M1.card + (M.nonMemberSubfamily x).card = M.card at hpart; omega
      by_cases hn2 : n = 2
      · -- `|M| = 2`: `|U(M)| ≥ 3`, and either `x ∉ Q` (`+1` in `shat1 \ Q`) or `x ∈ Q` (`+1` in `E_Q`)!
        have hU3 : 3 ≤ (usedPoints M).card := by
          have hsub : A0 ⊆ (usedPoints M).erase x := fun i hi =>
            mem_erase.mpr ⟨fun h => hnxA0 (h ▸ hi), in_used hA0M hi⟩
          have h1 := card_le_card hsub
          have h2 := card_erase_add_one hxU
          omega
        by_cases hxQ : x ∈ Q
        · obtain ⟨B, hBM1⟩ := card_pos.mp (by omega : 0 < M1.card)
          obtain ⟨hxBM, hnxB⟩ := mem_memberSubfamily.mp hBM1
          have hB1 : 1 ≤ B.card := by have := hl _ hxBM; rw [card_insert_of_notMem hnxB] at this; omega
          obtain ⟨y, hyB⟩ := card_pos.mp hB1
          have hyx : y ≠ x := fun h => hnxB (h ▸ hyB)
          have hxy_in : ({x, y} : Finset α) ∈ (shadow 2 M).filter (fun e => ¬ Disjoint e Q) :=
            mem_filter.mpr ⟨mem_shadow.mpr ⟨card_pair hyx.symm, insert x B, hxBM,
              insert_subset_iff.mpr ⟨mem_insert_self _ _, singleton_subset_iff.mpr (mem_insert_of_mem hyB)⟩⟩,
              fun hd => disjoint_left.mp hd (mem_insert_self _ _) hxQ⟩
          have hEQ1 : 1 ≤ ((shadow 2 M).filter fun e => ¬ Disjoint e Q).card := card_pos.mpr ⟨_, hxy_in⟩
          omega
        · have hs1 : 1 ≤ (shat1 M \ Q).card := card_pos.mpr ⟨x, mem_sdiff.mpr ⟨hxsh, hxQ⟩⟩
          omega
      · -- `n ≥ 3`, so `2 ≤ M1.card`, hence `M1.card ≤ (shat1 M1).card ≤ (usedPoints M1).card`!
        have hM1_ge2 : 2 ≤ M1.card := by omega
        have hM1_ac : IsAC M1 := link_ac hac x
        have hM1_vc : M1.vcDim ≤ 1 := member_vc_p hv x
        have hM1_le_s1 : M1.card ≤ (shat1 M1).card := vc1_card_le_shat1 hM1_ac hM1_vc hM1_ge2
        have hM1_s1_le_U : (shat1 M1).card ≤ (usedPoints M1).card := card_le_card (shat1_subset_used M1)
        have hU_ge : (usedPoints M1).card + 1 ≤ (usedPoints M).card := by
          have h1 := card_le_card (mem_used_erase_of_member_p M x)
          change (usedPoints M1).card ≤ ((usedPoints M).erase x).card at h1
          have h2 := card_erase_add_one hxU
          omega
        have hstar_in : ∀ y ∈ usedPoints M1, ({x, y} : Finset α) ∈ shadow 2 M := fun y hy => by
          obtain ⟨B, hBM1, hyB⟩ := mem_used.mp hy
          obtain ⟨hxBM, hnxB⟩ := mem_memberSubfamily.mp hBM1
          have hyx : y ≠ x := fun h => hnxB (h ▸ hyB)
          exact mem_shadow.mpr ⟨card_pair hyx.symm, insert x B, hxBM,
            insert_subset_iff.mpr ⟨mem_insert_self _ _, singleton_subset_iff.mpr (mem_insert_of_mem hyB)⟩⟩
        have hstar_inj : ∀ S : Finset α, S ⊆ usedPoints M1 →
            Set.InjOn (fun y => ({x, y} : Finset α)) (S : Set α) := fun S hS y1 hy1 y2 _ he => by
          have hy1x : y1 ≠ x := (mem_erase.mp (mem_used_erase_of_member_p M x (hS hy1))).1
          have h1 : y1 ∈ ({x, y2} : Finset α) := by
            dsimp only at he; rw [← he]; exact mem_insert_of_mem (mem_singleton_self _)
          exact mem_singleton.mp ((mem_insert.mp h1).resolve_left hy1x)
        by_cases hxQ : x ∈ Q
        · -- `x ∈ Q`: ALL stars `{x, y}` (`y ∈ usedPoints M1`) are in `E_Q(M)`!
          let stars := (usedPoints M1).image fun y => ({x, y} : Finset α)
          have hstars_card : stars.card = (usedPoints M1).card := card_image_of_injOn (hstar_inj _ Subset.rfl)
          have hstars_sub : stars ⊆ (shadow 2 M).filter fun e => ¬ Disjoint e Q := fun e he => by
            obtain ⟨y, hy, rfl⟩ := mem_image.mp he
            exact mem_filter.mpr ⟨hstar_in y hy, fun hd => disjoint_left.mp hd (mem_insert_self _ _) hxQ⟩
          have hEQ_ge : (usedPoints M1).card ≤ ((shadow 2 M).filter fun e => ¬ Disjoint e Q).card :=
            hstars_card ▸ card_le_card hstars_sub
          by_cases hUgt : M1.card + 1 ≤ (usedPoints M1).card
          · omega
          · -- Tight case: `(usedPoints M1).card = M1.card = (shat1 M1).card`, so `shat1 M1 = usedPoints M1`!
            have hs1_eq_U : shat1 M1 = usedPoints M1 :=
              eq_of_subset_of_card_le (shat1_subset_used M1) (by omega)
            by_cases hA0sub : A0 ⊆ usedPoints M1
            · obtain ⟨u, huA0, v, hvA0, huv⟩ := one_lt_card.mp (by omega : 1 < A0.card)
              by_cases huvQ : u ∈ Q ∨ v ∈ Q
              · have huv_in : ({u, v} : Finset α) ∈ (shadow 2 M).filter fun e => ¬ Disjoint e Q := by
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
                have hEQ_gt : (usedPoints M1).card + 1 ≤ ((shadow 2 M).filter fun e => ¬ Disjoint e Q).card := by
                  have := card_le_card (insert_subset_iff.mpr ⟨huv_in, hstars_sub⟩)
                  rw [card_insert_of_notMem huv_not, hstars_card] at this
                  omega
                omega
              · push Not at huvQ
                have hu_sh : u ∈ shat1 M := (mem_erase.mp (shat1_member_sub_p M x (hs1_eq_U.symm ▸ hA0sub huA0))).2
                have hs1_pos : 1 ≤ (shat1 M \ Q).card := card_pos.mpr ⟨u, mem_sdiff.mpr ⟨hu_sh, huvQ.1⟩⟩
                omega
            · obtain ⟨z, hzA0, hnzU1⟩ := Finset.not_subset.mp hA0sub
              have hzx : z ≠ x := fun h => hnxA0 (h ▸ hzA0)
              have hsub : insert z (usedPoints M1) ⊆ (usedPoints M).erase x :=
                insert_subset_iff.mpr ⟨mem_erase.mpr ⟨hzx, in_used hA0M hzA0⟩, mem_used_erase_of_member_p M x⟩
              have h1 := card_le_card hsub
              rw [card_insert_of_notMem hnzU1] at h1
              have h2 := card_erase_add_one hxU
              omega
        · -- `x ∉ Q`: split `shat1 M1` into `shat1 M1 ∩ Q` (gives stars in `E_Q`) and `shat1 M1 \ Q` (plus `x` in `shat1 M \ Q`)!
          let starsQ := (shat1 M1 ∩ Q).image fun y => ({x, y} : Finset α)
          have hsq_card : starsQ.card = (shat1 M1 ∩ Q).card :=
            card_image_of_injOn (hstar_inj _ (inter_subset_left.trans (shat1_subset_used M1)))
          have hsq_sub : starsQ ⊆ (shadow 2 M).filter fun e => ¬ Disjoint e Q := fun e he => by
            obtain ⟨y, hy, rfl⟩ := mem_image.mp he
            obtain ⟨hy1, hyQ⟩ := mem_inter.mp hy
            exact mem_filter.mpr ⟨hstar_in y (shat1_subset_used M1 hy1),
              fun hd => disjoint_left.mp hd (mem_insert_of_mem (mem_singleton_self _)) hyQ⟩
          have hEQ_ge : (shat1 M1 ∩ Q).card ≤ ((shadow 2 M).filter fun e => ¬ Disjoint e Q).card :=
            hsq_card ▸ card_le_card hsq_sub
          have hnx_s1 : x ∉ shat1 M1 \ Q := fun hm =>
            (mem_erase.mp (shat1_member_sub_p M x (mem_sdiff.mp hm).1)).1 rfl
          have hs1_sub : insert x (shat1 M1 \ Q) ⊆ shat1 M \ Q :=
            insert_subset_iff.mpr ⟨mem_sdiff.mpr ⟨hxsh, hxQ⟩, fun y hy => by
              obtain ⟨hy1, hnyQ⟩ := mem_sdiff.mp hy
              exact mem_sdiff.mpr ⟨(mem_erase.mp (shat1_member_sub_p M x hy1)).2, hnyQ⟩⟩
          have hs1_ge : (shat1 M1 \ Q).card + 1 ≤ (shat1 M \ Q).card := by
            have := card_le_card hs1_sub
            rw [card_insert_of_notMem hnx_s1] at this
            omega
          have hsplit := card_sdiff_add_card_inter (shat1 M1) Q
          omega

/-- Surplus in `shadow 2 N` from common elements `I = usedPoints N \ shat1 N` for a VC-1 antichain `N`
with `Large 2 N` and `2 ≤ N.card`. -/
theorem vc1_common_inter_shadow_surplus [Fintype α] {N : Finset (Finset α)}
    (hac : IsAC N) (hv : N.vcDim ≤ 1) (hl : Large 2 N) (h2 : 2 ≤ N.card) :
    let r := (usedPoints N \ shat1 N).card
    (r = 1 → 2 * N.card ≤ (shadow 2 N).card) ∧
    (r = 2 → 2 * N.card + 1 ≤ (shadow 2 N).card) ∧
    (3 ≤ r → 2 * N.card + r + 1 ≤ (shadow 2 N).card) := by
  intro r
  let I := usedPoints N \ shat1 N
  let S := shat1 N
  have hdisj_IS : Disjoint I S := disjoint_sdiff_self_left
  have hIN : ∀ A ∈ N, I ⊆ A := fun A hA i hi => mem_all_of_used_sdiff_shat1 hi hA
  have hNleS : N.card ≤ S.card := vc1_card_le_shat1 hac hv h2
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
  have hN'vc : N'.vcDim ≤ 1 := by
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
  -- Three pairwise disjoint subsets of `shadow 2 N`: `I.powersetCard 2`, cross pairs `I × S`, and `shadow 2 N'`!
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
    have hsub : (E_II ∪ E_IS) ∪ E_SS ⊆ shadow 2 N :=
      union_subset (union_subset hEII_sub hEIS_sub) hESS_sub
    have hc := card_le_card hsub
    rw [card_union_of_disjoint (disjoint_union_left.mpr ⟨hd_II_SS, hd_IS_SS⟩),
      card_union_of_disjoint hd_II_IS, card_powersetCard, hEIS_card] at hc
    exact hc
  have hIr : I.card = r := rfl
  refine ⟨fun hr1 => ?_, fun hr2 => ?_, fun hr3 => ?_⟩
  · -- `r = 1`: `N'` has `Large 1 N'`, so `N.card = N'.card ≤ E_SS.card` and `N.card ≤ S.card`!
    have hN'l1 : Large 1 N' := fun X hX => by
      obtain ⟨A, hA, rfl⟩ := mem_image.mp hX
      have hA3 := hl A hA
      rw [card_sdiff_of_subset (hIN A hA)]; omega
    have hE_ge := shadow_two_ge_card_of_large_one hN'ac (hN'vc.trans (by decide)) hN'l1
    change N'.card ≤ E_SS.card at hE_ge
    rw [hr1, one_mul] at htot
    omega
  · -- `r = 2`: `2.choose 2 = 1` and `2 * S.card ≥ 2 * N.card`!
    rw [hr2, show Nat.choose 2 2 = 1 by decide] at htot
    omega
  · -- `r ≥ 3`: `r.choose 2 + r * S.card ≥ r + (2 * N.card + (r - 2) * N.card) ≥ 2 * N.card + r + 1`!
    have hch_ge : r ≤ r.choose 2 := choose_two_ge_self hr3
    have hS2 : 2 ≤ S.card := by omega
    have hmul : 2 * N.card + 2 * (r - 2) ≤ r * S.card := by
      have h1 : 2 * N.card + 2 * (r - 2) ≤ 2 * S.card + (r - 2) * S.card := by nlinarith
      have h2 : 2 * S.card + (r - 2) * S.card = r * S.card := by
        rw [← add_mul, show 2 + (r - 2) = r by omega]
      omega
    omega

/-- **Universal sharp `|shat| = 1` shadow floor** (arbitrary finite ground set, arbitrary `|C|`):
every VC-2 antichain `C` with `Large 2 C` (`3 ≤ |A|`) and `(shatteredPairs C).card = 1`
satisfies `2 * C.card ≤ (shadow 2 C).card + 2`. -/
theorem shat_eq_one_large2_shadow [Fintype α] {C : Finset (Finset α)}
    (hac : IsAC C) (hl : Large 2 C)
    (hsh1 : (shatteredPairs C).card = 1) :
    2 * C.card ≤ (shadow 2 C).card + 2 := by
  obtain ⟨P0, hP0eq⟩ := card_eq_one.mp hsh1
  have hP0m : P0 ∈ shatteredPairs C := hP0eq ▸ mem_singleton_self P0
  obtain ⟨hP0sh_m, hP0c⟩ := mem_filter.mp hP0m
  have hP0sh : C.Shatters P0 := mem_shatterer.mp hP0sh_m
  obtain ⟨a, b, hab, rfl⟩ := card_eq_two.mp hP0c
  let M := C.memberSubfamily a
  let N := C.nonMemberSubfamily a
  have hpart : M.card + N.card = C.card := card_memberSubfamily_add_card_nonMemberSubfamily a C
  -- `{a, b}` shattered gives `b ∈ shat1 M`, `b ∈ shat1 N`, `2 ≤ M.card`, `2 ≤ N.card`!
  have hbM : b ∈ shat1 M := mem_shat1.mpr fun S hS => by
    rcases S.eq_empty_or_nonempty with rfl | hSne
    · obtain ⟨A, hAC, hEq⟩ := hP0sh (singleton_subset_iff.mpr (mem_insert_self a {b}))
      have haA : a ∈ A := (mem_inter.mp (hEq.symm ▸ mem_singleton_self a)).2
      have hnbA : b ∉ A := fun hbA => hab.symm (mem_singleton.mp (hEq ▸ mem_inter.mpr ⟨mem_insert_of_mem (mem_singleton_self b), hbA⟩))
      refine ⟨A.erase a, mem_memberSubfamily.mpr ⟨by rwa [insert_erase haA], notMem_erase a A⟩, ?_⟩
      ext i; simp only [mem_inter, mem_singleton, mem_erase, notMem_empty, iff_false, not_and]; rintro rfl _ hbA; exact hnbA hbA
    · have hSb : S = {b} := eq_of_subset_of_card_le hS (by rw [card_singleton]; exact card_pos.mpr hSne)
      subst hSb
      obtain ⟨A, hAC, hEq⟩ := hP0sh (Subset.rfl : ({a, b} : Finset α) ⊆ {a, b})
      have haA : a ∈ A := (mem_inter.mp (hEq.symm ▸ mem_insert_self a {b})).2
      have hbA : b ∈ A := (mem_inter.mp (hEq.symm ▸ mem_insert_of_mem (mem_singleton_self b))).2
      refine ⟨A.erase a, mem_memberSubfamily.mpr ⟨by rwa [insert_erase haA], notMem_erase a A⟩, ?_⟩
      ext i; simp only [mem_inter, mem_singleton, mem_erase, and_iff_left_iff_imp]; rintro rfl; exact ⟨hab.symm, hbA⟩
  have hbN : b ∈ shat1 N := mem_shat1.mpr fun S hS => by
    rcases S.eq_empty_or_nonempty with rfl | hSne
    · obtain ⟨A, hAC, hEq⟩ := hP0sh (empty_subset _)
      have hnaA : a ∉ A := fun haA => by have : a ∈ (∅ : Finset α) := hEq ▸ mem_inter.mpr ⟨mem_insert_self a {b}, haA⟩; exact notMem_empty a this
      have hnbA : b ∉ A := fun hbA => by have : b ∈ (∅ : Finset α) := hEq ▸ mem_inter.mpr ⟨mem_insert_of_mem (mem_singleton_self b), hbA⟩; exact notMem_empty b this
      refine ⟨A, mem_nonMemberSubfamily.mpr ⟨hAC, hnaA⟩, ?_⟩
      ext i; simp only [mem_inter, mem_singleton, notMem_empty, iff_false, not_and]; rintro rfl; exact hnbA
    · have hSb : S = {b} := eq_of_subset_of_card_le hS (by rw [card_singleton]; exact card_pos.mpr hSne)
      subst hSb
      obtain ⟨A, hAC, hEq⟩ := hP0sh (singleton_subset_iff.mpr (mem_insert_of_mem (mem_singleton_self b)))
      have hnaA : a ∉ A := fun haA => hab (mem_singleton.mp (hEq ▸ mem_inter.mpr ⟨mem_insert_self a {b}, haA⟩))
      have hbA : b ∈ A := (mem_inter.mp (hEq.symm ▸ mem_singleton_self b)).2
      refine ⟨A, mem_nonMemberSubfamily.mpr ⟨hAC, hnaA⟩, ?_⟩
      ext i; simp only [mem_inter, mem_singleton, and_iff_left_iff_imp]; rintro rfl; exact hbA
  have hM2 : 2 ≤ M.card := by
    obtain ⟨A1, h1, hEq1⟩ := mem_shat1.mp hbM (empty_subset _)
    obtain ⟨A2, h2, hEq2⟩ := mem_shat1.mp hbM (Subset.rfl : ({b} : Finset α) ⊆ {b})
    have hne : A1 ≠ A2 := fun h => by subst h; rw [hEq1] at hEq2; exact absurd (hEq2.symm ▸ mem_singleton_self b) (notMem_empty b)
    exact one_lt_card.mpr ⟨A1, h1, A2, h2, hne⟩
  have hN2 : 2 ≤ N.card := by
    obtain ⟨A1, h1, hEq1⟩ := mem_shat1.mp hbN (empty_subset _)
    obtain ⟨A2, h2, hEq2⟩ := mem_shat1.mp hbN (Subset.rfl : ({b} : Finset α) ⊆ {b})
    have hne : A1 ≠ A2 := fun h => by subst h; rw [hEq1] at hEq2; exact absurd (hEq2.symm ▸ mem_singleton_self b) (notMem_empty b)
    exact one_lt_card.mpr ⟨A1, h1, A2, h2, hne⟩
  -- Both `M` and `N` have `vcDim ≤ 1` (any shattered pair of `M` or `N` avoids `a`, contradicting `shat(C) = {{a, b}}`)!
  have hMvc1 : M.vcDim ≤ 1 := by
    refine vc_iff.mpr fun E hE => ?_
    by_contra! hge2
    obtain ⟨P, hPE, hPc2⟩ := exists_subset_card_eq hge2
    have hPshM : M.Shatters P := shatters_mono_p hE hPE
    have hnaP : a ∉ P := fun haP => by
      obtain ⟨A, hAM, hPA⟩ := hPshM.exists_superset
      exact (mem_memberSubfamily.mp hAM).2 (hPA haP)
    have hPshC : C.Shatters P := fun S hSP => by
      obtain ⟨A, hAM, hEq⟩ := hPshM hSP
      refine ⟨insert a A, (mem_memberSubfamily.mp hAM).1, ?_⟩
      rw [← hEq]; ext i; simp only [mem_inter, mem_insert]
      exact ⟨fun ⟨hiP, hi⟩ => ⟨hiP, hi.resolve_left (fun h => hnaP (h ▸ hiP))⟩, fun ⟨hiP, hi⟩ => ⟨hiP, Or.inr hi⟩⟩
    have hPin : P ∈ shatteredPairs C := mem_filter.mpr ⟨mem_shatterer.mpr hPshC, hPc2⟩
    rw [hP0eq, mem_singleton] at hPin
    exact hnaP (hPin.symm ▸ mem_insert_self a {b})
  have hNvc1 : N.vcDim ≤ 1 := by
    refine vc_iff.mpr fun E hE => ?_
    by_contra! hge2
    obtain ⟨P, hPE, hPc2⟩ := exists_subset_card_eq hge2
    have hPshN : N.Shatters P := shatters_mono_p hE hPE
    have hnaP : a ∉ P := fun haP => by
      obtain ⟨A, hAN, hPA⟩ := hPshN.exists_superset
      exact (mem_nonMemberSubfamily.mp hAN).2 (hPA haP)
    have hPshC : C.Shatters P := fun S hSP => by
      obtain ⟨A, hAN, hEq⟩ := hPshN hSP
      exact ⟨A, (mem_nonMemberSubfamily.mp hAN).1, hEq⟩
    have hPin : P ∈ shatteredPairs C := mem_filter.mpr ⟨mem_shatterer.mpr hPshC, hPc2⟩
    rw [hP0eq, mem_singleton] at hPin
    exact hnaP (hPin.symm ▸ mem_insert_self a {b})
  -- `shat1 M ∩ shat1 N = {b}`!
  have hinter_sub : shat1 M ∩ shat1 N ⊆ {b} := fun y hy => by
    obtain ⟨hyM, hyN⟩ := mem_inter.mp hy
    have hya : y ≠ a := (mem_erase.mp (shat1_member_sub_p C a hyM)).1
    have hsh_ay : C.Shatters {a, y} := fun S hS => by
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
    have hay_in : ({a, y} : Finset α) ∈ shatteredPairs C :=
      mem_filter.mpr ⟨mem_shatterer.mpr hsh_ay, card_pair hya.symm⟩
    rw [hP0eq, mem_singleton] at hay_in
    have hyab : y ∈ ({a, b} : Finset α) := hay_in ▸ mem_insert_of_mem (mem_singleton_self y)
    exact mem_singleton.mpr (mem_singleton.mp ((mem_insert.mp hyab).resolve_left hya))
  -- Apply `vc1_large1_used_add_eq` to `M` with `Q := shat1 M \ usedPoints N`!
  let Q := shat1 M \ usedPoints N
  let I := usedPoints N \ shat1 N
  have hs1Q_sub' : shat1 M \ Q ⊆ insert b I := fun y hy => by
    obtain ⟨hyM, hnyQ⟩ := mem_sdiff.mp hy
    have hyUN : y ∈ usedPoints N := by
      by_contra hnu; exact hnyQ (mem_sdiff.mpr ⟨hyM, hnu⟩)
    by_cases hySN : y ∈ shat1 N
    · exact mem_insert.mpr (Or.inl (mem_singleton.mp (hinter_sub (mem_inter.mpr ⟨hyM, hySN⟩))))
    · exact mem_insert_of_mem (mem_sdiff.mpr ⟨hyUN, hySN⟩)
  have hs1Q_le : (shat1 M \ Q).card ≤ 1 + I.card :=
    (card_le_card hs1Q_sub').trans (by have := card_insert_le b I; omega)
  have hM_bound := vc1_large1_used_add_eq M.card Q (link_ac hac a) hMvc1 (link_min hl a) rfl
  -- Split `shadow 2 C` into stars at `a` (`|usedPoints M|`), `E_Q M`, and `shadow 2 N` (all pairwise disjoint)!
  let stars := (usedPoints M).image fun y => ({a, y} : Finset α)
  let EQ := (shadow 2 M).filter fun e => ¬ Disjoint e Q
  change 2 * M.card ≤ (usedPoints M).card + EQ.card + (shat1 M \ Q).card at hM_bound
  have hstars_card : stars.card = (usedPoints M).card := card_image_of_injOn fun y1 hy1 y2 _ he => by
    have h1a : y1 ≠ a := (mem_erase.mp (mem_used_erase_of_member_p C a hy1)).1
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
  -- Now split by `I.card` (`0, 1, 2, ≥ 3`)!
  have hsur := vc1_common_inter_shadow_surplus (N := N) (hac.subfamily (omit_sub C a)) hNvc1 (hl.subfamily (omit_sub C a)) hN2
  change (I.card = 1 → 2 * N.card ≤ (shadow 2 N).card) ∧
    (I.card = 2 → 2 * N.card + 1 ≤ (shadow 2 N).card) ∧
    (3 ≤ I.card → 2 * N.card + I.card + 1 ≤ (shadow 2 N).card) at hsur
  by_cases hI0 : I.card = 0
  · -- When `I.card = 0`, we even get `2 * N.card ≤ (shadow 2 N).card` (ruling out `N = Q4^(3)`)!
    have hNsh_ge : 2 * N.card ≤ (shadow 2 N).card := by
      by_cases hN4 : N.card = 4
      · rcases vc1_large2_four_max (C := N) (hac.subfamily (omit_sub C a)) hNvc1 (hl.subfamily (omit_sub C a)) hN4 with h8 | ⟨Q4, hQ4c, hNeq, _⟩
        · omega
        · exfalso
          -- `N = Q4^(3)` is impossible because `M` contains a set avoiding `b`, forcing a 2nd shattered pair inside `Q4`!
          have hnaQ4 : a ∉ Q4 := fun haQ4 => by
            obtain ⟨A, hAN, haA⟩ : ∃ A ∈ N, a ∈ A := by
              obtain ⟨R, hRsub, hRc⟩ := exists_subset_card_eq (show 2 ≤ (Q4.erase a).card by
                have := card_erase_add_one haQ4; omega)
              refine ⟨insert a R, hNeq.symm ▸ mem_powersetCard.mpr ⟨insert_subset_iff.mpr ⟨haQ4, hRsub.trans (erase_subset _ _)⟩, ?_⟩, mem_insert_self _ _⟩
              rw [card_insert_of_notMem (fun h => (mem_erase.mp (hRsub h)).1 rfl), hRc]
            exact (mem_nonMemberSubfamily.mp hAN).2 haA
          have hbQ4 : b ∈ Q4 := by
            obtain ⟨A, hAN, hbA⟩ := mem_used.mp (shat1_subset_used N hbN)
            exact (mem_powersetCard.mp (hNeq ▸ hAN)).1 hbA
          obtain ⟨A, hAM, hEqA⟩ := mem_shat1.mp hbM (empty_subset _)
          have hnbA : b ∉ A := fun hbA => by
            have : b ∈ (∅ : Finset α) := hEqA ▸ mem_inter.mpr ⟨mem_singleton_self b, hbA⟩
            exact notMem_empty b this
          have hAQ4_le2 : (A ∩ Q4).card ≤ 2 := by
            by_contra! hge3
            have hsub : A ∩ Q4 ⊆ Q4.erase b := fun i hi =>
              mem_erase.mpr ⟨fun h => hnbA (h ▸ (mem_inter.mp hi).1), (mem_inter.mp hi).2⟩
            have h3 : (Q4.erase b).card = 3 := by have := card_erase_add_one hbQ4; omega
            have heq : A ∩ Q4 = Q4.erase b := eq_of_subset_of_card_le hsub (by omega)
            have hQ4b_N : Q4.erase b ∈ N := hNeq.symm ▸ mem_powersetCard.mpr ⟨erase_subset _ _, h3⟩
            have hsub_ins : Q4.erase b ⊆ insert a A :=
              (heq ▸ inter_subset_left).trans (subset_insert _ _)
            have heqC := hac _ (omit_sub C a hQ4b_N) _ (mem_memberSubfamily.mp hAM).1 hsub_ins
            exact (mem_nonMemberSubfamily.mp hQ4b_N).2 (heqC.symm ▸ mem_insert_self a A)
          have hsd_ge2 : 2 ≤ (Q4 \ A).card := by
            have h1 := card_sdiff_add_card_inter Q4 A
            rw [inter_comm] at h1; omega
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
                have hvQ4 : v ∈ Q4 := hPQ4 hvP
                have hmem : Q4.erase v ∈ N := hNeq.symm ▸ mem_powersetCard.mpr ⟨erase_subset _ _, by
                  have := card_erase_add_one hvQ4; omega⟩
                refine ⟨Q4.erase v, omit_sub C a hmem, ?_⟩
                ext i; simp only [mem_inter, mem_erase, mem_singleton]
                constructor
                · rintro ⟨hiP, hiv, _⟩
                  by_contra hiu
                  have hsub2 : ({u, v} : Finset α) ⊆ P := insert_subset_iff.mpr ⟨singleton_subset_iff.mp hSP, singleton_subset_iff.mpr hvP⟩
                  have hPeq : P = {u, v} := (eq_of_subset_of_card_le hsub2 (by rw [card_pair hvu.symm]; omega)).symm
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
  · by_cases hI1 : I.card = 1
    · have := hsur.1 hI1; omega
    · by_cases hI2 : I.card = 2
      · have := hsur.2.1 hI2; omega
      · have := hsur.2.2 (by omega); omega

/-- Combined universal low-shattering shadow floor (`|shat C| ≤ 1`):
every VC-2 antichain `C` with `Large 2 C` (`3 ≤ |A|`) and `(shatteredPairs C).card ≤ 1`
satisfies `2 * C.card ≤ (shadow 2 C).card + 2`. -/
theorem shat_le_one_large2_shadow [Fintype α] {C : Finset (Finset α)}
    (hac : IsAC C) (hl : Large 2 C)
    (hsh1 : (shatteredPairs C).card ≤ 1) :
    2 * C.card ≤ (shadow 2 C).card + 2 := by
  by_cases h0 : (shatteredPairs C).card = 0
  · have hvc1 : C.vcDim ≤ 1 := by
      refine vc_iff.mpr fun E hE => ?_
      by_contra! hge2
      obtain ⟨P, hPE, hPc2⟩ := exists_subset_card_eq hge2
      have hPin : P ∈ shatteredPairs C := mem_filter.mpr ⟨mem_shatterer.mpr (shatters_mono_p hE hPE), hPc2⟩
      have := card_pos.mpr ⟨P, hPin⟩; omega
    exact (vc1_large2_shadow_ge_double C.card hac hvc1 hl rfl).1
  · exact shat_eq_one_large2_shadow hac hl (by omega)

end VCShadow.Sections

#print axioms VCShadow.Sections.vc1_card_le_shat1
#print axioms VCShadow.Sections.vc1_large1_used_add_eq
#print axioms VCShadow.Sections.vc1_common_inter_shadow_surplus
#print axioms VCShadow.Sections.shat_eq_one_large2_shadow
#print axioms VCShadow.Sections.shat_le_one_large2_shadow
