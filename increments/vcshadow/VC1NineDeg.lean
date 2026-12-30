import GapOneUniversal

/-!
# Exact classification and degree bounds for VC-1 `|C| = 8` on 9 points

For any VC-1 `Large 2` antichain `C` of cardinality `8` on a 9-element ground set `W`
with `(shadow 2 C).card ≤ 19`:
1. (`vc1_eight_nine_struct`) `C` has `(shadow 2 C).card = 16`, and `W` partitions into
   a 2-set `H2` (universal in `shadow 2 C`), a 2-set `M2` (meeting only `H2` and each
   other, degree 3), and a 5-set `L5` (meeting only `H2`, degree 2).
2. (`vc1_eight_nine_deg_bounds`) Consequently, for ANY graph `shadow 2 C ⊆ H ⊆ W.powersetCard 2`:
   - `H.card = 16 → d3(H) ≤ 4 ∧ no K_5 ⊆ H` (kills `(5,2)` and `(6,1)` at `(8,0)`),
   - `H.card = 17 → d3(H) ≤ 6 ∧ d4(H) ≤ 4` (kills `(7,1)` at `(8,0)`),
   - `H.card = 18 → d4(H) ≤ 5` (kills `(8,1)` at `(8,0)`),
   - `H.card = 19 → no K_6 ⊆ H` (kills `(9,1)` at `(8,0)`).
-/

namespace VCShadow.Sections
open Finset
variable {α : Type*} [DecidableEq α]

private theorem member_vc_v9 [Fintype α] {F : Finset (Finset α)} {d : ℕ}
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

private theorem shat1_member_sub_v9 [Fintype α] (F : Finset (Finset α)) (x : α) :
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

private theorem shat1_nonmember_sub_v9 [Fintype α] (F : Finset (Finset α)) (x : α) :
    shat1 (F.nonMemberSubfamily x) ⊆ (shat1 F).erase x := fun y hy => by
  have hyx : y ≠ x := fun hxy => by
    subst hxy
    obtain ⟨S, hSN, hEq⟩ := mem_shat1.mp hy (Subset.rfl : ({y} : Finset α) ⊆ {y})
    have hyS : y ∈ S := (mem_inter.mp (hEq.symm ▸ mem_singleton_self y)).2
    exact (mem_nonMemberSubfamily.mp hSN).2 hyS
  refine mem_erase.mpr ⟨hyx, mem_shat1.mpr fun S hS => ?_⟩
  obtain ⟨A, hAN, hEq⟩ := mem_shat1.mp hy hS
  exact ⟨A, (mem_nonMemberSubfamily.mp hAN).1, hEq⟩

private theorem vc1_disjoint_shat1_split [Fintype α] {F : Finset (Finset α)}
    (hv : F.vcDim ≤ 1) (x : α) :
    Disjoint (shat1 (F.memberSubfamily x)) (shat1 (F.nonMemberSubfamily x)) := by
  refine disjoint_left.mpr fun y hyM hyN => ?_
  have hyx : y ≠ x := (mem_erase.mp (shat1_member_sub_v9 F x hyM)).1
  have hsh : F.Shatters ({x, y} : Finset α) := fun S hS => by
    by_cases hxS : x ∈ S
    · obtain ⟨A, hAM, hEq⟩ := mem_shat1.mp hyM (show S.erase x ⊆ {y} by
        intro i hi; exact (mem_insert.mp (hS (mem_of_mem_erase hi))).resolve_left (mem_erase.mp hi).1)
      refine ⟨insert x A, (mem_memberSubfamily.mp hAM).1, ?_⟩
      ext i; simp only [mem_inter, mem_insert, mem_singleton]
      constructor
      · rintro ⟨hix | hiy, hi⟩
        · exact hix ▸ hxS
        · rw [hiy] at hi ⊢
          have : y ∈ ({y} : Finset α) ∩ A := mem_inter.mpr ⟨mem_singleton_self y, hi.resolve_left hyx⟩
          rw [hEq] at this; exact mem_of_mem_erase this
      · intro hiS
        by_cases hix : i = x
        · exact ⟨Or.inl hix, Or.inl hix⟩
        · have hiy : i = y := mem_singleton.mp ((mem_insert.mp (hS hiS)).resolve_left hix)
          rw [hiy] at hiS ⊢
          have : y ∈ ({y} : Finset α) ∩ A := hEq.symm ▸ mem_erase.mpr ⟨hyx, hiS⟩
          exact ⟨Or.inr rfl, Or.inr (mem_inter.mp this).2⟩
    · obtain ⟨A, hAN, hEq⟩ := mem_shat1.mp hyN (show S ⊆ {y} by
        intro i hi; exact (mem_insert.mp (hS hi)).resolve_left (fun h => hxS (h ▸ hi)))
      refine ⟨A, (mem_nonMemberSubfamily.mp hAN).1, ?_⟩
      ext i; simp only [mem_inter, mem_insert, mem_singleton]
      constructor
      · rintro ⟨hix | hiy, hi⟩
        · exact ((mem_nonMemberSubfamily.mp hAN).2 (hix ▸ hi)).elim
        · rw [hiy] at hi ⊢
          have : y ∈ ({y} : Finset α) ∩ A := mem_inter.mpr ⟨mem_singleton_self y, hi⟩
          rwa [hEq] at this
      · intro hiS
        have hix : i ≠ x := fun h => hxS (h ▸ hiS)
        have hiy : i = y := mem_singleton.mp ((mem_insert.mp (hS hiS)).resolve_left hix)
        rw [hiy] at hiS ⊢
        have : y ∈ ({y} : Finset α) ∩ A := hEq.symm ▸ hiS
        exact ⟨Or.inr rfl, (mem_inter.mp this).2⟩
  have := hsh.card_le_vcDim.trans hv
  rw [card_pair hyx.symm] at this; omega

/-- Sauer–Shelah bound for VC-1 families: `F.card ≤ (shat1 F).card + 1`. -/
private theorem vc1_card_le_shat1_add_one [Fintype α] :
    ∀ k : ℕ, ∀ {F : Finset (Finset α)},
      F.vcDim ≤ 1 → (shat1 F).card = k → F.card ≤ (shat1 F).card + 1 := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro F hv hk
    by_cases h1 : F.card ≤ 1
    · omega
    obtain ⟨X, hXF, Y, hYF, hXY⟩ := one_lt_card.mp (by omega : 1 < F.card)
    have hsep : ∃ x, (x ∈ X ∧ x ∉ Y) ∨ (x ∈ Y ∧ x ∉ X) := by
      by_contra h
      push Not at h
      exact hXY (ext fun x => ⟨(h x).1, (h x).2⟩)
    obtain ⟨x, hx⟩ := hsep
    have hxS1 : x ∈ shat1 F := mem_shat1.mpr fun S hS => by
      rcases S.eq_empty_or_nonempty with rfl | hSne
      · rcases hx with ⟨_, hnxY⟩ | ⟨_, hnxX⟩
        · exact ⟨Y, hYF, by ext i; simp only [mem_inter, mem_singleton, notMem_empty, iff_false, not_and]; rintro rfl; exact hnxY⟩
        · exact ⟨X, hXF, by ext i; simp only [mem_inter, mem_singleton, notMem_empty, iff_false, not_and]; rintro rfl; exact hnxX⟩
      · have hSx : S = {x} := eq_of_subset_of_card_le hS (by rw [card_singleton]; exact card_pos.mpr hSne)
        subst hSx
        rcases hx with ⟨hxX, _⟩ | ⟨hxY, _⟩
        · exact ⟨X, hXF, by ext i; simp only [mem_inter, mem_singleton, and_iff_left_iff_imp]; rintro rfl; exact hxX⟩
        · exact ⟨Y, hYF, by ext i; simp only [mem_inter, mem_singleton, and_iff_left_iff_imp]; rintro rfl; exact hxY⟩
    let M := F.memberSubfamily x
    let N := F.nonMemberSubfamily x
    have hdisj := vc1_disjoint_shat1_split hv x
    have hunion : shat1 M ∪ shat1 N ⊆ (shat1 F).erase x :=
      union_subset (shat1_member_sub_v9 F x) (shat1_nonmember_sub_v9 F x)
    have her : ((shat1 F).erase x).card + 1 = k := by rw [← hk]; exact card_erase_add_one hxS1
    have hsum : (shat1 M).card + (shat1 N).card ≤ k - 1 := by
      have h1 := card_le_card hunion
      rw [card_union_of_disjoint hdisj] at h1
      change (shat1 M).card + (shat1 N).card ≤ ((shat1 F).erase x).card at h1
      omega
    have hM := ih (shat1 M).card (by omega) (member_vc_v9 hv x) rfl
    have hN := ih (shat1 N).card (by omega) (subfamily_vc hv (omit_sub F x)) rfl
    change M.card ≤ (shat1 M).card + 1 at hM
    change N.card ≤ (shat1 N).card + 1 at hN
    have hpart := card_memberSubfamily_add_card_nonMemberSubfamily x F
    change M.card + N.card = F.card at hpart
    omega

/-- Any antichain `A` of `k` nonempty subsets of a `k`-set `U` such that `insert ∅ A` has
`vcDim ≤ 1` must be the complete singleton layer `U.powersetCard 1`. -/
theorem vc1_empty_antichain_eq_singletons [Fintype α] {A : Finset (Finset α)} {U : Finset α}
    (hac : IsAC A) (hv : (insert ∅ A).vcDim ≤ 1)
    (hAU : ∀ X ∈ A, X ⊆ U) (hne : ∀ X ∈ A, 1 ≤ X.card) (hcard : A.card = U.card) :
    A = U.powersetCard 1 := by
  have hne0 : (∅ : Finset α) ∉ A := fun h0 => by have := hne ∅ h0; simp at this
  have hFcard : (insert ∅ A).card = U.card + 1 := by rw [card_insert_of_notMem hne0, hcard]
  have hdeg1 : ∀ x ∈ U, (A.memberSubfamily x).card ≤ 1 := fun x hxU => by
    by_contra! hge2
    let F := insert (∅ : Finset α) A
    have hMeq : F.memberSubfamily x = A.memberSubfamily x := by
      ext S; simp only [F, mem_memberSubfamily, mem_insert]
      exact ⟨fun ⟨h1, h2⟩ => ⟨h1.resolve_left (fun h => by exact insert_ne_empty x S h), h2⟩,
        fun ⟨h1, h2⟩ => ⟨Or.inr h1, h2⟩⟩
    have hM_le : (F.memberSubfamily x).card ≤ (shat1 (F.memberSubfamily x)).card := by
      rw [hMeq]
      exact vc1_card_le_shat1 (link_ac hac x) (member_vc_v9 (subfamily_vc hv (subset_insert ∅ A)) x) hge2
    have hN_le : (F.nonMemberSubfamily x).card ≤ (shat1 (F.nonMemberSubfamily x)).card + 1 :=
      vc1_card_le_shat1_add_one _ (subfamily_vc hv (omit_sub F x)) rfl
    have hS1U : shat1 F ⊆ U := fun y hy => by
      obtain ⟨X, hXF, hEq⟩ := mem_shat1.mp hy (Subset.rfl : ({y} : Finset α) ⊆ {y})
      have hyX : y ∈ X := (mem_inter.mp (hEq.symm ▸ mem_singleton_self y)).2
      rcases mem_insert.mp hXF with rfl | hXA
      · exact (notMem_empty y hyX).elim
      · exact hAU X hXA hyX
    have hunion : shat1 (F.memberSubfamily x) ∪ shat1 (F.nonMemberSubfamily x) ⊆ U.erase x :=
      (union_subset (shat1_member_sub_v9 F x) (shat1_nonmember_sub_v9 F x)).trans
        (erase_subset_erase x hS1U)
    have hdisj := vc1_disjoint_shat1_split hv x
    have hc1 := card_le_card hunion
    rw [card_union_of_disjoint hdisj] at hc1
    change (shat1 (F.memberSubfamily x)).card + (shat1 (F.nonMemberSubfamily x)).card ≤ (U.erase x).card at hc1
    have hc2 := card_erase_add_one hxU
    have hpart := card_memberSubfamily_add_card_nonMemberSubfamily x F
    change F.card = U.card + 1 at hFcard
    omega
  have hsum_le : ∑ X ∈ A, X.card ≤ A.card := by
    calc ∑ X ∈ A, X.card
        = ∑ X ∈ A, (U.filter fun x => x ∈ X).card := by
            refine sum_congr rfl fun X hX => ?_
            congr 1; ext x; simp only [mem_filter]; exact ⟨fun hx => ⟨hAU X hX hx, hx⟩, fun h => h.2⟩
      _ = ∑ x ∈ U, (A.filter fun X => x ∈ X).card := by
            simp_rw [card_filter]; exact sum_comm
      _ = ∑ x ∈ U, (A.memberSubfamily x).card := by
            refine sum_congr rfl fun x _ => card_bij (fun X _ => X.erase x)
              (fun X hX => mem_memberSubfamily.mpr ⟨by rw [insert_erase (mem_filter.mp hX).2]; exact (mem_filter.mp hX).1, notMem_erase x X⟩)
              (fun X1 h1 X2 h2 he => by rw [← insert_erase (mem_filter.mp h1).2, ← insert_erase (mem_filter.mp h2).2, he])
              (fun S hS => ⟨insert x S, mem_filter.mpr ⟨(mem_memberSubfamily.mp hS).1, mem_insert_self _ _⟩,
                erase_insert (mem_memberSubfamily.mp hS).2⟩)
      _ ≤ ∑ _x ∈ U, 1 := sum_le_sum fun x hx => hdeg1 x hx
      _ = U.card := by rw [sum_const, smul_eq_mul, mul_one]
      _ = A.card := hcard.symm
  have hall1 : ∀ X ∈ A, X.card = 1 := fun X hX => by
    by_contra hne1
    have hge2 : 2 ≤ X.card := by have := hne X hX; omega
    have hsum_ge : A.card + 1 ≤ ∑ Y ∈ A, Y.card := by
      have h1 : A.card - 1 ≤ ∑ Y ∈ A.erase X, Y.card := by
        calc A.card - 1 = (A.erase X).card := by have := card_erase_add_one hX; omega
          _ = ∑ _Y ∈ A.erase X, 1 := by rw [sum_const, smul_eq_mul, mul_one]
          _ ≤ _ := sum_le_sum fun Y hY => hne Y (mem_of_mem_erase hY)
      have h2 := add_sum_erase A (fun Y => Y.card) hX
      omega
    omega
  refine eq_of_subset_of_card_le (fun X hX => mem_powersetCard.mpr ⟨hAU X hX, hall1 X hX⟩) ?_
  rw [card_powersetCard, Nat.choose_one_right, hcard]

/-- Decomposition of any VC-1 antichain `A` of `k` nonempty subsets of a `k`-set `U` (`k ≥ 2`):
removing singleton sets `S1` leaves either `∅` or the complete `(V.card - 1)`-layer on
`V = U \ S1` with `3 ≤ V.card`. -/
theorem vc1_large0_card_eq_used_decomp [Fintype α] {A : Finset (Finset α)} {U : Finset α}
    (hac : IsAC A) (hv : A.vcDim ≤ 1)
    (hAU : ∀ X ∈ A, X ⊆ U) (hne : ∀ X ∈ A, 1 ≤ X.card) (hcard : A.card = U.card) :
    let S1 := U.filter fun u => ({u} : Finset α) ∈ A
    let V := U \ S1
    let A2 := A.filter fun X => 2 ≤ X.card
    A = S1.powersetCard 1 ∪ A2 ∧ Disjoint (S1.powersetCard 1) A2 ∧
    (∀ X ∈ A2, X ⊆ V) ∧
    (V = ∅ ∨ (3 ≤ V.card ∧ A2 = V.powersetCard (V.card - 1))) := by
  intro S1 V A2
  have hS1_sub : S1.powersetCard 1 ⊆ A := fun E hE => by
    obtain ⟨hES1, hE1⟩ := mem_powersetCard.mp hE
    obtain ⟨u, rfl⟩ := card_eq_one.mp hE1
    exact (mem_filter.mp (hES1 (mem_singleton_self u))).2
  have hA_eq : A = S1.powersetCard 1 ∪ A2 := by
    ext X; simp only [mem_union, mem_powersetCard, A2, mem_filter]
    constructor
    · intro hXA
      by_cases h2 : 2 ≤ X.card
      · exact Or.inr ⟨hXA, h2⟩
      · have h1 : X.card = 1 := by have := hne X hXA; omega
        obtain ⟨u, rfl⟩ := card_eq_one.mp h1
        exact Or.inl ⟨singleton_subset_iff.mpr (mem_filter.mpr ⟨hAU {u} hXA (mem_singleton_self u), hXA⟩), card_singleton u⟩
    · rintro (⟨hS, h1⟩ | ⟨hXA, _⟩)
      · exact hS1_sub (mem_powersetCard.mpr ⟨hS, h1⟩)
      · exact hXA
  have hdisj : Disjoint (S1.powersetCard 1) A2 := disjoint_left.mpr fun X h1 h2 => by
    have := (mem_powersetCard.mp h1).2; have := (mem_filter.mp h2).2; omega
  have hA2V : ∀ X ∈ A2, X ⊆ V := fun X hX i hi => by
    refine mem_sdiff.mpr ⟨hAU X (mem_filter.mp hX).1 hi, fun hiS1 => ?_⟩
    have heq := hac {i} (mem_filter.mp hiS1).2 X (mem_filter.mp hX).1 (singleton_subset_iff.mpr hi)
    have h2 := (mem_filter.mp hX).2
    rw [← heq, card_singleton] at h2; omega
  have hA2c : A2.card = V.card := by
    have h1 := card_sdiff_add_card_eq_card (filter_subset (fun u => ({u} : Finset α) ∈ A) U)
    have h2 : A.card = S1.card + A2.card := by
      rw [hA_eq, card_union_of_disjoint hdisj, card_powersetCard, Nat.choose_one_right]
    change V.card + S1.card = U.card at h1
    omega
  refine ⟨hA_eq, hdisj, hA2V, ?_⟩
  by_cases hV0 : V = ∅
  · exact Or.inl hV0
  right
  have hVpos : 1 ≤ V.card := card_pos.mpr (nonempty_iff_ne_empty.mpr hV0)
  have hU2_sub : usedPoints A2 ⊆ V := fun i hi => by
    obtain ⟨X, hX, hiX⟩ := mem_used.mp hi; exact hA2V X hX hiX
  have hU2_ge : A2.card ≤ (usedPoints A2).card :=
    vc1_nonempty_sets_card_le_used A2.card (hac.subfamily (filter_subset _ _))
      (subfamily_vc hv (filter_subset _ _)) (fun X hX => by have := (mem_filter.mp hX).2; omega) rfl
  have hU2_eq : usedPoints A2 = V := eq_of_subset_of_card_le hU2_sub (by have := card_le_card hU2_sub; omega)
  have hV3 : 3 ≤ V.card := by
    by_contra! hlt3
    by_cases hV1 : V.card = 1
    · obtain ⟨X, hX⟩ := card_pos.mp (by omega : 0 < A2.card)
      have := card_le_card (hA2V X hX); have := (mem_filter.mp hX).2; omega
    · have hV2 : V.card = 2 := by omega
      obtain ⟨X1, hX1, X2, hX2, h12⟩ := one_lt_card.mp (by omega : 1 < A2.card)
      have e1 := eq_of_subset_of_card_le (hA2V X1 hX1) (by have := (mem_filter.mp hX1).2; omega)
      have e2 := eq_of_subset_of_card_le (hA2V X2 hX2) (by have := (mem_filter.mp hX2).2; omega)
      exact h12 (e1.trans e2.symm)
  have hcomp := (vc1_card_eq_used_shadow_complete V.card hV3 (hac.subfamily (filter_subset _ _))
    (subfamily_vc hv (filter_subset _ _)) (fun X hX => (mem_filter.mp hX).2) hA2c (by rw [hU2_eq])).1
  rw [hU2_eq] at hcomp
  exact ⟨hV3, hcomp⟩

/-- If `A` is a VC-1 antichain of `k` nonempty subsets of a `k`-set `U` (`3 ≤ k`) and `I ⊆ U`
has `|I| ≥ 2` such that no pair in `I` takes all three patterns `(1,0),(0,1),(0,0)` in `A`,
then `A = U.powersetCard (k - 1)` and `shadow 2 A = U.powersetCard 2`. -/
theorem vc1_large0_avoid_triple_forces_complete [Fintype α] {A : Finset (Finset α)} {U I : Finset α}
    (hac : IsAC A) (hv : A.vcDim ≤ 1)
    (hAU : ∀ X ∈ A, X ⊆ U) (hne : ∀ X ∈ A, 1 ≤ X.card) (hcard : A.card = U.card) (hU3 : 3 ≤ U.card)
    (hIU : I ⊆ U) (hI2 : 2 ≤ I.card)
    (hno3 : ∀ y1 ∈ I, ∀ y2 ∈ I, y1 ≠ y2 →
      ¬ (∃ X10 ∈ A, ∃ X01 ∈ A, ∃ X00 ∈ A,
          (y1 ∈ X10 ∧ y2 ∉ X10) ∧ (y1 ∉ X01 ∧ y2 ∈ X01) ∧ (y1 ∉ X00 ∧ y2 ∉ X00))) :
    A = U.powersetCard (U.card - 1) ∧ shadow 2 A = U.powersetCard 2 := by
  obtain ⟨hA_eq, _, _, hdecomp⟩ := vc1_large0_card_eq_used_decomp hac hv hAU hne hcard
  let S1 := U.filter fun u => ({u} : Finset α) ∈ A
  let V := U \ S1
  let A2 := A.filter fun X => 2 ≤ X.card
  have hS1_empty : S1 = ∅ := by
    by_contra hneS1
    obtain ⟨s0, hs0⟩ := nonempty_iff_ne_empty.mpr hneS1
    have hs0A : ({s0} : Finset α) ∈ A := (mem_filter.mp hs0).2
    by_cases hIS2 : 2 ≤ (I ∩ S1).card
    · obtain ⟨y1, hy1, y2, hy2, h12⟩ := one_lt_card.mp (by omega : 1 < (I ∩ S1).card)
      have hy1A : ({y1} : Finset α) ∈ A := (mem_filter.mp (mem_inter.mp hy1).2).2
      have hy2A : ({y2} : Finset α) ∈ A := (mem_filter.mp (mem_inter.mp hy2).2).2
      have h3 : ∃ X0 ∈ A, X0 ≠ {y1} ∧ X0 ≠ {y2} := by
        obtain ⟨X0, hX0⟩ := card_pos.mp (show 0 < ((A.erase {y1}).erase {y2}).card by
          have h1 := card_erase_add_one hy1A
          have hy2' : ({y2} : Finset α) ∈ A.erase {y1} :=
            mem_erase.mpr ⟨fun h => h12 (singleton_injective h.symm), hy2A⟩
          have h2 := card_erase_add_one hy2'; omega)
        exact ⟨X0, mem_of_mem_erase (mem_of_mem_erase hX0), (mem_erase.mp (mem_of_mem_erase hX0)).1, (mem_erase.mp hX0).1⟩
      obtain ⟨X0, hX0A, hX01, hX02⟩ := h3
      have hny1 : y1 ∉ X0 := fun hy1X => hX01 (hac {y1} hy1A X0 hX0A (singleton_subset_iff.mpr hy1X)).symm
      have hny2 : y2 ∉ X0 := fun hy2X => hX02 (hac {y2} hy2A X0 hX0A (singleton_subset_iff.mpr hy2X)).symm
      exact hno3 y1 (mem_inter.mp hy1).1 y2 (mem_inter.mp hy2).1 h12
        ⟨{y1}, hy1A, {y2}, hy2A, X0, hX0A,
          ⟨mem_singleton_self _, fun h => h12 (mem_singleton.mp h).symm⟩,
          ⟨fun h => h12 (mem_singleton.mp h), mem_singleton_self _⟩, ⟨hny1, hny2⟩⟩
    · have hIVpos : 1 ≤ (I ∩ V).card := by
        have hIu : I = (I ∩ S1) ∪ (I ∩ V) := by
          ext i; simp only [mem_union, mem_inter, V, mem_sdiff]
          exact ⟨fun hi => if h : i ∈ S1 then Or.inl ⟨hi, h⟩ else Or.inr ⟨hi, hIU hi, h⟩,
            fun h => h.elim (fun h1 => h1.1) (fun h2 => h2.1)⟩
        have hdisj : Disjoint (I ∩ S1) (I ∩ V) := disjoint_left.mpr fun i h1 h2 =>
          (mem_sdiff.mp (mem_inter.mp h2).2).2 (mem_inter.mp h1).2
        have hc : I.card = (I ∩ S1).card + (I ∩ V).card := by rw [← card_union_of_disjoint hdisj, ← hIu]
        omega
      have hVne : V ≠ ∅ := fun hV0 => by
        obtain ⟨y, hy⟩ := card_pos.mp hIVpos
        exact notMem_empty y (hV0 ▸ (mem_inter.mp hy).2)
      obtain ⟨hV3, hA2eq⟩ := hdecomp.resolve_left hVne
      change 3 ≤ V.card at hV3
      change A2 = V.powersetCard (V.card - 1) at hA2eq
      have hA2subA : A2 ⊆ A := filter_subset _ _
      by_cases hIV2 : 2 ≤ (I ∩ V).card
      · obtain ⟨y1, hy1, y2, hy2, h12⟩ := one_lt_card.mp (by omega : 1 < (I ∩ V).card)
        have hy1V := (mem_inter.mp hy1).2; have hy2V := (mem_inter.mp hy2).2
        have hX10 : V.erase y2 ∈ A := hA2subA (hA2eq.symm ▸ mem_powersetCard.mpr
          ⟨erase_subset _ _, by have := card_erase_add_one hy2V; omega⟩)
        have hX01 : V.erase y1 ∈ A := hA2subA (hA2eq.symm ▸ mem_powersetCard.mpr
          ⟨erase_subset _ _, by have := card_erase_add_one hy1V; omega⟩)
        exact hno3 y1 (mem_inter.mp hy1).1 y2 (mem_inter.mp hy2).1 h12
          ⟨V.erase y2, hX10, V.erase y1, hX01, {s0}, hs0A,
            ⟨mem_erase.mpr ⟨h12, hy1V⟩, notMem_erase _ _⟩,
            ⟨notMem_erase _ _, mem_erase.mpr ⟨h12.symm, hy2V⟩⟩,
            ⟨fun h => (mem_sdiff.mp hy1V).2 (mem_singleton.mp h ▸ hs0),
             fun h => (mem_sdiff.mp hy2V).2 (mem_singleton.mp h ▸ hs0)⟩⟩
      · have hIS1 : 1 ≤ (I ∩ S1).card := by
          have hIu : I = (I ∩ S1) ∪ (I ∩ V) := by
            ext i; simp only [mem_union, mem_inter, V, mem_sdiff]
            exact ⟨fun hi => if h : i ∈ S1 then Or.inl ⟨hi, h⟩ else Or.inr ⟨hi, hIU hi, h⟩,
              fun h => h.elim (fun h1 => h1.1) (fun h2 => h2.1)⟩
          have hdisj : Disjoint (I ∩ S1) (I ∩ V) := disjoint_left.mpr fun i h1 h2 =>
            (mem_sdiff.mp (mem_inter.mp h2).2).2 (mem_inter.mp h1).2
          have hc : I.card = (I ∩ S1).card + (I ∩ V).card := by rw [← card_union_of_disjoint hdisj, ← hIu]
          omega
        obtain ⟨y1, hy1⟩ := card_pos.mp hIS1
        obtain ⟨y2, hy2⟩ := card_pos.mp hIVpos
        have hy1S1 := (mem_inter.mp hy1).2; have hy2V := (mem_inter.mp hy2).2
        have h12 : y1 ≠ y2 := fun h => (mem_sdiff.mp hy2V).2 (h ▸ hy1S1)
        obtain ⟨v0, hv0⟩ := card_pos.mp (show 0 < (V.erase y2).card by have := card_erase_add_one hy2V; omega)
        have hv0V := mem_of_mem_erase hv0; have hv0ne := (mem_erase.mp hv0).1
        have hX10 : ({y1} : Finset α) ∈ A := (mem_filter.mp hy1S1).2
        have hX01 : V.erase v0 ∈ A := hA2subA (hA2eq.symm ▸ mem_powersetCard.mpr
          ⟨erase_subset _ _, by have := card_erase_add_one hv0V; omega⟩)
        have hX00 : V.erase y2 ∈ A := hA2subA (hA2eq.symm ▸ mem_powersetCard.mpr
          ⟨erase_subset _ _, by have := card_erase_add_one hy2V; omega⟩)
        exact hno3 y1 (mem_inter.mp hy1).1 y2 (mem_inter.mp hy2).1 h12
          ⟨{y1}, hX10, V.erase v0, hX01, V.erase y2, hX00,
            ⟨mem_singleton_self _, fun h => h12 (mem_singleton.mp h).symm⟩,
            ⟨fun h => (mem_sdiff.mp (mem_of_mem_erase h)).2 hy1S1, mem_erase.mpr ⟨hv0ne.symm, hy2V⟩⟩,
            ⟨fun h => (mem_sdiff.mp (mem_of_mem_erase h)).2 hy1S1, notMem_erase _ _⟩⟩
  have hVeqU : V = U := by show U \ S1 = U; rw [hS1_empty, sdiff_empty]
  have hVne : V ≠ ∅ := by rw [hVeqU]; exact nonempty_iff_ne_empty.mp (card_pos.mp (by omega))
  obtain ⟨_, hA2eq⟩ := hdecomp.resolve_left hVne
  change A2 = V.powersetCard (V.card - 1) at hA2eq
  have hAeq : A = U.powersetCard (U.card - 1) := by
    have hAeq' : A = A2 := by
      have : S1.powersetCard 1 = ∅ := by rw [hS1_empty]; simp
      change A = S1.powersetCard 1 ∪ A2 at hA_eq
      rw [hA_eq, this, empty_union]
    rw [hAeq', hA2eq, hVeqU]
  refine ⟨hAeq, ?_⟩
  ext E; simp only [mem_shadow, mem_powersetCard]
  constructor
  · rintro ⟨hEc2, X, hXA, hEX⟩; exact ⟨hEX.trans (hAU X hXA), hEc2⟩
  · rintro ⟨hEU, hEc2⟩
    obtain ⟨z, hz⟩ := card_pos.mp (show 0 < (U \ E).card by
      have := card_sdiff_add_card_eq_card hEU; omega)
    refine ⟨hEc2, U.erase z, hAeq ▸ mem_powersetCard.mpr
      ⟨erase_subset _ _, by have := card_erase_add_one (mem_sdiff.mp hz).1; omega⟩, ?_⟩
    intro i hiE; exact mem_erase.mpr ⟨fun h => (mem_sdiff.mp hz).2 (h ▸ hiE), hEU hiE⟩
set_option maxHeartbeats 6000000 in
/-- **Exact structure of VC-1 `|C| = 8` on 9 points with `|shadow 2 C| ≤ 19`**:
`W` partitions into `H2` (size 2), `M2` (size 2), and `L5` (size 5) such that `shadow 2 C`
consists of EXACTLY the 16 pairs not meeting `L5` except via `H2` (so every vertex in `L5`
has degree 2 and connects only to `H2`, every vertex in `M2` has degree 3 and connects only
to `H2 ∪ M2`, and `(shadow 2 C).card = 16`). -/
theorem vc1_eight_nine_struct [Fintype α] {C : Finset (Finset α)} {W : Finset α}
    (hac : IsAC C) (hv : C.vcDim ≤ 1) (hl : Large 2 C)
    (hCW : usedPoints C ⊆ W) (hW9 : W.card = 9) (hC8 : C.card = 8)
    (hsh19 : (shadow 2 C).card ≤ 19) :
    ∃ H2 M2 L5 : Finset α,
      H2.card = 2 ∧ M2.card = 2 ∧ L5.card = 5 ∧
      Disjoint H2 M2 ∧ Disjoint H2 L5 ∧ Disjoint M2 L5 ∧
      H2 ∪ M2 ∪ L5 = W ∧
      (shadow 2 C).card = 16 ∧
      (∀ E ∈ shadow 2 C, E ⊆ H2 ∪ M2 ∨ (∃ h ∈ H2, ∃ l ∈ L5, E = {h, l})) := by
  -- Step 1: `usedPoints C = W` and `shat1 C = W` (if `|usedPoints C| ≤ 8` or `|shat1 C| ≤ 8`, `|shadow 2 C| ≥ 28`).
  have hU_ge8 : 8 ≤ (usedPoints C).card := by
    have := vc1_nonempty_sets_card_le_used 8 hac hv (fun X hX => by have := hl X hX; omega) hC8
    omega
  have hU_le9 : (usedPoints C).card ≤ 9 := (card_le_card hCW).trans (by omega)
  have hU9 : (usedPoints C).card = 9 := by
    by_contra hne9
    have hU8 : (usedPoints C).card = 8 := by omega
    have hsh28 := (vc1_card_eq_used_shadow_complete 8 (by decide) hac hv
      (fun X hX => by have := hl X hX; omega) hC8 hU8).2
    have hch : Nat.choose 8 2 = 28 := by decide
    omega
  have hUW : usedPoints C = W := eq_of_subset_of_card_le hCW (by omega)
  have hS1_ge8 : 8 ≤ (shat1 C).card := by have := vc1_card_le_shat1 hac hv (by omega); omega
  have hS1_le9 : (shat1 C).card ≤ 9 := (card_le_card (shat1_subset_used C)).trans (by omega)
  have hS1_9 : (shat1 C).card = 9 := by
    by_contra hne9
    have hS1_8 : (shat1 C).card = 8 := by omega
    obtain ⟨a, ha⟩ := card_pos.mp (show 0 < (usedPoints C \ shat1 C).card by
      have := card_sdiff_add_card_eq_card (shat1_subset_used C); omega)
    have haAll : ∀ X ∈ C, a ∈ X := fun X hX => mem_all_of_used_sdiff_shat1 ha hX
    let Ma := C.memberSubfamily a
    have hMac : Ma.card = 8 := by
      have hNa0 : (C.nonMemberSubfamily a).card = 0 := card_eq_zero.mpr (eq_empty_iff_forall_notMem.mpr fun X hX =>
        (mem_nonMemberSubfamily.mp hX).2 (haAll X (mem_nonMemberSubfamily.mp hX).1))
      have hpart := card_memberSubfamily_add_card_nonMemberSubfamily a C
      change Ma.card + (C.nonMemberSubfamily a).card = C.card at hpart; omega
    have hMaU_sub : usedPoints Ma ⊆ (usedPoints C).erase a := fun i hi => by
      obtain ⟨S, hSM, hiS⟩ := mem_used.mp hi
      exact mem_erase.mpr ⟨fun h => (mem_memberSubfamily.mp hSM).2 (h ▸ hiS),
        in_used (mem_memberSubfamily.mp hSM).1 (mem_insert_of_mem hiS)⟩
    have hMaU_ge : 8 ≤ (usedPoints Ma).card := by
      have h1 := vc1_nonempty_sets_card_le_used 8 (link_ac hac a) (member_vc_v9 hv a)
        (fun S hS => by
          have h1 := hl (insert a S) (mem_memberSubfamily.mp hS).1
          rw [card_insert_of_notMem (mem_memberSubfamily.mp hS).2] at h1; omega) hMac
      change Ma.card ≤ (usedPoints Ma).card at h1; omega
    have hMaU_le : (usedPoints Ma).card ≤ 8 := by
      have h1 := card_le_card hMaU_sub; have h2 := card_erase_add_one (mem_sdiff.mp ha).1; omega
    have hMaU8 : (usedPoints Ma).card = 8 := by omega
    have hsh28 : (shadow 2 Ma).card = Nat.choose 8 2 := (vc1_card_eq_used_shadow_complete 8 (by decide)
      (link_ac hac a) (member_vc_v9 hv a)
      (fun S hS => by
        have h1 := hl (insert a S) (mem_memberSubfamily.mp hS).1
        rw [card_insert_of_notMem (mem_memberSubfamily.mp hS).2] at h1; omega) hMac hMaU8).2
    have hsh_sub : shadow 2 Ma ⊆ shadow 2 C := fun E hE => by
      obtain ⟨hEc2, S, hSM, hES⟩ := mem_shadow.mp hE
      exact mem_shadow.mpr ⟨hEc2, insert a S, (mem_memberSubfamily.mp hSM).1, hES.trans (subset_insert a S)⟩
    have := card_le_card hsh_sub
    have hch : Nat.choose 8 2 = 28 := by decide
    omega
  have hS1W : shat1 C = W := eq_of_subset_of_card_le ((shat1_subset_used C).trans hCW) (by omega)
  -- Step 2: Partition `W = L0 ∪ R0 ∪ Mid` and show `Mid ≠ ∅`.
  let L0 := W.filter fun v => (C.memberSubfamily v).card = 1
  let R0 := W.filter fun v => (C.nonMemberSubfamily v).card = 1
  let Mid := W.filter fun v => 2 ≤ (C.memberSubfamily v).card ∧ 2 ≤ (C.nonMemberSubfamily v).card
  have hpos_MN : ∀ v ∈ W, 1 ≤ (C.memberSubfamily v).card ∧ 1 ≤ (C.nonMemberSubfamily v).card := fun v hvW => by
    have hvS1 : v ∈ shat1 C := hS1W.symm ▸ hvW
    constructor
    · obtain ⟨X, hXC, hEq⟩ := mem_shat1.mp hvS1 (Subset.rfl : ({v} : Finset α) ⊆ {v})
      have hvX : v ∈ X := (mem_inter.mp (hEq.symm ▸ mem_singleton_self v)).2
      exact card_pos.mpr ⟨X.erase v, mem_memberSubfamily.mpr ⟨by rwa [insert_erase hvX], notMem_erase v X⟩⟩
    · obtain ⟨X, hXC, hEq⟩ := mem_shat1.mp hvS1 (empty_subset _)
      have hnvX : v ∉ X := fun hvX => notMem_empty v (hEq ▸ mem_inter.mpr ⟨mem_singleton_self v, hvX⟩)
      exact card_pos.mpr ⟨X, mem_nonMemberSubfamily.mpr ⟨hXC, hnvX⟩⟩
  have hdisj_LR : Disjoint L0 R0 := disjoint_left.mpr fun v h1 h2 => by
    have := card_memberSubfamily_add_card_nonMemberSubfamily v C
    have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2; omega
  have hMid_ne : Mid.Nonempty := by
    by_contra hMid0
    rw [not_nonempty_iff_eq_empty] at hMid0
    have hW_LR : W = L0 ∪ R0 := by
      ext v; simp only [mem_union, L0, R0, mem_filter]
      constructor
      · intro hvW
        obtain ⟨h1, h2⟩ := hpos_MN v hvW
        by_cases hm1 : (C.memberSubfamily v).card = 1
        · exact Or.inl ⟨hvW, hm1⟩
        · by_cases hn1 : (C.nonMemberSubfamily v).card = 1
          · exact Or.inr ⟨hvW, hn1⟩
          · exact (notMem_empty v (hMid0 ▸ mem_filter.mpr ⟨hvW, by omega, by omega⟩)).elim
      · rintro (⟨hvW, _⟩ | ⟨hvW, _⟩) <;> exact hvW
    have hLR9 : L0.card + R0.card = 9 := by rw [← card_union_of_disjoint hdisj_LR, ← hW_LR, hW9]
    have hsum_deg : L0.card + 7 * R0.card ≥ 24 := by
      have h1 : 24 ≤ ∑ X ∈ C, X.card := by
        calc 24 = ∑ _X ∈ C, 3 := by rw [sum_const, smul_eq_mul, hC8]
          _ ≤ _ := sum_le_sum fun X hX => hl X hX
      have h2 : ∑ X ∈ C, X.card = ∑ v ∈ W, (C.memberSubfamily v).card := by
        calc ∑ X ∈ C, X.card
            = ∑ X ∈ C, (W.filter fun v => v ∈ X).card := by
                refine sum_congr rfl fun X hX => ?_
                congr 1; ext v; simp only [mem_filter]; exact ⟨fun hv => ⟨hCW (in_used hX hv), hv⟩, fun h => h.2⟩
          _ = ∑ v ∈ W, (C.filter fun X => v ∈ X).card := by simp_rw [card_filter]; exact sum_comm
          _ = ∑ v ∈ W, (C.memberSubfamily v).card := by
                refine sum_congr rfl fun v _ => card_bij (fun X _ => X.erase v)
                  (fun X hX => mem_memberSubfamily.mpr ⟨by rw [insert_erase (mem_filter.mp hX).2]; exact (mem_filter.mp hX).1, notMem_erase v X⟩)
                  (fun X1 h1 X2 h2 he => by rw [← insert_erase (mem_filter.mp h1).2, ← insert_erase (mem_filter.mp h2).2, he])
                  (fun S hS => ⟨insert v S, mem_filter.mpr ⟨(mem_memberSubfamily.mp hS).1, mem_insert_self _ _⟩,
                    erase_insert (mem_memberSubfamily.mp hS).2⟩)
      have h3 : ∑ v ∈ W, (C.memberSubfamily v).card = L0.card + 7 * R0.card := by
        rw [hW_LR, sum_union hdisj_LR]
        have sL : ∑ v ∈ L0, (C.memberSubfamily v).card = L0.card := by
          calc ∑ v ∈ L0, (C.memberSubfamily v).card = ∑ _v ∈ L0, 1 := sum_congr rfl fun v hv => (mem_filter.mp hv).2
            _ = L0.card := by rw [sum_const, smul_eq_mul, mul_one]
        have sR : ∑ v ∈ R0, (C.memberSubfamily v).card = 7 * R0.card := by
          calc ∑ v ∈ R0, (C.memberSubfamily v).card = ∑ _v ∈ R0, 7 := sum_congr rfl fun v hv => by
                have := card_memberSubfamily_add_card_nonMemberSubfamily v C
                have := (mem_filter.mp hv).2; omega
            _ = 7 * R0.card := by rw [sum_const, smul_eq_mul, mul_comm]
        rw [sL, sR]
      omega
    have hR0_ge3 : 3 ≤ R0.card := by omega
    -- Every pair in `R0` is in `shadow 2 C` (`7 + 7 > 8`).
    have hR0_pairs : R0.powersetCard 2 ⊆ shadow 2 C := fun E hE => by
      obtain ⟨hER, hEc2⟩ := mem_powersetCard.mp hE
      obtain ⟨r1, r2, h12, rfl⟩ := card_eq_two.mp hEc2
      have hr1 := hER (mem_insert_self _ _); have hr2 := hER (mem_insert_of_mem (mem_singleton_self _))
      have hmiss1 := (mem_filter.mp hr1).2; have hmiss2 := (mem_filter.mp hr2).2
      have hle2 : (C.nonMemberSubfamily r1 ∪ C.nonMemberSubfamily r2).card ≤ 2 :=
        (card_union_le _ _).trans (by omega)
      obtain ⟨X, hX⟩ := card_pos.mp (show 0 < (C \ (C.nonMemberSubfamily r1 ∪ C.nonMemberSubfamily r2)).card by
        have := card_sdiff_add_card_eq_card (union_subset (omit_sub C r1) (omit_sub C r2)); omega)
      obtain ⟨hXC, hnm⟩ := mem_sdiff.mp hX
      have hr1X : r1 ∈ X := by_contra fun h => hnm (mem_union_left _ (mem_nonMemberSubfamily.mpr ⟨hXC, h⟩))
      have hr2X : r2 ∈ X := by_contra fun h => hnm (mem_union_right _ (mem_nonMemberSubfamily.mpr ⟨hXC, h⟩))
      exact mem_shadow.mpr ⟨card_pair h12, X, hXC, insert_subset_iff.mpr ⟨hr1X, singleton_subset_iff.mpr hr2X⟩⟩
    by_cases hR0_ge7 : 7 ≤ R0.card
    · have hc := card_le_card hR0_pairs; rw [card_powersetCard] at hc
      have h21 : 21 ≤ R0.card.choose 2 := (show 21 = Nat.choose 7 2 by decide).trans_le (Nat.choose_le_choose 2 hR0_ge7)
      omega
    -- `3 ≤ R0.card ≤ 6`: let `C_full := {X ∈ C : R0 ⊆ X}` (`≥ 8 - R0.card ≥ 2`).
    let C_full := C.filter fun X => R0 ⊆ X
    have hCfull_ge : 8 - R0.card ≤ C_full.card := by
      have hmiss_sub : C \ C_full ⊆ R0.biUnion (fun r => C.nonMemberSubfamily r) := fun X hX => by
        obtain ⟨hXC, hnf⟩ := mem_sdiff.mp hX
        have hns : ¬ R0 ⊆ X := fun h => hnf (mem_filter.mpr ⟨hXC, h⟩)
        obtain ⟨r, hrR, hnrX⟩ := Finset.not_subset.mp hns
        exact mem_biUnion.mpr ⟨r, hrR, mem_nonMemberSubfamily.mpr ⟨hXC, hnrX⟩⟩
      have hc1 : (C \ C_full).card ≤ R0.card := (card_le_card hmiss_sub).trans
        ((card_biUnion_le).trans_eq (by
          calc ∑ r ∈ R0, (C.nonMemberSubfamily r).card = ∑ _r ∈ R0, 1 := sum_congr rfl fun r hr => (mem_filter.mp hr).2
            _ = R0.card := by rw [sum_const, smul_eq_mul, mul_one]))
      have hc2 := card_sdiff_add_card_eq_card (filter_subset (fun X => R0 ⊆ X) C)
      change (C \ C_full).card + C_full.card = C.card at hc2
      omega
    -- Every `X ∈ C_full` must contain a leaf in `L0` (since `2 ≤ C_full.card` and `C` is an antichain!).
    have hfull_leaf : ∀ X ∈ C_full, (X ∩ L0).Nonempty := fun X hX => by
      by_contra h0
      rw [not_nonempty_iff_eq_empty] at h0
      have hXR0 : X = R0 := eq_of_subset_of_card_le (fun i hi => by
        have hiW : i ∈ L0 ∪ R0 := hW_LR ▸ hCW (in_used (mem_filter.mp hX).1 hi)
        exact (mem_union.mp hiW).resolve_left fun hiL => notMem_empty i (h0 ▸ mem_inter.mpr ⟨hi, hiL⟩))
        (card_le_card (mem_filter.mp hX).2)
      obtain ⟨Y, hY⟩ := card_pos.mp (show 0 < (C_full.erase X).card by have := card_erase_add_one hX; omega)
      have hYX := hac X (mem_filter.mp hX).1 Y (mem_filter.mp (mem_of_mem_erase hY)).1
        (hXR0.symm ▸ (mem_filter.mp (mem_of_mem_erase hY)).2)
      exact (mem_erase.mp hY).1 hYX.symm
    -- Every leaf belongs to at most 1 set of `C`, so picking 1 leaf per `X ∈ C_full` gives `C_full.card` distinct leaves in `L0`!
    have hleaf_uniq : ∀ l ∈ L0, ∀ X1 ∈ C, ∀ X2 ∈ C, l ∈ X1 → l ∈ X2 → X1 = X2 := fun l hl X1 h1 X2 h2 hl1 hl2 => by
      have hm1 := (mem_filter.mp hl).2
      obtain ⟨S, hS⟩ := card_eq_one.mp hm1
      have h1e : X1.erase l ∈ C.memberSubfamily l := mem_memberSubfamily.mpr ⟨by rwa [insert_erase hl1], notMem_erase l X1⟩
      have h2e : X2.erase l ∈ C.memberSubfamily l := mem_memberSubfamily.mpr ⟨by rwa [insert_erase hl2], notMem_erase l X2⟩
      rw [hS, mem_singleton] at h1e h2e
      rw [← insert_erase hl1, ← insert_erase hl2, h1e, h2e]
    by_cases hR0_3 : R0.card = 3
    · -- Every `X ∈ C` contains a leaf (`X ∈ C_full` by `hfull_leaf`; `X ∉ C_full` has `|X ∩ R0| ≤ 2` and `|X| ≥ 3`), forcing `8 ≤ L0.card = 6`!
      have hall_leaf : ∀ X ∈ C, (X ∩ L0).Nonempty := fun X hX => by
        by_cases hf : R0 ⊆ X
        · exact hfull_leaf X (mem_filter.mpr ⟨hX, hf⟩)
        · by_contra h0
          rw [not_nonempty_iff_eq_empty] at h0
          have hXR : X ⊆ R0 := fun i hi => (mem_union.mp (hW_LR ▸ hCW (in_used hX hi))).resolve_left
            fun hiL => notMem_empty i (h0 ▸ mem_inter.mpr ⟨hi, hiL⟩)
          have hXeq := eq_of_subset_of_card_le hXR (by have := hl X hX; omega)
          exact hf (hXeq ▸ Subset.rfl)
      have hsumL : 8 ≤ L0.card := by
        calc 8 = ∑ _X ∈ C, 1 := by rw [sum_const, smul_eq_mul, mul_one, hC8]
          _ ≤ ∑ X ∈ C, (X ∩ L0).card := sum_le_sum fun X hX => card_pos.mpr (hall_leaf X hX)
          _ = ∑ l ∈ L0, (C.filter fun X => l ∈ X).card := by
                have h1 : ∀ X ∈ C, (X ∩ L0).card = (L0.filter fun l => l ∈ X).card := fun X _ => by
                  congr 1; ext l; simp only [mem_inter, mem_filter]; exact and_comm
                rw [sum_congr rfl h1]
                exact sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow _
          _ ≤ ∑ _l ∈ L0, 1 := sum_le_sum fun l hl => by
                by_contra! h2
                obtain ⟨X1, h1, X2, h2', hne⟩ := one_lt_card.mp (by omega : 1 < (C.filter fun X => l ∈ X).card)
                exact hne (hleaf_uniq l hl X1 (mem_filter.mp h1).1 X2 (mem_filter.mp h2').1
                  (mem_filter.mp h1).2 (mem_filter.mp h2').2)
          _ = L0.card := by rw [sum_const, smul_eq_mul, mul_one]
      omega
    · -- `4 ≤ R0.card ≤ 6`: `≥ C_full.card` leaves each meet ALL `R0.card` vertices of `R0`!
      let L_full := L0.filter fun l => ∃ X ∈ C_full, l ∈ X
      have hLfull_ge : C_full.card ≤ L_full.card := by
        calc C_full.card = ∑ _X ∈ C_full, 1 := by rw [sum_const, smul_eq_mul, mul_one]
          _ ≤ ∑ X ∈ C_full, (X ∩ L_full).card := sum_le_sum fun X hX => by
                obtain ⟨l, hl⟩ := hfull_leaf X hX
                exact card_pos.mpr ⟨l, mem_inter.mpr ⟨(mem_inter.mp hl).1,
                  mem_filter.mpr ⟨(mem_inter.mp hl).2, X, hX, (mem_inter.mp hl).1⟩⟩⟩
          _ = ∑ l ∈ L_full, (C_full.filter fun X => l ∈ X).card := by
                have h1 : ∀ X ∈ C_full, (X ∩ L_full).card = (L_full.filter fun l => l ∈ X).card := fun X _ => by
                  congr 1; ext l; simp only [mem_inter, mem_filter]; exact and_comm
                rw [sum_congr rfl h1]
                exact sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow _
          _ ≤ ∑ _l ∈ L_full, 1 := sum_le_sum fun l hl => by
                by_contra! h2
                obtain ⟨X1, h1, X2, h2', hne⟩ := one_lt_card.mp (by omega : 1 < (C_full.filter fun X => l ∈ X).card)
                exact hne (hleaf_uniq l (mem_filter.mp hl).1 X1 (mem_filter.mp (mem_filter.mp h1).1).1
                  X2 (mem_filter.mp (mem_filter.mp h2').1).1 (mem_filter.mp h1).2 (mem_filter.mp h2').2)
          _ = L_full.card := by rw [sum_const, smul_eq_mul, mul_one]
      let E_cr := (L_full ×ˢ R0).image (fun p => ({p.1, p.2} : Finset α))
      have hinj_cr : Set.InjOn (fun p : α × α => ({p.1, p.2} : Finset α)) ((L_full ×ˢ R0 : Finset (α × α)) : Set (α × α)) := by
        intro p1 hp1 p2 hp2 he; dsimp only at he
        have h1L := (mem_filter.mp (mem_product.mp hp1).1).1; have h1R := (mem_product.mp hp1).2
        have h2L := (mem_filter.mp (mem_product.mp hp2).1).1; have h2R := (mem_product.mp hp2).2
        have hp1_in : p1.1 ∈ ({p2.1, p2.2} : Finset α) := by rw [← he]; exact mem_insert_self _ _
        have he1 : p1.1 = p2.1 := (mem_insert.mp hp1_in).resolve_right fun h =>
          disjoint_left.mp hdisj_LR h1L ((mem_singleton.mp h) ▸ h2R)
        have hp2_in : p1.2 ∈ ({p2.1, p2.2} : Finset α) := by rw [← he]; exact mem_insert_of_mem (mem_singleton_self _)
        have he2 : p1.2 = p2.2 := mem_singleton.mp ((mem_insert.mp hp2_in).resolve_left fun h =>
          disjoint_left.mp hdisj_LR (h ▸ h2L) h1R)
        exact Prod.ext he1 he2
      have hEcr_sub : E_cr ⊆ shadow 2 C := fun E hE => by
        obtain ⟨⟨l, r⟩, hp, rfl⟩ := mem_image.mp hE
        obtain ⟨hlL, X, hXf, hlX⟩ := mem_filter.mp (mem_product.mp hp).1
        have hrR := (mem_product.mp hp).2
        have hne : l ≠ r := fun h => disjoint_left.mp hdisj_LR hlL (h ▸ hrR)
        exact mem_shadow.mpr ⟨card_pair hne, X, (mem_filter.mp hXf).1,
          insert_subset_iff.mpr ⟨hlX, singleton_subset_iff.mpr ((mem_filter.mp hXf).2 hrR)⟩⟩
      have hdisj_E : Disjoint (R0.powersetCard 2) E_cr := disjoint_left.mpr fun E h1 h2 => by
        obtain ⟨⟨l, r⟩, hp, rfl⟩ := mem_image.mp h2
        exact disjoint_left.mp hdisj_LR (mem_filter.mp (mem_product.mp hp).1).1
          ((mem_powersetCard.mp h1).1 (mem_insert_self _ _))
      have htot := card_le_card (union_subset hR0_pairs hEcr_sub)
      rw [card_union_of_disjoint hdisj_E, card_powersetCard, card_image_of_injOn hinj_cr, card_product] at htot
      have hR0_ge4 : 4 ≤ R0.card := by omega
      have hcr_lb : (8 - R0.card) * R0.card ≤ L_full.card * R0.card := Nat.mul_le_mul_right _ (by omega)
      have hbound : 22 ≤ R0.card.choose 2 + (8 - R0.card) * R0.card := by
        have h4 : R0.card = 4 ∨ R0.card = 5 ∨ R0.card = 6 := by omega
        rcases h4 with h | h | h <;> rw [h] <;> decide
      omega
  -- Step 3: Pick `x ∈ Mid` maximizing `m := (C.memberSubfamily x).card` (`2 ≤ m ≤ 6`, `n := 8 - m`).
  obtain ⟨x, hxMid, hxMax⟩ := exists_max_image Mid (fun v => (C.memberSubfamily v).card) hMid_ne
  have hxW : x ∈ W := (mem_filter.mp hxMid).1
  let M := C.memberSubfamily x
  let N := C.nonMemberSubfamily x
  let SM := shat1 M
  let SN := shat1 N
  have hM2 : 2 ≤ M.card := (mem_filter.mp hxMid).2.1
  have hN2 : 2 ≤ N.card := (mem_filter.mp hxMid).2.2
  have hMN8 : M.card + N.card = 8 := by
    have := card_memberSubfamily_add_card_nonMemberSubfamily x C
    change M.card + N.card = C.card at this; omega
  have hdisj_SMN : Disjoint SM SN := vc1_disjoint_shat1_split hv x
  have hunion_sub : SM ∪ SN ⊆ W.erase x :=
    hS1W ▸ union_subset (shat1_member_sub_v9 C x) (shat1_nonmember_sub_v9 C x)
  have hSM_ge : M.card ≤ SM.card := vc1_card_le_shat1 (link_ac hac x) (member_vc_v9 hv x) hM2
  have hSN_ge : N.card ≤ SN.card := vc1_card_le_shat1 (hac.subfamily (omit_sub C x)) (subfamily_vc hv (omit_sub C x)) hN2
  have hWx8 : (W.erase x).card = 8 := by have := card_erase_add_one hxW; omega
  have hSM_eq : SM.card = M.card := by
    have := card_le_card hunion_sub; rw [card_union_of_disjoint hdisj_SMN] at this; omega
  have hSN_eq : SN.card = N.card := by
    have := card_le_card hunion_sub; rw [card_union_of_disjoint hdisj_SMN] at this; omega
  have hunion_eq : SM ∪ SN = W.erase x := eq_of_subset_of_card_le hunion_sub (by
    rw [card_union_of_disjoint hdisj_SMN]; omega)
  -- Common elements `IM ⊆ SN` (in all sets of `M`) and `IN ⊆ SM` (in all sets of `N`).
  let IM := SN.filter fun z => ∀ A ∈ M, z ∈ A
  let IN := SM.filter fun y => ∀ B ∈ N, y ∈ B
  have hSN_constM : ∀ z ∈ SN \ IM, ∀ A ∈ M, z ∉ A := fun z hz => by
    obtain ⟨hzSN, hnzIM⟩ := mem_sdiff.mp hz
    have hnzSM : z ∉ SM := fun h => disjoint_left.mp hdisj_SMN h hzSN
    have hex0 : ∃ A0 ∈ M, z ∉ A0 := by
      by_contra h; push Not at h; exact hnzIM (mem_filter.mpr ⟨hzSN, h⟩)
    obtain ⟨A0, hA0, hnz0⟩ := hex0
    intro A hA hzA
    apply hnzSM
    refine mem_shat1.mpr fun S hS => ?_
    rcases S.eq_empty_or_nonempty with rfl | hSne
    · exact ⟨A0, hA0, by ext i; simp only [mem_inter, mem_singleton, notMem_empty, iff_false, not_and]; rintro rfl; exact hnz0⟩
    · have hSz : S = {z} := eq_of_subset_of_card_le hS (by rw [card_singleton]; exact card_pos.mpr hSne)
      subst hSz; exact ⟨A, hA, by ext i; simp only [mem_inter, mem_singleton, and_iff_left_iff_imp]; rintro rfl; exact hzA⟩
  have hSM_constN : ∀ y ∈ SM \ IN, ∀ B ∈ N, y ∉ B := fun y hy => by
    obtain ⟨hySM, hnyIN⟩ := mem_sdiff.mp hy
    have hnySN : y ∉ SN := fun h => disjoint_left.mp hdisj_SMN hySM h
    have hex0 : ∃ B0 ∈ N, y ∉ B0 := by
      by_contra h; push Not at h; exact hnyIN (mem_filter.mpr ⟨hySM, h⟩)
    obtain ⟨B0, hB0, hny0⟩ := hex0
    intro B hB hyB
    apply hnySN
    refine mem_shat1.mpr fun S hS => ?_
    rcases S.eq_empty_or_nonempty with rfl | hSne
    · exact ⟨B0, hB0, by ext i; simp only [mem_inter, mem_singleton, notMem_empty, iff_false, not_and]; rintro rfl; exact hny0⟩
    · have hSy : S = {y} := eq_of_subset_of_card_le hS (by rw [card_singleton]; exact card_pos.mpr hSne)
      subst hSy; exact ⟨B, hB, by ext i; simp only [mem_inter, mem_singleton, and_iff_left_iff_imp]; rintro rfl; exact hyB⟩
  have hM_sub : ∀ A ∈ M, A ⊆ SM ∪ IM := fun A hA i hi => by
    have hiW : i ∈ W.erase x := mem_erase.mpr ⟨fun h => (mem_memberSubfamily.mp hA).2 (h ▸ hi),
      hCW (in_used (mem_memberSubfamily.mp hA).1 (mem_insert_of_mem hi))⟩
    rcases mem_union.mp (hunion_eq.symm ▸ hiW) with hiSM | hiSN
    · exact mem_union_left _ hiSM
    · refine mem_union_right _ ?_
      by_contra hniIM
      exact hSN_constM i (mem_sdiff.mpr ⟨hiSN, hniIM⟩) A hA hi
  have hN_sub : ∀ B ∈ N, B ⊆ SN ∪ IN := fun B hB i hi => by
    have hiW : i ∈ W.erase x := mem_erase.mpr ⟨fun h => (mem_nonMemberSubfamily.mp hB).2 (h ▸ hi),
      hCW (in_used (mem_nonMemberSubfamily.mp hB).1 hi)⟩
    rcases mem_union.mp (hunion_eq.symm ▸ hiW) with hiSM | hiSN
    · refine mem_union_right _ ?_
      by_contra hniIN
      exact hSM_constN i (mem_sdiff.mpr ⟨hiSM, hniIN⟩) B hB hi
    · exact mem_union_left _ hiSN
  have hIM_inM : ∀ A ∈ M, IM ⊆ A := fun A hA z hz => (mem_filter.mp hz).2 A hA
  have hIN_inN : ∀ B ∈ N, IN ⊆ B := fun B hB y hy => (mem_filter.mp hy).2 B hB
  -- Projections `M'` onto `SM` and `N'` onto `SN`.
  let M' := M.image (· \ IM)
  let N' := N.image (· \ IN)
  have hM'_inj : Set.InjOn (· \ IM) (M : Set (Finset α)) := fun A1 h1 A2 h2 he => by
    dsimp only at he; rw [← sdiff_union_of_subset (hIM_inM A1 h1), ← sdiff_union_of_subset (hIM_inM A2 h2), he]
  have hN'_inj : Set.InjOn (· \ IN) (N : Set (Finset α)) := fun B1 h1 B2 h2 he => by
    dsimp only at he; rw [← sdiff_union_of_subset (hIN_inN B1 h1), ← sdiff_union_of_subset (hIN_inN B2 h2), he]
  have hM'_card : M'.card = M.card := card_image_of_injOn hM'_inj
  have hN'_card : N'.card = N.card := card_image_of_injOn hN'_inj
  have hM'_ac : IsAC M' := fun X1 h1 X2 h2 hsub => by
    obtain ⟨A1, hA1, rfl⟩ := mem_image.mp h1; obtain ⟨A2, hA2, rfl⟩ := mem_image.mp h2
    have hA12 : A1 ⊆ A2 := by
      rw [← sdiff_union_of_subset (hIM_inM A1 hA1), ← sdiff_union_of_subset (hIM_inM A2 hA2)]
      exact union_subset_union hsub Subset.rfl
    rw [link_ac hac x A1 hA1 A2 hA2 hA12]
  have hN'_ac : IsAC N' := fun X1 h1 X2 h2 hsub => by
    obtain ⟨B1, hB1, rfl⟩ := mem_image.mp h1; obtain ⟨B2, hB2, rfl⟩ := mem_image.mp h2
    have hB12 : B1 ⊆ B2 := by
      rw [← sdiff_union_of_subset (hIN_inN B1 hB1), ← sdiff_union_of_subset (hIN_inN B2 hB2)]
      exact union_subset_union hsub Subset.rfl
    rw [hac.subfamily (omit_sub C x) B1 hB1 B2 hB2 hB12]
  have hM'_sub : ∀ X ∈ M', X ⊆ SM := fun X hX i hi => by
    obtain ⟨A, hA, rfl⟩ := mem_image.mp hX
    obtain ⟨hiA, hniIM⟩ := mem_sdiff.mp hi
    exact (mem_union.mp (hM_sub A hA hiA)).resolve_right hniIM
  have hN'_sub : ∀ X ∈ N', X ⊆ SN := fun X hX i hi => by
    obtain ⟨B, hB, rfl⟩ := mem_image.mp hX
    obtain ⟨hiB, hniIN⟩ := mem_sdiff.mp hi
    exact (mem_union.mp (hN_sub B hB hiB)).resolve_right hniIN
  have hM'_vc : M'.vcDim ≤ 1 := vc_iff.mpr fun E hE => by
    have hdisjE : Disjoint E IM := disjoint_left.mpr fun i hiE hiIM => by
      obtain ⟨X, hXM', hEX⟩ := hE.exists_superset
      exact disjoint_left.mp hdisj_SMN (hM'_sub X hXM' (hEX hiE)) (mem_filter.mp hiIM).1
    have hMsh : M.Shatters E := fun S hSE => by
      obtain ⟨X, hXM', hEq⟩ := hE hSE
      obtain ⟨A, hAM, rfl⟩ := mem_image.mp hXM'
      refine ⟨A, hAM, ?_⟩
      rw [← hEq]; ext i; simp only [mem_inter, mem_sdiff]
      exact ⟨fun ⟨hiE, hiA⟩ => ⟨hiE, hiA, fun hiIM => disjoint_left.mp hdisjE hiE hiIM⟩,
        fun ⟨hiE, hiA, _⟩ => ⟨hiE, hiA⟩⟩
    exact hMsh.card_le_vcDim.trans (member_vc_v9 hv x)
  have hN'_vc : N'.vcDim ≤ 1 := vc_iff.mpr fun E hE => by
    have hdisjE : Disjoint E IN := disjoint_left.mpr fun i hiE hiIN => by
      obtain ⟨X, hXN', hEX⟩ := hE.exists_superset
      exact disjoint_left.mp hdisj_SMN (mem_filter.mp hiIN).1 (hN'_sub X hXN' (hEX hiE))
    have hNsh : N.Shatters E := fun S hSE => by
      obtain ⟨X, hXN', hEq⟩ := hE hSE
      obtain ⟨B, hBN, rfl⟩ := mem_image.mp hXN'
      refine ⟨B, hBN, ?_⟩
      rw [← hEq]; ext i; simp only [mem_inter, mem_sdiff]
      exact ⟨fun ⟨hiE, hiB⟩ => ⟨hiE, hiB, fun hiIN => disjoint_left.mp hdisjE hiE hiIN⟩,
        fun ⟨hiE, hiB, _⟩ => ⟨hiE, hiB⟩⟩
    exact hNsh.card_le_vcDim.trans (subfamily_vc hv (omit_sub C x))
  have hM'_ne : ∀ X ∈ M', 1 ≤ X.card := fun X hX => by
    by_contra! h0
    have hXe : X = ∅ := card_eq_zero.mp (by omega)
    obtain ⟨A, hAM, hAe⟩ := mem_image.mp hX
    have hAIM : A = IM := eq_of_subset_of_card_le (sdiff_eq_empty_iff_subset.mp (hAe.trans hXe)) (card_le_card (hIM_inM A hAM))
    obtain ⟨A2, hA2⟩ := card_pos.mp (show 0 < (M.erase A).card by have := card_erase_add_one hAM; omega)
    exact (mem_erase.mp hA2).1 (link_ac hac x A hAM A2 (mem_of_mem_erase hA2) (hAIM.symm ▸ hIM_inM A2 (mem_of_mem_erase hA2))).symm
  have hN'_ne : ∀ X ∈ N', 1 ≤ X.card := fun X hX => by
    by_contra! h0
    have hXe : X = ∅ := card_eq_zero.mp (by omega)
    obtain ⟨B, hBN, hBe⟩ := mem_image.mp hX
    have hBIN : B = IN := eq_of_subset_of_card_le (sdiff_eq_empty_iff_subset.mp (hBe.trans hXe)) (card_le_card (hIN_inN B hBN))
    obtain ⟨B2, hB2⟩ := card_pos.mp (show 0 < (N.erase B).card by have := card_erase_add_one hBN; omega)
    exact (mem_erase.mp hB2).1 (hac.subfamily (omit_sub C x) B hBN B2 (mem_of_mem_erase hB2) (hBIN.symm ▸ hIN_inN B2 (mem_of_mem_erase hB2))).symm
  -- Crucial maximality property: every `z ∈ IM` is a co-leaf (`z ∈ R0`)!
  have hIM_R0 : ∀ z ∈ IM, (C.nonMemberSubfamily z).card = 1 := fun z hzIM => by
    have hzSN := (mem_filter.mp hzIM).1
    have hzW : z ∈ W := mem_of_mem_erase (hunion_eq ▸ mem_union_right _ hzSN)
    obtain ⟨h1, h2⟩ := hpos_MN z hzW
    -- `z` is in ALL `M.card` sets of `C` containing `x`, PLUS at least 1 set in `N` (since `z ∈ shat1 N`)!
    obtain ⟨B0, hB0N, hEq0⟩ := mem_shat1.mp hzSN (Subset.rfl : ({z} : Finset α) ⊆ {z})
    have hzB0 : z ∈ B0 := (mem_inter.mp (hEq0.symm ▸ mem_singleton_self z)).2
    have hMz_gt : M.card < (C.memberSubfamily z).card := by
      have hsub : M.image (insert x) ⊆ C.filter fun X => z ∈ X := fun X hX => by
        obtain ⟨A, hAM, rfl⟩ := mem_image.mp hX
        exact mem_filter.mpr ⟨(mem_memberSubfamily.mp hAM).1, mem_insert_of_mem ((mem_filter.mp hzIM).2 A hAM)⟩
      have hB0_in : B0 ∈ C.filter fun X => z ∈ X := mem_filter.mpr ⟨(mem_nonMemberSubfamily.mp hB0N).1, hzB0⟩
      have hB0_not : B0 ∉ M.image (insert x) := fun h => by
        obtain ⟨A, _, hEq⟩ := mem_image.mp h
        exact (mem_nonMemberSubfamily.mp hB0N).2 (hEq ▸ mem_insert_self x A)
      have hinj : Set.InjOn (insert x) (M : Set (Finset α)) := fun A1 h1 A2 h2 he => by
        rw [← erase_insert (mem_memberSubfamily.mp h1).2, ← erase_insert (mem_memberSubfamily.mp h2).2, he]
      have hcf : (C.filter fun X => z ∈ X).card = (C.memberSubfamily z).card := card_bij (fun X _ => X.erase z)
        (fun X hX => mem_memberSubfamily.mpr ⟨by rw [insert_erase (mem_filter.mp hX).2]; exact (mem_filter.mp hX).1, notMem_erase z X⟩)
        (fun X1 h1 X2 h2 he => by rw [← insert_erase (mem_filter.mp h1).2, ← insert_erase (mem_filter.mp h2).2, he])
        (fun S hS => ⟨insert z S, mem_filter.mpr ⟨(mem_memberSubfamily.mp hS).1, mem_insert_self _ _⟩,
          erase_insert (mem_memberSubfamily.mp hS).2⟩)
      have hc := card_le_card (insert_subset_iff.mpr ⟨hB0_in, hsub⟩)
      rw [card_insert_of_notMem hB0_not, card_image_of_injOn hinj, hcf] at hc; omega
    by_contra hne1
    have hzMid : z ∈ Mid := mem_filter.mpr ⟨hzW, by omega, by omega⟩
    have hmax := hxMax z hzMid
    change (C.memberSubfamily z).card ≤ M.card at hmax
    omega
  -- Helper: four disjoint parts of `shadow 2 C` (`Ex`, `EMN`, `EM`, `EN`)!
  let Ex := (SM ∪ IM).image (fun y => ({x, y} : Finset α))
  let EMN := ((IN ×ˢ SN) ∪ (SM ×ˢ IM)).image (fun p => ({p.1, p.2} : Finset α))
  let EM := (shadow 2 C).filter fun E => E ⊆ SM
  let EN := (shadow 2 C).filter fun E => E ⊆ SN
  have hEx_sub : Ex ⊆ shadow 2 C := fun E hE => by
    obtain ⟨y, hy, rfl⟩ := mem_image.mp hE
    have hyU : y ∈ SM ∪ SN := by
      rcases mem_union.mp hy with h | h
      · exact mem_union_left _ h
      · exact mem_union_right _ (mem_filter.mp h).1
    have hyx : y ≠ x := (mem_erase.mp (hunion_eq ▸ hyU)).1
    rcases mem_union.mp hy with hySM | hyIM
    · obtain ⟨A, hAM, hEq⟩ := mem_shat1.mp hySM (Subset.rfl : ({y} : Finset α) ⊆ {y})
      have hyA : y ∈ A := (mem_inter.mp (hEq.symm ▸ mem_singleton_self y)).2
      exact mem_shadow.mpr ⟨card_pair hyx.symm, insert x A, (mem_memberSubfamily.mp hAM).1,
        insert_subset_iff.mpr ⟨mem_insert_self _ _, singleton_subset_iff.mpr (mem_insert_of_mem hyA)⟩⟩
    · obtain ⟨A, hAM⟩ := card_pos.mp (by omega : 0 < M.card)
      exact mem_shadow.mpr ⟨card_pair hyx.symm, insert x A, (mem_memberSubfamily.mp hAM).1,
        insert_subset_iff.mpr ⟨mem_insert_self _ _, singleton_subset_iff.mpr (mem_insert_of_mem ((mem_filter.mp hyIM).2 A hAM))⟩⟩
  have hEx_card : Ex.card = SM.card + IM.card := by
    have hinj : Set.InjOn (fun y => ({x, y} : Finset α)) ((SM ∪ IM : Finset α) : Set α) := fun y1 h1 y2 _ he => by
      dsimp only at he
      have hy1U : y1 ∈ SM ∪ SN := by
        rcases mem_union.mp h1 with h | h
        · exact mem_union_left _ h
        · exact mem_union_right _ (mem_filter.mp h).1
      have hne : y1 ≠ x := (mem_erase.mp (hunion_eq ▸ hy1U)).1
      have hm : y1 ∈ ({x, y2} : Finset α) := by rw [← he]; exact mem_insert_of_mem (mem_singleton_self _)
      exact mem_singleton.mp ((mem_insert.mp hm).resolve_left hne)
    rw [card_image_of_injOn hinj, card_union_of_disjoint (disjoint_left.mpr fun i h1 h2 => disjoint_left.mp hdisj_SMN h1 (mem_filter.mp h2).1)]
  have hEMN_sub : EMN ⊆ shadow 2 C := fun E hE => by
    obtain ⟨⟨y, z⟩, hp, rfl⟩ := mem_image.mp hE
    rcases mem_union.mp hp with h1 | h2
    · obtain ⟨hyIN, hzSN⟩ := mem_product.mp h1
      have hyz : y ≠ z := fun h => disjoint_left.mp hdisj_SMN (mem_filter.mp hyIN).1 (h ▸ hzSN)
      obtain ⟨B, hBN, hEq⟩ := mem_shat1.mp hzSN (Subset.rfl : ({z} : Finset α) ⊆ {z})
      have hzB : z ∈ B := (mem_inter.mp (hEq.symm ▸ mem_singleton_self z)).2
      exact mem_shadow.mpr ⟨card_pair hyz, B, (mem_nonMemberSubfamily.mp hBN).1,
        insert_subset_iff.mpr ⟨(mem_filter.mp hyIN).2 B hBN, singleton_subset_iff.mpr hzB⟩⟩
    · obtain ⟨hySM, hzIM⟩ := mem_product.mp h2
      have hyz : y ≠ z := fun h => disjoint_left.mp hdisj_SMN hySM (h ▸ (mem_filter.mp hzIM).1)
      obtain ⟨A, hAM, hEq⟩ := mem_shat1.mp hySM (Subset.rfl : ({y} : Finset α) ⊆ {y})
      have hyA : y ∈ A := (mem_inter.mp (hEq.symm ▸ mem_singleton_self y)).2
      exact mem_shadow.mpr ⟨card_pair hyz, insert x A, (mem_memberSubfamily.mp hAM).1,
        insert_subset_iff.mpr ⟨mem_insert_of_mem hyA, singleton_subset_iff.mpr (mem_insert_of_mem ((mem_filter.mp hzIM).2 A hAM))⟩⟩
  have hEMN_card : EMN.card + IN.card * IM.card = IN.card * SN.card + SM.card * IM.card := by
    have hinj : Set.InjOn (fun p : α × α => ({p.1, p.2} : Finset α)) ((((IN ×ˢ SN) ∪ (SM ×ˢ IM)) : Finset (α × α)) : Set (α × α)) := by
      intro p1 hp1 p2 hp2 he; dsimp only at he
      have hp1M : p1.1 ∈ SM := by
        rcases mem_union.mp hp1 with h | h
        · exact (mem_filter.mp (mem_product.mp h).1).1
        · exact (mem_product.mp h).1
      have hp1N : p1.2 ∈ SN := by
        rcases mem_union.mp hp1 with h | h
        · exact (mem_product.mp h).2
        · exact (mem_filter.mp (mem_product.mp h).2).1
      have hp2M : p2.1 ∈ SM := by
        rcases mem_union.mp hp2 with h | h
        · exact (mem_filter.mp (mem_product.mp h).1).1
        · exact (mem_product.mp h).1
      have hp2N : p2.2 ∈ SN := by
        rcases mem_union.mp hp2 with h | h
        · exact (mem_product.mp h).2
        · exact (mem_filter.mp (mem_product.mp h).2).1
      have h1 : p1.1 ∈ ({p2.1, p2.2} : Finset α) := by rw [← he]; exact mem_insert_self _ _
      have he1 : p1.1 = p2.1 := (mem_insert.mp h1).resolve_right fun h => disjoint_left.mp hdisj_SMN hp1M ((mem_singleton.mp h) ▸ hp2N)
      have h2 : p1.2 ∈ ({p2.1, p2.2} : Finset α) := by rw [← he]; exact mem_insert_of_mem (mem_singleton_self _)
      have he2 : p1.2 = p2.2 := mem_singleton.mp ((mem_insert.mp h2).resolve_left fun h => disjoint_left.mp hdisj_SMN (h ▸ hp2M) hp1N)
      exact Prod.ext he1 he2
    have hinter : (IN ×ˢ SN) ∩ (SM ×ˢ IM) = IN ×ˢ IM := by
      ext ⟨y, z⟩; simp only [mem_inter, mem_product]
      exact ⟨fun ⟨⟨hyIN, _⟩, ⟨_, hzIM⟩⟩ => ⟨hyIN, hzIM⟩,
        fun ⟨hyIN, hzIM⟩ => ⟨⟨hyIN, (mem_filter.mp hzIM).1⟩, ⟨(mem_filter.mp hyIN).1, hzIM⟩⟩⟩
    rw [card_image_of_injOn hinj]
    have hu := card_union_add_card_inter (IN ×ˢ SN) (SM ×ˢ IM)
    rw [hinter, card_product, card_product, card_product] at hu; exact hu
  have hdisj_4 : Ex.card + EMN.card + EM.card + EN.card ≤ (shadow 2 C).card := by
    have hd1 : Disjoint Ex EMN := disjoint_left.mpr fun E h1 h2 => by
      obtain ⟨y, _, rfl⟩ := mem_image.mp h1; obtain ⟨⟨a, b⟩, hp, hEq⟩ := mem_image.mp h2
      have hxab : x ∈ ({a, b} : Finset α) := hEq.symm ▸ mem_insert_self _ _
      have haSM : a ∈ SM := by
        rcases mem_union.mp hp with h | h
        · exact (mem_filter.mp (mem_product.mp h).1).1
        · exact (mem_product.mp h).1
      have hbSN : b ∈ SN := by
        rcases mem_union.mp hp with h | h
        · exact (mem_product.mp h).2
        · exact (mem_filter.mp (mem_product.mp h).2).1
      have haW : a ≠ x := (mem_erase.mp (hunion_eq ▸ mem_union_left _ haSM)).1
      have hbW : b ≠ x := (mem_erase.mp (hunion_eq ▸ mem_union_right _ hbSN)).1
      rcases mem_insert.mp hxab with h | h
      · exact haW h.symm
      · exact hbW (mem_singleton.mp h).symm
    have hd2 : Disjoint (Ex ∪ EMN) EM := disjoint_left.mpr fun E h1 h2 => by
      have hEM := (mem_filter.mp h2).2
      rcases mem_union.mp h1 with hEx | hEMN
      · obtain ⟨y, _, rfl⟩ := mem_image.mp hEx
        exact (mem_erase.mp (hunion_eq ▸ mem_union_left _ (hEM (mem_insert_self _ _)))).1 rfl
      · obtain ⟨⟨a, b⟩, hp, rfl⟩ := mem_image.mp hEMN
        have hbSN : b ∈ SN := by
          rcases mem_union.mp hp with h | h
          · exact (mem_product.mp h).2
          · exact (mem_filter.mp (mem_product.mp h).2).1
        exact disjoint_left.mp hdisj_SMN (hEM (mem_insert_of_mem (mem_singleton_self _))) hbSN
    have hd3 : Disjoint ((Ex ∪ EMN) ∪ EM) EN := disjoint_left.mpr fun E h1 h2 => by
      have hEN := (mem_filter.mp h2).2
      rcases mem_union.mp h1 with h12 | hEM
      · rcases mem_union.mp h12 with hEx | hEMN
        · obtain ⟨y, _, rfl⟩ := mem_image.mp hEx
          exact (mem_erase.mp (hunion_eq ▸ mem_union_right _ (hEN (mem_insert_self _ _)))).1 rfl
        · obtain ⟨⟨a, b⟩, hp, rfl⟩ := mem_image.mp hEMN
          have haSM : a ∈ SM := by
            rcases mem_union.mp hp with h | h
            · exact (mem_filter.mp (mem_product.mp h).1).1
            · exact (mem_product.mp h).1
          exact disjoint_left.mp hdisj_SMN haSM (hEN (mem_insert_self _ _))
      · obtain ⟨a, haE⟩ := card_pos.mp (show 0 < E.card by rw [(mem_shadow.mp (mem_filter.mp h2).1).1]; decide)
        exact disjoint_left.mp hdisj_SMN ((mem_filter.mp hEM).2 haE) (hEN haE)
    have hc := card_le_card (union_subset (union_subset (union_subset hEx_sub hEMN_sub)
      (show EM ⊆ shadow 2 C from filter_subset _ _)) (show EN ⊆ shadow 2 C from filter_subset _ _))
    rw [card_union_of_disjoint hd3, card_union_of_disjoint hd2, card_union_of_disjoint hd1] at hc
    exact hc
  -- Helper: `shadow 2 M' ⊆ EM` and `shadow 2 N' ⊆ EN`.
  have hshM'_sub : shadow 2 M' ⊆ EM := fun E hE => by
    obtain ⟨hEc2, X, hXM', hEX⟩ := mem_shadow.mp hE
    obtain ⟨A, hAM, rfl⟩ := mem_image.mp hXM'
    exact mem_filter.mpr ⟨mem_shadow.mpr ⟨hEc2, insert x A, (mem_memberSubfamily.mp hAM).1,
      hEX.trans (sdiff_subset.trans (subset_insert x A))⟩, hEX.trans (hM'_sub _ hXM')⟩
  have hshN'_sub : shadow 2 N' ⊆ EN := fun E hE => by
    obtain ⟨hEc2, X, hXN', hEX⟩ := mem_shadow.mp hE
    obtain ⟨B, hBN, rfl⟩ := mem_image.mp hXN'
    exact mem_filter.mpr ⟨mem_shadow.mpr ⟨hEc2, B, (mem_nonMemberSubfamily.mp hBN).1,
      hEX.trans sdiff_subset⟩, hEX.trans (hN'_sub _ hXN')⟩
  -- Helper: if `3 ≤ N.card` and `z ∈ IM`, then `N.card - 1 ≤ EN.card` (since `z ∈ R0` meets all of `SN.erase z`!).
  have hEN_of_IM : 3 ≤ N.card → ∀ z ∈ IM, N.card - 1 ≤ EN.card := fun hN3 z hzIM => by
    have hzSN := (mem_filter.mp hzIM).1
    have hNz_miss : (N.nonMemberSubfamily z).card = 1 := by
      have heq : N.nonMemberSubfamily z = C.nonMemberSubfamily z := by
        ext B; simp only [mem_nonMemberSubfamily, N]
        constructor
        · rintro ⟨⟨hBC, _⟩, hnzB⟩; exact ⟨hBC, hnzB⟩
        · rintro ⟨hBC, hnzB⟩
          refine ⟨⟨hBC, fun hxB => ?_⟩, hnzB⟩
          have hBe : B.erase x ∈ M := mem_memberSubfamily.mpr ⟨by rwa [insert_erase hxB], notMem_erase x B⟩
          exact hnzB (mem_of_mem_erase ((mem_filter.mp hzIM).2 (B.erase x) hBe))
      rw [heq]; exact hIM_R0 z hzIM
    let Nz := N.memberSubfamily z
    have hNz_card : Nz.card = N.card - 1 := by
      have h : Nz.card + (N.nonMemberSubfamily z).card = N.card := card_memberSubfamily_add_card_nonMemberSubfamily z N
      omega
    have hNz_S1 : shat1 Nz = SN.erase z := eq_of_subset_of_card_le (show shat1 Nz ⊆ SN.erase z from shat1_member_sub_v9 N z) (by
      have h1 := vc1_card_le_shat1 (A := Nz) (link_ac (hac.subfamily (omit_sub C x)) z)
        (member_vc_v9 (subfamily_vc hv (omit_sub C x)) z) (by omega)
      have h2 := card_erase_add_one hzSN
      omega)
    let Ez := (SN.erase z).image (fun w => ({z, w} : Finset α))
    have hEz_sub : Ez ⊆ EN := fun E hE => by
      obtain ⟨w, hw, rfl⟩ := mem_image.mp hE
      have hwS1 : w ∈ shat1 Nz := hNz_S1.symm ▸ hw
      obtain ⟨S, hSNz, hEq⟩ := mem_shat1.mp hwS1 (Subset.rfl : ({w} : Finset α) ⊆ {w})
      have hwS : w ∈ S := (mem_inter.mp (hEq.symm ▸ mem_singleton_self w)).2
      exact mem_filter.mpr ⟨mem_shadow.mpr ⟨card_pair (mem_erase.mp hw).1.symm,
        insert z S, (mem_nonMemberSubfamily.mp (mem_memberSubfamily.mp hSNz).1).1,
        insert_subset_iff.mpr ⟨mem_insert_self _ _, singleton_subset_iff.mpr (mem_insert_of_mem hwS)⟩⟩,
        insert_subset_iff.mpr ⟨hzSN, singleton_subset_iff.mpr (mem_of_mem_erase hw)⟩⟩
    have hinj : Set.InjOn (fun w => ({z, w} : Finset α)) (SN.erase z : Set α) := fun w1 h1 w2 _ he => by
      dsimp only at he
      have hm : w1 ∈ ({z, w2} : Finset α) := by rw [← he]; exact mem_insert_of_mem (mem_singleton_self _)
      exact mem_singleton.mp ((mem_insert.mp hm).resolve_left (mem_erase.mp h1).1)
    have hc := card_le_card hEz_sub
    rw [card_image_of_injOn hinj] at hc
    have := card_erase_add_one hzSN; omega
  -- Step 4: Rule out `IN.card ≤ 1` (`q ≤ 1 → N' = SN^(n-1) → IM.card ≥ n - 1 → |sh2| ≥ 20`).
  have hIN_ge2 : 2 ≤ IN.card := by
    by_contra! hIN1
    have hN'_l1 : Large 1 N' := fun X hX => by
      obtain ⟨B, hBN, rfl⟩ := mem_image.mp hX
      have hB3 := hl B (mem_nonMemberSubfamily.mp hBN).1
      have := card_sdiff_add_card_eq_card (hIN_inN B hBN); omega
    have hN_ge3 : 3 ≤ N.card := by
      by_contra! hlt3
      have hN2' : N'.card = 2 := by omega
      obtain ⟨X1, h1, X2, h2, h12⟩ := one_lt_card.mp (by omega : 1 < N'.card)
      have e1 := eq_of_subset_of_card_le (hN'_sub X1 h1) (by have := hN'_l1 X1 h1; omega)
      have e2 := eq_of_subset_of_card_le (hN'_sub X2 h2) (by have := hN'_l1 X2 h2; omega)
      exact h12 (e1.trans e2.symm)
    have hN'U : usedPoints N' = SN := eq_of_subset_of_card_le (fun i hi => by
      obtain ⟨X, hX, hiX⟩ := mem_used.mp hi; exact hN'_sub X hX hiX) (by
      have := vc1_nonempty_sets_card_le_used N'.card hN'_ac hN'_vc hN'_ne rfl; omega)
    obtain ⟨hN'_eq, hshN'_c⟩ := vc1_card_eq_used_shadow_complete N.card hN_ge3 hN'_ac hN'_vc hN'_l1 hN'_card (by rw [hN'U, hSN_eq])
    rw [hN'U] at hN'_eq
    -- No pair in `SN \ IM` exists (else `N'` gives `11,10,01` and `M` gives `00` → shatters!).
    have hSN_sdiff_le1 : (SN \ IM).card ≤ 1 := by
      by_contra! hge2
      obtain ⟨z1, hz1, z2, hz2, h12⟩ := one_lt_card.mp (by omega : 1 < (SN \ IM).card)
      have hz1SN := (mem_sdiff.mp hz1).1; have hz2SN := (mem_sdiff.mp hz2).1
      obtain ⟨z3, hz3⟩ := card_pos.mp (show 0 < ((SN.erase z1).erase z2).card by
        have := card_erase_add_one hz1SN
        have := card_erase_add_one (mem_erase.mpr ⟨h12.symm, hz2SN⟩); omega)
      have hz3SN := mem_of_mem_erase (mem_of_mem_erase hz3)
      have hz3ne1 := (mem_erase.mp (mem_of_mem_erase hz3)).1; have hz3ne2 := (mem_erase.mp hz3).1
      have hB11 : ∃ B ∈ N, z1 ∈ B ∧ z2 ∈ B := by
        have hX : SN.erase z3 ∈ N' := hN'_eq ▸ mem_powersetCard.mpr ⟨erase_subset _ _, by have := card_erase_add_one hz3SN; omega⟩
        obtain ⟨B, hBN, hEq⟩ := mem_image.mp hX
        exact ⟨B, hBN, (mem_sdiff.mp (hEq.symm ▸ mem_erase.mpr ⟨hz3ne1.symm, hz1SN⟩)).1,
          (mem_sdiff.mp (hEq.symm ▸ mem_erase.mpr ⟨hz3ne2.symm, hz2SN⟩)).1⟩
      have hB10 : ∃ B ∈ N, z1 ∈ B ∧ z2 ∉ B := by
        have hX : SN.erase z2 ∈ N' := hN'_eq ▸ mem_powersetCard.mpr ⟨erase_subset _ _, by have := card_erase_add_one hz2SN; omega⟩
        obtain ⟨B, hBN, hEq⟩ := mem_image.mp hX
        refine ⟨B, hBN, (mem_sdiff.mp (hEq.symm ▸ mem_erase.mpr ⟨h12, hz1SN⟩)).1, fun hz2B => ?_⟩
        have hz2nIN : z2 ∉ IN := fun h => disjoint_left.mp hdisj_SMN (mem_filter.mp h).1 hz2SN
        exact notMem_erase z2 SN (hEq ▸ mem_sdiff.mpr ⟨hz2B, hz2nIN⟩)
      have hB01 : ∃ B ∈ N, z1 ∉ B ∧ z2 ∈ B := by
        have hX : SN.erase z1 ∈ N' := hN'_eq ▸ mem_powersetCard.mpr ⟨erase_subset _ _, by have := card_erase_add_one hz1SN; omega⟩
        obtain ⟨B, hBN, hEq⟩ := mem_image.mp hX
        refine ⟨B, hBN, fun hz1B => ?_, (mem_sdiff.mp (hEq.symm ▸ mem_erase.mpr ⟨h12.symm, hz2SN⟩)).1⟩
        have hz1nIN : z1 ∉ IN := fun h => disjoint_left.mp hdisj_SMN (mem_filter.mp h).1 hz1SN
        exact notMem_erase z1 SN (hEq ▸ mem_sdiff.mpr ⟨hz1B, hz1nIN⟩)
      obtain ⟨A0, hA0M⟩ := card_pos.mp (by omega : 0 < M.card)
      have hnz1A : z1 ∉ insert x A0 := fun h => by
        rcases mem_insert.mp h with rfl | h'
        · exact (mem_erase.mp (hunion_eq ▸ mem_union_right _ hz1SN)).1 rfl
        · exact hSN_constM z1 hz1 A0 hA0M h'
      have hnz2A : z2 ∉ insert x A0 := fun h => by
        rcases mem_insert.mp h with rfl | h'
        · exact (mem_erase.mp (hunion_eq ▸ mem_union_right _ hz2SN)).1 rfl
        · exact hSN_constM z2 hz2 A0 hA0M h'
      have hsh : C.Shatters ({z1, z2} : Finset α) := fun S hS => by
        by_cases h1S : z1 ∈ S <;> by_cases h2S : z2 ∈ S
        · obtain ⟨B, hBN, hb1, hb2⟩ := hB11
          refine ⟨B, (mem_nonMemberSubfamily.mp hBN).1, ?_⟩
          ext i; simp only [mem_inter, mem_insert, mem_singleton]
          exact ⟨fun ⟨h, _⟩ => by rcases h with rfl | rfl; exact h1S; exact h2S,
            fun hiS => by rcases mem_insert.mp (hS hiS) with rfl | h; exact ⟨Or.inl rfl, hb1⟩; exact ⟨Or.inr (mem_singleton.mp h), (mem_singleton.mp h) ▸ hb2⟩⟩
        · obtain ⟨B, hBN, hb1, hb2⟩ := hB10
          refine ⟨B, (mem_nonMemberSubfamily.mp hBN).1, ?_⟩
          ext i; simp only [mem_inter, mem_insert, mem_singleton]
          exact ⟨fun ⟨h, hiB⟩ => by rcases h with rfl | rfl; exact h1S; exact (hb2 hiB).elim,
            fun hiS => by rcases mem_insert.mp (hS hiS) with rfl | h; exact ⟨Or.inl rfl, hb1⟩; exact (h2S ((mem_singleton.mp h) ▸ hiS)).elim⟩
        · obtain ⟨B, hBN, hb1, hb2⟩ := hB01
          refine ⟨B, (mem_nonMemberSubfamily.mp hBN).1, ?_⟩
          ext i; simp only [mem_inter, mem_insert, mem_singleton]
          exact ⟨fun ⟨h, hiB⟩ => by rcases h with rfl | rfl; exact (hb1 hiB).elim; exact h2S,
            fun hiS => by rcases mem_insert.mp (hS hiS) with rfl | h; exact (h1S hiS).elim; exact ⟨Or.inr (mem_singleton.mp h), (mem_singleton.mp h) ▸ hb2⟩⟩
        · refine ⟨insert x A0, (mem_memberSubfamily.mp hA0M).1, ?_⟩
          ext i; simp only [mem_inter, mem_insert, mem_singleton]
          exact ⟨fun ⟨h, hi⟩ => by rcases h with rfl | rfl; exact (hnz1A (mem_insert.mpr hi)).elim; exact (hnz2A (mem_insert.mpr hi)).elim,
            fun hiS => by rcases mem_insert.mp (hS hiS) with rfl | h; exact (h1S hiS).elim; exact (h2S ((mem_singleton.mp h) ▸ hiS)).elim⟩
      have := hsh.card_le_vcDim.trans hv; rw [card_pair h12] at this; omega
    have hIM_ge : N.card - 1 ≤ IM.card := by
      have := card_sdiff_add_card_eq_card (show IM ⊆ SN from filter_subset _ _); omega
    have hEN_ge : N.card.choose 2 ≤ EN.card := hshN'_c ▸ card_le_card hshN'_sub
    have hEMN_ge : M.card * IM.card ≤ EMN.card := by
      have h1 : IN.card * IM.card ≤ IN.card * SN.card := Nat.mul_le_mul_left _ (card_le_card (filter_subset _ _))
      rw [hSM_eq] at hEMN_card
      omega
    have hmul_ge : M.card * (N.card - 1) ≤ M.card * IM.card := Nat.mul_le_mul_left _ hIM_ge
    have h20 : 20 ≤ M.card + (N.card - 1) + M.card * (N.card - 1) + N.card.choose 2 := by
      have hcases : N.card = 3 ∨ N.card = 4 ∨ N.card = 5 ∨ N.card = 6 := by omega
      rcases hcases with h | h | h | h
      · have : M.card = 5 := by omega
        rw [h, this]; decide
      · have : M.card = 4 := by omega
        rw [h, this]; decide
      · have : M.card = 3 := by omega
        rw [h, this]; decide
      · have : M.card = 2 := by omega
        rw [h, this]; decide
    omega
  -- Helper: `M'` avoids triple `(1,0),(0,1),(0,0)` on every pair of `IN` (since `N` supplies `(1,1)`!).
  have hM'_no3 : ∀ y1 ∈ IN, ∀ y2 ∈ IN, y1 ≠ y2 →
      ¬ (∃ X10 ∈ M', ∃ X01 ∈ M', ∃ X00 ∈ M',
          (y1 ∈ X10 ∧ y2 ∉ X10) ∧ (y1 ∉ X01 ∧ y2 ∈ X01) ∧ (y1 ∉ X00 ∧ y2 ∉ X00)) := by
    intro y1 hy1 y2 hy2 h12 ⟨X10, h10, X01, h01, X00, h00, ⟨a1, a2⟩, ⟨b1, b2⟩, ⟨c1, c2⟩⟩
    obtain ⟨A10, hA10, rfl⟩ := mem_image.mp h10
    obtain ⟨A01, hA01, rfl⟩ := mem_image.mp h01
    obtain ⟨A00, hA00, rfl⟩ := mem_image.mp h00
    obtain ⟨B0, hB0N⟩ := card_pos.mp (by omega : 0 < N.card)
    have hy1nIM : y1 ∉ IM := fun h => disjoint_left.mp hdisj_SMN (mem_filter.mp hy1).1 (mem_filter.mp h).1
    have hy2nIM : y2 ∉ IM := fun h => disjoint_left.mp hdisj_SMN (mem_filter.mp hy2).1 (mem_filter.mp h).1
    have hy1nx : y1 ≠ x := (mem_erase.mp (hunion_eq ▸ mem_union_left _ (mem_filter.mp hy1).1)).1
    have hy2nx : y2 ≠ x := (mem_erase.mp (hunion_eq ▸ mem_union_left _ (mem_filter.mp hy2).1)).1
    have hsh : C.Shatters ({y1, y2} : Finset α) := fun S hS => by
      by_cases h1S : y1 ∈ S <;> by_cases h2S : y2 ∈ S
      · refine ⟨B0, (mem_nonMemberSubfamily.mp hB0N).1, ?_⟩
        ext i; simp only [mem_inter, mem_insert, mem_singleton]
        exact ⟨fun ⟨h, _⟩ => by rcases h with rfl | rfl; exact h1S; exact h2S,
          fun hiS => by rcases mem_insert.mp (hS hiS) with rfl | h
                        · exact ⟨Or.inl rfl, (mem_filter.mp hy1).2 B0 hB0N⟩
                        · exact ⟨Or.inr (mem_singleton.mp h), (mem_singleton.mp h) ▸ (mem_filter.mp hy2).2 B0 hB0N⟩⟩
      · refine ⟨insert x A10, (mem_memberSubfamily.mp hA10).1, ?_⟩
        ext i; simp only [mem_inter, mem_insert, mem_singleton]
        exact ⟨fun ⟨h, hi⟩ => by
          rcases h with rfl | rfl; · exact h1S
          · exact (a2 (mem_sdiff.mpr ⟨hi.resolve_left hy2nx, hy2nIM⟩)).elim,
          fun hiS => by rcases mem_insert.mp (hS hiS) with rfl | h
                        · exact ⟨Or.inl rfl, Or.inr (mem_sdiff.mp a1).1⟩
                        · exact (h2S ((mem_singleton.mp h) ▸ hiS)).elim⟩
      · refine ⟨insert x A01, (mem_memberSubfamily.mp hA01).1, ?_⟩
        ext i; simp only [mem_inter, mem_insert, mem_singleton]
        exact ⟨fun ⟨h, hi⟩ => by
          rcases h with rfl | rfl
          · exact (b1 (mem_sdiff.mpr ⟨hi.resolve_left hy1nx, hy1nIM⟩)).elim
          · exact h2S,
          fun hiS => by rcases mem_insert.mp (hS hiS) with rfl | h
                        · exact (h1S hiS).elim
                        · exact ⟨Or.inr (mem_singleton.mp h), Or.inr ((mem_singleton.mp h) ▸ (mem_sdiff.mp b2).1)⟩⟩
      · refine ⟨insert x A00, (mem_memberSubfamily.mp hA00).1, ?_⟩
        ext i; simp only [mem_inter, mem_insert, mem_singleton]
        exact ⟨fun ⟨h, hi⟩ => by
          rcases h with rfl | rfl
          · exact (c1 (mem_sdiff.mpr ⟨hi.resolve_left hy1nx, hy1nIM⟩)).elim
          · exact (c2 (mem_sdiff.mpr ⟨hi.resolve_left hy2nx, hy2nIM⟩)).elim,
          fun hiS => by rcases mem_insert.mp (hS hiS) with rfl | h
                        · exact (h1S hiS).elim
                        · exact (h2S ((mem_singleton.mp h) ▸ hiS)).elim⟩
    have := hsh.card_le_vcDim.trans hv; rw [card_pair h12] at this; omega
  -- Step 5: Rule out `1 ≤ IM.card` (`p ≥ 1`).
  have hIM_zero : IM.card = 0 := by
    by_contra hne0
    obtain ⟨z0, hz0IM⟩ := card_pos.mp (by omega : 0 < IM.card)
    have hIM_le_SN : IM.card ≤ SN.card := card_le_card (filter_subset _ _)
    have hIN_le_SM : IN.card ≤ SM.card := card_le_card (filter_subset _ _)
    have hEMN_lb : 2 * N.card + M.card - 2 ≤ EMN.card := by
      have h1 : 2 * (N.card - IM.card) ≤ IN.card * (N.card - IM.card) := Nat.mul_le_mul_right _ hIN_ge2
      have h2 : M.card - 2 ≤ (M.card - 2) * IM.card := Nat.le_mul_of_pos_right _ (by omega)
      have h3 : IN.card * (N.card - IM.card) + IN.card * IM.card = IN.card * N.card := by
        rw [← Nat.mul_add, Nat.sub_add_cancel (by omega)]
      have h4 : 2 * (N.card - IM.card) + 2 * IM.card = 2 * N.card := by
        rw [← Nat.mul_add, Nat.sub_add_cancel (by omega)]
      have h5 : (M.card - 2) * IM.card + 2 * IM.card = M.card * IM.card := by
        rw [← Nat.add_mul, Nat.sub_add_cancel (by omega)]
      rw [hSM_eq, hSN_eq] at hEMN_card
      omega
    by_cases hM2' : M.card = 2
    · -- `m = 2, n = 6, q = 2, p ≥ 1`: `Ex ≥ 3, EMN ≥ 12, EM ≥ 1 (IN^2), EN ≥ 5` → `≥ 21 > 19`!
      have hIN2 : IN.card = 2 := by omega
      have hEM1 : 1 ≤ EM.card := by
        obtain ⟨y1, y2, h12, hEq⟩ := card_eq_two.mp hIN2
        obtain ⟨B0, hB0N⟩ := card_pos.mp (by omega : 0 < N.card)
        have hmem : ({y1, y2} : Finset α) ∈ EM := mem_filter.mpr
          ⟨mem_shadow.mpr ⟨card_pair h12, B0, (mem_nonMemberSubfamily.mp hB0N).1, hEq ▸ hIN_inN B0 hB0N⟩,
            hEq ▸ filter_subset _ _⟩
        exact card_pos.mpr ⟨{y1, y2}, hmem⟩
      have hEN5 := hEN_of_IM (by omega) z0 hz0IM
      omega
    · -- `3 ≤ m ≤ 6, p ≥ 1, q ≥ 2`: `M' = SM^(m-1)` gives `EM ≥ C(m, 2)`!
      have hM3 : 3 ≤ M.card := by omega
      obtain ⟨_, hshM'_eq⟩ := vc1_large0_avoid_triple_forces_complete hM'_ac hM'_vc hM'_sub hM'_ne
        (by omega) (by omega) (filter_subset _ _) hIN_ge2 hM'_no3
      have hEM_ge : M.card.choose 2 ≤ EM.card := by
        have := card_le_card hshM'_sub; rw [hshM'_eq, card_powersetCard, hSM_eq] at this; exact this
      by_cases hM3' : M.card = 3
      · have hEN4 := hEN_of_IM (by omega) z0 hz0IM
        have hch3 : Nat.choose 3 2 = 3 := by decide
        rw [hM3', hch3] at hEM_ge; omega
      · have hEM6 : 6 ≤ EM.card := (show 6 = Nat.choose 4 2 by decide).trans_le
          ((Nat.choose_le_choose 2 (by omega)).trans hEM_ge)
        omega
  -- Step 6: `IM = ∅` (`p = 0`) forces `m = 3, n = 5, q = 2`, `N' = SN.powersetCard 1`, and exact 16-edge shadow!
  have hIM_emp : IM = ∅ := card_eq_zero.mp hIM_zero
  have hM_l1 : Large 1 M' := fun X hX => by
    obtain ⟨A, hAM, rfl⟩ := mem_image.mp hX
    have hA3 := hl (insert x A) (mem_memberSubfamily.mp hAM).1
    rw [card_insert_of_notMem (mem_memberSubfamily.mp hAM).2] at hA3
    rw [hIM_emp, sdiff_empty]; omega
  have hM3 : 3 ≤ M.card := by
    by_contra! hlt3
    obtain ⟨X1, h1, X2, h2, h12⟩ := one_lt_card.mp (by omega : 1 < M'.card)
    have e1 := eq_of_subset_of_card_le (hM'_sub X1 h1) (by have := hM_l1 X1 h1; omega)
    have e2 := eq_of_subset_of_card_le (hM'_sub X2 h2) (by have := hM_l1 X2 h2; omega)
    exact h12 (e1.trans e2.symm)
  obtain ⟨hM'_eq, hshM'_eq⟩ := vc1_large0_avoid_triple_forces_complete hM'_ac hM'_vc hM'_sub hM'_ne
    (by omega) (by omega) (filter_subset _ _) hIN_ge2 hM'_no3
  -- `SM \ IN` has size `≤ 1` (else `M'` gives `11,10,01` and `N` gives `00` → shatters!).
  have hSM_sdiff_le1 : (SM \ IN).card ≤ 1 := by
    by_contra! hge2
    obtain ⟨y1, hy1, y2, hy2, h12⟩ := one_lt_card.mp (by omega : 1 < (SM \ IN).card)
    have hy1SM := (mem_sdiff.mp hy1).1; have hy2SM := (mem_sdiff.mp hy2).1
    obtain ⟨y3, hy3⟩ := card_pos.mp (show 0 < ((SM.erase y1).erase y2).card by
      have := card_erase_add_one hy1SM
      have := card_erase_add_one (mem_erase.mpr ⟨h12.symm, hy2SM⟩); omega)
    have hy3SM := mem_of_mem_erase (mem_of_mem_erase hy3)
    have hy3ne1 := (mem_erase.mp (mem_of_mem_erase hy3)).1; have hy3ne2 := (mem_erase.mp hy3).1
    have hy1nx : y1 ≠ x := (mem_erase.mp (hunion_eq ▸ mem_union_left _ hy1SM)).1
    have hy2nx : y2 ≠ x := (mem_erase.mp (hunion_eq ▸ mem_union_left _ hy2SM)).1
    have hA_of_M' : ∀ X ∈ M', insert x X ∈ C := fun X hX => by
      obtain ⟨A, hAM, rfl⟩ := mem_image.mp hX; rw [hIM_emp, sdiff_empty]; exact (mem_memberSubfamily.mp hAM).1
    have hA11 : insert x (SM.erase y3) ∈ C := hA_of_M' _ (hM'_eq ▸ mem_powersetCard.mpr ⟨erase_subset _ _, by have := card_erase_add_one hy3SM; omega⟩)
    have hA10 : insert x (SM.erase y2) ∈ C := hA_of_M' _ (hM'_eq ▸ mem_powersetCard.mpr ⟨erase_subset _ _, by have := card_erase_add_one hy2SM; omega⟩)
    have hA01 : insert x (SM.erase y1) ∈ C := hA_of_M' _ (hM'_eq ▸ mem_powersetCard.mpr ⟨erase_subset _ _, by have := card_erase_add_one hy1SM; omega⟩)
    obtain ⟨B0, hB0N⟩ := card_pos.mp (by omega : 0 < N.card)
    have hsh : C.Shatters ({y1, y2} : Finset α) := fun S hS => by
      by_cases h1S : y1 ∈ S <;> by_cases h2S : y2 ∈ S
      · refine ⟨insert x (SM.erase y3), hA11, ?_⟩
        ext i; simp only [mem_inter, mem_insert, mem_singleton]
        exact ⟨fun ⟨h, _⟩ => by rcases h with rfl | rfl; exact h1S; exact h2S,
          fun hiS => by rcases mem_insert.mp (hS hiS) with rfl | h
                        · exact ⟨Or.inl rfl, Or.inr (mem_erase.mpr ⟨hy3ne1.symm, hy1SM⟩)⟩
                        · exact ⟨Or.inr (mem_singleton.mp h), Or.inr ((mem_singleton.mp h) ▸ mem_erase.mpr ⟨hy3ne2.symm, hy2SM⟩)⟩⟩
      · refine ⟨insert x (SM.erase y2), hA10, ?_⟩
        ext i; simp only [mem_inter, mem_insert, mem_singleton]
        exact ⟨fun ⟨h, hi⟩ => by
          rcases h with rfl | rfl; · exact h1S
          · exact (notMem_erase _ SM (hi.resolve_left hy2nx)).elim,
          fun hiS => by rcases mem_insert.mp (hS hiS) with rfl | h
                        · exact ⟨Or.inl rfl, Or.inr (mem_erase.mpr ⟨h12, hy1SM⟩)⟩
                        · exact (h2S ((mem_singleton.mp h) ▸ hiS)).elim⟩
      · refine ⟨insert x (SM.erase y1), hA01, ?_⟩
        ext i; simp only [mem_inter, mem_insert, mem_singleton]
        exact ⟨fun ⟨h, hi⟩ => by
          rcases h with rfl | rfl
          · exact (notMem_erase _ SM (hi.resolve_left hy1nx)).elim
          · exact h2S,
          fun hiS => by rcases mem_insert.mp (hS hiS) with rfl | h
                        · exact (h1S hiS).elim
                        · exact ⟨Or.inr (mem_singleton.mp h), Or.inr ((mem_singleton.mp h) ▸ mem_erase.mpr ⟨h12.symm, hy2SM⟩)⟩⟩
      · refine ⟨B0, (mem_nonMemberSubfamily.mp hB0N).1, ?_⟩
        ext i; simp only [mem_inter, mem_insert, mem_singleton]
        exact ⟨fun ⟨h, hi⟩ => by
          rcases h with rfl | rfl
          · exact (hSM_constN _ hy1 B0 hB0N hi).elim
          · exact (hSM_constN _ hy2 B0 hB0N hi).elim,
          fun hiS => by rcases mem_insert.mp (hS hiS) with rfl | h
                        · exact (h1S hiS).elim
                        · exact (h2S ((mem_singleton.mp h) ▸ hiS)).elim⟩
    have := hsh.card_le_vcDim.trans hv; rw [card_pair h12] at this; omega
  have hIN_ge_m1 : M.card - 1 ≤ IN.card := by
    have := card_sdiff_add_card_eq_card (show IN ⊆ SM from filter_subset _ _); omega
  have hEM_ge : M.card.choose 2 ≤ EM.card := by
    have := card_le_card hshM'_sub; rw [hshM'_eq, card_powersetCard, hSM_eq] at this; exact this
  have hEMN_eq : EMN.card = IN.card * N.card := by rw [hIM_zero, mul_zero, mul_zero, add_zero, add_zero, hSN_eq] at hEMN_card; exact hEMN_card
  have hM3_eq : M.card = 3 := by
    by_contra hne3
    have h4 : M.card = 4 ∨ M.card = 5 ∨ M.card = 6 := by omega
    have hlb : (M.card - 1) * N.card ≤ IN.card * N.card := Nat.mul_le_mul_right _ hIN_ge_m1
    rcases h4 with h | h | h
    · have hN4 : N.card = 4 := by omega
      have hch : Nat.choose 4 2 = 6 := by decide
      rw [h, hch] at hEM_ge; rw [h, hN4] at hlb; rw [hN4] at hEMN_eq; omega
    · have hN3 : N.card = 3 := by omega
      have hch : Nat.choose 5 2 = 10 := by decide
      rw [h, hch] at hEM_ge; rw [h, hN3] at hlb; rw [hN3] at hEMN_eq; omega
    · have hN2 : N.card = 2 := by omega
      have hch : Nat.choose 6 2 = 15 := by decide
      rw [h, hch] at hEM_ge; rw [h, hN2] at hlb; rw [hN2] at hEMN_eq; omega
  have hN5_eq : N.card = 5 := by omega
  have hIN2_eq : IN.card = 2 := by
    by_contra hne2
    have h3 : 3 ≤ IN.card := by omega
    have hlb : 3 * 5 ≤ IN.card * 5 := Nat.mul_le_mul_right _ h3
    have hch : Nat.choose 3 2 = 3 := by decide
    rw [hM3_eq, hch] at hEM_ge; rw [hN5_eq] at hEMN_eq; omega
  -- `insert ∅ N'` has `vcDim ≤ 1` (since `M` is disjoint from `SN`, providing `∅` on `SN`!), so `N' = SN.powersetCard 1`!
  have hN'_ins_vc : (insert (∅ : Finset α) N').vcDim ≤ 1 := vc_iff.mpr fun E hE => by
    by_contra! hge2
    have hESN : E ⊆ SN := fun i hi => by
      obtain ⟨X, hX, hEX⟩ := hE.exists_superset
      rcases mem_insert.mp hX with rfl | hXN'
      · exact (notMem_empty i (hEX hi)).elim
      · exact hN'_sub X hXN' (hEX hi)
    have hdisjE : Disjoint E IN := disjoint_left.mpr fun i hiE hiIN =>
      disjoint_left.mp hdisj_SMN (mem_filter.mp hiIN).1 (hESN hiE)
    obtain ⟨A0, hA0M⟩ := card_pos.mp (by omega : 0 < M.card)
    have hCsh : C.Shatters E := fun S hSE => by
      obtain ⟨X, hX, hEq⟩ := hE hSE
      rcases mem_insert.mp hX with rfl | hXN'
      · refine ⟨insert x A0, (mem_memberSubfamily.mp hA0M).1, ?_⟩
        rw [← hEq, inter_empty]; ext i; simp only [mem_inter, mem_insert, notMem_empty, iff_false, not_and]
        intro hiE hi
        rcases hi with rfl | hiA0
        · exact (mem_erase.mp (hunion_eq ▸ mem_union_right _ (hESN hiE))).1 rfl
        · exact hSN_constM i (mem_sdiff.mpr ⟨hESN hiE, by rw [hIM_emp]; exact notMem_empty i⟩) A0 hA0M hiA0
      · obtain ⟨B, hBN, rfl⟩ := mem_image.mp hXN'
        refine ⟨B, (mem_nonMemberSubfamily.mp hBN).1, ?_⟩
        rw [← hEq]; ext i; simp only [mem_inter, mem_sdiff]
        exact ⟨fun ⟨hiE, hiB⟩ => ⟨hiE, hiB, fun hiIN => disjoint_left.mp hdisjE hiE hiIN⟩,
          fun ⟨hiE, hiB, _⟩ => ⟨hiE, hiB⟩⟩
    have := hCsh.card_le_vcDim.trans hv; omega
  have hN'_singletons : N' = SN.powersetCard 1 :=
    vc1_empty_antichain_eq_singletons hN'_ac hN'_ins_vc hN'_sub hN'_ne (by omega)
  -- Assemble the partition `H2 := IN`, `M2 := insert x (SM \ IN)`, `L5 := SN`!
  let H2 := IN
  let M2 := insert x (SM \ IN)
  let L5 := SN
  have hxnSM : x ∉ SM := fun h => (mem_erase.mp (hunion_eq ▸ mem_union_left _ h)).1 rfl
  have hxnSN : x ∉ SN := fun h => (mem_erase.mp (hunion_eq ▸ mem_union_right _ h)).1 rfl
  have hSMsdiff1 : (SM \ IN).card = 1 := by
    have := card_sdiff_add_card_eq_card (show IN ⊆ SM from filter_subset _ _); omega
  have hM2_c : M2.card = 2 := by
    rw [card_insert_of_notMem (fun h => hxnSM (mem_sdiff.mp h).1), hSMsdiff1]
  have hd_HM : Disjoint H2 M2 := disjoint_left.mpr fun i h1 h2 => by
    rcases mem_insert.mp h2 with rfl | h2'
    · exact hxnSM (mem_filter.mp h1).1
    · exact (mem_sdiff.mp h2').2 h1
  have hd_HL : Disjoint H2 L5 := disjoint_left.mpr fun i h1 h2 => disjoint_left.mp hdisj_SMN (mem_filter.mp h1).1 h2
  have hd_ML : Disjoint M2 L5 := disjoint_left.mpr fun i h1 h2 => by
    rcases mem_insert.mp h1 with rfl | h1'
    · exact hxnSN h2
    · exact disjoint_left.mp hdisj_SMN (mem_sdiff.mp h1').1 h2
  have hHM_eq : H2 ∪ M2 = insert x SM := by
    ext i; simp only [H2, M2, mem_union, mem_insert, mem_sdiff]
    constructor
    · rintro (hiIN | rfl | ⟨hiSM, _⟩)
      · exact Or.inr (mem_filter.mp hiIN).1
      · exact Or.inl rfl
      · exact Or.inr hiSM
    · rintro (rfl | hiSM)
      · exact Or.inr (Or.inl rfl)
      · by_cases hiIN : i ∈ IN
        · exact Or.inl hiIN
        · exact Or.inr (Or.inr ⟨hiSM, hiIN⟩)
  have hpartW : H2 ∪ M2 ∪ L5 = W := by
    rw [hHM_eq, show L5 = SN from rfl, insert_union, hunion_eq, insert_erase hxW]

  have hsh_struct : ∀ E ∈ shadow 2 C, E ⊆ H2 ∪ M2 ∨ (∃ h ∈ H2, ∃ l ∈ L5, E = {h, l}) := by
    intro E hE
    obtain ⟨hEc2, X, hXC, hEX⟩ := mem_shadow.mp hE
    by_cases hxX : x ∈ X
    · left
      have hAe : X.erase x ∈ M := mem_memberSubfamily.mpr ⟨by rwa [insert_erase hxX], notMem_erase x X⟩
      have hXsub : X ⊆ insert x SM := fun i hi => by
        by_cases hix : i = x; · exact hix ▸ mem_insert_self _ _
        · have hiM := hM_sub (X.erase x) hAe (mem_erase.mpr ⟨hix, hi⟩)
          rw [hIM_emp, union_empty] at hiM; exact mem_insert_of_mem hiM
      exact hEX.trans (hHM_eq.symm ▸ hXsub)
    · have hXN : X ∈ N := mem_nonMemberSubfamily.mpr ⟨hXC, hxX⟩
      have hXs : X \ IN ∈ SN.powersetCard 1 := hN'_singletons ▸ mem_image.mpr ⟨X, hXN, rfl⟩
      obtain ⟨l, hlEq⟩ := card_eq_one.mp (mem_powersetCard.mp hXs).2
      have hlL5 : l ∈ L5 := (mem_powersetCard.mp hXs).1 (hlEq ▸ mem_singleton_self l)
      have hXeq : X = insert l H2 := by
        rw [← sdiff_union_of_subset (hIN_inN X hXN), hlEq, singleton_union]
      by_cases hlE : l ∈ E
      · right
        obtain ⟨h, hhEq⟩ := card_eq_one.mp (show (E.erase l).card = 1 by have := card_erase_add_one hlE; omega)
        have hhmem : h ∈ E.erase l := hhEq ▸ mem_singleton_self h
        have hhH2 : h ∈ H2 := (mem_insert.mp (hXeq ▸ hEX (mem_of_mem_erase hhmem))).resolve_left (mem_erase.mp hhmem).1
        refine ⟨h, hhH2, l, hlL5, ?_⟩
        rw [← insert_erase hlE, hhEq, Finset.pair_comm]
      · left
        intro i hiE
        have hiX := hEX hiE
        rw [hXeq] at hiX
        exact mem_union_left _ ((mem_insert.mp hiX).resolve_left fun h => hlE (h ▸ hiE))
  have hsh_card16 : (shadow 2 C).card = 16 := by
    have hlb : 16 ≤ (shadow 2 C).card := by
      have hch3 : Nat.choose 3 2 = 3 := by decide
      rw [hM3_eq, hch3] at hEM_ge
      rw [hN5_eq, hIN2_eq] at hEMN_eq
      rw [hSM_eq, hM3_eq, hIM_zero] at hEx_card
      omega
    have hub : (shadow 2 C).card ≤ 16 := by
      have hsub : shadow 2 C ⊆ (H2 ∪ M2).powersetCard 2 ∪ (H2 ×ˢ L5).image (fun p => ({p.1, p.2} : Finset α)) := fun E hE => by
        rcases hsh_struct E hE with h1 | ⟨h, hh, l, hl, rfl⟩
        · exact mem_union_left _ (mem_powersetCard.mpr ⟨h1, (mem_shadow.mp hE).1⟩)
        · exact mem_union_right _ (mem_image.mpr ⟨(h, l), mem_product.mpr ⟨hh, hl⟩, rfl⟩)
      have hc := card_le_card hsub
      have hc1 := card_union_le ((H2 ∪ M2).powersetCard 2) ((H2 ×ˢ L5).image (fun p => ({p.1, p.2} : Finset α)))
      have hc2 : ((H2 ∪ M2).powersetCard 2).card = 6 := by
        rw [card_powersetCard, card_union_of_disjoint hd_HM, hIN2_eq, hM2_c]; decide
      have hc3 : ((H2 ×ˢ L5).image (fun p => ({p.1, p.2} : Finset α))).card ≤ 10 :=
        card_image_le.trans (by rw [card_product, hIN2_eq, hSN_eq, hN5_eq])
      omega
    omega
  exact ⟨H2, M2, L5, hIN2_eq, hM2_c, hSN_eq.trans hN5_eq, hd_HM, hd_HL, hd_ML, hpartW, hsh_card16, hsh_struct⟩

set_option maxHeartbeats 1600000 in
/-- **Unified degree and clique bounds for `(8, 0)` on 9 points**:
given `C` VC-1, `Large 2`, `|C| = 8`, `|W| = 9`, and `shadow 2 C ⊆ H ⊆ W.powersetCard 2`:
- `H.card = 16 → d3(H) ≤ 4 ∧ ¬ (∃ V ⊆ W, V.card = 5 ∧ V.powersetCard 2 ⊆ H)`,
- `H.card = 17 → d3(H) ≤ 6 ∧ d4(H) ≤ 4`,
- `H.card = 18 → d4(H) ≤ 5`,
- `H.card = 19 → ¬ (∃ V ⊆ W, V.card = 6 ∧ V.powersetCard 2 ⊆ H)`. -/
theorem vc1_eight_nine_deg_bounds [Fintype α] {C : Finset (Finset α)} {W : Finset α}
    (hac : IsAC C) (hv : C.vcDim ≤ 1) (hl : Large 2 C)
    (hCW : usedPoints C ⊆ W) (hW9 : W.card = 9) (hC8 : C.card = 8)
    {H : Finset (Finset α)} (hCH : shadow 2 C ⊆ H) (hHW : H ⊆ W.powersetCard 2) :
    (H.card = 16 →
      (W.filter fun x => 3 ≤ (H.filter fun E => x ∈ E).card).card ≤ 4 ∧
      ¬ (∃ V ⊆ W, V.card = 5 ∧ V.powersetCard 2 ⊆ H)) ∧
    (H.card = 17 →
      (W.filter fun x => 3 ≤ (H.filter fun E => x ∈ E).card).card ≤ 6 ∧
      (W.filter fun x => 4 ≤ (H.filter fun E => x ∈ E).card).card ≤ 4) ∧
    (H.card = 18 →
      (W.filter fun x => 4 ≤ (H.filter fun E => x ∈ E).card).card ≤ 5) ∧
    (H.card = 19 →
      ¬ (∃ V ⊆ W, V.card = 6 ∧ V.powersetCard 2 ⊆ H)) := by
  have hprep : H.card ≤ 19 →
      ∃ H2 M2 L5 : Finset α,
        H2.card = 2 ∧ M2.card = 2 ∧ L5.card = 5 ∧
        Disjoint H2 M2 ∧ Disjoint H2 L5 ∧ Disjoint M2 L5 ∧
        H2 ∪ M2 ∪ L5 = W ∧
        (shadow 2 C).card = 16 ∧
        (∀ x ∈ L5, ((shadow 2 C).filter fun E => x ∈ E).card ≤ 2) ∧
        (∀ x ∈ M2, ((shadow 2 C).filter fun E => x ∈ E).card ≤ 3) ∧
        (∀ E ∈ shadow 2 C, E ⊆ H2 ∪ M2 ∨ (∃ h ∈ H2, ∃ l ∈ L5, E = {h, l})) := fun hH19 => by
    obtain ⟨H2, M2, L5, hH2c, hM2c, hL5c, hdHM, hdHL, hdML, hpartW, hsh16, hstruct⟩ :=
      vc1_eight_nine_struct hac hv hl hCW hW9 hC8 ((card_le_card hCH).trans hH19)
    have hdegL : ∀ x ∈ L5, ((shadow 2 C).filter fun E => x ∈ E).card ≤ 2 := fun x hxL => by
      have hsub : (shadow 2 C).filter (fun E => x ∈ E) ⊆ H2.image (fun h => ({h, x} : Finset α)) := fun E hE => by
        obtain ⟨hEsh, hxE⟩ := mem_filter.mp hE
        rcases hstruct E hEsh with h1 | ⟨h, hhH2, l, hlL5, rfl⟩
        · exact (disjoint_left.mp (disjoint_union_left.mpr ⟨hdHL, hdML⟩) (h1 hxE) hxL).elim
        · have hxl : l = x := (mem_insert.mp hxE).resolve_left (fun he => disjoint_left.mp hdHL (he ▸ hhH2) hxL) |> mem_singleton.mp |> Eq.symm
          exact mem_image.mpr ⟨h, hhH2, by rw [hxl]⟩
      exact (card_le_card hsub).trans (card_image_le.trans (by omega))
    have hdegM : ∀ x ∈ M2, ((shadow 2 C).filter fun E => x ∈ E).card ≤ 3 := fun x hxM => by
      have hsub : (shadow 2 C).filter (fun E => x ∈ E) ⊆ ((H2 ∪ M2).erase x).image (fun y => ({x, y} : Finset α)) := fun E hE => by
        obtain ⟨hEsh, hxE⟩ := mem_filter.mp hE
        rcases hstruct E hEsh with h1 | ⟨h, hhH2, l, hlL5, rfl⟩
        · obtain ⟨y, hyEq⟩ := card_eq_one.mp (show (E.erase x).card = 1 by
            have := card_erase_add_one hxE; have := (mem_shadow.mp hEsh).1; omega)
          have hy := hyEq ▸ mem_singleton_self y
          refine mem_image.mpr ⟨y, mem_erase.mpr ⟨(mem_erase.mp hy).1, h1 (mem_of_mem_erase hy)⟩, ?_⟩
          rw [← insert_erase hxE, hyEq]
        · rcases mem_insert.mp hxE with rfl | h2
          · exact (disjoint_left.mp hdHM hhH2 hxM).elim
          · exact (disjoint_left.mp hdML hxM ((mem_singleton.mp h2) ▸ hlL5)).elim
      have hc := card_le_card hsub
      have hc2 : ((H2 ∪ M2).erase x).card = 3 := by
        have := card_erase_add_one (mem_union_right H2 hxM)
        rw [card_union_of_disjoint hdHM, hH2c, hM2c] at this; omega
      exact hc.trans (card_image_le.trans (by omega))
    exact ⟨H2, M2, L5, hH2c, hM2c, hL5c, hdHM, hdHL, hdML, hpartW, hsh16, hdegL, hdegM, hstruct⟩
  -- Extra edges `Hex := H \ shadow 2 C` satisfy `∑ x ∈ W, deg_{Hex}(x) = 2 * Hex.card`!
  have hsum_ex : ∀ {Hex : Finset (Finset α)}, Hex ⊆ W.powersetCard 2 →
      ∑ x ∈ W, (Hex.filter fun E => x ∈ E).card = 2 * Hex.card := fun {Hex} hHexW => by
    calc ∑ x ∈ W, (Hex.filter fun E => x ∈ E).card
        = ∑ E ∈ Hex, (W.filter fun x => x ∈ E).card := by simp_rw [card_filter]; exact sum_comm
      _ = ∑ E ∈ Hex, 2 := sum_congr rfl fun E hE => by
            have heq : W.filter (fun x => x ∈ E) = E := by
              ext x; simp only [mem_filter, and_iff_right_iff_imp]; exact fun hx => (mem_powersetCard.mp (hHexW hE)).1 hx
            rw [heq]; exact (mem_powersetCard.mp (hHexW hE)).2
      _ = 2 * Hex.card := by rw [sum_const, smul_eq_mul, mul_comm]
  have hdeg_split : ∀ x : α, (H.filter fun E => x ∈ E).card =
      ((shadow 2 C).filter fun E => x ∈ E).card + ((H \ shadow 2 C).filter fun E => x ∈ E).card := fun x => by
    have hu : (H.filter fun E => x ∈ E) = ((shadow 2 C).filter fun E => x ∈ E) ∪ ((H \ shadow 2 C).filter fun E => x ∈ E) := by
      ext E; simp only [mem_filter, mem_union, mem_sdiff]
      exact ⟨fun ⟨hH, hx⟩ => if hs : E ∈ shadow 2 C then Or.inl ⟨hs, hx⟩ else Or.inr ⟨⟨hH, hs⟩, hx⟩,
        fun h => h.elim (fun ⟨hs, hx⟩ => ⟨hCH hs, hx⟩) (fun ⟨⟨hH, _⟩, hx⟩ => ⟨hH, hx⟩)⟩
    have hd : Disjoint ((shadow 2 C).filter fun E => x ∈ E) ((H \ shadow 2 C).filter fun E => x ∈ E) :=
      disjoint_left.mpr fun E h1 h2 => (mem_sdiff.mp (mem_filter.mp h2).1).2 (mem_filter.mp h1).1
    rw [hu, card_union_of_disjoint hd]
  refine ⟨fun h16 => ?_, fun h17 => ?_, fun h18 => ?_, fun h19 => ?_⟩
  · obtain ⟨H2, M2, L5, hH2c, hM2c, hL5c, hdHM, hdHL, hdML, hpartW, hsh16, hdegL, hdegM, _⟩ := hprep (by omega)
    have hHeq : H = shadow 2 C := (eq_of_subset_of_card_le hCH (by omega)).symm
    have hd3 : (W.filter fun x => 3 ≤ (H.filter fun E => x ∈ E).card).card ≤ 4 := by
      have hsub : W.filter (fun x => 3 ≤ (H.filter fun E => x ∈ E).card) ⊆ H2 ∪ M2 := fun x hx => by
        obtain ⟨hxW, h3⟩ := mem_filter.mp hx
        rcases mem_union.mp (hpartW.symm ▸ hxW) with hHM | hxL
        · exact hHM
        · have := hdegL x hxL; rw [hHeq] at h3; omega
      exact (card_le_card hsub).trans (by rw [card_union_of_disjoint hdHM]; omega)
    refine ⟨hd3, ?_⟩
    rintro ⟨V, hVW, hV5, hK5⟩
    have hVsub : V ⊆ W.filter fun x => 3 ≤ (H.filter fun E => x ∈ E).card := fun x hxV => by
      refine mem_filter.mpr ⟨hVW hxV, ?_⟩
      have h4 : 4 ≤ (H.filter fun E => x ∈ E).card := by
        let Ex := (V.erase x).image (fun y => ({x, y} : Finset α))
        have hsub : Ex ⊆ H.filter fun E => x ∈ E := fun E hE => by
          obtain ⟨y, hy, rfl⟩ := mem_image.mp hE
          exact mem_filter.mpr ⟨hK5 (mem_powersetCard.mpr ⟨insert_subset_iff.mpr ⟨hxV, singleton_subset_iff.mpr (mem_of_mem_erase hy)⟩,
            card_pair (mem_erase.mp hy).1.symm⟩), mem_insert_self _ _⟩
        have hinj : Set.InjOn (fun y => ({x, y} : Finset α)) (V.erase x : Set α) := fun y1 h1 y2 _ he => by
          dsimp only at he
          have hm : y1 ∈ ({x, y2} : Finset α) := by rw [← he]; exact mem_insert_of_mem (mem_singleton_self _)
          exact mem_singleton.mp ((mem_insert.mp hm).resolve_left (mem_erase.mp h1).1)
        have hc := card_le_card hsub; rw [card_image_of_injOn hinj] at hc
        have := card_erase_add_one hxV; omega
      omega
    have := card_le_card hVsub; omega
  · obtain ⟨H2, M2, L5, hH2c, hM2c, hL5c, hdHM, hdHL, hdML, hpartW, hsh16, hdegL, hdegM, _⟩ := hprep (by omega)
    let Hex := H \ shadow 2 C
    have hHex1 : Hex.card = 1 := by
      have h1 := card_sdiff_add_card_eq_card hCH
      change Hex.card + (shadow 2 C).card = H.card at h1; omega
    have hsum2 : ∑ x ∈ W, (Hex.filter fun E => x ∈ E).card = 2 := by
      rw [hsum_ex (sdiff_subset.trans hHW), hHex1]
    have hhit_le2 : (W.filter fun x => 1 ≤ (Hex.filter fun E => x ∈ E).card).card ≤ 2 := by
      calc (W.filter fun x => 1 ≤ (Hex.filter fun E => x ∈ E).card).card
          = ∑ _x ∈ W.filter (fun x => 1 ≤ (Hex.filter fun E => x ∈ E).card), 1 := by rw [sum_const, smul_eq_mul, mul_one]
        _ ≤ ∑ x ∈ W.filter (fun x => 1 ≤ (Hex.filter fun E => x ∈ E).card), (Hex.filter fun E => x ∈ E).card :=
              sum_le_sum fun x hx => (mem_filter.mp hx).2
        _ ≤ ∑ x ∈ W, (Hex.filter fun E => x ∈ E).card := sum_le_sum_of_subset (filter_subset _ _)
        _ = 2 := hsum2
    have hd3 : (W.filter fun x => 3 ≤ (H.filter fun E => x ∈ E).card).card ≤ 6 := by
      have hsub : W.filter (fun x => 3 ≤ (H.filter fun E => x ∈ E).card) ⊆
          (H2 ∪ M2) ∪ (W.filter fun x => 1 ≤ (Hex.filter fun E => x ∈ E).card) := fun x hx => by
        obtain ⟨hxW, h3⟩ := mem_filter.mp hx
        rcases mem_union.mp (hpartW.symm ▸ hxW) with hHM | hxL
        · exact mem_union_left _ hHM
        · have hd := hdeg_split x; have hL := hdegL x hxL
          change (H.filter fun E => x ∈ E).card = ((shadow 2 C).filter fun E => x ∈ E).card + (Hex.filter fun E => x ∈ E).card at hd
          exact mem_union_right _ (mem_filter.mpr ⟨hxW, by omega⟩)
      exact (card_le_card hsub).trans ((card_union_le _ _).trans (by rw [card_union_of_disjoint hdHM]; omega))
    have hd4 : (W.filter fun x => 4 ≤ (H.filter fun E => x ∈ E).card).card ≤ 4 := by
      have hsub : W.filter (fun x => 4 ≤ (H.filter fun E => x ∈ E).card) ⊆
          H2 ∪ (W.filter fun x => 1 ≤ (Hex.filter fun E => x ∈ E).card) := fun x hx => by
        obtain ⟨hxW, h4⟩ := mem_filter.mp hx
        rcases mem_union.mp (hpartW.symm ▸ hxW) with hHM | hxL
        · rcases mem_union.mp hHM with hxH2 | hxM2
          · exact mem_union_left _ hxH2
          · have hd := hdeg_split x; have hM := hdegM x hxM2
            change (H.filter fun E => x ∈ E).card = ((shadow 2 C).filter fun E => x ∈ E).card + (Hex.filter fun E => x ∈ E).card at hd
            exact mem_union_right _ (mem_filter.mpr ⟨hxW, by omega⟩)
        · have hd := hdeg_split x; have hL := hdegL x hxL
          change (H.filter fun E => x ∈ E).card = ((shadow 2 C).filter fun E => x ∈ E).card + (Hex.filter fun E => x ∈ E).card at hd
          exact mem_union_right _ (mem_filter.mpr ⟨hxW, by omega⟩)
      exact (card_le_card hsub).trans ((card_union_le _ _).trans (by omega))
    exact ⟨hd3, hd4⟩
  · obtain ⟨H2, M2, L5, hH2c, hM2c, hL5c, hdHM, hdHL, hdML, hpartW, hsh16, hdegL, hdegM, _⟩ := hprep (by omega)
    let Hex := H \ shadow 2 C
    have hHex2 : Hex.card = 2 := by
      have h1 := card_sdiff_add_card_eq_card hCH
      change Hex.card + (shadow 2 C).card = H.card at h1; omega
    have hsum4 : ∑ x ∈ W, (Hex.filter fun E => x ∈ E).card = 4 := by
      rw [hsum_ex (sdiff_subset.trans hHW), hHex2]
    let D4 := W.filter fun x => 4 ≤ (H.filter fun E => x ∈ E).card
    let D4M := D4 ∩ M2
    let D4L := D4 ∩ L5
    have hM_cost : D4M.card ≤ ∑ x ∈ D4M, (Hex.filter fun E => x ∈ E).card := by
      calc D4M.card = ∑ _x ∈ D4M, 1 := by rw [sum_const, smul_eq_mul, mul_one]
        _ ≤ _ := sum_le_sum fun x hx => by
              have h4 := (mem_filter.mp (mem_inter.mp hx).1).2
              have hM := hdegM x (mem_inter.mp hx).2
              have hd := hdeg_split x
              change (H.filter fun E => x ∈ E).card = ((shadow 2 C).filter fun E => x ∈ E).card + (Hex.filter fun E => x ∈ E).card at hd
              omega
    have hL_cost : 2 * D4L.card ≤ ∑ x ∈ D4L, (Hex.filter fun E => x ∈ E).card := by
      calc 2 * D4L.card = ∑ _x ∈ D4L, 2 := by rw [sum_const, smul_eq_mul, mul_comm]
        _ ≤ _ := sum_le_sum fun x hx => by
              have h4 := (mem_filter.mp (mem_inter.mp hx).1).2
              have hL := hdegL x (mem_inter.mp hx).2
              have hd := hdeg_split x
              change (H.filter fun E => x ∈ E).card = ((shadow 2 C).filter fun E => x ∈ E).card + (Hex.filter fun E => x ∈ E).card at hd
              omega
    have hdML' : Disjoint D4M D4L := disjoint_left.mpr fun x h1 h2 =>
      disjoint_left.mp hdML (mem_inter.mp h1).2 (mem_inter.mp h2).2
    have hML_subW : D4M ∪ D4L ⊆ W := union_subset (fun x hx => (mem_filter.mp (mem_inter.mp hx).1).1)
      (fun x hx => (mem_filter.mp (mem_inter.mp hx).1).1)
    have htot_cost : D4M.card + 2 * D4L.card ≤ 4 := by
      have h1 := sum_le_sum_of_subset (f := fun x => (Hex.filter fun E => x ∈ E).card) hML_subW
      rw [sum_union hdML'] at h1; omega
    have hM_le2 : D4M.card ≤ 2 := (card_le_card inter_subset_right).trans (by omega)
    have hD4_sub : D4 ⊆ H2 ∪ (D4M ∪ D4L) := fun x hx => by
      have hxW := (mem_filter.mp hx).1
      rcases mem_union.mp (hpartW.symm ▸ hxW) with hHM | hxL
      · rcases mem_union.mp hHM with hxH2 | hxM2
        · exact mem_union_left _ hxH2
        · exact mem_union_right _ (mem_union_left _ (mem_inter.mpr ⟨hx, hxM2⟩))
      · exact mem_union_right _ (mem_union_right _ (mem_inter.mpr ⟨hx, hxL⟩))
    have hc : D4.card ≤ H2.card + (D4M.card + D4L.card) :=
      (card_le_card hD4_sub).trans ((card_union_le _ _).trans_eq (by rw [card_union_of_disjoint hdML']))
    change D4.card ≤ 5
    omega
  · obtain ⟨H2, M2, L5, hH2c, hM2c, hL5c, hdHM, hdHL, hdML, hpartW, hsh16, _, _, hstruct⟩ := hprep (by omega)
    rintro ⟨V, hVW, hV6, hK6⟩
    -- Every pair in `V` meeting `L5` and NOT meeting `H2` is missing from `shadow 2 C`, hence lies in `H \ shadow 2 C` (size `3`)!
    let Hex := H \ shadow 2 C
    have hHex3 : Hex.card = 3 := by
      have h1 := card_sdiff_add_card_eq_card hCH
      change Hex.card + (shadow 2 C).card = H.card at h1; omega
    let VL := V ∩ L5
    let VM := V ∩ M2
    have hVL_ge2 : 2 ≤ VL.card := by
      have hsub : V \ VL ⊆ H2 ∪ M2 := fun x hx => by
        obtain ⟨hxV, hnxVL⟩ := mem_sdiff.mp hx
        exact (mem_union.mp (hpartW.symm ▸ hVW hxV)).resolve_right fun hxL => hnxVL (mem_inter.mpr ⟨hxV, hxL⟩)
      have h1 : (V \ VL).card + VL.card = V.card := card_sdiff_add_card_eq_card inter_subset_left
      have h2 : (V \ VL).card ≤ 4 := (card_le_card hsub).trans (by rw [card_union_of_disjoint hdHM]; omega)
      omega
    have hVM_ge : 4 - VL.card ≤ VM.card := by
      have hsub : V \ (VL ∪ VM) ⊆ H2 := fun x hx => by
        obtain ⟨hxV, hnx⟩ := mem_sdiff.mp hx
        rcases mem_union.mp (hpartW.symm ▸ hVW hxV) with hHM | hxL
        · exact (mem_union.mp hHM).resolve_right fun hxM => hnx (mem_union_right _ (mem_inter.mpr ⟨hxV, hxM⟩))
        · exact (hnx (mem_union_left _ (mem_inter.mpr ⟨hxV, hxL⟩))).elim
      have hd : Disjoint VL VM := disjoint_left.mpr fun x h1 h2 => disjoint_left.mp hdML (mem_inter.mp h2).2 (mem_inter.mp h1).2
      have h1 : (V \ (VL ∪ VM)).card + (VL ∪ VM).card = V.card := card_sdiff_add_card_eq_card (union_subset inter_subset_left inter_subset_left)
      rw [card_union_of_disjoint hd] at h1
      have h2 : (V \ (VL ∪ VM)).card ≤ 2 := (card_le_card hsub).trans hH2c.le
      omega
    let Miss1 := VL.powersetCard 2
    let Miss2 := (VL ×ˢ VM).image (fun p => ({p.1, p.2} : Finset α))
    have hM1_sub : Miss1 ⊆ Hex := fun E hE => by
      obtain ⟨hEVL, hEc2⟩ := mem_powersetCard.mp hE
      refine mem_sdiff.mpr ⟨hK6 (mem_powersetCard.mpr ⟨hEVL.trans inter_subset_left, hEc2⟩), fun hsh => ?_⟩
      obtain ⟨a, haE⟩ := card_pos.mp (by omega : 0 < E.card)
      have haL := (mem_inter.mp (hEVL haE)).2
      rcases hstruct E hsh with h1 | ⟨h, hhH2, l, _, rfl⟩
      · exact disjoint_left.mp (disjoint_union_left.mpr ⟨hdHL, hdML⟩) (h1 haE) haL
      · exact disjoint_left.mp hdHL hhH2 (mem_inter.mp (hEVL (mem_insert_self _ _))).2
    have hM2_sub : Miss2 ⊆ Hex := fun E hE => by
      obtain ⟨⟨l, m⟩, hp, rfl⟩ := mem_image.mp hE
      obtain ⟨hlVL, hmVM⟩ := mem_product.mp hp
      have hne : l ≠ m := fun h => disjoint_left.mp hdML ((mem_inter.mp hmVM).2) (h ▸ (mem_inter.mp hlVL).2)
      refine mem_sdiff.mpr ⟨hK6 (mem_powersetCard.mpr ⟨insert_subset_iff.mpr
        ⟨(mem_inter.mp hlVL).1, singleton_subset_iff.mpr (mem_inter.mp hmVM).1⟩, card_pair hne⟩), fun hsh => ?_⟩
      rcases hstruct {l, m} hsh with h1 | ⟨h, hhH2, l', hl'L, hEq⟩
      · exact disjoint_left.mp (disjoint_union_left.mpr ⟨hdHL, hdML⟩) (h1 (mem_insert_self _ _)) (mem_inter.mp hlVL).2
      · have hh_in : h ∈ ({l, m} : Finset α) := hEq.symm ▸ mem_insert_self _ _
        rcases mem_insert.mp hh_in with rfl | h2
        · exact disjoint_left.mp hdHL hhH2 (mem_inter.mp hlVL).2
        · exact disjoint_left.mp hdHM hhH2 ((mem_singleton.mp h2) ▸ (mem_inter.mp hmVM).2)
    have hdisj_M12 : Disjoint Miss1 Miss2 := disjoint_left.mpr fun E h1 h2 => by
      obtain ⟨⟨l, m⟩, hp, rfl⟩ := mem_image.mp h2
      have hmL := (mem_inter.mp ((mem_powersetCard.mp h1).1 (mem_insert_of_mem (mem_singleton_self _)))).2
      exact disjoint_left.mp hdML (mem_inter.mp (mem_product.mp hp).2).2 hmL
    have hinj_M2 : Set.InjOn (fun p : α × α => ({p.1, p.2} : Finset α)) ((VL ×ˢ VM : Finset (α × α)) : Set (α × α)) := by
      intro p1 hp1 p2 hp2 he; dsimp only at he
      have h1L := (mem_inter.mp (mem_product.mp hp1).1).2; have h1M := (mem_inter.mp (mem_product.mp hp1).2).2
      have h2L := (mem_inter.mp (mem_product.mp hp2).1).2; have h2M := (mem_inter.mp (mem_product.mp hp2).2).2
      have ha : p1.1 ∈ ({p2.1, p2.2} : Finset α) := by rw [← he]; exact mem_insert_self _ _
      have he1 : p1.1 = p2.1 := (mem_insert.mp ha).resolve_right fun h => disjoint_left.mp hdML ((mem_singleton.mp h) ▸ h2M) h1L
      have hb : p1.2 ∈ ({p2.1, p2.2} : Finset α) := by rw [← he]; exact mem_insert_of_mem (mem_singleton_self _)
      have he2 : p1.2 = p2.2 := mem_singleton.mp ((mem_insert.mp hb).resolve_left fun h => disjoint_left.mp hdML h1M (h ▸ h2L))
      exact Prod.ext he1 he2
    have htot := card_le_card (union_subset hM1_sub hM2_sub)
    rw [card_union_of_disjoint hdisj_M12, card_powersetCard, card_image_of_injOn hinj_M2, card_product] at htot
    have hVL_le5 : VL.card ≤ 5 := (card_le_card inter_subset_right).trans (by omega)
    have hmul : VL.card * (4 - VL.card) ≤ VL.card * VM.card := Nat.mul_le_mul_left _ hVM_ge
    have h4 : 5 ≤ VL.card.choose 2 + VL.card * (4 - VL.card) := by
      have hc : VL.card = 2 ∨ VL.card = 3 ∨ VL.card = 4 ∨ VL.card = 5 := by omega
      rcases hc with h | h | h | h <;> rw [h] <;> decide
    omega

end VCShadow.Sections

#print axioms VCShadow.Sections.vc1_empty_antichain_eq_singletons
#print axioms VCShadow.Sections.vc1_large0_card_eq_used_decomp
#print axioms VCShadow.Sections.vc1_large0_avoid_triple_forces_complete
#print axioms VCShadow.Sections.vc1_eight_nine_struct
#print axioms VCShadow.Sections.vc1_eight_nine_deg_bounds
