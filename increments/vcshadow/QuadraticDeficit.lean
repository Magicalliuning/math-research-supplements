import UniversalDeficit

/-!
# Exact quadratic shattered-pair deficit law and universal gap-one classification step

This module establishes two completely general theorems holding on **arbitrary**
ground set sizes `m` and densities `s`:

1. (`vc2_ac_quadratic_deficit`) For every `s ≥ 3` and every finite VC-2 antichain `A`,
   whenever `(shat1 A).card + s.choose 2 ≤ A.card`, we have
   `A.card + s + 2 ≤ (shat1 A).card + (shatteredPairs A).card`.
   This bound is sharp for every `k` and `s` (attained by `K_{s+1}^{(2)}` plus
   `k - s - 1` disjoint singletons).
2. (`vc2_ac_card_le_choose_two`, `vc2_ac_high_density_zero_deficit`) As immediate
   corollaries, every VC-2 antichain on `k ≥ 4` points (with no minimum-size
   hypothesis) satisfies `A.card ≤ k.choose 2`, and whenever `k ≥ 5` and
   `k + (k - 2).choose 2 ≤ A.card`, `A.card ≤ (shatteredPairs A).card`.
3. (`interior_ne_choose_minus_one_of_prev_classify`, `gap_one_classify_step`)
   For **every** `m ≥ 7`, gap-one classification on `≤ m - 1` points together with
   gap-one pair shadow completeness on `≤ m` points automatically implies full
   gap-one classification (`Layer 2 F` or `Q.powersetCard r \ {X}`) on `≤ m` points!
   The interior case (`|F| = m.choose 2 - 1` with all sizes in `[3, m - 3]`) is
   ruled out uniformly for all `m ≥ 7` via `vc2_ac_quadratic_deficit` and the
   identity `a.choose 2 + b.choose 2 + a * b = (a + b).choose 2`.
-/
namespace VCShadow.Sections
open Finset
variable {α : Type*} [DecidableEq α]

private theorem member_vc_q {A : Finset (Finset α)} {d : ℕ} (hv : A.vcDim ≤ d) (x : α) :
    (A.memberSubfamily x).vcDim ≤ d :=
  subfamily_vc (project_vc hv x) fun _ hS =>
    mem_project.mpr ⟨(mem_memberSubfamily.mp hS).2, Or.inr (mem_memberSubfamily.mp hS).1⟩

private theorem choose_two_mul_two (n : ℕ) : 2 * n.choose 2 = n * (n - 1) := by
  induction n with
  | zero => decide
  | succ k ih =>
    rw [Nat.choose_succ_succ, Nat.choose_one_right]
    cases k with
    | zero => decide
    | succ m =>
      simp only [Nat.add_sub_cancel] at ih ⊢
      have : 2 * (m + 1).choose 2 = (m + 1) * m := ih
      linarith

private theorem choose_two_succ (n : ℕ) : (n + 1).choose 2 = n.choose 2 + n := by
  rw [Nat.choose_succ_succ, Nat.choose_one_right, add_comm]

private theorem choose_two_add (a b : ℕ) : a.choose 2 + b.choose 2 + a * b = (a + b).choose 2 := by
  have h1 := choose_two_mul_two a
  have h2 := choose_two_mul_two b
  have h3 := choose_two_mul_two (a + b)
  cases a with
  | zero => simp
  | succ a' =>
    cases b with
    | zero => simp
    | succ b' =>
      have hab : a' + 1 + (b' + 1) - 1 = a' + b' + 1 := by omega
      rw [hab] at h3
      simp only [Nat.add_sub_cancel] at h1 h2
      nlinarith

private theorem sum_deg_shat1_q (A : Finset (Finset α)) :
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
          dsimp only at he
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
          have hix : i ≠ x := (mem_erase.mp hmem).1
          have hiE : i ∈ E := mem_of_mem_erase hmem
          have hEq : ({x, i} : Finset α) = E := by rw [← insert_erase hxE, hiEq]
          exact ⟨i, ⟨⟨hix, hsub E hE hiE⟩, hEq ▸ hE⟩, hEq⟩
    _ = ∑ E ∈ shatteredPairs A, (S1.filter fun x => x ∈ E).card :=
        sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow _
    _ = ∑ E ∈ shatteredPairs A, 2 := by
        refine sum_congr rfl fun E hE => ?_
        rw [filter_mem_eq_inter, inter_eq_right.mpr (hsub E hE), (mem_filter.mp hE).2]
    _ = 2 * (shatteredPairs A).card := by rw [sum_const, smul_eq_mul, mul_comm]

private theorem split_shat1_q {A : Finset (Finset α)} (hv : A.vcDim ≤ 2)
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
  have hM_sub : shat1 M ⊆ S1.erase x := by
    intro y hy
    have hsh := mem_shat1.mp hy
    have hynx : y ≠ x := by
      intro he; subst he
      obtain ⟨B, hBM, hEq⟩ := hsh (Subset.rfl : ({y} : Finset α) ⊆ {y})
      exact (mem_memberSubfamily.mp hBM).2 (mem_inter.mp (hEq.symm ▸ mem_singleton_self y)).2
    refine mem_erase.mpr ⟨hynx, mem_shat1.mpr fun S hS => ?_⟩
    obtain ⟨B, hBM, hEq⟩ := hsh hS
    refine ⟨insert x B, (mem_memberSubfamily.mp hBM).1, ?_⟩
    rw [← hEq]; ext z; simp only [mem_inter, mem_insert, mem_singleton]
    exact ⟨fun ⟨hzy, hz⟩ => ⟨hzy, hz.resolve_left (fun h => hynx (hzy.symm.trans h))⟩,
      fun ⟨hzy, hz⟩ => ⟨hzy, Or.inr hz⟩⟩
  have hN_sub : shat1 N ⊆ S1.erase x := by
    intro y hy
    have hsh := mem_shat1.mp hy
    have hynx : y ≠ x := by
      intro he; subst he
      obtain ⟨B, hBN, hEq⟩ := hsh (Subset.rfl : ({y} : Finset α) ⊆ {y})
      exact (mem_nonMemberSubfamily.mp hBN).2 (mem_inter.mp (hEq.symm ▸ mem_singleton_self y)).2
    refine mem_erase.mpr ⟨hynx, mem_shat1.mpr fun S hS => ?_⟩
    obtain ⟨B, hBN, hEq⟩ := hsh hS
    exact ⟨B, (mem_nonMemberSubfamily.mp hBN).1, hEq⟩
  have hinter_sub : shat1 M ∩ shat1 N ⊆ (S1.erase x).filter fun i => ({x, i} : Finset α) ∈ shatteredPairs A := by
    intro y hy
    obtain ⟨hyM, hyN⟩ := mem_inter.mp hy
    have hyE := hM_sub hyM
    have hne : x ≠ y := (mem_erase.mp hyE).1.symm
    exact mem_filter.mpr ⟨hyE, mem_filter.mpr ⟨mem_shatterer.mpr
      (pair_shatters_of_split hne (mem_shat1.mp hyM) (mem_shat1.mp hyN)), card_pair hne⟩⟩
  have hs1_sum : (shat1 M).card + (shat1 N).card ≤ (S1.erase x).card + dx := by
    have hu := card_union_add_card_inter (shat1 M) (shat1 N)
    have h1 := card_le_card (union_subset hM_sub hN_sub)
    have h2 := card_le_card hinter_sub
    omega
  have hshM_sub : shatteredPairs M ⊆ shatteredPairs A := fun E hE => by
    obtain ⟨hsh, hEc⟩ := mem_filter.mp hE
    have hnxE : x ∉ E := fun hxE =>
      (mem_erase.mp (hM_sub (pair_subset_shat1 hE hxE))).1 rfl
    refine mem_filter.mpr ⟨mem_shatterer.mpr fun S hSE => ?_, hEc⟩
    obtain ⟨B, hBM, hEq⟩ := mem_shatterer.mp hsh hSE
    refine ⟨insert x B, (mem_memberSubfamily.mp hBM).1, ?_⟩
    rw [← hEq]; ext z; simp only [mem_inter, mem_insert]
    exact ⟨fun ⟨hzE, hz⟩ => ⟨hzE, hz.resolve_left (fun h => hnxE (h ▸ hzE))⟩,
      fun ⟨hzE, hz⟩ => ⟨hzE, Or.inr hz⟩⟩
  have hshN_sub : shatteredPairs N ⊆ shatteredPairs A := fun E hE => by
    obtain ⟨hsh, hEc⟩ := mem_filter.mp hE
    refine mem_filter.mpr ⟨mem_shatterer.mpr fun S hSE => ?_, hEc⟩
    obtain ⟨B, hBN, hEq⟩ := mem_shatterer.mp hsh hSE
    exact ⟨B, (mem_nonMemberSubfamily.mp hBN).1, hEq⟩
  let Dx := ((S1.erase x).filter fun i => ({x, i} : Finset α) ∈ shatteredPairs A).image
    fun i => ({x, i} : Finset α)
  have hDx_card : Dx.card = dx := card_image_of_injOn fun i hi j _ he => by
    have hne := (mem_erase.mp (mem_filter.mp hi).1).1
    have hm : i ∈ ({x, j} : Finset α) := by rw [← he]; exact mem_insert_of_mem (mem_singleton_self _)
    exact mem_singleton.mp ((mem_insert.mp hm).resolve_left hne)
  have hDx_sub : Dx ⊆ shatteredPairs A := fun E hE => by
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hE; exact (mem_filter.mp hi).2
  have hdisj_MN : Disjoint (shatteredPairs M) (shatteredPairs N) :=
    disjoint_left.mpr fun E h1 h2 => no_common_trace hv (mem_filter.mp h1).2
      (mem_shatterer.mp (mem_filter.mp h1).1) (mem_shatterer.mp (mem_filter.mp h2).1)
  have hdisj_MD : Disjoint (shatteredPairs M) Dx := disjoint_left.mpr fun E h1 h2 => by
    obtain ⟨i, _, rfl⟩ := mem_image.mp h2
    exact (mem_erase.mp (hM_sub (pair_subset_shat1 h1 (mem_insert_self _ _)))).1 rfl
  have hdisj_ND : Disjoint (shatteredPairs N) Dx := disjoint_left.mpr fun E h1 h2 => by
    obtain ⟨i, _, rfl⟩ := mem_image.mp h2
    exact (mem_erase.mp (hN_sub (pair_subset_shat1 h1 (mem_insert_self _ _)))).1 rfl
  have hsh_sum : (shatteredPairs M).card + (shatteredPairs N).card + dx ≤ (shatteredPairs A).card := by
    have h1 := card_le_card (union_subset (union_subset hshM_sub hshN_sub) hDx_sub)
    rw [card_union_of_disjoint (disjoint_union_left.mpr ⟨hdisj_MD, hdisj_ND⟩),
      card_union_of_disjoint hdisj_MN, hDx_card] at h1
    exact h1
  have hpart : M.card + N.card = A.card := card_memberSubfamily_add_card_nonMemberSubfamily x A
  have hM_pos : 1 ≤ M.card := by
    obtain ⟨B, hBA, hEq⟩ := (mem_shat1.mp hx) (Subset.rfl : ({x} : Finset α) ⊆ {x})
    have hxB : x ∈ B := (mem_inter.mp (hEq.symm ▸ mem_singleton_self x)).2
    exact card_pos.mpr ⟨B.erase x, mem_memberSubfamily.mpr ⟨by rwa [insert_erase hxB], notMem_erase x B⟩⟩
  have hN_pos : 1 ≤ N.card := by
    obtain ⟨B, hBA, hEq⟩ := (mem_shat1.mp hx) (empty_subset {x})
    have hnxB : x ∉ B := fun hxB => notMem_empty x (hEq ▸ mem_inter.mpr ⟨mem_singleton_self x, hxB⟩)
    exact card_pos.mpr ⟨B, mem_nonMemberSubfamily.mpr ⟨hBA, hnxB⟩⟩
  have hM1_dx : M.card = 1 → dx = 0 := fun hM1 => by
    by_contra hne0
    obtain ⟨i, hi⟩ := card_pos.mp (Nat.pos_of_ne_zero hne0)
    have hix : i ≠ x := (mem_erase.mp (mem_filter.mp hi).1).1
    have hsh := mem_shatterer.mp (mem_filter.mp (mem_filter.mp hi).2).1
    obtain ⟨B1, hB1, hEq1⟩ := hsh (Subset.rfl : ({x, i} : Finset α) ⊆ {x, i})
    obtain ⟨B2, hB2, hEq2⟩ := hsh (singleton_subset_iff.mpr (mem_insert_self x {i}))
    have hx1 : x ∈ B1 := (mem_inter.mp (hEq1.symm ▸ mem_insert_self _ _)).2
    have hi1 : i ∈ B1 := (mem_inter.mp (hEq1.symm ▸ mem_insert_of_mem (mem_singleton_self _))).2
    have hx2 : x ∈ B2 := (mem_inter.mp (hEq2.symm ▸ mem_singleton_self x)).2
    have hni2 : i ∉ B2 := fun hi2 => by
      have : i ∈ ({x} : Finset α) := hEq2 ▸ mem_inter.mpr ⟨mem_insert_of_mem (mem_singleton_self _), hi2⟩
      exact hix (mem_singleton.mp this)
    have h1M : B1.erase x ∈ M := mem_memberSubfamily.mpr ⟨by rwa [insert_erase hx1], notMem_erase x B1⟩
    have h2M : B2.erase x ∈ M := mem_memberSubfamily.mpr ⟨by rwa [insert_erase hx2], notMem_erase x B2⟩
    have hneM : B1.erase x ≠ B2.erase x := fun he => hni2 (mem_of_mem_erase (he ▸ mem_erase.mpr ⟨hix, hi1⟩))
    have := one_lt_card.mpr ⟨_, h1M, _, h2M, hneM⟩
    omega
  have hN1_dx : N.card = 1 → dx = 0 := fun hN1 => by
    by_contra hne0
    obtain ⟨i, hi⟩ := card_pos.mp (Nat.pos_of_ne_zero hne0)
    have hix : i ≠ x := (mem_erase.mp (mem_filter.mp hi).1).1
    have hsh := mem_shatterer.mp (mem_filter.mp (mem_filter.mp hi).2).1
    obtain ⟨B1, hB1, hEq1⟩ := hsh (empty_subset {x, i})
    obtain ⟨B2, hB2, hEq2⟩ := hsh (singleton_subset_iff.mpr (mem_insert_of_mem (mem_singleton_self i)))
    have hnx1 : x ∉ B1 := fun hx1 => notMem_empty x (hEq1 ▸ mem_inter.mpr ⟨mem_insert_self _ _, hx1⟩)
    have hni1 : i ∉ B1 := fun hi1 => notMem_empty i (hEq1 ▸ mem_inter.mpr ⟨mem_insert_of_mem (mem_singleton_self _), hi1⟩)
    have hnx2 : x ∉ B2 := fun hx2 => by
      have : x ∈ ({i} : Finset α) := hEq2 ▸ mem_inter.mpr ⟨mem_insert_self _ _, hx2⟩
      exact hix (mem_singleton.mp this).symm
    have hi2 : i ∈ B2 := (mem_inter.mp (hEq2.symm ▸ mem_singleton_self i)).2
    have h1N : B1 ∈ N := mem_nonMemberSubfamily.mpr ⟨hB1, hnx1⟩
    have h2N : B2 ∈ N := mem_nonMemberSubfamily.mpr ⟨hB2, hnx2⟩
    have hneN : B1 ≠ B2 := fun he => hni1 (he ▸ hi2)
    have := one_lt_card.mpr ⟨_, h1N, _, h2N, hneN⟩
    omega
  exact ⟨hM_sub, hN_sub, hs1_sum, hsh_sum, hpart, hM_pos, hN_pos, hM1_dx, hN1_dx⟩

/-- Exact universal quadratic shattered-pair deficit law for all finite VC-2 antichains:
for every `s ≥ 3`, whenever `|shat1 A| + s.choose 2 ≤ |A|`, we have
`|A| + s + 2 ≤ |shat1 A| + |shatteredPairs A|`. -/
theorem vc2_ac_quadratic_deficit [Fintype α] :
    ∀ s : ℕ, 3 ≤ s → ∀ k : ℕ, ∀ {A : Finset (Finset α)},
      IsAC A → A.vcDim ≤ 2 → (shat1 A).card = k →
      k + s.choose 2 ≤ A.card →
      A.card + s + 2 ≤ k + (shatteredPairs A).card := by
  intro s
  induction s using Nat.strong_induction_on with
  | h s ihs =>
    intro hs3 k
    induction k using Nat.strong_induction_on with
    | h k ihk =>
      intro A hac hv hk hAge
      have hsh_le_ch : (shatteredPairs A).card ≤ k.choose 2 := by
        have hsub : shatteredPairs A ⊆ (shat1 A).powersetCard 2 := fun E hE =>
          mem_powersetCard.mpr ⟨pair_subset_shat1 hE, (mem_filter.mp hE).2⟩
        have := (card_le_card hsub).trans_eq (card_powersetCard 2 (shat1 A))
        rwa [hk] at this
      -- Rule out `k ≤ s + 1`.
      by_cases hks : k ≤ s + 1
      · exfalso
        by_cases hk3 : k ≤ 3
        · have hsp : A.card ≤ k.choose (k / 2) := by
            have h := ac_card_le_shatter_sperner hac Subset.rfl
            change A.card ≤ (shat1 A).card.choose ((shat1 A).card / 2) at h
            rwa [hk] at h
          have hs_ch : 3 ≤ s.choose 2 := (show 3 = Nat.choose 3 2 by decide).trans_le (Nat.choose_le_choose 2 hs3)
          interval_cases k <;> norm_num [Nat.choose] at hsp <;> omega
        · have hk4 : 4 ≤ k := by omega
          by_cases hs3_eq : s = 3
          · subst hs3_eq
            have hk4_eq : k = 4 := by omega
            subst hk4_eq
            have h32 : Nat.choose 3 2 = 3 := by decide
            have h42 : Nat.choose 4 2 = 6 := by decide
            have h4 := vc2_ac_shat_deficit_le_four 4 hac hv hk (by omega) (by omega)
            omega
          · have hs4 : 4 ≤ s := by omega
            have hprev_le : (s - 1).choose 2 ≤ s.choose 2 := Nat.choose_le_choose 2 (by omega)
            have hprev := ihs (s - 1) (by omega) (by omega) k hac hv hk (by omega)
            have hA_le : A.card ≤ k.choose 2 := by omega
            have hk_lt : k.choose 2 < k + s.choose 2 := by
              by_cases hkeq : k = s + 1
              · rw [hkeq, choose_two_succ]; omega
              · have hle : k.choose 2 ≤ s.choose 2 := Nat.choose_le_choose 2 (by omega)
                omega
            omega
      · have hks2 : s + 2 ≤ k := by omega
        -- Check if any coordinate `x ∈ shat1 A` either triggers inner IH on one side or gives `k1+|shat M|+k2+|shat N| ≥ |A|+s+1`.
        by_cases hwin : ∃ x ∈ shat1 A,
            ((shat1 (A.memberSubfamily x)).card + s.choose 2 ≤ (A.memberSubfamily x).card) ∨
            ((shat1 (A.nonMemberSubfamily x)).card + s.choose 2 ≤ (A.nonMemberSubfamily x).card) ∨
            (A.card + s + 1 ≤
              (shat1 (A.memberSubfamily x)).card + (shatteredPairs (A.memberSubfamily x)).card +
              (shat1 (A.nonMemberSubfamily x)).card + (shatteredPairs (A.nonMemberSubfamily x)).card)
        · obtain ⟨x, hx, hcase⟩ := hwin
          obtain ⟨hMs, hNs, hs1_sum, hsh_sum, hpart, _, _, _, _⟩ := split_shat1_q hv hx
          have her : ((shat1 A).erase x).card = k - 1 := by have := card_erase_add_one hx; omega
          have hMk : (shat1 (A.memberSubfamily x)).card < k := by have := card_le_card hMs; omega
          have hNk : (shat1 (A.nonMemberSubfamily x)).card < k := by have := card_le_card hNs; omega
          rcases hcase with hMbig | hNbig | hbonus
          · have hIH := ihk _ hMk (link_ac hac x) (member_vc_q hv x) rfl hMbig
            have hPaj := pajor_vc2 (subfamily_vc hv (omit_sub A x))
            omega
          · have hIH := ihk _ hNk (hac.subfamily (omit_sub A x)) (subfamily_vc hv (omit_sub A x)) rfl hNbig
            have hPaj := pajor_vc2 (member_vc_q hv x)
            omega
          · omega
        · push Not at hwin
          -- Helper: for any `B` with `2 ≤ |B|`, `|shat1 B| < |B|`, and `c := |shat1 B| + |shat B| - |B| < s`,
          -- we have `|B| - |shat1 B| ≤ (c - 1).choose 2`.
          have hbound_side : ∀ (B : Finset (Finset α)), IsAC B → B.vcDim ≤ 2 →
              2 ≤ B.card → (shat1 B).card < B.card →
              (shat1 B).card + (shatteredPairs B).card < B.card + s →
              3 ≤ (shat1 B).card + (shatteredPairs B).card - B.card ∧
              B.card - (shat1 B).card ≤ ((shat1 B).card + (shatteredPairs B).card - B.card - 1).choose 2 := by
            intro B hBac hBvc hB2 hBgt hBlt
            have hB3 := vc2_ac_shat_deficit_le _ hBac hBvc rfl hB2 (by omega)
            set c := (shat1 B).card + (shatteredPairs B).card - B.card
            have hc3 : 3 ≤ c := by omega
            have hcs : c < s := by omega
            refine ⟨hc3, ?_⟩
            by_cases hc3_eq : c = 3
            · rw [hc3_eq, show Nat.choose (3 - 1) 2 = 1 by decide]
              by_contra! hgt1
              have h4 := vc2_ac_shat_deficit_le_four _ hBac hBvc rfl hB2 (by omega)
              omega
            · by_cases hc4_eq : c = 4
              · rw [hc4_eq, show Nat.choose (4 - 1) 2 = 3 by decide]
                by_contra! hgt3
                have h32 : Nat.choose 3 2 = 3 := by decide
                have h5 := ihs 3 (by omega) (by decide) _ hBac hBvc rfl (by omega)
                omega
              · have hc5 : 5 ≤ c := by omega
                by_contra! hgt_ch
                have hih := ihs (c - 1) (by omega) (by omega) _ hBac hBvc rfl (by omega)
                omega
          -- Therefore at every `x ∈ shat1 A`, `M.card + N.card ≤ k1 + k2 + cap`, where `cap = max 1 ((s-1).choose 2 - 1)` (with `cap = 2` at `s = 4`).
          have hdeg_lb : ∀ x ∈ shat1 A,
              (if s = 3 then A.card - k
               else if s = 4 then A.card - k - 1
               else A.card - k - (s - 1).choose 2 + 2) ≤
              (((shat1 A).erase x).filter fun i => ({x, i} : Finset α) ∈ shatteredPairs A).card := by
            intro x hx
            obtain ⟨hMlt, hNlt, hble⟩ := hwin x hx
            obtain ⟨hMs, hNs, hs1_sum, _, hpart, hMpos, hNpos, hM1dx, hN1dx⟩ := split_shat1_q hv hx
            have her : ((shat1 A).erase x).card = k - 1 := by have := card_erase_add_one hx; omega
            have hM2 : 2 ≤ (A.memberSubfamily x).card := by
              by_contra! hlt
              have h1 : (A.memberSubfamily x).card = 1 := by omega
              have hdx0 := hM1dx h1
              have hNsk : (shat1 (A.nonMemberSubfamily x)).card ≤ k - 1 := by
                have := card_le_card hNs; omega
              omega
            have hN2 : 2 ≤ (A.nonMemberSubfamily x).card := by
              by_contra! hlt
              have h1 : (A.nonMemberSubfamily x).card = 1 := by omega
              have hdx0 := hN1dx h1
              have hMsk : (shat1 (A.memberSubfamily x)).card ≤ k - 1 := by
                have := card_le_card hMs; omega
              omega
            set M := A.memberSubfamily x
            set N := A.nonMemberSubfamily x
            have hMac : IsAC M := link_ac hac x
            have hMvc : M.vcDim ≤ 2 := member_vc_q hv x
            have hNac : IsAC N := hac.subfamily (omit_sub A x)
            have hNvc : N.vcDim ≤ 2 := subfamily_vc hv (omit_sub A x)
            -- Prove `M.card + N.card ≤ (shat1 M).card + (shat1 N).card + cap`.
            have hcap : M.card + N.card ≤ (shat1 M).card + (shat1 N).card +
                (if s = 3 then 1 else if s = 4 then 2 else (s - 1).choose 2 - 1) := by
              by_cases hMgt : (shat1 M).card < M.card
              · by_cases hNgt : (shat1 N).card < N.card
                · have hM3 := vc2_ac_shat_deficit_le _ hMac hMvc rfl hM2 (by omega)
                  have hN3 := vc2_ac_shat_deficit_le _ hNac hNvc rfl hN2 (by omega)
                  have hs6 : 6 ≤ s := by omega
                  have hMb := hbound_side M hMac hMvc hM2 hMgt (by omega)
                  have hNb := hbound_side N hNac hNvc hN2 hNgt (by omega)
                  set a := (shat1 M).card + (shatteredPairs M).card - M.card - 1
                  set b := (shat1 N).card + (shatteredPairs N).card - N.card - 1
                  have ha2 : 2 ≤ a := by omega
                  have hb2 : 2 ≤ b := by omega
                  have hab : a + b ≤ s - 2 := by omega
                  have hadd := choose_two_add a b
                  have h4le : 4 ≤ a * b := Nat.mul_le_mul ha2 hb2
                  have hch_mono : (a + b).choose 2 ≤ (s - 2).choose 2 := Nat.choose_le_choose 2 hab
                  have hch_step : (s - 2).choose 2 ≤ (s - 1).choose 2 := Nat.choose_le_choose 2 (by omega)
                  have hpos : 4 ≤ (s - 1).choose 2 := (show 4 ≤ Nat.choose 5 2 by decide).trans
                    (Nat.choose_le_choose 2 (by omega))
                  have hne3 : s ≠ 3 := by omega
                  have hne4 : s ≠ 4 := by omega
                  simp only [hne3, hne4, ↓reduceIte]
                  omega
                · -- `N.card ≤ (shat1 N).card`, so `(shat1 M).card + |shat M| ≤ M.card + s`.
                  have hM_le_s : (shat1 M).card + (shatteredPairs M).card ≤ M.card + s := by omega
                  by_cases hs3' : s = 3
                  · simp only [hs3', ↓reduceIte]
                    by_contra! hgt
                    have := vc2_ac_shat_deficit_le_four _ hMac hMvc rfl hM2 (by omega)
                    omega
                  · by_cases hs4' : s = 4
                    · simp only [hs3', ↓reduceIte]
                      simp only [hs4', ↓reduceIte]
                      by_contra! hgt
                      have h32 : Nat.choose 3 2 = 3 := by decide
                      have := ihs 3 (by omega) (by decide) _ hMac hMvc rfl (by omega)
                      omega
                    · simp only [hs3', hs4', ↓reduceIte]
                      have hs5 : 5 ≤ s := by omega
                      by_contra! hgt
                      have hpos : 1 ≤ (s - 1).choose 2 := (show 1 ≤ Nat.choose 4 2 by decide).trans
                        (Nat.choose_le_choose 2 (by omega))
                      have := ihs (s - 1) (by omega) (by omega) _ hMac hMvc rfl (by omega)
                      omega
              · by_cases hNgt : (shat1 N).card < N.card
                · have hN_le_s : (shat1 N).card + (shatteredPairs N).card ≤ N.card + s := by omega
                  by_cases hs3' : s = 3
                  · simp only [hs3', ↓reduceIte]
                    by_contra! hgt
                    have := vc2_ac_shat_deficit_le_four _ hNac hNvc rfl hN2 (by omega)
                    omega
                  · by_cases hs4' : s = 4
                    · simp only [hs3', ↓reduceIte]
                      simp only [hs4', ↓reduceIte]
                      by_contra! hgt
                      have h32 : Nat.choose 3 2 = 3 := by decide
                      have := ihs 3 (by omega) (by decide) _ hNac hNvc rfl (by omega)
                      omega
                    · simp only [hs3', hs4', ↓reduceIte]
                      have hs5 : 5 ≤ s := by omega
                      by_contra! hgt
                      have hpos : 1 ≤ (s - 1).choose 2 := (show 1 ≤ Nat.choose 4 2 by decide).trans
                        (Nat.choose_le_choose 2 (by omega))
                      have := ihs (s - 1) (by omega) (by omega) _ hNac hNvc rfl (by omega)
                      omega
                · omega
            split_ifs at hcap ⊢
            · omega
            · omega
            · have hpos_sm1 : 6 ≤ (s - 1).choose 2 :=
                (show 6 = Nat.choose 4 2 by decide).trans_le (Nat.choose_le_choose 2 (by omega))
              have hle_ch : (s - 1).choose 2 ≤ s.choose 2 := Nat.choose_le_choose 2 (by omega)
              omega
          -- Sum `d(x)` over all `x ∈ shat1 A`.
          set lb := if s = 3 then A.card - k else if s = 4 then A.card - k - 1 else A.card - k - (s - 1).choose 2 + 2
          have hsum_lb : k * lb ≤ 2 * (shatteredPairs A).card := by
            calc k * lb = ∑ _x ∈ shat1 A, lb := by rw [sum_const, hk, smul_eq_mul]
              _ ≤ ∑ x ∈ shat1 A, (((shat1 A).erase x).filter fun i => ({x, i} : Finset α) ∈ shatteredPairs A).card :=
                  sum_le_sum hdeg_lb
              _ = 2 * (shatteredPairs A).card := sum_deg_shat1_q A
          by_cases hs3' : s = 3
          · subst hs3'
            have hlb_eq : lb = A.card - k := by simp [lb]
            rw [hlb_eq] at hsum_lb
            have hch3 : Nat.choose 3 2 = 3 := by decide
            have h5mul : 5 * (A.card - k) ≤ k * (A.card - k) := Nat.mul_le_mul_right _ (by omega)
            omega
          · by_cases hs4' : s = 4
            · subst hs4'
              have hlb_eq : lb = A.card - k - 1 := by simp [lb]
              rw [hlb_eq] at hsum_lb
              have hch4 : Nat.choose 4 2 = 6 := by decide
              have h6mul : 6 * (A.card - k - 1) ≤ k * (A.card - k - 1) := Nat.mul_le_mul_right _ (by omega)
              omega
            · have hs5 : 5 ≤ s := by omega
              have hlb_eq : lb = A.card - k - (s - 1).choose 2 + 2 := by simp [lb, hs3', hs4']
              rw [hlb_eq] at hsum_lb
              have hstep : s.choose 2 = (s - 1).choose 2 + (s - 1) := by
                have := choose_two_succ (s - 1)
                rwa [show s - 1 + 1 = s by omega] at this
              set δ := A.card - k - s.choose 2
              have hE : A.card - k = s.choose 2 + δ := by omega
              have hlb_val : A.card - k - (s - 1).choose 2 + 2 = s + 1 + δ := by omega
              rw [hlb_val] at hsum_lb
              have hmul : (s + 2) * (s + 1 + δ) ≤ k * (s + 1 + δ) := Nat.mul_le_mul_right _ hks2
              have hch2 := choose_two_mul_two s
              have hkey : 2 * (s.choose 2 + δ + s + 2) ≤ (s + 2) * (s + 1 + δ) := by
                have h2s : 2 * s.choose 2 + s = s * s := by
                  obtain ⟨r, rfl⟩ : ∃ r, s = r + 5 := ⟨s - 5, by omega⟩
                  rw [show r + 5 - 1 = r + 4 by omega] at hch2
                  nlinarith
                nlinarith
              omega

/-- Ground-set version of `vc2_ac_quadratic_deficit`: for any `V ⊇ usedPoints A` and `s ≥ 3`,
`V.card + s.choose 2 ≤ A.card` implies `A.card + s + 2 ≤ V.card + (shatteredPairs A).card`. -/
theorem vc2_ac_quadratic_deficit_on [Fintype α] {A : Finset (Finset α)} {V : Finset α} {s : ℕ}
    (hs3 : 3 ≤ s) (hac : IsAC A) (hv : A.vcDim ≤ 2) (hsub : usedPoints A ⊆ V)
    (hge : V.card + s.choose 2 ≤ A.card) :
    A.card + s + 2 ≤ V.card + (shatteredPairs A).card := by
  have hs1 : (shat1 A).card ≤ V.card := card_le_card ((shat1_subset_used A).trans hsub)
  have h := vc2_ac_quadratic_deficit s hs3 _ hac hv rfl (by omega)
  omega

/-- Every finite VC-2 antichain `A` with `4 ≤ (shat1 A).card` satisfies `A.card ≤ (shat1 A).card.choose 2`
(with no `Large 1` hypothesis). -/
theorem vc2_ac_card_le_choose_two [Fintype α] {A : Finset (Finset α)}
    (hac : IsAC A) (hv : A.vcDim ≤ 2) (h4 : 4 ≤ (shat1 A).card) :
    A.card ≤ (shat1 A).card.choose 2 := by
  set k := (shat1 A).card
  have hsh_le : (shatteredPairs A).card ≤ k.choose 2 := by
    have hsub : shatteredPairs A ⊆ (shat1 A).powersetCard 2 := fun E hE =>
      mem_powersetCard.mpr ⟨pair_subset_shat1 hE, (mem_filter.mp hE).2⟩
    exact (card_le_card hsub).trans_eq (card_powersetCard 2 (shat1 A))
  by_cases hk4 : k = 4
  · by_contra! hgt
    have hch4 : k.choose 2 = 6 := by rw [hk4]; decide
    have := vc2_ac_shat_deficit_le_four k hac hv rfl (by omega) (by omega)
    omega
  · have hk5 : 5 ≤ k := by omega
    by_contra! hgt
    have hch_step : k + (k - 2).choose 2 ≤ k.choose 2 + 1 := by
      have h1 := choose_two_succ (k - 2)
      have h2 := choose_two_succ (k - 1)
      rw [show k - 2 + 1 = k - 1 by omega] at h1
      rw [show k - 1 + 1 = k by omega] at h2
      omega
    have hq := vc2_ac_quadratic_deficit (k - 2) (by omega) k hac hv rfl (by omega)
    omega

/-- High-density zero-deficit theorem: for every VC-2 antichain `A` with `k = (shat1 A).card ≥ 5`,
`k + (k - 2).choose 2 ≤ A.card` implies `A.card ≤ (shatteredPairs A).card`. -/
theorem vc2_ac_high_density_zero_deficit [Fintype α] {A : Finset (Finset α)}
    (hac : IsAC A) (hv : A.vcDim ≤ 2) (h5 : 5 ≤ (shat1 A).card)
    (hge : (shat1 A).card + ((shat1 A).card - 2).choose 2 ≤ A.card) :
    A.card ≤ (shatteredPairs A).card := by
  have hq := vc2_ac_quadratic_deficit ((shat1 A).card - 2) (by omega) _ hac hv rfl hge
  omega

/-- Ground-set version of `vc2_ac_card_le_choose_two`: for `4 ≤ V.card` and `usedPoints A ⊆ V`,
`A.card ≤ V.card.choose 2`. -/
theorem vc2_ac_card_le_choose_two_on [Fintype α] {A : Finset (Finset α)} {V : Finset α}
    (hac : IsAC A) (hv : A.vcDim ≤ 2) (hsub : usedPoints A ⊆ V) (h4 : 4 ≤ V.card) :
    A.card ≤ V.card.choose 2 := by
  by_cases hs4 : 4 ≤ (shat1 A).card
  · exact (vc2_ac_card_le_choose_two hac hv hs4).trans
      (Nat.choose_le_choose 2 (card_le_card ((shat1_subset_used A).trans hsub)))
  · have hsp : A.card ≤ (shat1 A).card.choose ((shat1 A).card / 2) :=
      ac_card_le_shatter_sperner hac Subset.rfl
    have hle3 : A.card ≤ 3 := by
      interval_cases h : (shat1 A).card <;> norm_num [Nat.choose] at hsp <;> omega
    have h6 : 6 ≤ V.card.choose 2 := (show 6 = Nat.choose 4 2 by decide).trans_le (Nat.choose_le_choose 2 h4)
    omega

private theorem compl_ac_q {F : Finset (Finset α)} {Q : Finset α}
    (hsub : ∀ A ∈ F, A ⊆ Q) (hac : IsAC F) : IsAC (F.image fun A => Q \ A) := by
  intro X hX Y hY hXY
  obtain ⟨A, hA, rfl⟩ := mem_image.mp hX
  obtain ⟨B, hB, rfl⟩ := mem_image.mp hY
  have hBA : B ⊆ A := fun i hiB => by
    by_contra hniA
    exact (mem_sdiff.mp (hXY (mem_sdiff.mpr ⟨hsub B hB hiB, hniA⟩))).2 hiB
  rw [hac B hB A hA hBA]

private theorem compl_vc_q {F : Finset (Finset α)} {Q : Finset α} {d : ℕ}
    (hv : F.vcDim ≤ d) : (F.image fun A => Q \ A).vcDim ≤ d := by
  refine vc_iff.mpr fun E hE => ?_
  have hEQ : E ⊆ Q := by
    obtain ⟨X, hX, hEX⟩ := hE.exists_superset
    obtain ⟨_, _, rfl⟩ := mem_image.mp hX
    exact hEX.trans sdiff_subset
  have hFsh : F.Shatters E := fun S hSE => by
    obtain ⟨X, hX, hEq⟩ := hE (sdiff_subset : E \ S ⊆ E)
    obtain ⟨A, hA, rfl⟩ := mem_image.mp hX
    refine ⟨A, hA, ?_⟩
    ext i; simp only [mem_inter]
    constructor
    · rintro ⟨hiE, hiA⟩
      by_contra hniS
      have : i ∈ E ∩ (Q \ A) := by rw [hEq]; exact mem_sdiff.mpr ⟨hiE, hniS⟩
      exact (mem_sdiff.mp (mem_inter.mp this).2).2 hiA
    · intro hiS
      have hiE : i ∈ E := hSE hiS
      refine ⟨hiE, ?_⟩
      by_contra hniA
      have : i ∈ E \ S := by rw [← hEq]; exact mem_inter.mpr ⟨hiE, mem_sdiff.mpr ⟨hEQ hiE, hniA⟩⟩
      exact (mem_sdiff.mp this).2 hiS
  exact hFsh.card_le_vcDim.trans hv

/-- Universal interior exclusion for ALL `m ≥ 7`: assuming gap-one classification on `≤ m - 1`
points, no VC-2 antichain on `m` points with all sizes in `[3, m - 3]` has cardinality `m.choose 2 - 1`. -/
theorem interior_ne_choose_minus_one_of_prev [Fintype α] {m : ℕ} (hm7 : 7 ≤ m)
    (hprev : ∀ G : Finset (Finset α), G.Nonempty → IsAC G → G.vcDim ≤ 2 → Large 2 G →
      (shadow 2 G).card ≤ G.card + 1 → (usedPoints G).card ≤ m - 1 →
      Layer 2 G ∨ ∃ r X, 3 ≤ r ∧ (usedPoints G).card = r + 2 ∧
        X ∈ (usedPoints G).powersetCard r ∧ G = (usedPoints G).powersetCard r \ {X})
    {F : Finset (Finset α)} {Q : Finset α} (hQm : Q.card = m)
    (hsub : ∀ A ∈ F, A ⊆ Q ∧ 3 ≤ A.card ∧ A.card ≤ m - 3)
    (hac : IsAC F) (hv : F.vcDim ≤ 2) :
    F.card ≠ m.choose 2 - 1 := by
  intro hFcard
  obtain ⟨u, huQ⟩ := card_pos.mp (by omega : 0 < Q.card)
  set k := m - 1
  set V := Q.erase u
  have hVk : V.card = k := by
    have : V.card + 1 = Q.card := card_erase_add_one huQ
    omega
  have hch_m : m.choose 2 = k.choose 2 + k := by
    have := choose_two_succ k; rwa [show k + 1 = m by omega] at this
  have hch_k : k.choose 2 = (k - 1).choose 2 + (k - 1) := by
    have := choose_two_succ (k - 1); rwa [show k - 1 + 1 = k by omega] at this
  -- Step 1: `|G_{-u}| ≤ k.choose 2 - 2` for any interior family `G` of size `m.choose 2 - 1`.
  have homit_le : ∀ (G : Finset (Finset α)),
      (∀ A ∈ G, A ⊆ Q ∧ 3 ≤ A.card ∧ A.card ≤ m - 3) → IsAC G → G.vcDim ≤ 2 → G.card = m.choose 2 - 1 →
      (G.nonMemberSubfamily u).card ≤ k.choose 2 - 2 := by
    intro G hGsub hGac hGvc hGcard
    set N := G.nonMemberSubfamily u
    set M := G.memberSubfamily u
    have hpart : M.card + N.card = m.choose 2 - 1 := by
      have : M.card + N.card = G.card := card_memberSubfamily_add_card_nonMemberSubfamily u G
      omega
    have hNV : usedPoints N ⊆ V := fun i hi => by
      obtain ⟨A, hAN, hiA⟩ := mem_used.mp hi
      obtain ⟨hAG, hnu⟩ := mem_nonMemberSubfamily.mp hAN
      exact mem_erase.mpr ⟨fun e => hnu (e ▸ hiA), (hGsub A hAG).1 hiA⟩
    by_contra! hNbig
    have hch_k_ge15 : 15 ≤ k.choose 2 := (show 15 = Nat.choose 6 2 by decide).trans_le (Nat.choose_le_choose 2 (by omega))
    have hN_ne : N.Nonempty := card_pos.mp (by omega)
    have hN_ac : IsAC N := hGac.subfamily (omit_sub G u)
    have hN_vc : N.vcDim ≤ 2 := subfamily_vc hGvc (omit_sub G u)
    have hN_l2 : Large 2 N := fun A hA => (hGsub A (omit_sub G u hA)).2.1
    have hN_sh_le : (shadow 2 N).card ≤ k.choose 2 := by
      have hsub2 : shadow 2 N ⊆ V.powersetCard 2 := fun E hE => by
        obtain ⟨hEc, A, hAN, hEA⟩ := mem_shadow.mp hE
        exact mem_powersetCard.mpr ⟨hEA.trans ((in_used hAN).trans hNV), hEc⟩
      have := (card_le_card hsub2).trans_eq (card_powersetCard 2 V)
      rwa [hVk] at this
    have hN_u_le : (usedPoints N).card ≤ k := hVk ▸ card_le_card hNV
    have hN_u_ge : k ≤ (usedPoints N).card := by
      by_contra! hlt
      have hsub2 : shadow 2 N ⊆ (usedPoints N).powersetCard 2 := fun E hE => by
        obtain ⟨hEc, A, hAN, hEA⟩ := mem_shadow.mp hE
        exact mem_powersetCard.mpr ⟨hEA.trans (in_used hAN), hEc⟩
      have h1 := (dimension_two_shadow hN_ne hN_ac hN_vc hN_l2).1
      have h2 := (card_le_card hsub2).trans_eq (card_powersetCard 2 (usedPoints N))
      have h3 := Nat.choose_le_choose 2 (show (usedPoints N).card ≤ k - 1 by omega)
      omega
    have hUN_eq : usedPoints N = V := eq_of_subset_of_card_le hNV (by omega)
    have hN_cls := hprev N hN_ne hN_ac hN_vc hN_l2 (by omega) hN_u_le
    have hN_has_om : ∃ X ∈ V.powersetCard (k - 2), V.powersetCard (k - 2) \ {X} ⊆ N := by
      rcases hN_cls with ⟨r, U, hr, hU, hNeq⟩ | ⟨r, X, hr, hUr, hXp, hNeq⟩
      · have hUV : U = V := by
          rw [← hUN_eq]; ext i; simp only [mem_used, hNeq, mem_powersetCard]
          constructor
          · intro hiU
            obtain ⟨R, hR⟩ := card_pos.mp (show 0 < ((U.erase i).powersetCard (r - 1)).card by
              rw [card_powersetCard, show (U.erase i).card = r + 1 by have := card_erase_add_one hiU; omega]
              exact Nat.choose_pos (by omega))
            obtain ⟨hRU, hRc⟩ := mem_powersetCard.mp hR
            exact ⟨insert i R, ⟨insert_subset_iff.mpr ⟨hiU, hRU.trans (erase_subset _ _)⟩, by
              rw [card_insert_of_notMem (fun h => (mem_erase.mp (hRU h)).1 rfl), hRc]; omega⟩,
              mem_insert_self _ _⟩
          · rintro ⟨B, ⟨hBU, _⟩, hiB⟩; exact hBU hiB
        subst hUV
        have hrk : r = k - 2 := by omega
        subst hrk
        obtain ⟨X, hX⟩ := card_pos.mp (show 0 < (V.powersetCard (k - 2)).card by
          rw [card_powersetCard, hVk]; exact Nat.choose_pos (by omega))
        exact ⟨X, hX, sdiff_subset.trans hNeq.symm.subset⟩
      · rw [hUN_eq] at hUr hXp hNeq
        have hrk : r = k - 2 := by omega
        subst hrk
        exact ⟨X, hXp, hNeq.symm.subset⟩
    obtain ⟨X, hXp, hXsub⟩ := hN_has_om
    obtain ⟨hXV, hXc⟩ := mem_powersetCard.mp hXp
    have hM_ge : k - 1 ≤ M.card := by
      have := (dimension_two_shadow hN_ne hN_ac hN_vc hN_l2).1; omega
    have hexS : ∃ S ∈ M, ¬ (S ⊆ X ∧ S.card = k - 3) := by
      by_contra! hall
      have hsub5 : M ⊆ X.powersetCard (k - 3) := fun S hS => mem_powersetCard.mpr (hall S hS)
      have h1 := (card_le_card hsub5).trans_eq (card_powersetCard (k - 3) X)
      rw [hXc, ← Nat.choose_symm (by omega : k - 3 ≤ k - 2),
        show k - 2 - (k - 3) = 1 by omega, Nat.choose_one_right] at h1
      omega
    obtain ⟨S, hSM, hSnot⟩ := hexS
    obtain ⟨huSG, hnuS⟩ := mem_memberSubfamily.mp hSM
    have hSV : S ⊆ V := fun i hi => mem_erase.mpr
      ⟨fun e => hnuS (e ▸ hi), (hGsub _ huSG).1 (mem_insert_of_mem hi)⟩
    have hSc_le : S.card ≤ k - 3 := by
      have := (hGsub _ huSG).2.2; rw [card_insert_of_notMem hnuS] at this; omega
    have hVX_c : (V \ X).card = 2 := by rw [card_sdiff_of_subset hXV, hVk, hXc]; omega
    have hT_ex : ∃ T ⊆ V \ S, T.card = 3 ∧ ¬ (V \ X ⊆ T) := by
      by_cases hSmax : S.card = k - 3
      · refine ⟨V \ S, Subset.rfl, by rw [card_sdiff_of_subset hSV, hVk, hSmax]; omega, fun hsub => ?_⟩
        apply hSnot; refine ⟨fun i hiS => ?_, hSmax⟩
        by_contra hniX
        exact (mem_sdiff.mp (hsub (mem_sdiff.mpr ⟨hSV hiS, hniX⟩))).2 hiS
      · obtain ⟨p, hp⟩ := card_pos.mp (by omega : 0 < (V \ X).card)
        have hrem : 3 ≤ ((V \ S).erase p).card := by
          have h1 : (V \ S).card = k - S.card := by rw [card_sdiff_of_subset hSV, hVk]
          by_cases hpVS : p ∈ V \ S
          · have := card_erase_add_one hpVS; omega
          · rw [erase_eq_of_notMem hpVS]; omega
        obtain ⟨T, hTsub, hTc⟩ := exists_subset_card_eq hrem
        refine ⟨T, hTsub.trans (erase_subset _ _), hTc, fun hsub => ?_⟩
        exact (mem_erase.mp (hTsub (hsub hp))).1 rfl
    obtain ⟨T, hTVS, hTc, hnotVX⟩ := hT_ex
    have hTV : T ⊆ V := hTVS.trans sdiff_subset
    have hVTc : (V \ T).card = k - 3 := by rw [card_sdiff_of_subset hTV, hVk, hTc]
    have hshT : G.Shatters T := fun E hET => by
      rcases E.eq_empty_or_nonempty with rfl | hEne
      · refine ⟨insert u S, huSG, ?_⟩
        ext i; simp only [mem_inter, mem_insert, notMem_empty, iff_false]
        rintro ⟨hiT, rfl | hiS⟩
        · exact (mem_erase.mp (hTV hiT)).1 rfl
        · exact (mem_sdiff.mp (hTVS hiT)).2 hiS
      · have hEc_pos : 1 ≤ E.card := card_pos.mpr hEne
        have hEc_le : E.card ≤ 3 := hTc ▸ card_le_card hET
        by_cases hE1 : E.card = 1
        · let Y := V \ (T \ E)
          have hTE_sub : T \ E ⊆ V := sdiff_subset.trans hTV
          have hTE_c : (T \ E).card = 2 := by rw [card_sdiff_of_subset hET, hTc, hE1]
          have hYp : Y ∈ V.powersetCard (k - 2) := mem_powersetCard.mpr
            ⟨sdiff_subset, by rw [card_sdiff_of_subset hTE_sub, hVk, hTE_c]⟩
          have hYneX : Y ≠ X := fun he => by
            apply hnotVX
            have h1 := congrArg (fun Z => V \ Z) he
            dsimp only [Y] at h1
            rw [Finset.sdiff_sdiff_eq_self hTE_sub] at h1
            rw [← h1]; exact sdiff_subset
          refine ⟨Y, omit_sub G u (hXsub (mem_sdiff.mpr ⟨hYp, fun hm => hYneX (mem_singleton.mp hm)⟩)), ?_⟩
          ext i; simp only [Y, mem_inter, mem_sdiff]
          exact ⟨fun ⟨hiT, _, hnot⟩ => by by_contra hniE; exact hnot ⟨hiT, hniE⟩,
            fun hiE => ⟨hET hiE, hTV (hET hiE), fun h => h.2 hiE⟩⟩
        · by_cases hE2 : E.card = 2
          · obtain ⟨t0, ht0_eq⟩ := card_eq_one.mp (show (T \ E).card = 1 by
              rw [card_sdiff_of_subset hET, hTc, hE2])
            have ht0_mem : t0 ∈ T \ E := ht0_eq ▸ mem_singleton_self t0
            have hexq : ∃ q ∈ V \ T, V \ {t0, q} ≠ X := by
              obtain ⟨q1, hq1, q2, hq2, hne⟩ := one_lt_card.mp (by omega : 1 < (V \ T).card)
              by_cases h1 : V \ {t0, q1} = X
              · refine ⟨q2, hq2, fun h2 => hne ?_⟩
                have h3 : V \ {t0, q1} = V \ {t0, q2} := h1.trans h2.symm
                have hs1 : ({t0, q1} : Finset α) ⊆ V := insert_subset_iff.mpr
                  ⟨hTV (mem_sdiff.mp ht0_mem).1, singleton_subset_iff.mpr (mem_sdiff.mp hq1).1⟩
                have hs2 : ({t0, q2} : Finset α) ⊆ V := insert_subset_iff.mpr
                  ⟨hTV (mem_sdiff.mp ht0_mem).1, singleton_subset_iff.mpr (mem_sdiff.mp hq2).1⟩
                have h4 := congrArg (fun Z => V \ Z) h3
                rw [Finset.sdiff_sdiff_eq_self hs1, Finset.sdiff_sdiff_eq_self hs2] at h4
                have hm : q1 ∈ ({t0, q2} : Finset α) := h4 ▸ mem_insert_of_mem (mem_singleton_self _)
                have hq1t0 : q1 ≠ t0 := fun e => (mem_sdiff.mp hq1).2 (e ▸ (mem_sdiff.mp ht0_mem).1)
                exact mem_singleton.mp ((mem_insert.mp hm).resolve_left hq1t0)
              · exact ⟨q1, hq1, h1⟩
            obtain ⟨q, hqVT, hneX⟩ := hexq
            have ht0q : t0 ≠ q := fun e => (mem_sdiff.mp hqVT).2 (e ▸ (mem_sdiff.mp ht0_mem).1)
            have hs_sub : ({t0, q} : Finset α) ⊆ V := insert_subset_iff.mpr
              ⟨hTV (mem_sdiff.mp ht0_mem).1, singleton_subset_iff.mpr (mem_sdiff.mp hqVT).1⟩
            have hYp : V \ {t0, q} ∈ V.powersetCard (k - 2) := mem_powersetCard.mpr
              ⟨sdiff_subset, by rw [card_sdiff_of_subset hs_sub, hVk, card_pair ht0q]⟩
            refine ⟨V \ {t0, q}, omit_sub G u (hXsub (mem_sdiff.mpr ⟨hYp, fun hm => hneX (mem_singleton.mp hm)⟩)), ?_⟩
            ext i; simp only [mem_inter, mem_sdiff, mem_insert, mem_singleton, not_or]
            constructor
            · rintro ⟨hiT, _, hnit0, _⟩
              by_contra hniE
              have : i ∈ T \ E := mem_sdiff.mpr ⟨hiT, hniE⟩
              rw [ht0_eq, mem_singleton] at this
              exact hnit0 this
            · intro hiE
              refine ⟨hET hiE, hTV (hET hiE), fun he => (mem_sdiff.mp ht0_mem).2 (he ▸ hiE),
                fun he => (mem_sdiff.mp hqVT).2 (he ▸ hET hiE)⟩
          · have hETeq : E = T := eq_of_subset_of_card_le hET (by omega)
            have hge2 : 2 ≤ ((V \ T).powersetCard 2).card := by
              rw [card_powersetCard, hVTc]
              exact (show 2 ≤ Nat.choose 3 2 by decide).trans (Nat.choose_le_choose 2 (by omega))
            obtain ⟨P1, hP1, P2, hP2, hneP⟩ := one_lt_card.mp (by omega : 1 < ((V \ T).powersetCard 2).card)
            have hexP : ∃ P ∈ (V \ T).powersetCard 2, V \ P ≠ X := by
              by_cases h1 : V \ P1 = X
              · refine ⟨P2, hP2, fun h2 => hneP ?_⟩
                have h3 : V \ P1 = V \ P2 := h1.trans h2.symm
                have h4 := congrArg (fun Z => V \ Z) h3
                rw [Finset.sdiff_sdiff_eq_self ((mem_powersetCard.mp hP1).1.trans sdiff_subset),
                  Finset.sdiff_sdiff_eq_self ((mem_powersetCard.mp hP2).1.trans sdiff_subset)] at h4
                exact h4
              · exact ⟨P1, hP1, h1⟩
            obtain ⟨P, hPp, hneX⟩ := hexP
            obtain ⟨hPVT, hPc⟩ := mem_powersetCard.mp hPp
            have hPV : P ⊆ V := hPVT.trans sdiff_subset
            have hYp : V \ P ∈ V.powersetCard (k - 2) := mem_powersetCard.mpr
              ⟨sdiff_subset, by rw [card_sdiff_of_subset hPV, hVk, hPc]⟩
            refine ⟨V \ P, omit_sub G u (hXsub (mem_sdiff.mpr ⟨hYp, fun hm => hneX (mem_singleton.mp hm)⟩)), ?_⟩
            rw [hETeq]
            ext i; simp only [mem_inter, mem_sdiff]
            exact ⟨fun h => h.1, fun hiT => ⟨hiT, hTV hiT, fun hiP => (mem_sdiff.mp (hPVT hiP)).2 hiT⟩⟩
    have := hshT.card_le_vcDim.trans hGvc
    omega
  -- Step 2: Apply `homit_le` to both `F` and `Fc` to get `m ≤ |M|, |N|`.
  have hNu_le := homit_le F hsub hac hv hFcard
  let Fc := F.image fun A => Q \ A
  have hFc_inj : Set.InjOn (fun A => Q \ A) (F : Set (Finset α)) := fun A hA B hB heq => by
    have h := congrArg (fun Z => Q \ Z) heq
    dsimp only at h
    rwa [Finset.sdiff_sdiff_eq_self (hsub A hA).1, Finset.sdiff_sdiff_eq_self (hsub B hB).1] at h
  have hFc_card : Fc.card = m.choose 2 - 1 := by rw [card_image_of_injOn hFc_inj, hFcard]
  have hFc_sub : ∀ B ∈ Fc, B ⊆ Q ∧ 3 ≤ B.card ∧ B.card ≤ m - 3 := by
    intro B hB
    obtain ⟨A, hA, rfl⟩ := mem_image.mp hB
    obtain ⟨hAQ, hA3, hAm⟩ := hsub A hA
    exact ⟨sdiff_subset, by rw [card_sdiff_of_subset hAQ, hQm]; omega,
      by rw [card_sdiff_of_subset hAQ, hQm]; omega⟩
  have hFc_omit_le := homit_le Fc hFc_sub (compl_ac_q (fun A hA => (hsub A hA).1) hac) (compl_vc_q hv) hFc_card
  have hMu_eq : (F.memberSubfamily u).card = (Fc.nonMemberSubfamily u).card := by
    refine card_bij (fun S _ => Q \ insert u S) ?_ ?_ ?_
    · intro S hS
      obtain ⟨huSF, _⟩ := mem_memberSubfamily.mp hS
      exact mem_nonMemberSubfamily.mpr ⟨mem_image_of_mem _ huSF, fun hm => (mem_sdiff.mp hm).2 (mem_insert_self _ _)⟩
    · intro S1 h1 S2 h2 heq
      obtain ⟨h1F, hnu1⟩ := mem_memberSubfamily.mp h1
      obtain ⟨h2F, hnu2⟩ := mem_memberSubfamily.mp h2
      have h := congrArg (fun Z => Q \ Z) heq
      rw [Finset.sdiff_sdiff_eq_self (hsub _ h1F).1, Finset.sdiff_sdiff_eq_self (hsub _ h2F).1] at h
      have h' := congrArg (·.erase u) h
      simpa [erase_insert hnu1, erase_insert hnu2] using h'
    · intro B hB
      obtain ⟨hBFc, hnuB⟩ := mem_nonMemberSubfamily.mp hB
      obtain ⟨A, hAF, rfl⟩ := mem_image.mp hBFc
      have huA : u ∈ A := by by_contra hnuA; exact hnuB (mem_sdiff.mpr ⟨huQ, hnuA⟩)
      exact ⟨A.erase u, mem_memberSubfamily.mpr ⟨by rwa [insert_erase huA], notMem_erase u A⟩,
        by rw [insert_erase huA]⟩
  set M := F.memberSubfamily u
  set N := F.nonMemberSubfamily u
  have hpart : M.card + N.card = m.choose 2 - 1 := by
    have : M.card + N.card = F.card := card_memberSubfamily_add_card_nonMemberSubfamily u F
    omega
  have hM_ge : k + 1 ≤ M.card := by omega
  have hN_ge : k + 1 ≤ N.card := by omega
  -- Step 3: Disjointness of `shat M` and `shat N` inside `V.powersetCard 2` + `vc2_ac_quadratic_deficit`.
  have hMu_used : usedPoints M ⊆ V := fun i hi => by
    obtain ⟨S, hS, hiS⟩ := mem_used.mp hi
    obtain ⟨huSF, hnuS⟩ := mem_memberSubfamily.mp hS
    exact mem_erase.mpr ⟨fun e => hnuS (e ▸ hiS), (hsub _ huSF).1 (mem_insert_of_mem hiS)⟩
  have hNu_used : usedPoints N ⊆ V := fun i hi => by
    obtain ⟨A, hAN, hiA⟩ := mem_used.mp hi
    obtain ⟨hAF, hnuA⟩ := mem_nonMemberSubfamily.mp hAN
    exact mem_erase.mpr ⟨fun e => hnuA (e ▸ hiA), (hsub A hAF).1 hiA⟩
  have hdisj_sh : Disjoint (shatteredPairs M) (shatteredPairs N) :=
    disjoint_left.mpr fun E h1 h2 => no_common_trace hv (mem_filter.mp h1).2
      (mem_shatterer.mp (mem_filter.mp h1).1) (mem_shatterer.mp (mem_filter.mp h2).1)
  have hsh_sum_le : (shatteredPairs M).card + (shatteredPairs N).card ≤ k.choose 2 := by
    have hsub2 : shatteredPairs M ∪ shatteredPairs N ⊆ V.powersetCard 2 := union_subset
      (fun E hE => by
        obtain ⟨hsh, hEc⟩ := mem_filter.mp hE
        obtain ⟨B, hB, hEB⟩ := (mem_shatterer.mp hsh).exists_superset
        exact mem_powersetCard.mpr ⟨hEB.trans ((in_used hB).trans hMu_used), hEc⟩)
      (fun E hE => by
        obtain ⟨hsh, hEc⟩ := mem_filter.mp hE
        obtain ⟨B, hB, hEB⟩ := (mem_shatterer.mp hsh).exists_superset
        exact mem_powersetCard.mpr ⟨hEB.trans ((in_used hB).trans hNu_used), hEc⟩)
    have hc := card_le_card hsub2
    rw [card_union_of_disjoint hdisj_sh, card_powersetCard, hVk] at hc
    exact hc
  have hM_def_le : M.card + 3 ≤ k + (shatteredPairs M).card := by
    have hM := vc2_ac_shat_deficit_le_on (A := M) (link_ac hac u) (member_vc_q hv u) hMu_used (by omega) (by omega)
    omega
  have hN_def_le : N.card + 3 ≤ k + (shatteredPairs N).card := by
    have hN := vc2_ac_shat_deficit_le_on (A := N) (hac.subfamily (omit_sub F u)) (subfamily_vc hv (omit_sub F u))
      hNu_used (by omega) (by omega)
    omega
  set t1 := M.card - (shatteredPairs M).card
  set t2 := N.card - (shatteredPairs N).card
  have ht1_le : t1 ≤ k - 3 := by omega
  have ht2_le : t2 ≤ k - 3 := by omega
  have ht_sum : k - 1 ≤ t1 + t2 := by omega
  have ht1_ge2 : 2 ≤ t1 := by omega
  have ht2_ge2 : 2 ≤ t2 := by omega
  -- Contrapositive of `vc2_ac_quadratic_deficit_on` gives `M.card ≤ k + (k - 1 - t1).choose 2`.
  have hcard_ub : ∀ (B : Finset (Finset α)), IsAC B → B.vcDim ≤ 2 → usedPoints B ⊆ V →
      k + 1 ≤ B.card → 2 ≤ B.card - (shatteredPairs B).card → B.card - (shatteredPairs B).card ≤ k - 3 →
      B.card ≤ k + (k - 1 - (B.card - (shatteredPairs B).card)).choose 2 := by
    intro B hBac hBvc hBV hBge ht2' htle'
    set t := B.card - (shatteredPairs B).card
    by_cases ht_max : t = k - 3
    · rw [ht_max, show k - 1 - (k - 3) = 2 by omega, show Nat.choose 2 2 = 1 by decide]
      by_contra! hgt
      have := vc2_ac_shat_deficit_le_four_on hBac hBvc hBV (by omega) (by omega)
      omega
    · set s := k - 1 - t
      have hs3 : 3 ≤ s := by omega
      by_contra! hgt
      have := vc2_ac_quadratic_deficit_on hs3 hBac hBvc hBV (by omega)
      omega
  have hM_ub := hcard_ub M (link_ac hac u) (member_vc_q hv u) hMu_used hM_ge ht1_ge2 ht1_le
  have hN_ub := hcard_ub N (hac.subfamily (omit_sub F u)) (subfamily_vc hv (omit_sub F u))
    hNu_used hN_ge ht2_ge2 ht2_le
  set a := k - 1 - t1
  set b := k - 1 - t2
  have ha2 : 2 ≤ a := by omega
  have hb2 : 2 ≤ b := by omega
  have hab : a + b ≤ k - 1 := by omega
  have hadd := choose_two_add a b
  have h4le : 4 ≤ a * b := Nat.mul_le_mul ha2 hb2
  have hch_mono : (a + b).choose 2 ≤ (k - 1).choose 2 := Nat.choose_le_choose 2 hab
  -- `M.card + N.card ≤ 2*k + (k-1).choose 2 - 4 < 2*k + (k-1).choose 2 - 2 = m.choose 2 - 1`!
  omega

private theorem shatter_cross_layer_q {G : Finset (Finset α)} {U X : Finset α}
    {r : ℕ} {y e : α}
    (hr : 3 ≤ r) (hU : U.card = r + 2) (hnyU : y ∉ U) (heU : e ∈ U)
    (hye : ({y, e} : Finset α) ∈ G)
    (hH_sub : U.powersetCard r \ {X} ⊆ G) (hneX : e ∉ X) :
    ¬ G.vcDim ≤ 2 := by
  intro hv
  have her_card : (U.erase e).card = r + 1 := by have := card_erase_add_one heU; omega
  have hT_exists : ∃ T ∈ (U.erase e).powersetCard 3, T ≠ X := by
    have h4 : 4 ≤ ((U.erase e).powersetCard 3).card := by
      rw [card_powersetCard, her_card]
      exact (show 4 = Nat.choose 4 3 by decide).trans_le (Nat.choose_le_choose 3 (by omega))
    obtain ⟨T1, hT1, T2, hT2, hne⟩ := one_lt_card.mp (by omega : 1 < ((U.erase e).powersetCard 3).card)
    by_cases h1 : T1 = X
    · exact ⟨T2, hT2, fun h2 => hne (h1.trans h2.symm)⟩
    · exact ⟨T1, hT1, h1⟩
  obtain ⟨T, hTp, hTneX⟩ := hT_exists
  obtain ⟨hTsub, hTc⟩ := mem_powersetCard.mp hTp
  have hTU : T ⊆ U := hTsub.trans (erase_subset _ _)
  have hneT : e ∉ T := fun h => (mem_erase.mp (hTsub h)).1 rfl
  have hUTc : (U \ T).card = r - 1 := by rw [card_sdiff_of_subset hTU, hU, hTc]; omega
  have heUT : e ∈ U \ T := mem_sdiff.mpr ⟨heU, hneT⟩
  have hsh : G.Shatters T := fun S hST => by
    rcases S.eq_empty_or_nonempty with rfl | hSne
    · refine ⟨{y, e}, hye, ?_⟩
      ext j; simp only [mem_inter, mem_insert, mem_singleton, notMem_empty, iff_false]
      rintro ⟨hjT, rfl | rfl⟩
      · exact hnyU (hTU hjT)
      · exact hneT hjT
    · have hSc_pos : 1 ≤ S.card := card_pos.mpr hSne
      have hSc_le : S.card ≤ 3 := hTc ▸ card_le_card hST
      by_cases hfull : S.card = r
      · have hSeq : S = T := eq_of_subset_of_card_le hST (by omega)
        rw [hSeq]
        exact ⟨T, hH_sub (mem_sdiff.mpr ⟨mem_powersetCard.mpr ⟨hTU, by omega⟩,
          fun hm => hTneX (mem_singleton.mp hm)⟩), inter_self _⟩
      · have hrem : r - S.card - 1 ≤ ((U \ T).erase e).card := by
          have := card_erase_add_one heUT; omega
        obtain ⟨R, hRsub, hRc⟩ := exists_subset_card_eq hrem
        have hdisjSR : Disjoint S (insert e R) := disjoint_left.mpr fun j hjS hjR => by
          rcases mem_insert.mp hjR with rfl | hjR'
          · exact hneT (hST hjS)
          · exact (mem_sdiff.mp (mem_of_mem_erase (hRsub hjR'))).2 (hST hjS)
        have hneR : e ∉ R := fun h => (mem_erase.mp (hRsub h)).1 rfl
        have hmem_pow : S ∪ insert e R ∈ U.powersetCard r := mem_powersetCard.mpr
          ⟨union_subset (hST.trans hTU) (insert_subset_iff.mpr
            ⟨heU, hRsub.trans ((erase_subset _ _).trans sdiff_subset)⟩), by
            rw [card_union_of_disjoint hdisjSR, card_insert_of_notMem hneR, hRc]; omega⟩
        have hneX' : S ∪ insert e R ≠ X := fun he =>
          hneX (he ▸ mem_union_right _ (mem_insert_self _ _))
        refine ⟨S ∪ insert e R, hH_sub (mem_sdiff.mpr ⟨hmem_pow, fun hm => hneX' (mem_singleton.mp hm)⟩), ?_⟩
        ext j; simp only [mem_inter, mem_union, mem_insert]
        constructor
        · rintro ⟨hjT, hjS | rfl | hjR⟩
          · exact hjS
          · exact (hneT hjT).elim
          · exact ((mem_sdiff.mp (mem_of_mem_erase (hRsub hjR))).2 hjT).elim
        · intro hjS; exact ⟨hST hjS, Or.inl hjS⟩
  have := hsh.card_le_vcDim.trans hv
  omega

/-- Universal gap-one classification step for EVERY `m ≥ 7`:
assuming gap-one classification on `≤ m - 1` points and pair-shadow completeness on `≤ m`
points, every nonempty gap-one VC-2 antichain (`Large 2 F`) on `≤ m` points is either
`Layer 2 F` or a single-omission layer `Q.powersetCard r \ {X}` (`3 ≤ r`, `|Q| = r + 2`). -/
theorem gap_one_classify_step [Fintype α] {m : ℕ} (hm7 : 7 ≤ m)
    (hprev : ∀ G : Finset (Finset α), G.Nonempty → IsAC G → G.vcDim ≤ 2 → Large 2 G →
      (shadow 2 G).card ≤ G.card + 1 → (usedPoints G).card ≤ m - 1 →
      Layer 2 G ∨ ∃ r X, 3 ≤ r ∧ (usedPoints G).card = r + 2 ∧
        X ∈ (usedPoints G).powersetCard r ∧ G = (usedPoints G).powersetCard r \ {X})
    (hcomp_all : ∀ G : Finset (Finset α), IsAC G → G.vcDim ≤ 2 → Large 2 G →
      (shadow 2 G).card ≤ G.card + 1 → (usedPoints G).card ≤ m →
      ∀ u ∈ usedPoints G, ∀ v ∈ usedPoints G, u ≠ v → v ∈ nbr u G)
    {F : Finset (Finset α)} (hne : F.Nonempty) (hac : IsAC F)
    (hv : F.vcDim ≤ 2) (hl : Large 2 F)
    (hgap : (shadow 2 F).card ≤ F.card + 1) (hsize : (usedPoints F).card ≤ m) :
    Layer 2 F ∨
      ∃ r X, 3 ≤ r ∧ (usedPoints F).card = r + 2 ∧
        X ∈ (usedPoints F).powersetCard r ∧ F = (usedPoints F).powersetCard r \ {X} := by
  by_cases hlt : (usedPoints F).card ≤ m - 1
  · exact hprev F hne hac hv hl hgap hlt
  set Q := usedPoints F
  have hQm : Q.card = m := by omega
  have hcomp := hcomp_all F hac hv hl hgap hsize
  have hsh_eq : shadow 2 F = Q.powersetCard 2 := by
    ext E; simp only [mem_shadow, mem_powersetCard]
    constructor
    · rintro ⟨hc, A, hA, hEA⟩; exact ⟨hEA.trans (in_used hA), hc⟩
    · rintro ⟨hEQ, hEc⟩
      obtain ⟨x, hx, y, hy, hxy⟩ := one_lt_card.mp (by omega : 1 < E.card)
      obtain ⟨_, A, hA, hxA, hyA⟩ := mem_nbr.mp (hcomp x (hEQ hx) y (hEQ hy) hxy)
      have hE_eq : ({x, y} : Finset α) = E := eq_of_subset_of_card_le
        (insert_subset_iff.mpr ⟨hx, singleton_subset_iff.mpr hy⟩) (by rw [card_pair hxy, hEc])
      exact ⟨hEc, A, hA, hE_eq ▸ insert_subset_iff.mpr ⟨hxA, singleton_subset_iff.mpr hyA⟩⟩
  have hsh_card : (shadow 2 F).card = m.choose 2 := by rw [hsh_eq, card_powersetCard, hQm]
  have hle := (dimension_two_shadow hne hac hv hl).1
  by_cases heq : F.card = (shadow 2 F).card
  · exact Or.inl ((dimension_two_shadow hne hac hv hl).2.mp heq)
  have hch_m_ge21 : 21 ≤ m.choose 2 := (show 21 = Nat.choose 7 2 by decide).trans_le (Nat.choose_le_choose 2 hm7)
  have hFcard : F.card = m.choose 2 - 1 := by omega
  have hch_step : m.choose 2 = (m - 1).choose 2 + (m - 1) := by
    have := choose_two_succ (m - 1); rwa [show m - 1 + 1 = m by omega] at this
  have hle_m2 : ∀ A ∈ F, A.card ≤ m - 2 := by
    intro A hA
    by_contra! hgt
    have hAQ : A ⊆ Q := in_used hA
    have hAc_le : A.card ≤ m := hQm ▸ card_le_card hAQ
    by_cases hAm : A.card = m
    · have hAQeq : A = Q := eq_of_subset_of_card_le hAQ (by omega)
      have hF1 : F ⊆ {A} := fun B hB => mem_singleton.mpr (hac B hB A hA (hAQeq ▸ in_used hB))
      have := (card_le_card hF1).trans_eq (card_singleton A)
      omega
    · have hAm1 : A.card = m - 1 := by omega
      obtain ⟨v, hv_eq⟩ := card_eq_one.mp (show (Q \ A).card = 1 by rw [card_sdiff_of_subset hAQ, hQm, hAm1]; omega)
      have hv_mem : v ∈ Q \ A := hv_eq ▸ mem_singleton_self v
      have hvQ : v ∈ Q := (mem_sdiff.mp hv_mem).1
      have hsub_link : F.erase A ⊆ (F.memberSubfamily v).image (insert v) := fun B hB => by
        obtain ⟨hBA, hBF⟩ := mem_erase.mp hB
        have hvB : v ∈ B := by
          by_contra hnvB
          have hsubA : B ⊆ A := fun i hiB => by
            by_contra hniA
            have hiQA : i ∈ Q \ A := mem_sdiff.mpr ⟨in_used hBF hiB, hniA⟩
            rw [hv_eq, mem_singleton] at hiQA
            exact hnvB (hiQA ▸ hiB)
          exact hBA (hac B hBF A hA hsubA)
        exact mem_image.mpr ⟨B.erase v, mem_memberSubfamily.mpr ⟨by rwa [insert_erase hvB], notMem_erase v B⟩,
          insert_erase hvB⟩
      have hlk_le : (F.memberSubfamily v).card ≤ (m - 1).choose 2 := by
        have hlk_sh := shadow_two_ge_card_of_large_one (link_ac hac v) (member_vc_q hv v) (link_min hl v)
        have hlk_sub : shadow 2 (F.memberSubfamily v) ⊆ (Q.erase v).powersetCard 2 := fun E hE => by
          obtain ⟨hEc, B, hB, hEB⟩ := mem_shadow.mp hE
          exact mem_powersetCard.mpr ⟨hEB.trans (fun i hi =>
            mem_erase.mpr ⟨fun e => (mem_memberSubfamily.mp hB).2 (e ▸ hi),
              in_used (mem_memberSubfamily.mp hB).1 (mem_insert_of_mem hi)⟩), hEc⟩
        have h1 := (card_le_card hlk_sub).trans_eq (card_powersetCard 2 (Q.erase v))
        have h2 : (Q.erase v).card = m - 1 := by have := card_erase_add_one hvQ; omega
        rw [h2] at h1
        omega
      have h1 := (card_le_card hsub_link).trans card_image_le
      have h2 := card_erase_add_one hA
      omega
  set G := F.image fun A => Q \ A
  have hG_inj : Set.InjOn (fun A => Q \ A) (F : Set (Finset α)) := fun A hA B hB heq => by
    have h := congrArg (fun Z => Q \ Z) heq
    dsimp only at h
    rwa [Finset.sdiff_sdiff_eq_self (in_used hA), Finset.sdiff_sdiff_eq_self (in_used hB)] at h
  have hG_card : G.card = m.choose 2 - 1 := by rw [card_image_of_injOn hG_inj, hFcard]
  have hG_ac : IsAC G := compl_ac_q (fun A hA => in_used hA) hac
  have hG_vc : G.vcDim ≤ 2 := compl_vc_q hv
  have hG_sub : ∀ B ∈ G, B ⊆ Q ∧ 2 ≤ B.card ∧ B.card ≤ m - 3 := by
    intro B hB
    obtain ⟨A, hA, rfl⟩ := mem_image.mp hB
    have hAQ := in_used hA
    have hA3 := hl A hA
    have hAm2 := hle_m2 A hA
    exact ⟨sdiff_subset, by rw [card_sdiff_of_subset hAQ, hQm]; omega,
      by rw [card_sdiff_of_subset hAQ, hQm]; omega⟩
  set G2 := G.filter fun B => B.card = 2
  set H := G.filter fun B => 3 ≤ B.card
  have hpart : G2.card + H.card = m.choose 2 - 1 := by
    have hHeq : H = G.filter fun B => ¬ B.card = 2 := by
      ext B; simp only [H, mem_filter]
      exact ⟨fun ⟨h, hc⟩ => ⟨h, by omega⟩, fun ⟨h, hne⟩ => ⟨h, by have := (hG_sub B h).2.1; omega⟩⟩
    rw [hHeq, card_filter_add_card_filter_not (s := G) (fun B => B.card = 2), hG_card]
  by_cases hHe : H = ∅
  · right
    have hG2_card : G2.card = m.choose 2 - 1 := by rw [hHe, card_empty] at hpart; omega
    have hG2_sub : G2 ⊆ Q.powersetCard 2 := fun B hB =>
      mem_powersetCard.mpr ⟨(hG_sub B (mem_filter.mp hB).1).1, (mem_filter.mp hB).2⟩
    have hmiss : (Q.powersetCard 2 \ G2).card = 1 := by
      have := card_sdiff_add_card_eq_card hG2_sub
      rw [card_powersetCard, hQm] at this; omega
    obtain ⟨Y, hYeq⟩ := card_eq_one.mp hmiss
    have hYm : Y ∈ Q.powersetCard 2 \ G2 := hYeq ▸ mem_singleton_self Y
    obtain ⟨hYQ, hYc⟩ := mem_powersetCard.mp (mem_sdiff.mp hYm).1
    have hG2_eq : G2 = Q.powersetCard 2 \ {Y} := by
      ext E; simp only [mem_sdiff, mem_singleton]
      constructor
      · intro hE; exact ⟨hG2_sub hE, fun hEY => (mem_sdiff.mp hYm).2 (hEY ▸ hE)⟩
      · rintro ⟨hEp, hneY⟩
        by_contra hnot
        have hm : E ∈ Q.powersetCard 2 \ G2 := mem_sdiff.mpr ⟨hEp, hnot⟩
        rw [hYeq, mem_singleton] at hm
        exact hneY hm
    have hGeq : G = Q.powersetCard 2 \ {Y} := by
      have hsub : G2 ⊆ G := filter_subset _ _
      have heq' := eq_of_subset_of_card_le hsub (by omega)
      rwa [← heq']
    refine ⟨m - 2, Q \ Y, by omega, by omega,
      mem_powersetCard.mpr ⟨sdiff_subset, by rw [card_sdiff_of_subset hYQ, hQm, hYc]⟩, ?_⟩
    ext A; simp only [mem_sdiff, mem_powersetCard, mem_singleton]
    constructor
    · intro hA
      have hAQ := in_used hA
      have hm : Q \ A ∈ Q.powersetCard 2 \ {Y} := hGeq ▸ mem_image_of_mem _ hA
      obtain ⟨hQp, hneY⟩ := mem_sdiff.mp hm
      have hAc : A.card = m - 2 := by
        have := (mem_powersetCard.mp hQp).2; rw [card_sdiff_of_subset hAQ, hQm] at this; omega
      refine ⟨⟨hAQ, hAc⟩, fun he => hneY ?_⟩
      have h1 := congrArg (fun Z => Q \ Z) he
      rw [Finset.sdiff_sdiff_eq_self hYQ] at h1
      exact mem_singleton.mpr h1
    · rintro ⟨⟨hAQ, hAc⟩, hneQY⟩
      have hQAp : Q \ A ∈ Q.powersetCard 2 \ {Y} := mem_sdiff.mpr
        ⟨mem_powersetCard.mpr ⟨sdiff_subset, by rw [card_sdiff_of_subset hAQ, hQm, hAc]; omega⟩,
          fun he => hneQY (by
            have h1 := congrArg (fun Z => Q \ Z) (mem_singleton.mp he)
            rwa [Finset.sdiff_sdiff_eq_self hAQ] at h1)⟩
      rw [← hGeq] at hQAp
      obtain ⟨B, hBF, hBeq⟩ := mem_image.mp hQAp
      have h1 := congrArg (fun Z => Q \ Z) hBeq
      rw [Finset.sdiff_sdiff_eq_self (in_used hBF), Finset.sdiff_sdiff_eq_self hAQ] at h1
      rwa [← h1]
  · exfalso
    have hH_ne : H.Nonempty := nonempty_iff_ne_empty.mpr hHe
    have hH_ac : IsAC H := hG_ac.subfamily (filter_subset _ _)
    have hH_vc : H.vcDim ≤ 2 := subfamily_vc hG_vc (filter_subset _ _)
    have hH_l : Large 2 H := fun B hB => (mem_filter.mp hB).2
    have hG2_sub : G2 ⊆ Q.powersetCard 2 := fun B hB =>
      mem_powersetCard.mpr ⟨(hG_sub B (mem_filter.mp hB).1).1, (mem_filter.mp hB).2⟩
    have hHsh_sub : shadow 2 H ⊆ Q.powersetCard 2 := fun E hE => by
      obtain ⟨hEc, B, hBH, hEB⟩ := mem_shadow.mp hE
      exact mem_powersetCard.mpr ⟨hEB.trans (hG_sub B (mem_filter.mp hBH).1).1, hEc⟩
    have hdisj : Disjoint G2 (shadow 2 H) := disjoint_left.mpr fun E hE2 hEH => by
      obtain ⟨hEG, hEc⟩ := mem_filter.mp hE2
      obtain ⟨_, B, hBH, hEB⟩ := mem_shadow.mp hEH
      obtain ⟨hBG, hBc⟩ := mem_filter.mp hBH
      have := hG_ac E hEG B hBG hEB
      rw [this] at hEc; omega
    have hsum_le : G2.card + (shadow 2 H).card ≤ m.choose 2 := by
      have h1 := (card_le_card (union_subset hG2_sub hHsh_sub)).trans_eq (card_powersetCard 2 Q)
      rw [card_union_of_disjoint hdisj, hQm] at h1
      exact h1
    have hH_gap : (shadow 2 H).card ≤ H.card + 1 := by omega
    set U := usedPoints H
    have hUQ : U ⊆ Q := fun i hi => by
      obtain ⟨B, hBH, hiB⟩ := mem_used.mp hi
      exact (hG_sub B (mem_filter.mp hBH).1).1 hiB
    have hU_le : U.card ≤ m := hQm ▸ card_le_card hUQ
    have hH_comp := hcomp_all H hH_ac hH_vc hH_l hH_gap hU_le
    have hH_sh_eq : shadow 2 H = U.powersetCard 2 := by
      ext E; simp only [mem_shadow, mem_powersetCard]
      constructor
      · rintro ⟨hc, B, hB, hEB⟩; exact ⟨hEB.trans (in_used hB), hc⟩
      · rintro ⟨hEU, hEc⟩
        obtain ⟨x, hx, y, hy, hxy⟩ := one_lt_card.mp (by omega : 1 < E.card)
        obtain ⟨_, B, hB, hxB, hyB⟩ := mem_nbr.mp (hH_comp x (hEU hx) y (hEU hy) hxy)
        have hE_eq : ({x, y} : Finset α) = E := eq_of_subset_of_card_le
          (insert_subset_iff.mpr ⟨hx, singleton_subset_iff.mpr hy⟩) (by rw [card_pair hxy, hEc])
        exact ⟨hEc, B, hB, hE_eq ▸ insert_subset_iff.mpr ⟨hxB, singleton_subset_iff.mpr hyB⟩⟩
    by_cases hUm : U.card = m
    · have hUQeq : U = Q := eq_of_subset_of_card_le hUQ (by omega)
      have hHsh_eq_m : (shadow 2 H).card = m.choose 2 := by
        rw [hH_sh_eq, hUQeq, card_powersetCard, hQm]
      have hG2_0 : G2.card = 0 := by omega
      have hF_int : ∀ A ∈ F, A ⊆ Q ∧ 3 ≤ A.card ∧ A.card ≤ m - 3 := by
        intro A hA
        refine ⟨in_used hA, hl A hA, ?_⟩
        have hAm2 := hle_m2 A hA
        by_contra! hgt
        have hAeq : A.card = m - 2 := by omega
        have hm : Q \ A ∈ G2 := mem_filter.mpr ⟨mem_image_of_mem _ hA, by
          rw [card_sdiff_of_subset (in_used hA), hQm, hAeq]; omega⟩
        have := card_pos.mpr ⟨Q \ A, hm⟩
        omega
      exact interior_ne_choose_minus_one_of_prev hm7 hprev hQm hF_int hac hv hFcard
    · have hU_lt : U.card ≤ m - 1 := by omega
      have hcls := hprev H hH_ne hH_ac hH_vc hH_l hH_gap hU_lt
      have hG2_miss : ((Q.powersetCard 2 \ U.powersetCard 2) \ G2).card ≤ 1 := by
        have hG2_in : G2 ⊆ Q.powersetCard 2 \ U.powersetCard 2 := fun E hE =>
          mem_sdiff.mpr ⟨hG2_sub hE, fun hEU => disjoint_left.mp hdisj hE (hH_sh_eq.symm ▸ hEU)⟩
        have h1 := card_sdiff_add_card_eq_card hG2_in
        have h2 := card_sdiff_add_card_eq_card (powersetCard_mono (n := 2) hUQ)
        have hshU : (shadow 2 H).card = U.card.choose 2 := by rw [hH_sh_eq, card_powersetCard]
        rw [card_powersetCard, card_powersetCard, hQm] at h2
        have hHle := (dimension_two_shadow hH_ne hH_ac hH_vc hH_l).1
        omega
      rcases hcls with ⟨r, V, hr, hvr, hHeq⟩ | ⟨r, X, hr, hUr, hXp, hHeq⟩
      · have hVU : V = U := by
          ext i; simp only [U, mem_used, hHeq, mem_powersetCard]
          constructor
          · intro hiV
            obtain ⟨R, hR⟩ := card_pos.mp (show 0 < ((V.erase i).powersetCard (r - 1)).card by
              rw [card_powersetCard, show (V.erase i).card = r + 1 by have := card_erase_add_one hiV; omega]
              exact Nat.choose_pos (by omega))
            have hRp := mem_powersetCard.mp hR
            exact ⟨insert i R, ⟨insert_subset_iff.mpr ⟨hiV, hRp.1.trans (erase_subset _ _)⟩, by
              rw [card_insert_of_notMem (fun h => (mem_erase.mp (hRp.1 h)).1 rfl), hRp.2]; omega⟩,
              mem_insert_self _ _⟩
          · rintro ⟨B, ⟨hBV, _⟩, hiB⟩; exact hBV hiB
        subst hVU
        obtain ⟨y, hy⟩ := card_pos.mp (show 0 < (Q \ U).card by
          rw [card_sdiff_of_subset hUQ, hQm]; omega)
        have hyQ : y ∈ Q := (mem_sdiff.mp hy).1
        have hnyU : y ∉ U := (mem_sdiff.mp hy).2
        let cross := U.image fun e => ({y, e} : Finset α)
        have hcross_sub : cross ⊆ Q.powersetCard 2 \ U.powersetCard 2 := fun E hE => by
          obtain ⟨e, heU, rfl⟩ := mem_image.mp hE
          have hye : y ≠ e := fun h => hnyU (h ▸ heU)
          exact mem_sdiff.mpr ⟨mem_powersetCard.mpr
            ⟨insert_subset_iff.mpr ⟨hyQ, singleton_subset_iff.mpr (hUQ heU)⟩, card_pair hye⟩,
            fun hm => hnyU ((mem_powersetCard.mp hm).1 (mem_insert_self _ _))⟩
        have hcross_card : cross.card = U.card := card_image_of_injOn fun e1 he1 e2 _ he => by
          have h1 : e1 ∈ ({y, e2} : Finset α) := by rw [← he]; exact mem_insert_of_mem (mem_singleton_self _)
          exact mem_singleton.mp ((mem_insert.mp h1).resolve_left fun h => hnyU (h ▸ he1))
        have hcross_inter : (cross ∩ G2).Nonempty := card_pos.mp (by
          have hsd := card_sdiff_add_card_inter cross G2
          have hle1 : (cross \ G2).card ≤ ((Q.powersetCard 2 \ U.powersetCard 2) \ G2).card :=
            card_le_card (sdiff_subset_sdiff hcross_sub Subset.rfl)
          omega)
        obtain ⟨E, hE⟩ := hcross_inter
        obtain ⟨e, heU, rfl⟩ := mem_image.mp (mem_inter.mp hE).1
        exact shatter_cross_layer_q (by omega) hvr hnyU heU
          ((filter_subset _ _) (mem_inter.mp hE).2)
          (sdiff_subset.trans (hHeq.symm.subset.trans (filter_subset _ _)))
          (by simp : e ∉ (∅ : Finset α)) hG_vc
      · change U.card = r + 2 at hUr
        have hH_card : H.card = U.card.choose 2 - 1 := by
          rw [hHeq, card_sdiff_of_subset (singleton_subset_iff.mpr hXp), card_singleton,
            card_powersetCard, hUr, show (r + 2).choose r = (r + 2).choose 2 by
              simpa using Nat.choose_symm (n := r + 2) (k := 2) (by omega)]
        have hG2_full : Q.powersetCard 2 \ U.powersetCard 2 ⊆ G2 := by
          have hG2_in : G2 ⊆ Q.powersetCard 2 \ U.powersetCard 2 := fun E hE =>
            mem_sdiff.mpr ⟨hG2_sub hE, fun hEU => disjoint_left.mp hdisj hE (hH_sh_eq.symm ▸ hEU)⟩
          have h1 := card_sdiff_add_card_eq_card hG2_in
          have h2 := card_sdiff_add_card_eq_card (powersetCard_mono (n := 2) hUQ)
          rw [card_powersetCard, card_powersetCard, hQm] at h2
          have hpos : 1 ≤ U.card.choose 2 := Nat.choose_pos (by omega)
          have h0 : ((Q.powersetCard 2 \ U.powersetCard 2) \ G2).card = 0 := by omega
          exact sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp h0)
        obtain ⟨y, hy⟩ := card_pos.mp (show 0 < (Q \ U).card by
          rw [card_sdiff_of_subset hUQ, hQm]; omega)
        have hyQ : y ∈ Q := (mem_sdiff.mp hy).1
        have hnyU : y ∉ U := (mem_sdiff.mp hy).2
        obtain ⟨hXU, hXc⟩ := mem_powersetCard.mp hXp
        obtain ⟨e, he⟩ := card_pos.mp (show 0 < (U \ X).card by
          rw [card_sdiff_of_subset hXU, hUr, hXc]; omega)
        have heU : e ∈ U := (mem_sdiff.mp he).1
        have hneX : e ∉ X := (mem_sdiff.mp he).2
        have hye_ne : y ≠ e := fun h => hnyU (h ▸ heU)
        have hye_G2 : ({y, e} : Finset α) ∈ G2 := hG2_full (mem_sdiff.mpr ⟨mem_powersetCard.mpr
          ⟨insert_subset_iff.mpr ⟨hyQ, singleton_subset_iff.mpr (hUQ heU)⟩, card_pair hye_ne⟩,
          fun hm => hnyU ((mem_powersetCard.mp hm).1 (mem_insert_self _ _))⟩)
        exact shatter_cross_layer_q hr hUr hnyU heU ((filter_subset _ _) hye_G2)
          (hHeq.symm.subset.trans (filter_subset _ _)) hneX hG_vc

end VCShadow.Sections
#print axioms VCShadow.Sections.vc2_ac_quadratic_deficit
#print axioms VCShadow.Sections.vc2_ac_card_le_choose_two
#print axioms VCShadow.Sections.vc2_ac_high_density_zero_deficit
#print axioms VCShadow.Sections.interior_ne_choose_minus_one_of_prev
#print axioms VCShadow.Sections.gap_one_classify_step
