import AltSumCarryParity

/-!
# Exact prefix-tree branching conservation, Kraft's inequality for dead-end leaves,
unconditional `R n = o(10^n)`, and the exact summable-deficit equivalence for positive prefix density
Liuning Peng (@Magicalliuning), with Antigravity (2026-12-30).
Does not modify any previously verified module.

Establishes three unifying structural laws for base-10 prefix trees (`∀ x, P x → P (x / 10)`)
and OEIS A301743:

1. **Exact missing-extension conservation, Kraft's inequality, and unconditional `R n = o(10^n)`**
   (`A_succ_add_missingExtSum_eq`, `rightDef_le_missingExtSum`, `missingExtSum_le_ten_mul_rightDef`,
    `ten_mul_deadLeaves_le_missingExtSum`, `missingExtSum_telescoping_eq`,
    `kraft_deadLeaves_nat`, `kraft_deadLeaves_rat`, `unconditional_R_bad_count_le`,
    `unconditional_R_vanishing_pow10`, `unconditional_deadLeaves_vanishing_pow10`):
   - Defining `missingExtCount P x := |{d < 10 : ¬ P (10 * x + d)}|` and
     `missingExtSum P n := ∑ x ∈ prefSet P n, missingExtCount P x`, every prefix-closed `P`
     obeys the exact one-step conservation law
     `|prefSet P (n + 1)| + missingExtSum P n = 10 * |prefSet P n|`
     and, when `P 0`, the exact telescoping decomposition
     `|prefSet P n| + ∑ t < n, 10^(n - 1 - t) * missingExtSum P t = 10^n`.
   - Dead-end leaves `deadLeaves P n := {x ∈ prefSet P n : ∀ d < 10, ¬ P (10 * x + d)}` obey
     Kraft's inequality in both `ℕ` and `ℚ`:
     `∑ t < n, |deadLeaves P t| / 10^t + |prefSet P n| / 10^n ≤ 1`.
   - **Completely unconditionally** (with ZERO density assumption!), for every `M : ℕ`:
     at most `10 * M` scales `t` satisfy `10^t < M * |rightDef P t|`, forcing
     `|rightDef P t| = o(10^t)` and `|deadLeaves P t| = o(10^t)`.

2. **Exact equivalence: positive prefix density ↔ summable relative right-branching deficit**
   (`weierstrass_prod_ge_one_sub_sum`, `density_ratio_ge_one_sub_R_div_A`,
    `pos_density_implies_sum_R_div_A_le`, `sum_R_div_A_bounded_implies_small_tail`,
    `small_tail_R_div_A_implies_pos_density`, `pos_density_iff_sum_R_div_A_bounded`,
    `pos_density_iff_sum_missingExt_div_A_bounded`, `pos_density_iff_small_tail_R_div_A`):
   - For EVERY prefix-closed `P` with `P 0`, the following are **exact mathematical equivalents**:
     * Positive lower prefix density (`∃ c > 0, ∀ n, 10^n ≤ c * |prefSet P n|`),
     * Uniformly bounded partial sums `∑_{t < N} |rightDef P t| / |prefSet P t| ≤ M`,
     * Uniformly bounded partial sums `∑_{t < N} missingExtSum P t / |prefSet P t| ≤ M`,
     * Tail sum `≤ 1/2`: `∃ N0, ∀ N ≥ N0, ∑_{t ∈ Ico N0 N} |rightDef P t| / |prefSet P t| ≤ 1/2`.

3. **OEIS A301743 consequences of summable relative right-branching deficit and Kraft's law**
   (`a301743_unconditional_R_vanishing_pow10`,
    `summable_R_implies_disjunctive_and_unbounded_runs`,
    `summable_R_and_S0_implies_permutation`,
    `summable_R_and_S1_implies_permutation`):
   - Unconditionally on OEIS A301743: `|rightDef (postSeedPref a) t| = o(10^t)` and Kraft's
     inequality holds for all post-seed dead-end leaves.
   - Summable relative right-branching deficit `∑ |R t| / |A t| < ∞` ALONE forces raw-stream
     disjunctivity, unbounded `v10`, unbounded `maxNineRun`, and exclusion of every eventual
     congruence `a i % q = c % q` (`q ≥ 2`); combined with `S0 = o(A)` or `S1 = o(A)`, it
     proves that OEIS A301743 is a permutation of `ℕ+`.
-/

namespace Sum301.PrefixTreeKraft
open OMA.S_oeis_a301743 Sum301.Crossings Sum301.Lookahead Sum301.StuckTransfer
open Sum301.PrefixDensityClosure Sum301.TailWordAvoidance Sum301.AltSumCarryParity
open scoped Classical

/-! ### Part 1: Exact missing-extension conservation, Kraft's inequality, and unconditional `R = o(10^n)` -/

/-- Number of base-10 single-digit right extensions `10 * x + d` (`d < 10`) missing from `P`. -/
noncomputable def missingExtCount (P : ℕ → Prop) (x : ℕ) : ℕ :=
  ((Finset.range 10).filter (fun d => ¬ P (10 * x + d))).card

/-- Total number of missing single-digit right extensions across all `x ∈ prefSet P n`. -/
noncomputable def missingExtSum (P : ℕ → Prop) (n : ℕ) : ℕ :=
  ∑ x ∈ prefSet P n, missingExtCount P x

/-- Dead-end leaves at width `n`: prefixes `x ∈ prefSet P n` with NO right extension in `P`. -/
noncomputable def deadLeaves (P : ℕ → Prop) (n : ℕ) : Finset ℕ :=
  (prefSet P n).filter (fun x => ∀ d < 10, ¬ P (10 * x + d))

private theorem postSeedPref_zero_ptk (a : ℕ → ℕ) : postSeedPref a 0 :=
  ⟨12, le_rfl, by simp⟩

private theorem postSeedPref_div_ptk (a : ℕ → ℕ) :
    ∀ x, postSeedPref a x → postSeedPref a (x / 10) := by
  intro x hx
  by_cases hx0 : x = 0
  · simpa [hx0] using hx
  obtain ⟨j, hj, hpre⟩ := hx
  have hcons : Nat.digits 10 x = x % 10 :: Nat.digits 10 (x / 10) := by
    have eq := Nat.digits_add 10 (by decide) (x % 10) (x / 10) (Nat.mod_lt x (by decide))
      (by
        by_cases hm : x % 10 = 0
        · right; omega
        · left; exact hm)
    rwa [Nat.mod_add_div] at eq
  refine ⟨j, hj, List.IsPrefix.trans ?_ hpre⟩
  rw [hcons, List.reverse_cons]
  exact ⟨_, rfl⟩

/-- **Exact one-step prefix-tree branching conservation**:
for any prefix-closed `P` and `n : ℕ`,
`(prefSet P (n + 1)).card + missingExtSum P n = 10 * (prefSet P n).card`. -/
theorem A_succ_add_missingExtSum_eq (P : ℕ → Prop) (hdiv : ∀ x, P x → P (x / 10)) (n : ℕ) :
    (prefSet P (n + 1)).card + missingExtSum P n = 10 * (prefSet P n).card := by
  let S := (prefSet P n) ×ˢ Finset.range 10
  let Good := S.filter (fun p => P (10 * p.1 + p.2))
  let Bad := S.filter (fun p => ¬ P (10 * p.1 + p.2))
  have hpart : Good.card + Bad.card = 10 * (prefSet P n).card := by
    have h := Sum301.NzLengthTradeoff.card_filter_add_not S (fun p => P (10 * p.1 + p.2))
    dsimp only [Good, Bad]
    rw [h]
    dsimp only [S]
    rw [Finset.card_product, Finset.card_range, Nat.mul_comm]
  have hGood : Good.card = (prefSet P (n + 1)).card := by
    have hinj : Set.InjOn (fun p : ℕ × ℕ => 10 * p.1 + p.2) ↑Good := by
      intro p1 hp1 p2 hp2 heq
      have hc1 : p1.2 < 10 := Finset.mem_range.mp (Finset.mem_product.mp (Finset.mem_filter.mp hp1).1).2
      have hc2 : p2.2 < 10 := Finset.mem_range.mp (Finset.mem_product.mp (Finset.mem_filter.mp hp2).1).2
      dsimp only at heq
      exact Prod.ext (by omega) (by omega)
    have himg : Good.image (fun p => 10 * p.1 + p.2) = prefSet P (n + 1) := by
      ext y
      simp only [Finset.mem_image, Good, S, prefSet, Finset.mem_filter, Finset.mem_product,
        Finset.mem_range]
      constructor
      · rintro ⟨⟨x, d⟩, ⟨⟨⟨hx, _⟩, hd⟩, hP⟩, rfl⟩
        exact ⟨by rw [pow_succ']; omega, hP⟩
      · rintro ⟨hy, hP⟩
        refine ⟨(y / 10, y % 10), ⟨⟨⟨?_, hdiv y hP⟩, Nat.mod_lt y (by decide)⟩, ?_⟩, ?_⟩
        · rw [pow_succ'] at hy; omega
        · rw [Nat.div_add_mod]; exact hP
        · exact Nat.div_add_mod y 10
    rw [← himg, Finset.card_image_of_injOn hinj]
  have hBad : Bad.card = missingExtSum P n := by
    unfold missingExtSum missingExtCount
    have hbi : Bad = (prefSet P n).biUnion
        (fun x => ((Finset.range 10).filter (fun d => ¬ P (10 * x + d))).image (fun d => (x, d))) := by
      ext ⟨x, d⟩
      simp only [Bad, S, Finset.mem_filter, Finset.mem_product, Finset.mem_biUnion,
        Finset.mem_image, Prod.mk.injEq]
      constructor
      · rintro ⟨⟨hx, hd⟩, hnot⟩
        exact ⟨x, hx, d, ⟨hd, hnot⟩, rfl, rfl⟩
      · rintro ⟨x', hx', d', ⟨hd', hnot'⟩, rfl, rfl⟩
        exact ⟨⟨hx', hd'⟩, hnot'⟩
    rw [hbi, Finset.card_biUnion]
    · apply Finset.sum_congr rfl
      intro x _
      exact Finset.card_image_of_injective _ (fun a b hab => (Prod.mk.inj hab).2)
    · intro x1 _ x2 _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      simp only [Finset.mem_image] at hp1 hp2
      rcases hp1 with ⟨_, _, rfl⟩
      rcases hp2 with ⟨_, _, h2⟩
      exact hne (Prod.mk.inj h2).1.symm
  omega

/-- Lower comparison: `(rightDef P n).card ≤ missingExtSum P n`. -/
theorem rightDef_le_missingExtSum (P : ℕ → Prop) (n : ℕ) :
    (rightDef P n).card ≤ missingExtSum P n := by
  unfold missingExtSum
  have hsub : rightDef P n ⊆ prefSet P n := by
    intro x hx; simp only [rightDef, Finset.mem_filter] at hx; exact hx.1
  calc
    (rightDef P n).card
        = ∑ _x ∈ rightDef P n, 1 := by simp
    _ ≤ ∑ x ∈ rightDef P n, missingExtCount P x := by
          apply Finset.sum_le_sum
          intro x hx
          simp only [rightDef, Finset.mem_filter] at hx
          obtain ⟨_, d, hd, hnot⟩ := hx
          have hmem : d ∈ (Finset.range 10).filter (fun c => ¬ P (10 * x + c)) :=
            Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hd, hnot⟩
          exact Finset.card_pos.mpr ⟨d, hmem⟩
    _ ≤ ∑ x ∈ prefSet P n, missingExtCount P x :=
          Finset.sum_le_sum_of_subset hsub

/-- Upper comparison: `missingExtSum P n ≤ 10 * (rightDef P n).card`. -/
theorem missingExtSum_le_ten_mul_rightDef (P : ℕ → Prop) (n : ℕ) :
    missingExtSum P n ≤ 10 * (rightDef P n).card := by
  unfold missingExtSum
  have hsub : rightDef P n ⊆ prefSet P n := by
    intro x hx; simp only [rightDef, Finset.mem_filter] at hx; exact hx.1
  have hzero : ∀ x ∈ prefSet P n, x ∉ rightDef P n → missingExtCount P x = 0 := by
    intro x hx hnot
    simp only [rightDef, Finset.mem_filter, not_and, not_exists] at hnot
    have hall := hnot hx
    unfold missingExtCount
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro d hd hnp
    exact hall d (Finset.mem_range.mp hd) hnp
  rw [← Finset.sum_subset hsub hzero]
  calc
    ∑ x ∈ rightDef P n, missingExtCount P x
        ≤ ∑ _x ∈ rightDef P n, 10 := by
          apply Finset.sum_le_sum
          intro x _
          unfold missingExtCount
          exact (Finset.card_filter_le _ _).trans (by simp)
    _ = 10 * (rightDef P n).card := by rw [Finset.sum_const, smul_eq_mul, Nat.mul_comm]

/-- Every dead-end leaf consumes all `10` single-digit extensions. -/
theorem ten_mul_deadLeaves_le_missingExtSum (P : ℕ → Prop) (n : ℕ) :
    10 * (deadLeaves P n).card ≤ missingExtSum P n := by
  unfold missingExtSum
  have hsub : deadLeaves P n ⊆ prefSet P n := by
    intro x hx; simp only [deadLeaves, Finset.mem_filter] at hx; exact hx.1
  calc
    10 * (deadLeaves P n).card
        = ∑ _x ∈ deadLeaves P n, 10 := by rw [Finset.sum_const, smul_eq_mul, Nat.mul_comm]
    _ = ∑ x ∈ deadLeaves P n, missingExtCount P x := by
          apply Finset.sum_congr rfl
          intro x hx
          simp only [deadLeaves, Finset.mem_filter] at hx
          have hall := hx.2
          unfold missingExtCount
          have hflt : (Finset.range 10).filter (fun d => ¬ P (10 * x + d)) = Finset.range 10 := by
            rw [Finset.filter_eq_self]
            intro d hd
            exact hall d (Finset.mem_range.mp hd)
          rw [hflt, Finset.card_range]
    _ ≤ ∑ x ∈ prefSet P n, missingExtCount P x :=
          Finset.sum_le_sum_of_subset hsub

/-- **Exact telescoping missing-extension partition of `[0, 10^n)`**:
when `P 0` and `hdiv`,
`(prefSet P n).card + ∑ t ∈ Finset.range n, 10 ^ (n - 1 - t) * missingExtSum P t = 10 ^ n`. -/
theorem missingExtSum_telescoping_eq (P : ℕ → Prop) (h0 : P 0)
    (hdiv : ∀ x, P x → P (x / 10)) (n : ℕ) :
    (prefSet P n).card + ∑ t ∈ Finset.range n, 10 ^ (n - 1 - t) * missingExtSum P t = 10 ^ n := by
  induction n with
  | zero =>
    have hA0 : (prefSet P 0).card = 1 := by
      have hset : prefSet P 0 = {0} := by
        ext x
        simp only [prefSet, pow_zero, Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
        constructor
        · intro ⟨hx, _⟩; omega
        · rintro rfl; exact ⟨by decide, h0⟩
      rw [hset, Finset.card_singleton]
    simp [hA0]
  | succ n ih =>
    have hstep := A_succ_add_missingExtSum_eq P hdiv n
    have h10ih : 10 * ((prefSet P n).card +
        ∑ t ∈ Finset.range n, 10 ^ (n - 1 - t) * missingExtSum P t) = 10 ^ (n + 1) := by
      rw [ih, ← pow_succ']
    rw [Nat.mul_add, Finset.mul_sum] at h10ih
    have hsum_eq : ∑ t ∈ Finset.range (n + 1), 10 ^ (n - t) * missingExtSum P t =
        (∑ t ∈ Finset.range n, 10 * (10 ^ (n - 1 - t) * missingExtSum P t)) +
          missingExtSum P n := by
      rw [Finset.sum_range_succ, Nat.sub_self, pow_zero, one_mul]
      congr 1
      apply Finset.sum_congr rfl
      intro t ht
      have htn : t < n := Finset.mem_range.mp ht
      rw [← Nat.mul_assoc, ← pow_succ', show n - 1 - t + 1 = n - t by omega]
    have hsimp : n + 1 - 1 = n := Nat.add_sub_cancel n 1
    rw [hsimp, hsum_eq]
    omega

/-- **Kraft's inequality in `ℕ` for dead-end leaves of any base-10 prefix tree**:
`(prefSet P n).card + ∑ t ∈ Finset.range n, 10 ^ (n - t) * (deadLeaves P t).card ≤ 10 ^ n`. -/
theorem kraft_deadLeaves_nat (P : ℕ → Prop) (hdiv : ∀ x, P x → P (x / 10)) (n : ℕ) :
    (prefSet P n).card + ∑ t ∈ Finset.range n, 10 ^ (n - t) * (deadLeaves P t).card ≤ 10 ^ n := by
  induction n with
  | zero =>
    simp only [Finset.range_zero, Finset.sum_empty, Nat.add_zero, pow_zero]
    exact (Finset.card_filter_le _ _).trans (by simp)
  | succ n ih =>
    have hstep := A_succ_add_missingExtSum_eq P hdiv n
    have hleaf := ten_mul_deadLeaves_le_missingExtSum P n
    have h10ih := Nat.mul_le_mul_left 10 ih
    rw [Nat.mul_add, Finset.mul_sum, ← pow_succ'] at h10ih
    have hsum_eq : ∑ t ∈ Finset.range (n + 1), 10 ^ (n + 1 - t) * (deadLeaves P t).card =
        (∑ t ∈ Finset.range n, 10 * (10 ^ (n - t) * (deadLeaves P t).card)) +
          10 * (deadLeaves P n).card := by
      rw [Finset.sum_range_succ, Nat.add_sub_cancel_left, pow_one]
      congr 1
      apply Finset.sum_congr rfl
      intro t ht
      have htn : t < n := Finset.mem_range.mp ht
      rw [← Nat.mul_assoc, ← pow_succ', show n - t + 1 = n + 1 - t by omega]
    rw [hsum_eq]
    omega

/-- **Classical rational Kraft's inequality** for base-10 prefix trees:
`∑ t ∈ Finset.range n, |deadLeaves P t| / 10^t + |prefSet P n| / 10^n ≤ 1`. -/
theorem kraft_deadLeaves_rat (P : ℕ → Prop) (hdiv : ∀ x, P x → P (x / 10)) (n : ℕ) :
    (∑ t ∈ Finset.range n, ((deadLeaves P t).card : ℚ) / (10 : ℚ) ^ t) +
      ((prefSet P n).card : ℚ) / (10 : ℚ) ^ n ≤ 1 := by
  have hnat : ((prefSet P n).card : ℚ) +
      ∑ t ∈ Finset.range n, (10 : ℚ) ^ (n - t) * ((deadLeaves P t).card : ℚ) ≤ (10 : ℚ) ^ n := by
    exact_mod_cast kraft_deadLeaves_nat P hdiv n
  have hpos : (0 : ℚ) < (10 : ℚ) ^ n := by positivity
  rw [← mul_le_mul_iff_left₀ hpos]
  rw [add_mul, Finset.sum_mul, one_mul]
  have hterm : ∑ t ∈ Finset.range n, ((deadLeaves P t).card : ℚ) / (10 : ℚ) ^ t * (10 : ℚ) ^ n =
      ∑ t ∈ Finset.range n, (10 : ℚ) ^ (n - t) * ((deadLeaves P t).card : ℚ) := by
    apply Finset.sum_congr rfl
    intro t ht
    have htn : t ≤ n := (Finset.mem_range.mp ht).le
    have htpos : ((10 : ℚ) ^ t) ≠ 0 := by positivity
    have hpow : (10 : ℚ) ^ n = (10 : ℚ) ^ (n - t) * (10 : ℚ) ^ t := by
      rw [← pow_add, Nat.sub_add_cancel htn]
    rw [hpow]
    field_simp [htpos]
  have hA : ((prefSet P n).card : ℚ) / (10 : ℚ) ^ n * (10 : ℚ) ^ n = ((prefSet P n).card : ℚ) := by
    field_simp [hpos.ne']
  rw [hterm, hA]
  linarith

/-- **Unconditional bad-scale count for `rightDef P t` vs `10^t`** (NO density assumption!):
at most `10 * M` scales `t < N` can satisfy `10 ^ t < M * (rightDef P t).card`. -/
theorem unconditional_R_bad_count_le (P : ℕ → Prop) (hdiv : ∀ x, P x → P (x / 10)) (M N : ℕ) :
    ((Finset.range N).filter (fun t => 10 ^ t < M * (rightDef P t).card)).card ≤ 10 * M := by
  by_cases hN0 : N = 0
  · subst hN0; simp
  let Bad := (Finset.range N).filter (fun t => 10 ^ t < M * (rightDef P t).card)
  have hbud := weighted_R_sum_add_A_le_pow P hdiv N
  have hsum_le : ∑ t ∈ Finset.range N, 10 ^ (N - 1 - t) * (rightDef P t).card ≤ 10 ^ N := by omega
  have hMsum := Nat.mul_le_mul_left M hsum_le
  rw [Finset.mul_sum] at hMsum
  have hbad_le : Bad.card * 10 ^ (N - 1) ≤
      ∑ t ∈ Finset.range N, M * (10 ^ (N - 1 - t) * (rightDef P t).card) := by
    calc
      Bad.card * 10 ^ (N - 1)
          = ∑ _t ∈ Bad, 10 ^ (N - 1) := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ ∑ t ∈ Bad, M * (10 ^ (N - 1 - t) * (rightDef P t).card) := by
            apply Finset.sum_le_sum
            intro t ht
            obtain ⟨htN, hgt⟩ := Finset.mem_filter.mp ht
            have ht_lt : t < N := Finset.mem_range.mp htN
            calc
              10 ^ (N - 1) = 10 ^ (N - 1 - t) * 10 ^ t := by
                rw [← pow_add, Nat.sub_add_cancel (by omega)]
              _ ≤ 10 ^ (N - 1 - t) * (M * (rightDef P t).card) :=
                Nat.mul_le_mul_left _ hgt.le
              _ = M * (10 ^ (N - 1 - t) * (rightDef P t).card) := by ring
      _ ≤ ∑ t ∈ Finset.range N, M * (10 ^ (N - 1 - t) * (rightDef P t).card) :=
            Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
  have hpowN : M * 10 ^ N = (10 * M) * 10 ^ (N - 1) := by
    have h10 : 10 ^ N = 10 * 10 ^ (N - 1) := by
      conv_lhs => rw [show N = (N - 1) + 1 by omega, pow_succ']
    rw [h10]; ring
  have hfin : Bad.card * 10 ^ (N - 1) ≤ (10 * M) * 10 ^ (N - 1) := by omega
  exact Nat.le_of_mul_le_mul_right hfin (by positivity)

private theorem exists_bound_of_finite_bad {Q : ℕ → Prop} [DecidablePred Q] {B : ℕ}
    (hcard : ∀ N, ((Finset.range N).filter Q).card ≤ B) :
    ∃ N, ∀ t ≥ N, ¬ Q t := by
  by_contra hno
  push Not at hno
  have hnext : ∀ n, ∃ t ≥ n, Q t := hno
  let f : ℕ → ℕ := Nat.rec (Classical.choose (hnext 0))
    (fun _ prev => Classical.choose (hnext (prev + 1)))
  have hfQ : ∀ k, Q (f k) := by
    intro k
    cases k with
    | zero => exact (Classical.choose_spec (hnext 0)).2
    | succ k => exact (Classical.choose_spec (hnext (f k + 1))).2
  have hf_strict : ∀ k, f k < f (k + 1) := by
    intro k
    have hge := (Classical.choose_spec (hnext (f k + 1))).1
    change f k + 1 ≤ f (k + 1) at hge
    omega
  have hf_mono : StrictMono f := strictMono_nat_of_lt_succ hf_strict
  let N := f B + 1
  have hsub : (Finset.range (B + 1)).image f ⊆ (Finset.range N).filter Q := by
    intro y hy
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hy
    have hkB : k ≤ B := by have := Finset.mem_range.mp hk; omega
    have hfk : f k < N := by
      have hle : f k ≤ f B := hf_mono.monotone hkB
      dsimp only [N]; omega
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hfk, hfQ k⟩
  have hB1 : B + 1 ≤ ((Finset.range N).filter Q).card := by
    calc
      B + 1 = (Finset.range (B + 1)).card := (Finset.card_range _).symm
      _ = ((Finset.range (B + 1)).image f).card :=
            (Finset.card_image_of_injective _ hf_mono.injective).symm
      _ ≤ ((Finset.range N).filter Q).card := Finset.card_le_card hsub
  have hle := hcard N
  omega

/-- **Unconditional `|rightDef P t| = o(10^t)`** for ANY prefix-closed `P` (ZERO density hypothesis!). -/
theorem unconditional_R_vanishing_pow10 (P : ℕ → Prop) (hdiv : ∀ x, P x → P (x / 10)) :
    ∀ M, ∃ N, ∀ t ≥ N, M * (rightDef P t).card ≤ 10 ^ t := by
  intro M
  obtain ⟨N, hN⟩ := exists_bound_of_finite_bad (Q := fun t => 10 ^ t < M * (rightDef P t).card)
    (unconditional_R_bad_count_le P hdiv M)
  exact ⟨N, fun t ht => Nat.le_of_not_lt (hN t ht)⟩

/-- **Unconditional `|deadLeaves P t| = o(10^t)`** for ANY prefix-closed `P`. -/
theorem unconditional_deadLeaves_vanishing_pow10 (P : ℕ → Prop) (hdiv : ∀ x, P x → P (x / 10)) :
    ∀ M, ∃ N, ∀ t ≥ N, M * (deadLeaves P t).card ≤ 10 ^ t := by
  intro M
  obtain ⟨N, hN⟩ := unconditional_R_vanishing_pow10 P hdiv M
  refine ⟨N, fun t ht => ?_⟩
  have hsub : deadLeaves P t ⊆ rightDef P t := by
    intro x hx
    simp only [deadLeaves, rightDef, Finset.mem_filter] at hx ⊢
    exact ⟨hx.1, 0, by decide, hx.2 0 (by decide)⟩
  exact (Nat.mul_le_mul_left M (Finset.card_le_card hsub)).trans (hN t ht)

/-! ### Part 2: Exact equivalence between positive prefix density and summable `|R t| / |A t|` -/

/-- Elementary Weierstrass product inequality in `ℚ`:
for `u : ℕ → ℚ` with `0 ≤ u k ≤ 1` and `a ≤ b`,
`1 - ∑ k ∈ Finset.Ico a b, u k ≤ ∏ k ∈ Finset.Ico a b, (1 - u k)`. -/
theorem weierstrass_prod_ge_one_sub_sum {u : ℕ → ℚ}
    (h0 : ∀ k, 0 ≤ u k) (h1 : ∀ k, u k ≤ 1) {a b : ℕ} (hab : a ≤ b) :
    1 - ∑ k ∈ Finset.Ico a b, u k ≤ ∏ k ∈ Finset.Ico a b, (1 - u k) := by
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ b hab ih =>
    rw [Finset.sum_Ico_succ_top hab, Finset.prod_Ico_succ_top hab]
    have hnonneg_prod : 0 ≤ ∏ k ∈ Finset.Ico a b, (1 - u k) :=
      Finset.prod_nonneg (fun k _ => by have := h1 k; linarith)
    have hnonneg_u : 0 ≤ 1 - u b := by have := h1 b; linarith
    have hS_nonneg : 0 ≤ ∑ k ∈ Finset.Ico a b, u k :=
      Finset.sum_nonneg (fun k _ => h0 k)
    by_cases hS1 : 1 ≤ ∑ k ∈ Finset.Ico a b, u k
    · have hprod0 : 0 ≤ (∏ k ∈ Finset.Ico a b, (1 - u k)) * (1 - u b) :=
        mul_nonneg hnonneg_prod hnonneg_u
      have hub : 0 ≤ u b := h0 b
      linarith
    · have hmul : (1 - ∑ k ∈ Finset.Ico a b, u k) * (1 - u b) ≤
          (∏ k ∈ Finset.Ico a b, (1 - u k)) * (1 - u b) :=
        mul_le_mul_of_nonneg_right ih hnonneg_u
      have hprod_su : 0 ≤ (∑ k ∈ Finset.Ico a b, u k) * u b :=
        mul_nonneg hS_nonneg (h0 b)
      linarith

private theorem prefSet_card_pos_of_zero {P : ℕ → Prop} (h0 : P 0) (n : ℕ) :
    0 < (prefSet P n).card :=
  Finset.card_pos.mpr ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by positivity), h0⟩⟩

/-- **One-step relative density retention**:
`(A n / 10^n) * (1 - R n / A n) ≤ A (n + 1) / 10^(n + 1)`. -/
theorem density_ratio_ge_one_sub_R_div_A (P : ℕ → Prop) (h0 : P 0) (n : ℕ) :
    ((prefSet P n).card : ℚ) / (10 : ℚ) ^ n *
        (1 - ((rightDef P n).card : ℚ) / (prefSet P n).card) ≤
      ((prefSet P (n + 1)).card : ℚ) / (10 : ℚ) ^ (n + 1) := by
  have hApos : (0 : ℚ) < ((prefSet P n).card : ℚ) := by
    exact_mod_cast prefSet_card_pos_of_zero h0 n
  have h10pos : (0 : ℚ) < (10 : ℚ) ^ n := by positivity
  have hstep : 10 * ((prefSet P n).card : ℚ) ≤
      ((prefSet P (n + 1)).card : ℚ) + 10 * ((rightDef P n).card : ℚ) := by
    exact_mod_cast A_succ_add_ten_R_ge P n
  have hlhs : ((prefSet P n).card : ℚ) / (10 : ℚ) ^ n *
      (1 - ((rightDef P n).card : ℚ) / (prefSet P n).card) =
      (10 * ((prefSet P n).card : ℚ) - 10 * ((rightDef P n).card : ℚ)) / (10 : ℚ) ^ (n + 1) := by
    rw [pow_succ']
    field_simp [hApos.ne', h10pos.ne']
  rw [hlhs]
  have h10n1 : (0 : ℚ) < (10 : ℚ) ^ (n + 1) := by positivity
  exact div_le_div_of_nonneg_right (by linarith) h10n1.le

/-- **Forward direction**: positive lower prefix density `∀ n, 10^n ≤ c * |A n|`
forces the relative right-branching series `∑ n < N, |R n| / |A n|` to be uniformly bounded by `10 * c`. -/
theorem pos_density_implies_sum_R_div_A_le (P : ℕ → Prop) (h0 : P 0)
    (hdiv : ∀ x, P x → P (x / 10)) {c : ℕ}
    (hdens : ∀ n, 10 ^ n ≤ c * (prefSet P n).card) (N : ℕ) :
    ∑ n ∈ Finset.range N, ((rightDef P n).card : ℚ) / (prefSet P n).card ≤ 10 * (c : ℚ) := by
  have hbud_nat := weighted_R_sum_add_A_le_pow P hdiv N
  have hbud_sum : ∑ t ∈ Finset.range N, 10 ^ (N - 1 - t) * (rightDef P t).card ≤ 10 ^ N := by omega
  have hbud_q : ∑ t ∈ Finset.range N,
      ((rightDef P t).card : ℚ) / (10 : ℚ) ^ (t + 1) ≤ 1 := by
    have hpos : (0 : ℚ) < (10 : ℚ) ^ N := by positivity
    rw [← mul_le_mul_iff_left₀ hpos, Finset.sum_mul, one_mul]
    have heq : ∑ t ∈ Finset.range N, ((rightDef P t).card : ℚ) / (10 : ℚ) ^ (t + 1) * (10 : ℚ) ^ N =
        ∑ t ∈ Finset.range N, (10 : ℚ) ^ (N - 1 - t) * ((rightDef P t).card : ℚ) := by
      apply Finset.sum_congr rfl
      intro t ht
      have htN : t < N := Finset.mem_range.mp ht
      have hpow : (10 : ℚ) ^ N = (10 : ℚ) ^ (N - 1 - t) * (10 : ℚ) ^ (t + 1) := by
        rw [← pow_add, show N - 1 - t + (t + 1) = N by omega]
      have ht1pos : ((10 : ℚ) ^ (t + 1)) ≠ 0 := by positivity
      rw [hpow]
      field_simp [ht1pos]
    rw [heq]
    exact_mod_cast hbud_sum
  calc
    ∑ n ∈ Finset.range N, ((rightDef P n).card : ℚ) / (prefSet P n).card
        ≤ ∑ n ∈ Finset.range N,
            (10 * (c : ℚ)) * (((rightDef P n).card : ℚ) / (10 : ℚ) ^ (n + 1)) := by
          apply Finset.sum_le_sum
          intro n _
          have hApos : (0 : ℚ) < ((prefSet P n).card : ℚ) := by
            exact_mod_cast prefSet_card_pos_of_zero h0 n
          have h10pos : (0 : ℚ) < (10 : ℚ) ^ (n + 1) := by positivity
          have hdq : (10 : ℚ) ^ n ≤ (c : ℚ) * ((prefSet P n).card : ℚ) := by
            exact_mod_cast hdens n
          have hRnn : (0 : ℚ) ≤ ((rightDef P n).card : ℚ) := Nat.cast_nonneg _
          rw [div_le_iff₀ hApos]
          have hmul_eq : (10 * (c : ℚ)) * (((rightDef P n).card : ℚ) / (10 : ℚ) ^ (n + 1)) *
              ((prefSet P n).card : ℚ) =
              ((rightDef P n).card : ℚ) * (((c : ℚ) * ((prefSet P n).card : ℚ)) / (10 : ℚ) ^ n) := by
            rw [pow_succ']
            field_simp [h10pos.ne']
          rw [hmul_eq]
          have hge1 : (1 : ℚ) ≤ ((c : ℚ) * ((prefSet P n).card : ℚ)) / (10 : ℚ) ^ n := by
            have h10n : (0 : ℚ) < (10 : ℚ) ^ n := by positivity
            rw [one_le_div h10n]
            exact hdq
          nlinarith
    _ = (10 * (c : ℚ)) * ∑ n ∈ Finset.range N,
          ((rightDef P n).card : ℚ) / (10 : ℚ) ^ (n + 1) := by
          rw [← Finset.mul_sum]
    _ ≤ (10 * (c : ℚ)) * 1 := by
          have hc_nn : (0 : ℚ) ≤ 10 * (c : ℚ) := by positivity
          exact mul_le_mul_of_nonneg_left hbud_q hc_nn
    _ = 10 * (c : ℚ) := mul_one _

/-- Uniformly bounded partial sums of a nonnegative sequence in `ℚ` force an eventual tail `≤ 1/2`. -/
theorem sum_R_div_A_bounded_implies_small_tail (P : ℕ → Prop)
    {M : ℚ} (hM : ∀ N, ∑ n ∈ Finset.range N, ((rightDef P n).card : ℚ) / (prefSet P n).card ≤ M) :
    ∃ N0, ∀ N ≥ N0,
      ∑ n ∈ Finset.Ico N0 N, ((rightDef P n).card : ℚ) / (prefSet P n).card ≤ 1 / 2 := by
  let u : ℕ → ℚ := fun n => ((rightDef P n).card : ℚ) / (prefSet P n).card
  have hu_nn : ∀ n, 0 ≤ u n := fun n => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  by_contra hno
  push Not at hno
  have hnext : ∀ n, ∃ m ≥ n, (1 / 2 : ℚ) < ∑ k ∈ Finset.Ico n m, u k := hno
  let f : ℕ → ℕ := Nat.rec 0 (fun _ prev => Classical.choose (hnext prev))
  have hf_ge : ∀ k, f k ≤ f (k + 1) := fun k => (Classical.choose_spec (hnext (f k))).1
  have hf_step : ∀ k, (1 / 2 : ℚ) < ∑ n ∈ Finset.Ico (f k) (f (k + 1)), u n :=
    fun k => (Classical.choose_spec (hnext (f k))).2
  have hsum_ge : ∀ k : ℕ, (k : ℚ) * (1 / 2) ≤ ∑ n ∈ Finset.range (f k), u n := by
    intro k
    induction k with
    | zero => simp [f]
    | succ k ih =>
      have hsplit : Finset.range (f (k + 1)) =
          Finset.range (f k) ∪ Finset.Ico (f k) (f (k + 1)) := by
        ext n; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]
        have := hf_ge k; omega
      have hdisj : Disjoint (Finset.range (f k)) (Finset.Ico (f k) (f (k + 1))) := by
        rw [Finset.disjoint_left]; intro n h1 h2
        simp only [Finset.mem_range, Finset.mem_Ico] at h1 h2; omega
      rw [hsplit, Finset.sum_union hdisj]
      have hst := hf_step k
      push_cast
      linarith
  obtain ⟨K, hK⟩ := exists_nat_gt (2 * M)
  have h1 := hsum_ge K
  have h2 := hM (f K)
  change ∑ n ∈ Finset.range (f K), u n ≤ M at h2
  linarith

/-- **Converse direction**: an eventual tail sum `≤ 1/2` of `|R n| / |A n|`
forces explicit positive lower prefix density `∀ n, 10^n ≤ (2 * 10^N0) * |A n|`. -/
theorem small_tail_R_div_A_implies_pos_density (P : ℕ → Prop) (h0 : P 0)
    {N0 : ℕ}
    (htail : ∀ N ≥ N0,
      ∑ n ∈ Finset.Ico N0 N, ((rightDef P n).card : ℚ) / (prefSet P n).card ≤ 1 / 2) :
    ∃ c > 0, ∀ n, 10 ^ n ≤ c * (prefSet P n).card := by
  let u : ℕ → ℚ := fun n => ((rightDef P n).card : ℚ) / (prefSet P n).card
  have hu0 : ∀ k, 0 ≤ u k := fun k => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hu1 : ∀ k, u k ≤ 1 := by
    intro k
    have hApos : (0 : ℚ) < ((prefSet P k).card : ℚ) := by
      exact_mod_cast prefSet_card_pos_of_zero h0 k
    have hsub : rightDef P k ⊆ prefSet P k := by
      intro x hx; simp only [rightDef, Finset.mem_filter] at hx; exact hx.1
    have hle : ((rightDef P k).card : ℚ) ≤ ((prefSet P k).card : ℚ) := by
      exact_mod_cast Finset.card_le_card hsub
    exact (div_le_one hApos).mpr hle
  have hprod_bound : ∀ n ≥ N0,
      ((prefSet P N0).card : ℚ) / (10 : ℚ) ^ N0 *
          (∏ k ∈ Finset.Ico N0 n, (1 - u k)) ≤
        ((prefSet P n).card : ℚ) / (10 : ℚ) ^ n := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => simp
    | succ n hn ih =>
      rw [Finset.prod_Ico_succ_top hn, ← mul_assoc]
      have h1u : 0 ≤ 1 - u n := by have := hu1 n; linarith
      calc
        ((prefSet P N0).card : ℚ) / (10 : ℚ) ^ N0 *
            (∏ k ∈ Finset.Ico N0 n, (1 - u k)) * (1 - u n)
            ≤ ((prefSet P n).card : ℚ) / (10 : ℚ) ^ n * (1 - u n) :=
              mul_le_mul_of_nonneg_right ih h1u
        _ ≤ ((prefSet P (n + 1)).card : ℚ) / (10 : ℚ) ^ (n + 1) :=
              density_ratio_ge_one_sub_R_div_A P h0 n
  refine ⟨2 * 10 ^ N0, by positivity, fun n => ?_⟩
  by_cases hn : n < N0
  · have hA1 : 1 ≤ (prefSet P n).card := prefSet_card_pos_of_zero h0 n
    have hpow : 10 ^ n ≤ 10 ^ N0 := Nat.pow_le_pow_right (by decide) hn.le
    calc
      10 ^ n ≤ 10 ^ N0 := hpow
      _ ≤ 2 * 10 ^ N0 := by omega
      _ = (2 * 10 ^ N0) * 1 := (Nat.mul_one _).symm
      _ ≤ (2 * 10 ^ N0) * (prefSet P n).card := Nat.mul_le_mul_left _ hA1
  · have hn_ge : N0 ≤ n := Nat.le_of_not_lt hn
    have hwei := weierstrass_prod_ge_one_sub_sum hu0 hu1 hn_ge
    have ht := htail n hn_ge
    have hprod_half : (1 / 2 : ℚ) ≤ ∏ k ∈ Finset.Ico N0 n, (1 - u k) := by
      change ∑ k ∈ Finset.Ico N0 n, u k ≤ 1 / 2 at ht
      linarith
    have hA0_ge1 : (1 : ℚ) ≤ ((prefSet P N0).card : ℚ) := by
      exact_mod_cast prefSet_card_pos_of_zero h0 N0
    have h10N0 : (0 : ℚ) < (10 : ℚ) ^ N0 := by positivity
    have hrho0 : (1 : ℚ) / (10 : ℚ) ^ N0 ≤ ((prefSet P N0).card : ℚ) / (10 : ℚ) ^ N0 :=
      div_le_div_of_nonneg_right hA0_ge1 h10N0.le
    have hcomb : (1 : ℚ) / (2 * (10 : ℚ) ^ N0) ≤ ((prefSet P n).card : ℚ) / (10 : ℚ) ^ n := by
      have h1 : (1 : ℚ) / (10 : ℚ) ^ N0 * (1 / 2 : ℚ) ≤
          ((prefSet P N0).card : ℚ) / (10 : ℚ) ^ N0 * (∏ k ∈ Finset.Ico N0 n, (1 - u k)) :=
        mul_le_mul hrho0 hprod_half (by norm_num) (div_nonneg (Nat.cast_nonneg _) h10N0.le)
      have h2 := hprod_bound n hn_ge
      have hsimp : (1 : ℚ) / (10 : ℚ) ^ N0 * (1 / 2 : ℚ) = (1 : ℚ) / (2 * (10 : ℚ) ^ N0) := by
        ring
      linarith
    have hq_nat : ((10 ^ n : ℕ) : ℚ) ≤ ((2 * 10 ^ N0 * (prefSet P n).card : ℕ) : ℚ) := by
      have h10n : (0 : ℚ) < (10 : ℚ) ^ n := by positivity
      have h2N0 : (0 : ℚ) < 2 * (10 : ℚ) ^ N0 := by positivity
      rw [div_le_div_iff₀ h2N0 h10n] at hcomb
      push_cast
      linarith
    exact_mod_cast hq_nat

/-- **EXACT EQUIVALENCE #1**: positive lower prefix density ↔ summable relative right-branching
deficit `∑ |rightDef P n| / |prefSet P n| < ∞`. -/
theorem pos_density_iff_sum_R_div_A_bounded (P : ℕ → Prop) (h0 : P 0)
    (hdiv : ∀ x, P x → P (x / 10)) :
    (∃ c > 0, ∀ n, 10 ^ n ≤ c * (prefSet P n).card) ↔
      (∃ M : ℚ, ∀ N,
        ∑ n ∈ Finset.range N, ((rightDef P n).card : ℚ) / (prefSet P n).card ≤ M) := by
  constructor
  · rintro ⟨c, _, hdens⟩
    exact ⟨10 * (c : ℚ), fun N => pos_density_implies_sum_R_div_A_le P h0 hdiv hdens N⟩
  · rintro ⟨M, hM⟩
    obtain ⟨N0, htail⟩ := sum_R_div_A_bounded_implies_small_tail P hM
    exact small_tail_R_div_A_implies_pos_density P h0 htail

/-- **EXACT EQUIVALENCE #2**: positive lower prefix density ↔ summable relative missing-extension
loss `∑ missingExtSum P n / |prefSet P n| < ∞`. -/
theorem pos_density_iff_sum_missingExt_div_A_bounded (P : ℕ → Prop) (h0 : P 0)
    (hdiv : ∀ x, P x → P (x / 10)) :
    (∃ c > 0, ∀ n, 10 ^ n ≤ c * (prefSet P n).card) ↔
      (∃ M : ℚ, ∀ N,
        ∑ n ∈ Finset.range N, (missingExtSum P n : ℚ) / (prefSet P n).card ≤ M) := by
  rw [pos_density_iff_sum_R_div_A_bounded P h0 hdiv]
  constructor
  · rintro ⟨M, hM⟩
    refine ⟨10 * M, fun N => ?_⟩
    calc
      ∑ n ∈ Finset.range N, (missingExtSum P n : ℚ) / (prefSet P n).card
          ≤ ∑ n ∈ Finset.range N, 10 * (((rightDef P n).card : ℚ) / (prefSet P n).card) := by
            apply Finset.sum_le_sum
            intro n _
            have hle : (missingExtSum P n : ℚ) ≤ 10 * ((rightDef P n).card : ℚ) := by
              exact_mod_cast missingExtSum_le_ten_mul_rightDef P n
            have hAnn : (0 : ℚ) ≤ ((prefSet P n).card : ℚ) := Nat.cast_nonneg _
            have hdiv_le := div_le_div_of_nonneg_right hle hAnn
            simpa [mul_div_assoc] using hdiv_le
      _ = 10 * ∑ n ∈ Finset.range N, ((rightDef P n).card : ℚ) / (prefSet P n).card := by
            rw [← Finset.mul_sum]
      _ ≤ 10 * M := by linarith [hM N]
  · rintro ⟨M, hM⟩
    refine ⟨M, fun N => (Finset.sum_le_sum (fun n _ => ?_)).trans (hM N)⟩
    have hle : ((rightDef P n).card : ℚ) ≤ (missingExtSum P n : ℚ) := by
      exact_mod_cast rightDef_le_missingExtSum P n
    exact div_le_div_of_nonneg_right hle (Nat.cast_nonneg _)

/-- **EXACT EQUIVALENCE #3**: positive lower prefix density ↔ eventual tail sum `≤ 1/2` of
`|rightDef P n| / |prefSet P n|`. -/
theorem pos_density_iff_small_tail_R_div_A (P : ℕ → Prop) (h0 : P 0)
    (hdiv : ∀ x, P x → P (x / 10)) :
    (∃ c > 0, ∀ n, 10 ^ n ≤ c * (prefSet P n).card) ↔
      (∃ N0, ∀ N ≥ N0,
        ∑ n ∈ Finset.Ico N0 N, ((rightDef P n).card : ℚ) / (prefSet P n).card ≤ 1 / 2) := by
  constructor
  · intro hdens
    obtain ⟨M, hM⟩ := (pos_density_iff_sum_R_div_A_bounded P h0 hdiv).mp hdens
    exact sum_R_div_A_bounded_implies_small_tail P hM
  · rintro ⟨N0, htail⟩
    exact small_tail_R_div_A_implies_pos_density P h0 htail

/-! ### Part 3: OEIS A301743 consequences of Kraft's law and summable relative deficit -/

/-- **Unconditional A301743 Kraft & `o(10^t)` right-branching law**:
completely unconditionally on OEIS A301743, `|rightDef (postSeedPref a) t| = o(10^t)` and
all post-seed dead-end leaves obey Kraft's inequality `∑ |leaves t|/10^t + |A n|/10^n ≤ 1`. -/
theorem a301743_unconditional_R_vanishing_pow10 (a : ℕ → ℕ) :
    (∀ M, ∃ N, ∀ t ≥ N, M * (rightDef (postSeedPref a) t).card ≤ 10 ^ t) ∧
    (∀ n, (∑ t ∈ Finset.range n, ((deadLeaves (postSeedPref a) t).card : ℚ) / (10 : ℚ) ^ t) +
      ((prefSet (postSeedPref a) n).card : ℚ) / (10 : ℚ) ^ n ≤ 1) :=
  ⟨unconditional_R_vanishing_pow10 (postSeedPref a) (postSeedPref_div_ptk a),
    fun n => kraft_deadLeaves_rat (postSeedPref a) (postSeedPref_div_ptk a) n⟩

/-- **Summable relative right-branching deficit alone forces disjunctivity, unbounded `v10`,
unbounded `maxNineRun`, and universal modular non-constancy on OEIS A301743**. -/
theorem summable_R_implies_disjunctive_and_unbounded_runs {a : ℕ → ℕ} (ha : IsLexEarliest a)
    {M : ℚ}
    (hsum : ∀ N,
      ∑ n ∈ Finset.range N,
        ((rightDef (postSeedPref a) n).card : ℚ) / (prefSet (postSeedPref a) n).card ≤ M) :
    (∀ w : List ℕ, (∀ d ∈ w, d < 10) → ∃ n, w <:+: digitStr a n) ∧
    (∀ r N, ∃ i ≥ N, 10 ^ r ∣ a i) ∧
    (∀ K N, ∃ i ≥ N, K ≤ maxNineRun (D (a i))) ∧
    (∀ q c N, 2 ≤ q → ∃ i ≥ N, a i % q ≠ c % q) := by
  obtain ⟨c, hc, hdens⟩ :=
    (pos_density_iff_sum_R_div_A_bounded (postSeedPref a) (postSeedPref_zero_ptk a)
      (postSeedPref_div_ptk a)).mpr ⟨M, hsum⟩
  exact ⟨fun w hw => pos_density_implies_raw_disjunctive hc hdens hw,
    fun r N => pos_density_implies_v10_unbounded ha hdens r N,
    fun K N => pos_density_implies_maxNineRun_unbounded hdens K N,
    fun q c N hq => pos_density_rules_out_eventual_const_mod ha hdens hq N⟩

/-- **Summable relative right-branching deficit + `S0 = o(A)` implies A301743 is a permutation of `ℕ+`**. -/
theorem summable_R_and_S0_implies_permutation {a : ℕ → ℕ} (ha : IsLexEarliest a)
    {M : ℚ}
    (hsum : ∀ N,
      ∑ n ∈ Finset.range N,
        ((rightDef (postSeedPref a) n).card : ℚ) / (prefSet (postSeedPref a) n).card ≤ M)
    (hS0 : ∀ L, ∃ N, ∀ n ≥ N,
      L * (S0 (postSeedPref a) n).card ≤ (prefSet (postSeedPref a) n).card) :
    Function.Injective a ∧ (∀ n, 0 < a n) ∧ ∀ m : ℕ, 0 < m → ∃ n, a n = m := by
  obtain ⟨_, _, hdens⟩ :=
    (pos_density_iff_sum_R_div_A_bounded (postSeedPref a) (postSeedPref_zero_ptk a)
      (postSeedPref_div_ptk a)).mpr ⟨M, hsum⟩
  exact pos_density_and_S0_implies_permutation ha hdens hS0

/-- **Summable relative right-branching deficit + `S1 = o(A)` implies A301743 is a permutation of `ℕ+`**. -/
theorem summable_R_and_S1_implies_permutation {a : ℕ → ℕ} (ha : IsLexEarliest a)
    {M : ℚ}
    (hsum : ∀ N,
      ∑ n ∈ Finset.range N,
        ((rightDef (postSeedPref a) n).card : ℚ) / (prefSet (postSeedPref a) n).card ≤ M)
    (hS1 : ∀ L, ∃ N, ∀ n ≥ N,
      L * (S1 (postSeedPref a) n).card ≤ (prefSet (postSeedPref a) n).card) :
    Function.Injective a ∧ (∀ n, 0 < a n) ∧ ∀ m : ℕ, 0 < m → ∃ n, a n = m := by
  obtain ⟨_, _, hdens⟩ :=
    (pos_density_iff_sum_R_div_A_bounded (postSeedPref a) (postSeedPref_zero_ptk a)
      (postSeedPref_div_ptk a)).mpr ⟨M, hsum⟩
  exact pos_density_and_S1_implies_permutation ha hdens hS1

end Sum301.PrefixTreeKraft
