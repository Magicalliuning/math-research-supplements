import CesaroDensityBridge

/-!
# Exact Abel harmonic identity, linear missing-reciprocal dichotomy,
upper logarithmic density equivalences, and general `p`-th moment closures on OEIS A301743
Liuning Peng (@Magicalliuning), with Antigravity (2026-12-30).
Does not modify any previously verified module.

Extends the term-density and Cesàro framework to harmonic / logarithmic density and arbitrary
`p`-th moments (`p ≥ 1`) on OEIS A301743:

1. **Exact Abel summation & harmonic shell bounds (`harmHits_add_harmMiss_eq`,
   `harmSum_pow_ten_le`, `harmSum_pow_ten_ge`, `harmHits_eq_abel`,
   `pos_lower_natural_density_implies_harm_ge`, `harmHits_pow_ten_le_sum_termsBelow`)**:
   - In `ℚ` (zero analysis imports!), `harmSum N := ∑_{x ∈ [1, N]} 1/x` satisfies
     `(9/10) * N + 1 ≤ harmSum (10^N) ≤ 9 * N + 1`.
   - Exact Abel summation identity for EVERY `M ≥ 1`:
     `harmHits a M = |hitsUpTo a M| / M + ∑_{k=1}^{M-1} |hitsUpTo a k| / (k * (k + 1))`.
   - Consequently, positive lower natural density `∀ M ≥ 1, M ≤ c * |hitsUpTo a M|`
     preserves the EXACT SAME constant `c` harmonically: `harmSum M ≤ c * harmHits a M`.

2. **Disjoint shell harmonic obstruction & 0-or-linear missing-reciprocal dichotomy
   (`missing_term_shell_harmonic_lower`, `missing_term_forces_linear_harmMiss`,
    `zero_or_linear_harmMiss_dichotomy`, `convergent_missing_reciprocals_implies_permutation`,
    `upper_log_density_one_implies_permutation`, `permutation_iff_log_density_one`)**:
   - If OEIS A301743 omits EVEN ONE positive integer `m > 0` (`L := (D m).length`), its
     forbidden decimal cones `Cone_n ⊆ [10^(n-1), 10^n)` (`n ≥ L + 3`) are pairwise disjoint
     across decades and each carries reciprocal mass `≥ 9 / 10^(L + 1)`, forcing
     `((N - (L + 3) : ℕ) : ℚ) * (9 / 10^(L + 1)) ≤ harmMiss a (10^N)` for every `N ≥ L + 3`.
   - Hence **convergent missing reciprocals** (`∃ B : ℚ, ∀ N, harmMiss a N ≤ B`) or even
     **upper logarithmic density `1`** (`∀ K > 0, ∃ N ≥ K, K * harmMiss a (10^N) ≤ N`)
     IMPLIES OEIS A301743 IS A PERMUTATION OF `ℕ+`!

3. **Grand unified logarithmic-density equivalence & general `p`-th moment Markov closures
   (`pos_upper_log_density_iff_pos_lower_prefix_density`,
    `pos_lower_log_density_iff_pos_lower_prefix_density`,
    `pos_upper_log_density_iff_pos_lower_log_density`,
    `pos_upper_log_density_iff_sum_R_div_A_bounded`,
    `pos_upper_log_density_implies_disjunctive_and_runs`,
    `pos_upper_log_density_and_S0_implies_permutation`,
    `pos_upper_log_density_and_S1_implies_permutation`,
    `pth_moment_implies_pos_upper_term_density`,
    `pth_moment_and_S0_implies_permutation`)**:
   - Positive upper logarithmic density ↔ positive lower logarithmic density ↔ positive
     upper/lower natural density ↔ positive upper/lower term density along `10^n` ↔
     positive lower prefix density ↔ summable relative right-branching deficit `∑ |R n| / |A n| < ∞`.
   - For ANY `p ≥ 1`, a `p`-th moment bound `∑_{i < M} (a i)^p ≤ C * M^(p + 1)` along ANY
     infinite subsequence forces positive lower natural/logarithmic/prefix density,
     disjunctivity, unbounded `v10`/`maxNineRun`, and `+ S0 = o(A) → permutation`.
-/

namespace Sum301.HarmonicLogDensity
open OMA.S_oeis_a301743 Sum301.Crossings Sum301.Lookahead Sum301.StuckTransfer
open Sum301.PrefixDensityClosure Sum301.TailWordAvoidance Sum301.AltSumCarryParity
open Sum301.PrefixTreeKraft Sum301.TermDensityDichotomy Sum301.CesaroDensityBridge
open scoped Classical

/-- Exact rational harmonic number `H_N = ∑_{x=1}^N 1/x`. -/
def harmSum (N : ℕ) : ℚ :=
  ∑ x ∈ Finset.Icc 1 N, (1 : ℚ) / (x : ℚ)

/-- Rational reciprocal sum over actual terms of `a` in `[1, N]`. -/
noncomputable def harmHits (a : ℕ → ℕ) (N : ℕ) : ℚ :=
  ∑ x ∈ hitsUpTo a N, (1 : ℚ) / (x : ℚ)

/-- Rational reciprocal sum over positive integers in `[1, N]` omitted by `a`. -/
noncomputable def harmMiss (a : ℕ → ℕ) (N : ℕ) : ℚ :=
  ∑ x ∈ missUpTo a N, (1 : ℚ) / (x : ℚ)

private theorem lt_ten_pow_D_len_hld (z : ℕ) : z < 10 ^ (D z).length := by
  simpa only [D, List.length_reverse] using
    (Nat.digits_length_le_iff (by decide : 1 < 10) z).mp le_rfl

private theorem ten_pow_D_len_pred_le_hld {z : ℕ} (hz : 0 < z) :
    10 ^ ((D z).length - 1) ≤ z := by
  have hne : (D z).length ≠ 0 := by
    unfold D; rw [List.length_reverse]
    exact (List.length_pos_iff.mpr (Nat.digits_ne_nil_iff_ne_zero.mpr hz.ne')).ne'
  by_contra! hlt
  have hle : (D z).length ≤ (D z).length - 1 := by
    simpa only [D, List.length_reverse] using
      (Nat.digits_length_le_iff (by decide : 1 < 10) z).mpr hlt
  omega

private theorem postSeedPref_zero_hld (a : ℕ → ℕ) : postSeedPref a 0 :=
  ⟨12, le_rfl, by simp⟩

private theorem postSeedPref_div_hld (a : ℕ → ℕ) :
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

/-! ### Part 1: Exact Abel summation and base-10 harmonic shell bounds -/

/-- Exact harmonic partition: `harmHits a N + harmMiss a N = harmSum N`. -/
theorem harmHits_add_harmMiss_eq (a : ℕ → ℕ) (N : ℕ) :
    harmHits a N + harmMiss a N = harmSum N := by
  unfold harmHits harmMiss harmSum
  have hunion : hitsUpTo a N ∪ missUpTo a N = Finset.Icc 1 N := by
    ext x
    simp only [hitsUpTo, missUpTo, Finset.mem_union, Finset.mem_filter]
    by_cases hex : ∃ i, a i = x
    · simp [hex]
    · have hall : ∀ i, a i ≠ x := by push Not at hex; exact hex
      simp [hall]
  have hdisj : Disjoint (hitsUpTo a N) (missUpTo a N) := by
    rw [Finset.disjoint_left]
    intro x h1 h2
    simp only [hitsUpTo, missUpTo, Finset.mem_filter] at h1 h2
    rcases h1.2 with ⟨i, hi⟩
    exact h2.2 i hi
  rw [← Finset.sum_union hdisj, hunion]

/-- Upper linear harmonic bound at powers of `10`: `harmSum (10 ^ N) ≤ 9 * N + 1`. -/
theorem harmSum_pow_ten_le (N : ℕ) :
    harmSum (10 ^ N) ≤ 9 * (N : ℚ) + 1 := by
  induction N with
  | zero =>
    unfold harmSum
    norm_num
  | succ N ih =>
    unfold harmSum at ih ⊢
    have hpow : 1 ≤ 10 ^ N := Nat.one_le_pow _ _ (by decide)
    have hpow1 : 10 ^ N ≤ 10 ^ (N + 1) := Nat.pow_le_pow_right (by decide) (Nat.le_succ N)
    have hsplit : Finset.Icc 1 (10 ^ (N + 1)) =
        Finset.Icc 1 (10 ^ N) ∪ Finset.Ioc (10 ^ N) (10 ^ (N + 1)) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_Ioc]; omega
    have hdisj : Disjoint (Finset.Icc 1 (10 ^ N)) (Finset.Ioc (10 ^ N) (10 ^ (N + 1))) := by
      rw [Finset.disjoint_left]; intro x h1 h2
      simp only [Finset.mem_Icc, Finset.mem_Ioc] at h1 h2; omega
    rw [hsplit, Finset.sum_union hdisj]
    have hshell : ∑ x ∈ Finset.Ioc (10 ^ N : ℕ) (10 ^ (N + 1)), (1 : ℚ) / (x : ℚ) ≤ 9 := by
      have hle : ∑ x ∈ Finset.Ioc (10 ^ N : ℕ) (10 ^ (N + 1)), (1 : ℚ) / (x : ℚ) ≤
          ∑ _x ∈ Finset.Ioc (10 ^ N : ℕ) (10 ^ (N + 1)), (1 : ℚ) / (10 : ℚ) ^ N := by
        apply Finset.sum_le_sum
        intro x hx
        have hgt : 10 ^ N < x := (Finset.mem_Ioc.mp hx).1
        have hpos : (0 : ℚ) < (10 : ℚ) ^ N := by positivity
        have hle_q : (10 : ℚ) ^ N ≤ (x : ℚ) := by exact_mod_cast hgt.le
        exact one_div_le_one_div_of_le hpos hle_q
      rw [Finset.sum_const, Nat.card_Ioc, nsmul_eq_mul] at hle
      have hcard : 10 ^ (N + 1) - 10 ^ N = 9 * 10 ^ N := by rw [pow_succ']; omega
      rw [hcard] at hle
      have h10pos : ((10 : ℚ) ^ N) ≠ 0 := by positivity
      have heq : ((9 * 10 ^ N : ℕ) : ℚ) * ((1 : ℚ) / (10 : ℚ) ^ N) = 9 := by
        push_cast; field_simp [h10pos]
      linarith
    push_cast
    linarith

/-- Lower linear harmonic bound at powers of `10`: `(9 / 10) * N + 1 ≤ harmSum (10 ^ N)`. -/
theorem harmSum_pow_ten_ge (N : ℕ) :
    (9 / 10 : ℚ) * (N : ℚ) + 1 ≤ harmSum (10 ^ N) := by
  induction N with
  | zero =>
    unfold harmSum
    norm_num
  | succ N ih =>
    unfold harmSum at ih ⊢
    have hpow : 1 ≤ 10 ^ N := Nat.one_le_pow _ _ (by decide)
    have hpow1 : 10 ^ N ≤ 10 ^ (N + 1) := Nat.pow_le_pow_right (by decide) (Nat.le_succ N)
    have hsplit : Finset.Icc 1 (10 ^ (N + 1)) =
        Finset.Icc 1 (10 ^ N) ∪ Finset.Ioc (10 ^ N) (10 ^ (N + 1)) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_Ioc]; omega
    have hdisj : Disjoint (Finset.Icc 1 (10 ^ N)) (Finset.Ioc (10 ^ N) (10 ^ (N + 1))) := by
      rw [Finset.disjoint_left]; intro x h1 h2
      simp only [Finset.mem_Icc, Finset.mem_Ioc] at h1 h2; omega
    rw [hsplit, Finset.sum_union hdisj]
    have hshell : (9 / 10 : ℚ) ≤ ∑ x ∈ Finset.Ioc (10 ^ N : ℕ) (10 ^ (N + 1)), (1 : ℚ) / (x : ℚ) := by
      have hge : ∑ _x ∈ Finset.Ioc (10 ^ N : ℕ) (10 ^ (N + 1)), (1 : ℚ) / (10 : ℚ) ^ (N + 1) ≤
          ∑ x ∈ Finset.Ioc (10 ^ N : ℕ) (10 ^ (N + 1)), (1 : ℚ) / (x : ℚ) := by
        apply Finset.sum_le_sum
        intro x hx
        have hgt : 10 ^ N < x := (Finset.mem_Ioc.mp hx).1
        have hle_x : x ≤ 10 ^ (N + 1) := (Finset.mem_Ioc.mp hx).2
        have hxpos : (0 : ℚ) < (x : ℚ) := by exact_mod_cast (show 0 < x by omega)
        have hle_q : (x : ℚ) ≤ (10 : ℚ) ^ (N + 1) := by exact_mod_cast hle_x
        exact one_div_le_one_div_of_le hxpos hle_q
      rw [Finset.sum_const, Nat.card_Ioc, nsmul_eq_mul] at hge
      have hcard : 10 ^ (N + 1) - 10 ^ N = 9 * 10 ^ N := by rw [pow_succ']; omega
      rw [hcard] at hge
      have h10pos : ((10 : ℚ) ^ N) ≠ 0 := by positivity
      have heq : ((9 * 10 ^ N : ℕ) : ℚ) * ((1 : ℚ) / (10 : ℚ) ^ (N + 1)) = 9 / 10 := by
        rw [pow_succ']
        push_cast
        field_simp [h10pos]
      linarith
    push_cast
    linarith

/-- **Exact Abel summation identity for `harmHits`**:
for every `M ≥ 1`,
`harmHits a M = |hitsUpTo a M| / M + ∑ k ∈ Finset.Ico 1 M, |hitsUpTo a k| / (k * (k + 1))`. -/
theorem harmHits_eq_abel (a : ℕ → ℕ) {M : ℕ} (hM : 1 ≤ M) :
    harmHits a M = ((hitsUpTo a M).card : ℚ) / (M : ℚ) +
      ∑ k ∈ Finset.Ico 1 M, ((hitsUpTo a k).card : ℚ) / ((k : ℚ) * ((k : ℚ) + 1)) := by
  induction M, hM using Nat.le_induction with
  | base =>
    simp only [Finset.Ico_self, Finset.sum_empty, add_zero, Nat.cast_one, div_one]
    unfold harmHits hitsUpTo
    by_cases h1 : ∃ i, a i = 1
    · have hf : (Finset.Icc 1 1).filter (fun x => ∃ i, a i = x) = {1} := by
        ext x; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_singleton]
        constructor
        · intro ⟨⟨h1, h2⟩, _⟩; omega
        · rintro rfl; exact ⟨⟨le_rfl, le_rfl⟩, h1⟩
      rw [hf]; simp
    · have hf : (Finset.Icc 1 1).filter (fun x => ∃ i, a i = x) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro x hx; simp only [Finset.mem_Icc] at hx
        have hx1 : x = 1 := by omega
        subst hx1; exact h1
      rw [hf]; simp
  | succ M hM ih =>
    have hsplit_hits : hitsUpTo a (M + 1) =
        hitsUpTo a M ∪ (if ∃ i, a i = M + 1 then {M + 1} else ∅) := by
      ext x
      simp only [hitsUpTo, Finset.mem_union, Finset.mem_filter, Finset.mem_Icc]
      split_ifs with hhit
      · simp only [Finset.mem_singleton]
        constructor
        · rintro ⟨⟨h1, h2⟩, hex⟩
          by_cases hxM : x = M + 1
          · exact Or.inr hxM
          · exact Or.inl ⟨⟨h1, by omega⟩, hex⟩
        · rintro (⟨⟨h1, h2⟩, hex⟩ | rfl)
          · exact ⟨⟨h1, by omega⟩, hex⟩
          · exact ⟨⟨by omega, le_rfl⟩, hhit⟩
      · simp only [Finset.notMem_empty, or_false]
        constructor
        · rintro ⟨⟨h1, h2⟩, hex⟩
          have hne : x ≠ M + 1 := by rintro rfl; exact hhit hex
          exact ⟨⟨h1, by omega⟩, hex⟩
        · rintro ⟨⟨h1, h2⟩, hex⟩
          exact ⟨⟨h1, by omega⟩, hex⟩
    have hdisj : Disjoint (hitsUpTo a M) (if ∃ i, a i = M + 1 then {M + 1} else ∅) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      have hle : x ≤ M := (Finset.mem_Icc.mp (Finset.mem_filter.mp hx1).1).2
      split_ifs at hx2
      · simp only [Finset.mem_singleton] at hx2; omega
      · simp at hx2
    have hcard_step : ((hitsUpTo a (M + 1)).card : ℚ) =
        ((hitsUpTo a M).card : ℚ) + (if ∃ i, a i = M + 1 then (1 : ℚ) else 0) := by
      rw [hsplit_hits, Finset.card_union_of_disjoint hdisj]
      split_ifs <;> simp
    have hharm_step : harmHits a (M + 1) =
        harmHits a M + (if ∃ i, a i = M + 1 then (1 : ℚ) / ((M + 1 : ℕ) : ℚ) else 0) := by
      unfold harmHits
      rw [hsplit_hits, Finset.sum_union hdisj]
      split_ifs <;> simp
    rw [hharm_step, ih, Finset.sum_Ico_succ_top hM, hcard_step]
    have hMpos : (M : ℚ) ≠ 0 := by positivity
    have hM1pos : ((M : ℚ) + 1) ≠ 0 := by positivity
    push_cast
    split_ifs <;> field_simp [hMpos, hM1pos] <;> ring

/-- **Exact-constant harmonic transfer**: positive lower natural density `∀ M ≥ 1, M ≤ c * |hitsUpTo a M|`
implies `harmSum M ≤ c * harmHits a M` for every `M ≥ 1` with the SAME constant `c`! -/
theorem pos_lower_natural_density_implies_harm_ge {a : ℕ → ℕ} {c : ℕ}
    (hlo : ∀ M ≥ 1, M ≤ c * (hitsUpTo a M).card) {M : ℕ} (hM : 1 ≤ M) :
    harmSum M ≤ (c : ℚ) * harmHits a M := by
  have habel_all : harmSum M = 1 + ∑ k ∈ Finset.Ico 1 M, (1 : ℚ) / ((k : ℚ) + 1) := by
    induction M, hM using Nat.le_induction with
    | base => unfold harmSum; simp
    | succ M hM ih =>
      unfold harmSum at ih ⊢
      have hsplit : Finset.Icc 1 (M + 1) = Finset.Icc 1 M ∪ {M + 1} := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_singleton]; omega
      have hdisj : Disjoint (Finset.Icc 1 M) {M + 1} := by
        rw [Finset.disjoint_left]; intro x h1 h2
        simp only [Finset.mem_Icc, Finset.mem_singleton] at h1 h2; omega
      rw [hsplit, Finset.sum_union hdisj, Finset.sum_singleton, ih, Finset.sum_Ico_succ_top hM]
      push_cast
      ring
  have habel := harmHits_eq_abel a hM
  rw [habel, habel_all, mul_add, Finset.mul_sum]
  have hterm1 : (1 : ℚ) ≤ (c : ℚ) * (((hitsUpTo a M).card : ℚ) / (M : ℚ)) := by
    have hMpos : (0 : ℚ) < (M : ℚ) := by exact_mod_cast (show 0 < M by omega)
    have hq : (M : ℚ) ≤ (c : ℚ) * ((hitsUpTo a M).card : ℚ) := by exact_mod_cast hlo M hM
    rw [mul_div_assoc', one_le_div hMpos]
    exact hq
  have hsum : ∑ k ∈ Finset.Ico 1 M, (1 : ℚ) / ((k : ℚ) + 1) ≤
      ∑ k ∈ Finset.Ico 1 M, (c : ℚ) * (((hitsUpTo a k).card : ℚ) / ((k : ℚ) * ((k : ℚ) + 1))) := by
    apply Finset.sum_le_sum
    intro k hk
    have hk1 : 1 ≤ k := (Finset.mem_Ico.mp hk).1
    have hkpos : (0 : ℚ) < (k : ℚ) := by exact_mod_cast (show 0 < k by omega)
    have hk1pos : (0 : ℚ) < (k : ℚ) + 1 := by positivity
    have hq : (k : ℚ) ≤ (c : ℚ) * ((hitsUpTo a k).card : ℚ) := by exact_mod_cast hlo k hk1
    have hl : (1 : ℚ) / ((k : ℚ) + 1) = (k : ℚ) / ((k : ℚ) * ((k : ℚ) + 1)) := by
      field_simp [hkpos.ne', hk1pos.ne']
    rw [hl, mul_div_assoc']
    exact div_le_div_of_nonneg_right hq (mul_nonneg hkpos.le hk1pos.le)
  linarith

/-- **Decade-shell harmonic upper bound**: for any sequence `a : ℕ → ℕ` and `N : ℕ`,
`harmHits a (10 ^ N) ≤ 10 * ∑ k ∈ Finset.range N, |termsBelow a (k + 1)| / 10^(k + 1) + 1`. -/
theorem harmHits_pow_ten_le_sum_termsBelow (a : ℕ → ℕ) (N : ℕ) :
    harmHits a (10 ^ N) ≤
      10 * (∑ k ∈ Finset.range N, ((termsBelow a (k + 1)).card : ℚ) / (10 : ℚ) ^ (k + 1)) + 1 := by
  have hstrict : ∀ M, ∑ x ∈ (Finset.Ico 1 (10 ^ M)).filter (fun x => ∃ i, a i = x),
      (1 : ℚ) / (x : ℚ) ≤
      10 * ∑ k ∈ Finset.range M, ((termsBelow a (k + 1)).card : ℚ) / (10 : ℚ) ^ (k + 1) := by
    intro M
    induction M with
    | zero => simp
    | succ M ihM =>
      have hpM : 1 ≤ 10 ^ M := Nat.one_le_pow _ _ (by decide)
      have hpM1 : 10 ^ M ≤ 10 ^ (M + 1) := Nat.pow_le_pow_right (by decide) (Nat.le_succ M)
      let Shell := (Finset.Ico (10 ^ M) (10 ^ (M + 1))).filter (fun x => ∃ i, a i = x)
      have hsp : (Finset.Ico 1 (10 ^ (M + 1))).filter (fun x => ∃ i, a i = x) =
          (Finset.Ico 1 (10 ^ M)).filter (fun x => ∃ i, a i = x) ∪ Shell := by
        ext x
        simp only [Shell, Finset.mem_union, Finset.mem_filter, Finset.mem_Ico]
        by_cases hex : ∃ i, a i = x
        · simp [hex]; omega
        · simp [hex]
      have hdj : Disjoint ((Finset.Ico 1 (10 ^ M)).filter (fun x => ∃ i, a i = x)) Shell := by
        rw [Finset.disjoint_left]; intro x h1 h2
        simp only [Shell, Finset.mem_filter, Finset.mem_Ico] at h1 h2; omega
      rw [hsp, Finset.sum_union hdj, Finset.sum_range_succ, mul_add]
      have hsh_sub : Shell ⊆ termsBelow a (M + 1) := by
        intro x hx
        simp only [Shell, termsBelow, Finset.mem_filter, Finset.mem_Ico, Finset.mem_range] at hx ⊢
        exact ⟨hx.1.2, hx.2⟩
      have hsh_le : ∑ x ∈ Shell, (1 : ℚ) / (x : ℚ) ≤
          10 * (((termsBelow a (M + 1)).card : ℚ) / (10 : ℚ) ^ (M + 1)) := by
        calc
          ∑ x ∈ Shell, (1 : ℚ) / (x : ℚ)
              ≤ ∑ _x ∈ Shell, (1 : ℚ) / (10 : ℚ) ^ M := by
                apply Finset.sum_le_sum
                intro x hx
                have hxge : 10 ^ M ≤ x := (Finset.mem_Ico.mp (Finset.mem_filter.mp hx).1).1
                exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast hxge)
          _ = (Shell.card : ℚ) / (10 : ℚ) ^ M := by
                rw [Finset.sum_const, nsmul_eq_mul, mul_one_div]
          _ ≤ ((termsBelow a (M + 1)).card : ℚ) / (10 : ℚ) ^ M := by
                exact div_le_div_of_nonneg_right (by exact_mod_cast Finset.card_le_card hsh_sub)
                  (by positivity)
          _ = 10 * (((termsBelow a (M + 1)).card : ℚ) / (10 : ℚ) ^ (M + 1)) := by
                have h10pos : ((10 : ℚ) ^ M) ≠ 0 := by positivity
                rw [pow_succ']
                field_simp [h10pos]
      linarith
  have hsub_all : hitsUpTo a (10 ^ N) ⊆
      (Finset.Ico 1 (10 ^ N)).filter (fun x => ∃ i, a i = x) ∪ {10 ^ N} := by
    intro x hx
    simp only [hitsUpTo, Finset.mem_union, Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ico,
      Finset.mem_singleton] at hx ⊢
    by_cases hxeq : x = 10 ^ N
    · exact Or.inr hxeq
    · exact Or.inl ⟨⟨hx.1.1, by omega⟩, hx.2⟩
  have hsum_le : harmHits a (10 ^ N) ≤
      (∑ x ∈ (Finset.Ico 1 (10 ^ N)).filter (fun x => ∃ i, a i = x), (1 : ℚ) / (x : ℚ)) +
      (1 : ℚ) / (10 : ℚ) ^ N := by
    unfold harmHits
    calc
      ∑ x ∈ hitsUpTo a (10 ^ N), (1 : ℚ) / (x : ℚ)
          ≤ ∑ x ∈ (Finset.Ico 1 (10 ^ N)).filter (fun x => ∃ i, a i = x) ∪ {10 ^ N},
              (1 : ℚ) / (x : ℚ) :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub_all (fun _ _ _ => by positivity)
      _ = (∑ x ∈ (Finset.Ico 1 (10 ^ N)).filter (fun x => ∃ i, a i = x), (1 : ℚ) / (x : ℚ)) +
            (1 : ℚ) / (10 : ℚ) ^ N := by
            have hdj : Disjoint ((Finset.Ico 1 (10 ^ N)).filter (fun x => ∃ i, a i = x))
                {10 ^ N} := by
              rw [Finset.disjoint_left]; intro x h1 h2
              simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_singleton] at h1 h2; omega
            rw [Finset.sum_union hdj, Finset.sum_singleton]
            push_cast; rfl
  have h1_le : (1 : ℚ) / (10 : ℚ) ^ N ≤ 1 := by
    have hge1 : (1 : ℚ) ≤ (10 : ℚ) ^ N := by
      exact_mod_cast Nat.one_le_pow N 10 (by decide)
    exact (div_le_one (by positivity)).mpr hge1
  have hst := hstrict N
  linarith

/-! ### Part 2: Disjoint shell harmonic obstruction and 0-or-linear missing-reciprocal dichotomy -/

/-- **Single-decade harmonic mass of a missing-term cone**:
if `m > 0` is omitted from OEIS A301743 (`L = (D m).length`), then in EVERY decade `n ≥ L + 3`,
missing integers in `[10^(n-1), 10^n)` contribute reciprocal sum `≥ 9 / 10^(L + 1)`. -/
theorem missing_term_shell_harmonic_lower {a : ℕ → ℕ} (ha : IsLexEarliest a)
    {m : ℕ} (hm : 0 < m) (hmiss : ∀ i, a i ≠ m) {n : ℕ} (hn : (D m).length + 3 ≤ n) :
    (9 : ℚ) / (10 : ℚ) ^ ((D m).length + 1) ≤
      ∑ x ∈ (Finset.Ico (10 ^ (n - 1)) (10 ^ n)).filter (fun x => ∀ i, a i ≠ x),
        (1 : ℚ) / (x : ℚ) := by
  let L := (D m).length
  let k := n - L - 1
  have hk2 : 2 ≤ k := by dsimp only [k, L]; omega
  have hL1 : 1 ≤ L := by
    dsimp only [L]; unfold D; rw [List.length_reverse]
    exact List.length_pos_iff.mpr (Nat.digits_ne_nil_iff_ne_zero.mpr hm.ne')
  let S := Finset.Ico 1 10 ×ˢ Finset.range (10 ^ k)
  let Cone := S.image (fun p : ℕ × ℕ => (10 * m + p.1) * 10 ^ k + p.2)
  let Shell := (Finset.Ico (10 ^ (n - 1)) (10 ^ n)).filter (fun x => ∀ i, a i ≠ x)
  have hsub : Cone ⊆ Shell := by
    intro y hy
    obtain ⟨⟨d, r⟩, hdr, rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨hd, hr⟩ := Finset.mem_product.mp hdr
    have hd1 : 1 ≤ d := (Finset.mem_Ico.mp hd).1
    have hd10 : d < 10 := (Finset.mem_Ico.mp hd).2
    have hr_lt : r < 10 ^ k := Finset.mem_range.mp hr
    have hm_lo : 10 ^ (L - 1) ≤ m := ten_pow_D_len_pred_le_hld hm
    have hm_hi : m < 10 ^ L := lt_ten_pow_D_len_hld m
    have hmd_lo : 10 ^ L ≤ 10 * m + d := by
      have h10 : 10 ^ L = 10 * 10 ^ (L - 1) := by
        conv_lhs => rw [show L = (L - 1) + 1 by omega, pow_succ']
      omega
    have hmd_hi : 10 * m + d < 10 ^ (L + 1) := by rw [pow_succ']; omega
    have hy_lo : 10 ^ (n - 1) ≤ (10 * m + d) * 10 ^ k + r := by
      have h1 : 10 ^ (n - 1) = 10 ^ L * 10 ^ k := by
        rw [← pow_add, show L + k = n - 1 by dsimp only [k, L]; omega]
      have h2 : 10 ^ L * 10 ^ k ≤ (10 * m + d) * 10 ^ k := Nat.mul_le_mul_right _ hmd_lo
      omega
    have hy_hi : (10 * m + d) * 10 ^ k + r < 10 ^ n := by
      have h1 : (10 * m + d) * 10 ^ k + r < (10 * m + d + 1) * 10 ^ k := by nlinarith
      have h2 : (10 * m + d + 1) * 10 ^ k ≤ 10 ^ (L + 1) * 10 ^ k :=
        Nat.mul_le_mul_right _ (by omega)
      have h3 : 10 ^ (L + 1) * 10 ^ k = 10 ^ n := by
        rw [← pow_add, show L + 1 + k = n by dsimp only [k, L]; omega]
      omega
    exact Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by dsimp only; omega, by dsimp only; omega⟩,
      missing_term_forbids_cone_range ha hm hmiss hd1 hd10 hk2 hr_lt⟩
  have hinj : Set.InjOn (fun p : ℕ × ℕ => (10 * m + p.1) * 10 ^ k + p.2) ↑S := by
    intro p1 hp1 p2 hp2 heq
    have hr1 : p1.2 < 10 ^ k := Finset.mem_range.mp (Finset.mem_product.mp hp1).2
    have hr2 : p2.2 < 10 ^ k := Finset.mem_range.mp (Finset.mem_product.mp hp2).2
    dsimp only at heq
    have hrem : p1.2 = p2.2 := by
      have h1 := congrArg (· % 10 ^ k) heq
      rw [Nat.mul_comm _ (10 ^ k), Nat.mul_comm _ (10 ^ k),
        Nat.mul_add_mod, Nat.mul_add_mod, Nat.mod_eq_of_lt hr1, Nat.mod_eq_of_lt hr2] at h1
      exact h1
    have hquot : 10 * m + p1.1 = 10 * m + p2.1 := by
      have hpos : 0 < 10 ^ k := by positivity
      have h1 : (10 * m + p1.1) * 10 ^ k = (10 * m + p2.1) * 10 ^ k := by omega
      exact Nat.eq_of_mul_eq_mul_right hpos h1
    exact Prod.ext (by omega) hrem
  have hcard : Cone.card = 9 * 10 ^ k := by
    dsimp only [Cone]; rw [Finset.card_image_of_injOn hinj]
    dsimp only [S]; rw [Finset.card_product, Nat.card_Ico, Finset.card_range]
  calc
    (9 : ℚ) / (10 : ℚ) ^ (L + 1)
        = (Cone.card : ℚ) / (10 : ℚ) ^ n := by
          rw [hcard]
          have hpow : (10 : ℚ) ^ n = (10 : ℚ) ^ (L + 1) * (10 : ℚ) ^ k := by
            rw [← pow_add, show L + 1 + k = n by dsimp only [k, L]; omega]
          have hkpos : ((10 : ℚ) ^ k) ≠ 0 := by positivity
          have hLpos : ((10 : ℚ) ^ (L + 1)) ≠ 0 := by positivity
          rw [hpow]
          push_cast
          field_simp [hkpos, hLpos]
    _ = ∑ _x ∈ Cone, (1 : ℚ) / (10 : ℚ) ^ n := by
          rw [Finset.sum_const, nsmul_eq_mul, mul_one_div]
    _ ≤ ∑ x ∈ Cone, (1 : ℚ) / (x : ℚ) := by
          apply Finset.sum_le_sum
          intro x hx
          have hxsh := Finset.mem_Ico.mp (Finset.mem_filter.mp (hsub hx)).1
          have hxpos : (0 : ℚ) < (x : ℚ) := by
            have h1 : 1 ≤ 10 ^ (n - 1) := Nat.one_le_pow _ _ (by decide)
            exact_mod_cast (show 0 < x by omega)
          exact one_div_le_one_div_of_le hxpos (by exact_mod_cast hxsh.2.le)
    _ ≤ ∑ x ∈ Shell, (1 : ℚ) / (x : ℚ) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)

/-- **Linear missing-reciprocal growth from a single omitted integer**:
if `m > 0` is omitted from OEIS A301743 (`L = (D m).length`), then for EVERY `N ≥ L + 3`:
`((N - (L + 3) : ℕ) : ℚ) * (9 / 10^(L + 1)) ≤ harmMiss a (10 ^ N)`. -/
theorem missing_term_forces_linear_harmMiss {a : ℕ → ℕ} (ha : IsLexEarliest a)
    {m : ℕ} (hm : 0 < m) (hmiss : ∀ i, a i ≠ m) {N : ℕ} (_hN : (D m).length + 3 ≤ N) :
    ((N - ((D m).length + 3) : ℕ) : ℚ) * ((9 : ℚ) / (10 : ℚ) ^ ((D m).length + 1)) ≤
      harmMiss a (10 ^ N) := by
  let L := (D m).length
  let Sh : ℕ → Finset ℕ := fun n =>
    (Finset.Ico (10 ^ (n - 1)) (10 ^ n)).filter (fun x => ∀ i, a i ≠ x)
  let U := (Finset.Ico (L + 3) N).biUnion Sh
  have hsub : U ⊆ missUpTo a (10 ^ N) := by
    intro x hx
    obtain ⟨n, hn, hxSh⟩ := Finset.mem_biUnion.mp hx
    have hn1 : L + 3 ≤ n := (Finset.mem_Ico.mp hn).1
    have hn2 : n < N := (Finset.mem_Ico.mp hn).2
    obtain ⟨hxIco, hall⟩ := Finset.mem_filter.mp hxSh
    have hxlo : 1 ≤ x := (Nat.one_le_pow _ _ (by decide)).trans (Finset.mem_Ico.mp hxIco).1
    have hxhi : x ≤ 10 ^ N := by
      have hlt : x < 10 ^ n := (Finset.mem_Ico.mp hxIco).2
      have hpow : 10 ^ n ≤ 10 ^ N := Nat.pow_le_pow_right (by decide) hn2.le
      omega
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hxlo, hxhi⟩, hall⟩
  have hdisj : Set.PairwiseDisjoint (↑(Finset.Ico (L + 3) N) : Set ℕ) Sh := by
    intro n1 hn1 n2 hn2 hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    have h1 := Finset.mem_Ico.mp (Finset.mem_filter.mp hx1).1
    have h2 := Finset.mem_Ico.mp (Finset.mem_filter.mp hx2).1
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hp : 10 ^ n1 ≤ 10 ^ (n2 - 1) := Nat.pow_le_pow_right (by decide) (by omega)
      omega
    · have hp : 10 ^ n2 ≤ 10 ^ (n1 - 1) := Nat.pow_le_pow_right (by decide) (by omega)
      omega
  calc
    ((N - (L + 3) : ℕ) : ℚ) * ((9 : ℚ) / (10 : ℚ) ^ (L + 1))
        = ∑ _n ∈ Finset.Ico (L + 3) N, (9 : ℚ) / (10 : ℚ) ^ (L + 1) := by
          rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
    _ ≤ ∑ n ∈ Finset.Ico (L + 3) N, ∑ x ∈ Sh n, (1 : ℚ) / (x : ℚ) := by
          apply Finset.sum_le_sum
          intro n hn
          exact missing_term_shell_harmonic_lower ha hm hmiss (Finset.mem_Ico.mp hn).1
    _ = ∑ x ∈ U, (1 : ℚ) / (x : ℚ) := (Finset.sum_biUnion hdisj).symm
    _ ≤ harmMiss a (10 ^ N) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)

/-- **CROWN JEWEL — Sharp 0-or-linear missing-harmonic dichotomy on OEIS A301743**:
either OEIS A301743 is a permutation of `ℕ+` (`∀ N, harmMiss a N = 0`), OR there exists
`m > 0` (`L = (D m).length`) forcing `((N - (L + 3) : ℕ) : ℚ) * (9 / 10^(L + 1)) ≤ harmMiss a (10^N)`
for every `N ≥ L + 3`. -/
theorem zero_or_linear_harmMiss_dichotomy {a : ℕ → ℕ} (ha : IsLexEarliest a) :
    ((Function.Injective a ∧ (∀ n, 0 < a n) ∧ ∀ m : ℕ, 0 < m → ∃ n, a n = m) ∧
      ∀ N, harmMiss a N = 0) ∨
    (∃ m > 0, (∀ i, a i ≠ m) ∧ ∀ N ≥ (D m).length + 3,
      ((N - ((D m).length + 3) : ℕ) : ℚ) * ((9 : ℚ) / (10 : ℚ) ^ ((D m).length + 1)) ≤
        harmMiss a (10 ^ N)) := by
  have hv := (OMA.R_oeis_a301743_R1.valid_and_first_of_lex ha).1
  by_cases hsurj : ∀ m : ℕ, 0 < m → ∃ n, a n = m
  · left
    refine ⟨⟨hv.2.1, hv.1, hsurj⟩, fun N => ?_⟩
    have hemp : missUpTo a N = ∅ := by
      unfold missUpTo
      rw [Finset.filter_eq_empty_iff]
      intro x hx hall
      obtain ⟨i, hi⟩ := hsurj x (Finset.mem_Icc.mp hx).1
      exact hall i hi
    simp [harmMiss, hemp]
  · right
    push Not at hsurj
    obtain ⟨m, hm, hmiss⟩ := hsurj
    exact ⟨m, hm, hmiss, fun N hN => missing_term_forces_linear_harmMiss ha hm hmiss hN⟩

/-- **Convergent missing reciprocals imply OEIS A301743 is a permutation of `ℕ+`**. -/
theorem convergent_missing_reciprocals_implies_permutation {a : ℕ → ℕ} (ha : IsLexEarliest a)
    {B : ℚ} (hB : ∀ N, harmMiss a N ≤ B) :
    Function.Injective a ∧ (∀ n, 0 < a n) ∧ ∀ m : ℕ, 0 < m → ∃ n, a n = m := by
  rcases zero_or_linear_harmMiss_dichotomy ha with ⟨hperm, _⟩ | ⟨m, _, _, hlin⟩
  · exact hperm
  · exfalso
    let L := (D m).length
    obtain ⟨K, hK⟩ := exists_nat_gt (B * (10 : ℚ) ^ (L + 1) / 9)
    let N := L + 3 + K
    have hlo := hlin N (by dsimp only [N, L]; omega)
    have hhi := hB (10 ^ N)
    have hsub : N - (L + 3) = K := by dsimp only [N, L]; omega
    have hpos : (0 : ℚ) < (9 : ℚ) / (10 : ℚ) ^ (L + 1) := by positivity
    dsimp only [L] at hsub hpos hK
    rw [hsub] at hlo
    have hKmul : B < (K : ℚ) * ((9 : ℚ) / (10 : ℚ) ^ ((D m).length + 1)) := by
      have h10pos : (0 : ℚ) < (10 : ℚ) ^ ((D m).length + 1) := by positivity
      have h9 : (0 : ℚ) < 9 := by norm_num
      have h1 : B * (10 : ℚ) ^ ((D m).length + 1) < (K : ℚ) * 9 := by
        rwa [div_lt_iff₀ h9] at hK
      rw [mul_div_assoc', lt_div_iff₀ h10pos]
      linarith
    linarith

/-- **Upper logarithmic density `1` implies OEIS A301743 is a permutation of `ℕ+`**. -/
theorem upper_log_density_one_implies_permutation {a : ℕ → ℕ} (ha : IsLexEarliest a)
    (hup : ∀ K : ℕ, 0 < K → ∃ N ≥ K, (K : ℚ) * harmMiss a (10 ^ N) ≤ (N : ℚ)) :
    Function.Injective a ∧ (∀ n, 0 < a n) ∧ ∀ m : ℕ, 0 < m → ∃ n, a n = m := by
  rcases zero_or_linear_harmMiss_dichotomy ha with ⟨hperm, _⟩ | ⟨m, _, _, hlin⟩
  · exact hperm
  · exfalso
    let L := (D m).length
    let K := max (10 ^ (L + 1)) (2 * (L + 3))
    have hKpos : 0 < K := by dsimp only [K]; positivity
    obtain ⟨N, hNK, hKN⟩ := hup K hKpos
    have hNge : L + 3 ≤ N := by
      have : 2 * (L + 3) ≤ K := le_max_right _ _
      omega
    have h2sub : N ≤ 2 * (N - (L + 3)) := by
      have : 2 * (L + 3) ≤ K := le_max_right _ _
      omega
    have hlo := hlin N hNge
    have hK10 : ((10 : ℚ) ^ (L + 1)) ≤ (K : ℚ) := by
      exact_mod_cast le_max_left (10 ^ (L + 1)) (2 * (L + 3))
    have hhm_nn : 0 ≤ harmMiss a (10 ^ N) := Finset.sum_nonneg (fun _ _ => by positivity)
    have h1 : (10 : ℚ) ^ (L + 1) * harmMiss a (10 ^ N) ≤ (N : ℚ) :=
      (mul_le_mul_of_nonneg_right hK10 hhm_nn).trans hKN
    have h2 : ((N - (L + 3) : ℕ) : ℚ) * 9 ≤ (10 : ℚ) ^ (L + 1) * harmMiss a (10 ^ N) := by
      have h10pos : (0 : ℚ) < (10 : ℚ) ^ (L + 1) := by positivity
      have hmul := mul_le_mul_of_nonneg_left hlo h10pos.le
      have heq : (10 : ℚ) ^ (L + 1) *
          (((N - (L + 3) : ℕ) : ℚ) * ((9 : ℚ) / (10 : ℚ) ^ (L + 1))) =
          ((N - (L + 3) : ℕ) : ℚ) * 9 := by
        field_simp [h10pos.ne']
      dsimp only [L] at heq hmul ⊢
      linarith
    have h2sub_q : (N : ℚ) ≤ 2 * ((N - (L + 3) : ℕ) : ℚ) := by exact_mod_cast h2sub
    have hNpos : (1 : ℚ) ≤ (N : ℚ) := by
      have : 1 ≤ N := by omega
      exact_mod_cast this
    linarith

/-- **Exact 3-way logarithmic-density-`1` permutation equivalence on OEIS A301743**. -/
theorem permutation_iff_log_density_one {a : ℕ → ℕ} (ha : IsLexEarliest a) :
    ((Function.Injective a ∧ (∀ n, 0 < a n) ∧ ∀ m : ℕ, 0 < m → ∃ n, a n = m) ↔
      (∀ K : ℕ, 0 < K → ∃ N0 : ℕ, ∀ N : ℕ, N0 ≤ N → (K : ℚ) * harmMiss a (10 ^ N) ≤ (N : ℚ))) ∧
    ((∀ K : ℕ, 0 < K → ∃ N0 : ℕ, ∀ N : ℕ, N0 ≤ N → (K : ℚ) * harmMiss a (10 ^ N) ≤ (N : ℚ)) ↔
      (∀ K : ℕ, 0 < K → ∃ N : ℕ, K ≤ N ∧ (K : ℚ) * harmMiss a (10 ^ N) ≤ (N : ℚ))) := by
  have hperm_to_lo : (∀ m : ℕ, 0 < m → ∃ n, a n = m) →
      ∀ K : ℕ, 0 < K → ∃ N0 : ℕ, ∀ N : ℕ, N0 ≤ N → (K : ℚ) * harmMiss a (10 ^ N) ≤ (N : ℚ) := by
    intro hsurj K _
    refine ⟨0, fun N _ => ?_⟩
    have hemp : missUpTo a (10 ^ N) = ∅ := by
      unfold missUpTo
      rw [Finset.filter_eq_empty_iff]
      intro x hx hall
      obtain ⟨i, hi⟩ := hsurj x (Finset.mem_Icc.mp hx).1
      exact hall i hi
    simp [harmMiss, hemp]
  constructor
  · constructor
    · intro hperm; exact hperm_to_lo hperm.2.2
    · intro hlo
      exact upper_log_density_one_implies_permutation ha
        (fun K hK => by obtain ⟨N0, hN0⟩ := hlo K hK; exact ⟨max K N0, le_max_left _ _, hN0 _ (le_max_right _ _)⟩)
  · constructor
    · intro hlo K hK
      obtain ⟨N0, hN0⟩ := hlo K hK
      exact ⟨max K N0, le_max_left _ _, hN0 _ (le_max_right _ _)⟩
    · intro hup
      exact hperm_to_lo (upper_log_density_one_implies_permutation ha hup).2.2

/-! ### Part 3: Grand unified logarithmic-density equivalence and general `p`-th moment closures -/

/-- **Exact equivalence**: positive UPPER logarithmic density ↔ positive LOWER prefix density. -/
theorem pos_upper_log_density_iff_pos_lower_prefix_density {a : ℕ → ℕ} (ha : IsLexEarliest a) :
    (∃ c : ℕ, 0 < c ∧ ∀ N0 : ℕ, ∃ N : ℕ, N0 ≤ N ∧ (N : ℚ) ≤ (c : ℚ) * harmHits a (10 ^ N)) ↔
      (∃ c > 0, ∀ n, 10 ^ n ≤ c * (prefSet (postSeedPref a) n).card) := by
  constructor
  · rintro ⟨c, hc, hup⟩
    by_contra hzero
    -- Since positive lower prefix density fails, prefix density `|A k| / 10^k → 0`,
    -- and by `term_prefix_gap_vanishing`, `|termsBelow a k| / 10^k → 0` too!
    have hnot_up_pref : ¬ ∃ c0 > 0, ∀ N, ∃ n ≥ N, 10 ^ n ≤ c0 * (prefSet (postSeedPref a) n).card := by
      intro hup_p
      exact hzero ((pos_upper_density_iff_pos_lower_density (postSeedPref a)
        (postSeedPref_div_hld a)).mp hup_p)
    have hpref_small : ∃ K1, ∀ k ≥ K1,
        40 * c * (prefSet (postSeedPref a) k).card < 10 ^ k := by
      by_contra hno
      push Not at hno
      exact hnot_up_pref ⟨40 * c, by omega, hno⟩
    obtain ⟨K1, hK1⟩ := hpref_small
    obtain ⟨K2, hK2⟩ := term_prefix_gap_vanishing ha (40 * c)
    let K := max K1 K2
    have hterm_small : ∀ k ≥ K,
        ((termsBelow a k).card : ℚ) / (10 : ℚ) ^ k ≤ 1 / (20 * (c : ℚ)) := by
      intro k hk
      have h1 := hK1 k ((le_max_left _ _).trans hk)
      have h2 := (hK2 k ((le_max_right _ _).trans hk)).2
      have htb : (termsBelow a k).card ≤
          (prefSet (postSeedPref a) k).card +
          ((termsBelow a k).card - (prefSet (postSeedPref a) k).card) := by omega
      have h40 : 40 * c * (termsBelow a k).card ≤ 2 * 10 ^ k := by
        have hmul := Nat.mul_le_mul_left (40 * c) htb
        rw [Nat.mul_add] at hmul
        omega
      have h20 : 20 * c * (termsBelow a k).card ≤ 10 ^ k := by
        have h40eq : 40 * c * (termsBelow a k).card = 2 * (20 * c * (termsBelow a k).card) := by ring
        omega
      have h20q : 20 * (c : ℚ) * ((termsBelow a k).card : ℚ) ≤ (10 : ℚ) ^ k := by
        exact_mod_cast h20
      have h10pos : (0 : ℚ) < (10 : ℚ) ^ k := by positivity
      have h20cpos : (0 : ℚ) < 20 * (c : ℚ) := by positivity
      rw [div_le_div_iff₀ h10pos h20cpos]
      linarith
    obtain ⟨N, hNge, hNlo⟩ := hup (max K (2 * c * (10 * K + 1) + 1))
    have hNK : K ≤ N := (le_max_left _ _).trans hNge
    have hNbig : 2 * c * (10 * K + 1) + 1 ≤ N := (le_max_right _ _).trans hNge
    have hub := harmHits_pow_ten_le_sum_termsBelow a N
    have hsplit : Finset.range N = Finset.range K ∪ Finset.Ico K N := by
      ext k; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
    have hdisj : Disjoint (Finset.range K) (Finset.Ico K N) := by
      rw [Finset.disjoint_left]; intro k h1 h2
      simp only [Finset.mem_range, Finset.mem_Ico] at h1 h2; omega
    have hhead : ∑ k ∈ Finset.range K,
        ((termsBelow a (k + 1)).card : ℚ) / (10 : ℚ) ^ (k + 1) ≤ (K : ℚ) := by
      calc
        ∑ k ∈ Finset.range K, ((termsBelow a (k + 1)).card : ℚ) / (10 : ℚ) ^ (k + 1)
            ≤ ∑ _k ∈ Finset.range K, (1 : ℚ) := by
              apply Finset.sum_le_sum
              intro k _
              have hle : ((termsBelow a (k + 1)).card : ℚ) ≤ (10 : ℚ) ^ (k + 1) := by
                exact_mod_cast (Finset.card_filter_le _ _).trans (by simp)
              exact (div_le_one (by positivity)).mpr hle
        _ = (K : ℚ) := by simp
    have htail : ∑ k ∈ Finset.Ico K N,
        ((termsBelow a (k + 1)).card : ℚ) / (10 : ℚ) ^ (k + 1) ≤
        ((N - K : ℕ) : ℚ) / (20 * (c : ℚ)) := by
      calc
        ∑ k ∈ Finset.Ico K N, ((termsBelow a (k + 1)).card : ℚ) / (10 : ℚ) ^ (k + 1)
            ≤ ∑ _k ∈ Finset.Ico K N, (1 : ℚ) / (20 * (c : ℚ)) := by
              apply Finset.sum_le_sum
              intro k hk
              exact hterm_small (k + 1) (by have := (Finset.mem_Ico.mp hk).1; omega)
        _ = ((N - K : ℕ) : ℚ) / (20 * (c : ℚ)) := by
              rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, mul_one_div]
    rw [hsplit, Finset.sum_union hdisj] at hub
    have hN_sub_le : ((N - K : ℕ) : ℚ) ≤ (N : ℚ) := by exact_mod_cast Nat.sub_le N K
    have hc_pos : (0 : ℚ) < (c : ℚ) := by exact_mod_cast hc
    have hch : (c : ℚ) * harmHits a (10 ^ N) ≤
        (c : ℚ) * (10 * (K : ℚ) + 1) + (N : ℚ) / 2 := by
      have h1 : harmHits a (10 ^ N) ≤
          10 * (K : ℚ) + 10 * (((N - K : ℕ) : ℚ) / (20 * (c : ℚ))) + 1 := by linarith
      have h2 := mul_le_mul_of_nonneg_left h1 hc_pos.le
      have hsimp : (c : ℚ) * (10 * (((N - K : ℕ) : ℚ) / (20 * (c : ℚ)))) =
          ((N - K : ℕ) : ℚ) / 2 := by
        field_simp [hc_pos.ne']
        ring
      linarith
    have hNbig_q : 2 * (c : ℚ) * (10 * (K : ℚ) + 1) + 1 ≤ (N : ℚ) := by
      exact_mod_cast hNbig
    linarith
  · intro hdens
    obtain ⟨c, hc, hlo⟩ := (pos_lower_natural_density_iff_pos_lower_term_density ha).mpr
      ((pos_lower_term_density_iff_pos_lower_prefix_density ha).mpr hdens)
    refine ⟨2 * c, by omega, fun N0 => ?_⟩
    refine ⟨max N0 1, le_max_left _ _, ?_⟩
    let N := max N0 1
    have h1 : 1 ≤ 10 ^ N := Nat.one_le_pow _ _ (by decide)
    have hharm := pos_lower_natural_density_implies_harm_ge hlo h1
    have hge := harmSum_pow_ten_ge N
    have hnn : 0 ≤ harmHits a (10 ^ N) := Finset.sum_nonneg (fun _ _ => by positivity)
    have h2c : ((2 * c : ℕ) : ℚ) = 2 * (c : ℚ) := by push_cast; rfl
    change (N : ℚ) ≤ ((2 * c : ℕ) : ℚ) * harmHits a (10 ^ N)
    rw [h2c]
    linarith

/-- **Exact equivalence**: positive LOWER logarithmic density (`∀ N ≥ 1`) ↔ positive LOWER prefix density. -/
theorem pos_lower_log_density_iff_pos_lower_prefix_density {a : ℕ → ℕ} (ha : IsLexEarliest a) :
    (∃ c : ℕ, 0 < c ∧ ∀ N : ℕ, 1 ≤ N → (N : ℚ) ≤ (c : ℚ) * harmHits a (10 ^ N)) ↔
      (∃ c > 0, ∀ n, 10 ^ n ≤ c * (prefSet (postSeedPref a) n).card) := by
  constructor
  · rintro ⟨c, hc, hlo⟩
    exact (pos_upper_log_density_iff_pos_lower_prefix_density ha).mp
      ⟨c, hc, fun N0 => ⟨max N0 1, le_max_left _ _, hlo _ (le_max_right _ _)⟩⟩
  · intro hdens
    obtain ⟨c, hc, hlo⟩ := (pos_lower_natural_density_iff_pos_lower_term_density ha).mpr
      ((pos_lower_term_density_iff_pos_lower_prefix_density ha).mpr hdens)
    refine ⟨2 * c, by omega, fun N _ => ?_⟩
    have h1 : 1 ≤ 10 ^ N := Nat.one_le_pow _ _ (by decide)
    have hharm := pos_lower_natural_density_implies_harm_ge hlo h1
    have hge := harmSum_pow_ten_ge N
    have hnn : 0 ≤ harmHits a (10 ^ N) := Finset.sum_nonneg (fun _ _ => by positivity)
    have h2c : ((2 * c : ℕ) : ℚ) = 2 * (c : ℚ) := by push_cast; rfl
    change (N : ℚ) ≤ ((2 * c : ℕ) : ℚ) * harmHits a (10 ^ N)
    rw [h2c]
    linarith

/-- **Exact equivalence**: positive UPPER logarithmic density ↔ positive LOWER logarithmic density. -/
theorem pos_upper_log_density_iff_pos_lower_log_density {a : ℕ → ℕ} (ha : IsLexEarliest a) :
    (∃ c : ℕ, 0 < c ∧ ∀ N0 : ℕ, ∃ N : ℕ, N0 ≤ N ∧ (N : ℚ) ≤ (c : ℚ) * harmHits a (10 ^ N)) ↔
      (∃ c : ℕ, 0 < c ∧ ∀ N : ℕ, 1 ≤ N → (N : ℚ) ≤ (c : ℚ) * harmHits a (10 ^ N)) :=
  (pos_upper_log_density_iff_pos_lower_prefix_density ha).trans
    (pos_lower_log_density_iff_pos_lower_prefix_density ha).symm

/-- **Exact equivalence**: positive upper logarithmic density ↔ summable relative right-branching deficit. -/
theorem pos_upper_log_density_iff_sum_R_div_A_bounded {a : ℕ → ℕ} (ha : IsLexEarliest a) :
    (∃ c : ℕ, 0 < c ∧ ∀ N0 : ℕ, ∃ N : ℕ, N0 ≤ N ∧ (N : ℚ) ≤ (c : ℚ) * harmHits a (10 ^ N)) ↔
      (∃ B : ℚ, ∀ N,
        ∑ n ∈ Finset.range N,
          ((rightDef (postSeedPref a) n).card : ℚ) / (prefSet (postSeedPref a) n).card ≤ B) :=
  (pos_upper_log_density_iff_pos_lower_prefix_density ha).trans
    (pos_density_iff_sum_R_div_A_bounded (postSeedPref a) (postSeedPref_zero_hld a)
      (postSeedPref_div_hld a))

/-- **Positive upper logarithmic density alone forces disjunctivity, unbounded `v10`,
unbounded `maxNineRun`, and universal modular non-constancy on OEIS A301743**. -/
theorem pos_upper_log_density_implies_disjunctive_and_runs {a : ℕ → ℕ} (ha : IsLexEarliest a)
    {c : ℕ} (hc : 0 < c) (hup : ∀ N0 : ℕ, ∃ N : ℕ, N0 ≤ N ∧ (N : ℚ) ≤ (c : ℚ) * harmHits a (10 ^ N)) :
    (∀ w : List ℕ, (∀ d ∈ w, d < 10) → ∃ n, w <:+: digitStr a n) ∧
    (∀ r N, ∃ i ≥ N, 10 ^ r ∣ a i) ∧
    (∀ K N, ∃ i ≥ N, K ≤ maxNineRun (D (a i))) ∧
    (∀ q c0 N, 2 ≤ q → ∃ i ≥ N, a i % q ≠ c0 % q) := by
  obtain ⟨c', hc', hdens⟩ :=
    (pos_upper_log_density_iff_pos_lower_prefix_density ha).mp ⟨c, hc, hup⟩
  exact ⟨fun w hw => pos_density_implies_raw_disjunctive hc' hdens hw,
    fun r N => pos_density_implies_v10_unbounded ha hdens r N,
    fun K N => pos_density_implies_maxNineRun_unbounded hdens K N,
    fun q c0 N hq => pos_density_rules_out_eventual_const_mod ha hdens hq N⟩

/-- **Positive upper logarithmic density + `S0 = o(A)` implies OEIS A301743 is a permutation of `ℕ+`**. -/
theorem pos_upper_log_density_and_S0_implies_permutation {a : ℕ → ℕ} (ha : IsLexEarliest a)
    {c : ℕ} (hc : 0 < c) (hup : ∀ N0 : ℕ, ∃ N : ℕ, N0 ≤ N ∧ (N : ℚ) ≤ (c : ℚ) * harmHits a (10 ^ N))
    (hS0 : ∀ L, ∃ N, ∀ n ≥ N,
      L * (S0 (postSeedPref a) n).card ≤ (prefSet (postSeedPref a) n).card) :
    Function.Injective a ∧ (∀ n, 0 < a n) ∧ ∀ m : ℕ, 0 < m → ∃ n, a n = m := by
  obtain ⟨_, _, hdens⟩ :=
    (pos_upper_log_density_iff_pos_lower_prefix_density ha).mp ⟨c, hc, hup⟩
  exact pos_density_and_S0_implies_permutation ha hdens hS0

/-- **Positive upper logarithmic density + `S1 = o(A)` implies OEIS A301743 is a permutation of `ℕ+`**. -/
theorem pos_upper_log_density_and_S1_implies_permutation {a : ℕ → ℕ} (ha : IsLexEarliest a)
    {c : ℕ} (hc : 0 < c) (hup : ∀ N0 : ℕ, ∃ N : ℕ, N0 ≤ N ∧ (N : ℚ) ≤ (c : ℚ) * harmHits a (10 ^ N))
    (hS1 : ∀ L, ∃ N, ∀ n ≥ N,
      L * (S1 (postSeedPref a) n).card ≤ (prefSet (postSeedPref a) n).card) :
    Function.Injective a ∧ (∀ n, 0 < a n) ∧ ∀ m : ℕ, 0 < m → ∃ n, a n = m := by
  obtain ⟨_, _, hdens⟩ :=
    (pos_upper_log_density_iff_pos_lower_prefix_density ha).mp ⟨c, hc, hup⟩
  exact pos_density_and_S1_implies_permutation ha hdens hS1

/-- **General `p`-th moment Markov closure (`p ≥ 1`)**:
for ANY `p ≥ 1` and `C > 0`, a `p`-th moment bound `∑_{i < M} (a i)^p ≤ C * M^(p + 1)` along
ANY infinite subsequence forces positive upper term density! -/
theorem pth_moment_implies_pos_upper_term_density {a : ℕ → ℕ}
    (hinj : Function.Injective a) {p C : ℕ} (hp : 1 ≤ p) (hC : 0 < C)
    (hmom : ∀ N, ∃ M ≥ N, ∑ i ∈ Finset.range M, (a i) ^ p ≤ C * M ^ (p + 1)) :
    ∃ c > 0, ∀ N, ∃ n ≥ N, 10 ^ n ≤ c * (termsBelow a n).card := by
  apply quantile_growth_implies_pos_upper_term_density hinj (C := 2 * C) (K := 2)
    (by omega) (by decide)
  intro N
  obtain ⟨M, hMN, hMm⟩ := hmom (max N 1)
  refine ⟨M, (le_max_left _ _).trans hMN, ?_⟩
  let Small := (Finset.range M).filter (fun i => a i < 2 * C * M)
  let Big := (Finset.range M).filter (fun i => 2 * C * M ≤ a i)
  have hpart : Small.card + Big.card = M := by
    have h := Sum301.NzLengthTradeoff.card_filter_add_not (Finset.range M) (fun i => a i < 2 * C * M)
    have hbig : (Finset.range M).filter (fun i => ¬ a i < 2 * C * M) = Big := by
      ext i; simp [Big]
    rw [hbig, Finset.card_range] at h
    exact h
  have h2C_pow : 2 * C ≤ (2 * C) ^ p := by
    calc 2 * C = (2 * C) ^ 1 := (pow_one _).symm
      _ ≤ (2 * C) ^ p := Nat.pow_le_pow_right (by omega) hp
  have hmarkov : Big.card * (2 * C * M ^ p) ≤ C * M ^ (p + 1) := by
    calc
      Big.card * (2 * C * M ^ p)
          = ∑ _i ∈ Big, (2 * C * M ^ p) := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ ∑ i ∈ Big, (a i) ^ p := by
            apply Finset.sum_le_sum
            intro i hi
            have hge : 2 * C * M ≤ a i := (Finset.mem_filter.mp hi).2
            calc
              2 * C * M ^ p ≤ (2 * C) ^ p * M ^ p := Nat.mul_le_mul_right _ h2C_pow
              _ = (2 * C * M) ^ p := (mul_pow (2 * C) M p).symm
              _ ≤ (a i) ^ p := Nat.pow_le_pow_left hge p
      _ ≤ ∑ i ∈ Finset.range M, (a i) ^ p := Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
      _ ≤ C * M ^ (p + 1) := hMm
  have hMpos : 0 < C * M ^ p := by have : 1 ≤ M := (le_max_right _ _).trans hMN; positivity
  have h2big : 2 * Big.card ≤ M := by
    have h1 : (2 * Big.card) * (C * M ^ p) ≤ M * (C * M ^ p) := by
      have hl : (2 * Big.card) * (C * M ^ p) = Big.card * (2 * C * M ^ p) := by ring
      have hr : M * (C * M ^ p) = C * M ^ (p + 1) := by rw [pow_succ']; ring
      omega
    exact Nat.le_of_mul_le_mul_right h1 hMpos
  dsimp only [Small] at hpart
  omega

/-- **General `p`-th moment (`p ≥ 1`) + `S0 = o(A)` implies OEIS A301743 is a permutation of `ℕ+`**. -/
theorem pth_moment_and_S0_implies_permutation {a : ℕ → ℕ} (ha : IsLexEarliest a)
    {p C : ℕ} (hp : 1 ≤ p) (hC : 0 < C)
    (hmom : ∀ N, ∃ M ≥ N, ∑ i ∈ Finset.range M, (a i) ^ p ≤ C * M ^ (p + 1))
    (hS0 : ∀ L, ∃ N, ∀ n ≥ N,
      L * (S0 (postSeedPref a) n).card ≤ (prefSet (postSeedPref a) n).card) :
    Function.Injective a ∧ (∀ n, 0 < a n) ∧ ∀ m : ℕ, 0 < m → ∃ n, a n = m := by
  have hv := (OMA.R_oeis_a301743_R1.valid_and_first_of_lex ha).1
  obtain ⟨c, hc, hup⟩ := pth_moment_implies_pos_upper_term_density hv.2.1 hp hC hmom
  exact pos_upper_term_density_and_S0_implies_permutation ha hc hup hS0

end Sum301.HarmonicLogDensity
