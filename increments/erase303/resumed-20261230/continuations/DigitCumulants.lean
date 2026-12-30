import TotalCorrelation

/-!
# Higher Centered Digit Moments, Sliding-Window Chebyshev Concentration, and Pearson χ² Divergence

Extends `TotalCorrelation`, `KTupleMixing`, and `OrbitAutocorrelation` with quantitative higher
central moments, sliding-window Weak Law of Large Numbers (Chebyshev concentration with exact
diffusive variance constant `33 / 4`), Pearson χ² divergence decay, and `L^∞` block convergence
rates on the true greedy digit stream `D` of OEIS A303462:

1. **Higher Centered Digit Moments (Skewness & Fourth Moment / Kurtosis)**:
   * `digit_centered_third_moment_rate` & `digit_centered_third_moment_tendsto`:
     `|(1/M) ∑_{n < M} (D n - 9/2)^3| ≤ (729 / 4) * √(12500 / log₂ M) → 0`.
   * `digit_centered_fourth_moment_rate` & `digit_centered_fourth_moment_tendsto`:
     `|(1/M) ∑_{n < M} (D n - 9/2)^4 - 9669 / 80| ≤ (6561 / 8) * √(12500 / log₂ M) → 0`
     (matching exact discrete uniform excess kurtosis `-202 / 165`).

2. **Sliding-Window Chebyshev Concentration (Quantitative WLLN)**:
   * `window_digit_sum_chebyshev_bound`: for EVERY `M ≥ 2`, `W ≥ 1`, and `ε > 0`, the empirical
     fraction of positions `n < M` with `|(1/W) ∑_{j < W} D (n + j) - 9/2| ≥ ε` is at most
     `((33 / 4) / W + (81 / 2) * √(12500 * W^2 / log₂ M)) / ε^2`.

3. **Pearson χ² Divergence & `L^∞` Block Uniformity Rates**:
   * `chiSquaredDiv M h := 10^h * ∑ u, (empLaw M h u - 10^(-h))^2`.
   * `chiSquaredDiv_bounds` & `chiSquaredDiv_tendsto_zero`:
     `0 ≤ chiSquaredDiv M h ≤ 50000 * 10^h * h^2 / log₂ M → 0`.
   * `empLaw_linf_rate`: `|empLaw M h u - 1 / 10^h| ≤ √(50000 * h^2 / log₂ M)` for every `h`-block `u`.
-/

open OMA.S_oeis_a303462 OMA.R_oeis_a303462_R1 Erasure
namespace Suffix303
noncomputable section
open scoped Classical

/-! ## 1. Higher Centered Digit Moments (3rd & 4th) -/

/-- Quantitative rate for the empirical 3rd central moment (skewness) of the digit stream `D`:
`|(1/M) ∑_{n < M} (D n - 9/2)^3| ≤ (729 / 4) * √(12500 / log₂ M)`. -/
theorem digit_centered_third_moment_rate {M : ℕ} (hM : 2 ≤ M) :
    |(∑ n ∈ Finset.range M, ((D n : ℝ) - 9 / 2) ^ 3) / (M : ℝ)| ≤
      (729 / 4 : ℝ) * Real.sqrt (12500 / Real.logb 2 (M : ℝ)) := by
  let Δ : Fin 1 → ℕ := fun _ => 0
  let f : Fin 1 → (Fin 1 → Fin 10) → ℝ := fun _ u => (((u 0).val : ℝ) - 9 / 2) ^ 3
  have hsep : ∀ a b : Fin 1, a.val < b.val → Δ a + 1 ≤ Δ b := fun a b h => by omega
  have hL : ∀ a : Fin 1, Δ a + 1 ≤ 1 := fun _ => le_rfl
  have hbd : ∀ a u, |f a u| ≤ 729 / 8 := fun _ u => by
    dsimp [f]
    have h0 : (0 : ℝ) ≤ ((u 0).val : ℝ) := Nat.cast_nonneg _
    have h9 : ((u 0).val : ℝ) ≤ 9 := by exact_mod_cast (show (u 0).val ≤ 9 by omega)
    have habs : |((u 0).val : ℝ) - 9 / 2| ≤ 9 / 2 := by rw [abs_le]; constructor <;> linarith
    rw [abs_pow]
    calc |((u 0).val : ℝ) - 9 / 2| ^ 3 ≤ (9 / 2 : ℝ) ^ 3 := pow_le_pow_left₀ (abs_nonneg _) habs 3
      _ = 729 / 8 := by norm_num
  have hmix := multi_observable_mixing_bound hM (by decide : 1 ≤ 1) (by decide : 1 ≤ 1) Δ hsep hL
    f (fun _ => 729 / 8) (fun _ => by norm_num) hbd
  have hval_unif : ∏ a : Fin 1, (∑ u : Fin 1 → Fin 10, unifLaw u * f a u) = 0 := by
    rw [Fin.prod_univ_one]
    have hunif : ∀ u : Fin 1 → Fin 10, (unifLaw u : ℝ) = 1 / 10 := fun _ => by unfold unifLaw; simp
    simp_rw [hunif, ← Finset.mul_sum]
    have heq : ∑ u : Fin 1 → Fin 10, f 0 u = ∑ d : Fin 10, ((d.val : ℝ) - 9 / 2) ^ 3 :=
      Fintype.sum_equiv (Equiv.funUnique (Fin 1) (Fin 10)) _ _ (fun _ => rfl)
    rw [heq]; norm_num [Fin.sum_univ_succ]
  have hrew : (∑ n ∈ Finset.range M, ∏ a : Fin 1, f a (fun k : Fin 1 => ⟨D (n + Δ a + k.val), bounded _⟩)) / (M : ℝ) =
      (∑ n ∈ Finset.range M, ((D n : ℝ) - 9 / 2) ^ 3) / (M : ℝ) := by
    congr 1; apply Finset.sum_congr rfl; intro n _
    rw [Fin.prod_univ_one]; simp only [f, Δ, Fin.val_zero, Nat.add_zero]
  rw [hval_unif, sub_zero, hrew] at hmix
  have hB : 2 * (∏ _a : Fin 1, (729 / 8 : ℝ)) = 729 / 4 := by norm_num
  have h125 : 12500 * ((1 : ℕ) : ℝ) ^ 2 = 12500 := by norm_num
  rw [hB, h125] at hmix
  exact hmix

/-- The empirical 3rd central moment of the digit stream `D` converges to `0` as `M → ∞`. -/
theorem digit_centered_third_moment_tendsto :
    Filter.Tendsto (fun M : ℕ => (∑ n ∈ Finset.range M, ((D n : ℝ) - 9 / 2) ^ 3) / (M : ℝ))
      Filter.atTop (nhds 0) := by
  have hlog : Filter.Tendsto (fun M : ℕ => Real.logb 2 (M : ℝ)) Filter.atTop Filter.atTop := by
    have hlg := Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
    exact (hlg.atTop_div_const (Real.log_pos (by norm_num : (1 : ℝ) < 2))).congr fun M => by simp [Real.logb]
  have hterm : Filter.Tendsto
      (fun M : ℕ => (729 / 4 : ℝ) * Real.sqrt (12500 / Real.logb 2 (M : ℝ)))
      Filter.atTop (nhds 0) := by
    have hsq := (Real.continuous_sqrt.tendsto 0).comp
      ((tendsto_const_nhds (x := (12500 : ℝ))).div_atTop hlog)
    rw [Real.sqrt_zero] at hsq
    have hmul := hsq.const_mul (729 / 4 : ℝ)
    rwa [mul_zero] at hmul
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp (hterm.eventually (gt_mem_nhds hε))
  refine ⟨max N₀ 2, fun M hM => ?_⟩
  rw [Real.dist_eq, sub_zero]
  exact lt_of_le_of_lt (digit_centered_third_moment_rate (le_trans (le_max_right _ _) hM))
    (hN₀ M (le_trans (le_max_left _ _) hM))

/-- Quantitative rate for the empirical 4th central moment of the digit stream `D`:
`|(1/M) ∑_{n < M} (D n - 9/2)^4 - 9669 / 80| ≤ (6561 / 8) * √(12500 / log₂ M)`. -/
theorem digit_centered_fourth_moment_rate {M : ℕ} (hM : 2 ≤ M) :
    |(∑ n ∈ Finset.range M, ((D n : ℝ) - 9 / 2) ^ 4) / (M : ℝ) - 9669 / 80| ≤
      (6561 / 8 : ℝ) * Real.sqrt (12500 / Real.logb 2 (M : ℝ)) := by
  let Δ : Fin 1 → ℕ := fun _ => 0
  let f : Fin 1 → (Fin 1 → Fin 10) → ℝ := fun _ u => (((u 0).val : ℝ) - 9 / 2) ^ 4
  have hsep : ∀ a b : Fin 1, a.val < b.val → Δ a + 1 ≤ Δ b := fun a b h => by omega
  have hL : ∀ a : Fin 1, Δ a + 1 ≤ 1 := fun _ => le_rfl
  have hbd : ∀ a u, |f a u| ≤ 6561 / 16 := fun _ u => by
    dsimp [f]
    have h0 : (0 : ℝ) ≤ ((u 0).val : ℝ) := Nat.cast_nonneg _
    have h9 : ((u 0).val : ℝ) ≤ 9 := by exact_mod_cast (show (u 0).val ≤ 9 by omega)
    have habs : |((u 0).val : ℝ) - 9 / 2| ≤ 9 / 2 := by rw [abs_le]; constructor <;> linarith
    rw [abs_pow]
    calc |((u 0).val : ℝ) - 9 / 2| ^ 4 ≤ (9 / 2 : ℝ) ^ 4 := pow_le_pow_left₀ (abs_nonneg _) habs 4
      _ = 6561 / 16 := by norm_num
  have hmix := multi_observable_mixing_bound hM (by decide : 1 ≤ 1) (by decide : 1 ≤ 1) Δ hsep hL
    f (fun _ => 6561 / 16) (fun _ => by norm_num) hbd
  have hval_unif : ∏ a : Fin 1, (∑ u : Fin 1 → Fin 10, unifLaw u * f a u) = 9669 / 80 := by
    rw [Fin.prod_univ_one]
    have hunif : ∀ u : Fin 1 → Fin 10, (unifLaw u : ℝ) = 1 / 10 := fun _ => by unfold unifLaw; simp
    simp_rw [hunif, ← Finset.mul_sum]
    have heq : ∑ u : Fin 1 → Fin 10, f 0 u = ∑ d : Fin 10, ((d.val : ℝ) - 9 / 2) ^ 4 :=
      Fintype.sum_equiv (Equiv.funUnique (Fin 1) (Fin 10)) _ _ (fun _ => rfl)
    rw [heq]; norm_num [Fin.sum_univ_succ]
  have hrew : (∑ n ∈ Finset.range M, ∏ a : Fin 1, f a (fun k : Fin 1 => ⟨D (n + Δ a + k.val), bounded _⟩)) / (M : ℝ) =
      (∑ n ∈ Finset.range M, ((D n : ℝ) - 9 / 2) ^ 4) / (M : ℝ) := by
    congr 1; apply Finset.sum_congr rfl; intro n _
    rw [Fin.prod_univ_one]; simp only [f, Δ, Fin.val_zero, Nat.add_zero]
  rw [hval_unif, hrew] at hmix
  have hB : 2 * (∏ _a : Fin 1, (6561 / 16 : ℝ)) = 6561 / 8 := by norm_num
  have h125 : 12500 * ((1 : ℕ) : ℝ) ^ 2 = 12500 := by norm_num
  rw [hB, h125] at hmix
  exact hmix

/-- The empirical 4th central moment of the digit stream `D` converges to `9669 / 80` as `M → ∞`. -/
theorem digit_centered_fourth_moment_tendsto :
    Filter.Tendsto (fun M : ℕ => (∑ n ∈ Finset.range M, ((D n : ℝ) - 9 / 2) ^ 4) / (M : ℝ))
      Filter.atTop (nhds (9669 / 80 : ℝ)) := by
  have hlog : Filter.Tendsto (fun M : ℕ => Real.logb 2 (M : ℝ)) Filter.atTop Filter.atTop := by
    have hlg := Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
    exact (hlg.atTop_div_const (Real.log_pos (by norm_num : (1 : ℝ) < 2))).congr fun M => by simp [Real.logb]
  have hterm : Filter.Tendsto
      (fun M : ℕ => (6561 / 8 : ℝ) * Real.sqrt (12500 / Real.logb 2 (M : ℝ)))
      Filter.atTop (nhds 0) := by
    have hsq := (Real.continuous_sqrt.tendsto 0).comp
      ((tendsto_const_nhds (x := (12500 : ℝ))).div_atTop hlog)
    rw [Real.sqrt_zero] at hsq
    have hmul := hsq.const_mul (6561 / 8 : ℝ)
    rwa [mul_zero] at hmul
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp (hterm.eventually (gt_mem_nhds hε))
  refine ⟨max N₀ 2, fun M hM => ?_⟩
  rw [Real.dist_eq]
  exact lt_of_le_of_lt (digit_centered_fourth_moment_rate (le_trans (le_max_right _ _) hM))
    (hN₀ M (le_trans (le_max_left _ _) hM))

/-! ## 2. Quantitative Sliding-Window Chebyshev Concentration (WLLN) -/

/-- Quantitative sliding-window Chebyshev concentration (Weak Law of Large Numbers):
for EVERY `M ≥ 2`, window length `W ≥ 1`, and deviation `ε > 0`, the fraction of positions `n < M`
whose `W`-digit average `(1/W) ∑_{j < W} D (n + j)` deviates from `9 / 2` by at least `ε` is at most
`((33 / 4) / W + (81 / 2) * √(12500 * W^2 / log₂ M)) / ε^2`. -/
theorem window_digit_sum_chebyshev_bound {M W : ℕ} (hM : 2 ≤ M) (hW : 1 ≤ W) {ε : ℝ} (hε : 0 < ε) :
    ((((Finset.range M).filter fun n =>
        ε ≤ |(∑ j ∈ Finset.range W, (D (n + j) : ℝ)) / (W : ℝ) - 9 / 2|).card : ℝ) / (M : ℝ)) ≤
      ((33 / 4 : ℝ) / (W : ℝ) +
        (81 / 2 : ℝ) * Real.sqrt (12500 * (W : ℝ) ^ 2 / Real.logb 2 (M : ℝ))) / ε ^ 2 := by
  let bad := (Finset.range M).filter fun n =>
    ε ≤ |(∑ j ∈ Finset.range W, (D (n + j) : ℝ)) / (W : ℝ) - 9 / 2|
  have hWpos : (0 : ℝ) < (W : ℝ) := by exact_mod_cast (by omega : 0 < W)
  have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
  have hsum_bad : (bad.card : ℝ) * (ε * (W : ℝ)) ^ 2 ≤
      ∑ n ∈ Finset.range M, (∑ j ∈ Finset.range W, ((D (n + j) : ℝ) - 9 / 2)) ^ 2 := by
    have h1 : (bad.card : ℝ) * (ε * (W : ℝ)) ^ 2 = ∑ _n ∈ bad, (ε * (W : ℝ)) ^ 2 := by
      rw [Finset.sum_const, nsmul_eq_mul]
    rw [h1]
    calc ∑ _n ∈ bad, (ε * (W : ℝ)) ^ 2
        ≤ ∑ n ∈ bad, (∑ j ∈ Finset.range W, ((D (n + j) : ℝ) - 9 / 2)) ^ 2 := by
          apply Finset.sum_le_sum; intro n hn
          have hdev : ε ≤ |(∑ j ∈ Finset.range W, (D (n + j) : ℝ)) / (W : ℝ) - 9 / 2| :=
            (Finset.mem_filter.mp hn).2
          have hrew : (∑ j ∈ Finset.range W, ((D (n + j) : ℝ) - 9 / 2)) =
              ((∑ j ∈ Finset.range W, (D (n + j) : ℝ)) / (W : ℝ) - 9 / 2) * (W : ℝ) := by
            rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
            field_simp [hWpos.ne']
          have hmul : ε * (W : ℝ) ≤ |∑ j ∈ Finset.range W, ((D (n + j) : ℝ) - 9 / 2)| := by
            rw [hrew, abs_mul, abs_of_pos hWpos]
            exact mul_le_mul_of_nonneg_right hdev hWpos.le
          have hsq := pow_le_pow_left₀ (mul_nonneg hε.le hWpos.le) hmul 2
          rwa [sq_abs] at hsq
      _ ≤ ∑ n ∈ Finset.range M, (∑ j ∈ Finset.range W, ((D (n + j) : ℝ) - 9 / 2)) ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => sq_nonneg _
  have hvar := (abs_le.mp (window_digit_sum_variance_rate hM hW)).2
  have hstep1 : ((bad.card : ℝ) / (M : ℝ)) * (ε * (W : ℝ)) ^ 2 ≤
      (33 / 4 : ℝ) * (W : ℝ) +
        (81 / 2 : ℝ) * (W : ℝ) ^ 2 * Real.sqrt (12500 * (W : ℝ) ^ 2 / Real.logb 2 (M : ℝ)) := by
    have hdiv := div_le_div_of_nonneg_right hsum_bad hMpos.le
    rw [mul_div_right_comm] at hdiv
    linarith
  have hden_pos : 0 < (ε * (W : ℝ)) ^ 2 := by positivity
  have hfinal := div_le_div_of_nonneg_right hstep1 hden_pos.le
  rw [mul_div_cancel_right₀ _ hden_pos.ne'] at hfinal
  have hrhs_eq :
      ((33 / 4 : ℝ) * (W : ℝ) +
        (81 / 2 : ℝ) * (W : ℝ) ^ 2 * Real.sqrt (12500 * (W : ℝ) ^ 2 / Real.logb 2 (M : ℝ))) /
        (ε * (W : ℝ)) ^ 2 =
      ((33 / 4 : ℝ) / (W : ℝ) +
        (81 / 2 : ℝ) * Real.sqrt (12500 * (W : ℝ) ^ 2 / Real.logb 2 (M : ℝ))) / ε ^ 2 := by
    field_simp [hWpos.ne', hε.ne']
  rwa [hrhs_eq] at hfinal

/-! ## 3. Pearson χ² Divergence & `L^∞` Block Uniformity Rates -/

/-- Pearson χ² divergence `∑ u, (empLaw M h u - 10^(-h))^2 / 10^(-h)` against uniform `h`-blocks. -/
def chiSquaredDiv (M h : ℕ) : ℝ :=
  (10 : ℝ) ^ h * ∑ u : Fin h → Fin 10, (empLaw M h u - (unifLaw u : ℝ)) ^ 2

/-- Sharp nonnegativity and explicit `O(10^h * h^2 / log₂ M)` upper bound on Pearson χ² divergence
of the empirical `h`-block distribution of OEIS A303462. -/
theorem chiSquaredDiv_bounds {M h : ℕ} (hM : 2 ≤ M) (hh : 1 ≤ h) :
    0 ≤ chiSquaredDiv M h ∧
    chiSquaredDiv M h ≤ 50000 * (10 : ℝ) ^ h * (h : ℝ) ^ 2 / Real.logb 2 (M : ℝ) := by
  have hcoll := collisionProb_bounds hM hh
  have hM0 : 0 < M := by omega
  have hident : ∑ u : Fin h → Fin 10, (empLaw M h u - (unifLaw u : ℝ)) ^ 2 =
      collisionProb M h - 1 / (10 : ℝ) ^ h := by
    have hcard : (Fintype.card (Fin h → Fin 10) : ℝ) = (10 : ℝ) ^ h := by simp
    have hexp : ∀ u : Fin h → Fin 10, (empLaw M h u - (unifLaw u : ℝ)) ^ 2 =
        (empLaw M h u) ^ 2 - (2 / (10 : ℝ) ^ h) * empLaw M h u + (1 / (10 : ℝ) ^ h) ^ 2 := fun u => by
      unfold unifLaw; rw [hcard]; ring
    simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      sum_empLaw hM0 h, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard]
    unfold collisionProb
    have h10 : (10 : ℝ) ^ h ≠ 0 := by positivity
    field_simp [h10]; ring
  constructor
  · unfold chiSquaredDiv
    exact mul_nonneg (by positivity) (Finset.sum_nonneg fun u _ => sq_nonneg _)
  · unfold chiSquaredDiv
    rw [hident]
    have hsub : collisionProb M h - 1 / (10 : ℝ) ^ h ≤
        50000 * (h : ℝ) ^ 2 / Real.logb 2 (M : ℝ) := by linarith [hcoll.2]
    have hmul := mul_le_mul_of_nonneg_left hsub (by positivity : (0 : ℝ) ≤ (10 : ℝ) ^ h)
    have hrhs : (10 : ℝ) ^ h * (50000 * (h : ℝ) ^ 2 / Real.logb 2 (M : ℝ)) =
        50000 * (10 : ℝ) ^ h * (h : ℝ) ^ 2 / Real.logb 2 (M : ℝ) := by ring
    rwa [hrhs] at hmul

/-- Pearson χ² divergence of empirical `h`-blocks against uniform vanishes as `M → ∞`. -/
theorem chiSquaredDiv_tendsto_zero {h : ℕ} (hh : 1 ≤ h) :
    Filter.Tendsto (fun M : ℕ => chiSquaredDiv M h) Filter.atTop (nhds 0) := by
  have hlog : Filter.Tendsto (fun M : ℕ => Real.logb 2 (M : ℝ)) Filter.atTop Filter.atTop := by
    have hlg := Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
    exact (hlg.atTop_div_const (Real.log_pos (by norm_num : (1 : ℝ) < 2))).congr fun M => by simp [Real.logb]
  have hup : Filter.Tendsto
      (fun M : ℕ => 50000 * (10 : ℝ) ^ h * (h : ℝ) ^ 2 / Real.logb 2 (M : ℝ))
      Filter.atTop (nhds 0) :=
    (tendsto_const_nhds (x := 50000 * (10 : ℝ) ^ h * (h : ℝ) ^ 2)).div_atTop hlog
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup ?_ ?_
  · filter_upwards [Filter.eventually_ge_atTop 2] with M hM
    exact (chiSquaredDiv_bounds hM hh).1
  · filter_upwards [Filter.eventually_ge_atTop 2] with M hM
    exact (chiSquaredDiv_bounds hM hh).2

/-- Explicit `L^∞` pointwise block-frequency rate via `L^2` collision-probability bound:
for every `h ≥ 1`, `M ≥ 2`, and every `h`-digit block `u`,
`|empLaw M h u - 1 / 10^h| ≤ √(50000 * h^2 / log₂ M)`. -/
theorem empLaw_linf_rate {M h : ℕ} (hM : 2 ≤ M) (hh : 1 ≤ h) (u : Fin h → Fin 10) :
    |empLaw M h u - 1 / (10 : ℝ) ^ h| ≤
      Real.sqrt (50000 * (h : ℝ) ^ 2 / Real.logb 2 (M : ℝ)) := by
  have hchi := (chiSquaredDiv_bounds hM hh).2
  have h10pos : (0 : ℝ) < (10 : ℝ) ^ h := by positivity
  have hl2 : ∑ v : Fin h → Fin 10, (empLaw M h v - (unifLaw v : ℝ)) ^ 2 ≤
      50000 * (h : ℝ) ^ 2 / Real.logb 2 (M : ℝ) := by
    unfold chiSquaredDiv at hchi
    have hdiv := div_le_div_of_nonneg_right hchi h10pos.le
    rw [mul_div_cancel_left₀ _ h10pos.ne'] at hdiv
    have hrhs : (50000 * (10 : ℝ) ^ h * (h : ℝ) ^ 2 / Real.logb 2 (M : ℝ)) / (10 : ℝ) ^ h =
        50000 * (h : ℝ) ^ 2 / Real.logb 2 (M : ℝ) := by
      field_simp [h10pos.ne']
    rwa [hrhs] at hdiv
  have hsingle : (empLaw M h u - (unifLaw u : ℝ)) ^ 2 ≤
      50000 * (h : ℝ) ^ 2 / Real.logb 2 (M : ℝ) :=
    (Finset.single_le_sum (fun v _ => sq_nonneg (empLaw M h v - (unifLaw v : ℝ)))
      (Finset.mem_univ u)).trans hl2
  have hu_unif : (unifLaw u : ℝ) = 1 / (10 : ℝ) ^ h := by unfold unifLaw; simp
  rw [hu_unif] at hsingle
  have hsqrt := Real.sqrt_le_sqrt hsingle
  rwa [Real.sqrt_sq_eq_abs] at hsqrt

end
end Suffix303

#print axioms Suffix303.digit_centered_third_moment_rate
#print axioms Suffix303.digit_centered_third_moment_tendsto
#print axioms Suffix303.digit_centered_fourth_moment_rate
#print axioms Suffix303.digit_centered_fourth_moment_tendsto
#print axioms Suffix303.window_digit_sum_chebyshev_bound
#print axioms Suffix303.chiSquaredDiv_bounds
#print axioms Suffix303.chiSquaredDiv_tendsto_zero
#print axioms Suffix303.empLaw_linf_rate
