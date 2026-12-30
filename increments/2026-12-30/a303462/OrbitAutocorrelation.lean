import WeylFourier
import KLMixing

/-!
# Digit Autocorrelation, Orbit Variance, and Exponential Mixing of `{10^n · α_A303462}`

Combines the KL data-processing / pairwise block-mixing theory (`KLMixing`) with the harmonic /
Lipschitz Birkhoff ergodic framework (`WeylFourier`) to establish unconditional second-order
statistical and dynamical mixing theorems for OEIS A303462:

1. **Digit-stream empirical mean, variance, and exact zero autocorrelation (`D n`)**:
   * `digit_emp_avg_rate`: explicit `O(1 / √(log₂ M))` convergence rate for any digit observable
     `φ : Fin 10 → ℝ` along `D`.
   * `digit_pair_ergodic_rate`: for ANY lag `Δ ≥ 1` and ANY digit observables `φ, ψ : Fin 10 → ℝ`,
     `(1/M) ∑_{n < M} φ(D n) ψ(D (n + Δ))` converges to `E[φ] E[ψ]` at explicit rate
     `O(√((Δ + 1)^2 / log₂ M))`.
   * `digit_mean_rate`, `digit_mean_tendsto`: `(1/M) ∑_{n < M} D n → 9 / 2`.
   * `digit_variance_rate`, `digit_variance_tendsto`: `(1/M) ∑_{n < M} (D n - 9/2)^2 → 33 / 4`.
   * `digit_autocovariance_rate`, `digit_autocovariance_tendsto_zero`: for EVERY lag `Δ ≥ 1`,
     `(1/M) ∑_{n < M} (D n - 9/2) (D (n + Δ) - 9/2) → 0` with explicit rate.

2. **Orbit variance and exponential lag mixing of `{10^n · α_A303462}`**:
   * `a303462Real_variance_rate`, `a303462Real_variance_tendsto`:
     `(1/M) ∑_{n < M} ({10^n α} - 1/2)^2 → 1 / 12`.
   * `a303462Real_lag_product_rate`: for ANY bounded Lipschitz observables `f, g` on `[0, 1]`,
     ANY `1 ≤ h ≤ Δ`, and `M ≥ 2`,
     `|(1/M) ∑_{n < M} f({10^n α}) g({10^(n+Δ) α}) - (∫_0^1 f)(∫_0^1 g)| ≤
       2 (L_f B_g + B_f L_g) / 10^h + 2 B_f B_g √(12500 (Δ + h)^2 / log₂ M)`.
   * `a303462Real_lag_product_exp_mixing`: for EVERY lag `Δ ≥ 1`, eventually as `M → ∞`,
     `|(1/M) ∑_{n < M} f({10^n α}) g({10^(n+Δ) α}) - (∫_0^1 f)(∫_0^1 g)| ≤
       (2 (L_f B_g + B_f L_g) + 1) / 10^Δ` (exponential `O(10^(-Δ))` mixing).
   * `a303462Real_lag_autocovariance_rate`, `a303462Real_lag_autocovariance_exp_decay`:
     explicit `2 / 10^Δ + (1/2) √(12500 (2Δ)^2 / log₂ M)` bound and eventual `3 / 10^Δ`
     exponential decay of the lag-`Δ` orbit autocovariance.
-/

open OMA.S_oeis_a303462 OMA.R_oeis_a303462_R1 Erasure
namespace Suffix303
noncomputable section
open scoped Classical

/-! ## 1. Digit-stream mean, variance, and exact zero autocorrelation -/

private lemma empLaw_one_sum_eq (M : ℕ) (hM : 0 < M) (φ : Fin 10 → ℝ) :
    (∑ n ∈ Finset.range M, φ ⟨D n, bounded n⟩) / (M : ℝ) =
      ∑ u : Fin 1 → Fin 10, empLaw M 1 u * φ (u ⟨0, by decide⟩) := by
  have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
  have hfib : ∑ n ∈ Finset.range M, φ ⟨D n, bounded n⟩ =
      ∑ u : Fin 1 → Fin 10,
        (((Finset.range M).filter fun n => ∀ j : Fin 1, D (n + j.val) = (u j).val).card : ℝ) *
          φ (u ⟨0, by decide⟩) := by
    have h1 := (Finset.sum_fiberwise_of_maps_to (s := Finset.range M)
      (t := (Finset.univ : Finset (Fin 1 → Fin 10)))
      (g := fun n (_j : Fin 1) => (⟨D (n + _j.val), bounded _⟩ : Fin 10))
      (f := fun n => φ ⟨D n, bounded n⟩)
      (fun _ _ => Finset.mem_univ _)).symm
    rw [h1]
    apply Finset.sum_congr rfl; intro u _
    have hfilt : (Finset.range M).filter (fun n => (fun j : Fin 1 => (⟨D (n + j.val), bounded _⟩ : Fin 10)) = u) =
        (Finset.range M).filter (fun n => ∀ j : Fin 1, D (n + j.val) = (u j).val) := by
      ext n; simp only [Finset.mem_filter, Finset.mem_range, and_congr_right_iff]
      intro _; constructor
      · intro h j; exact congrArg Fin.val (congrFun h j)
      · intro h; funext j; exact Fin.ext (h j)
    rw [hfilt]
    have hcongr : ∑ n ∈ (Finset.range M).filter (fun n => ∀ j : Fin 1, D (n + j.val) = (u j).val),
        φ ⟨D n, bounded n⟩ =
        ∑ _n ∈ (Finset.range M).filter (fun n => ∀ j : Fin 1, D (n + j.val) = (u j).val),
          φ (u ⟨0, by decide⟩) := by
      apply Finset.sum_congr rfl; intro n hn
      have h0 := (Finset.mem_filter.mp hn).2 ⟨0, by decide⟩
      simp only [Nat.add_zero] at h0
      congr 1; exact Fin.ext h0
    rw [hcongr, Finset.sum_const, nsmul_eq_mul]
  rw [hfib, Finset.sum_div]
  apply Finset.sum_congr rfl; intro u _
  unfold empLaw; ring

private lemma unifLaw_one_sum_eq (φ : Fin 10 → ℝ) :
    ∑ u : Fin 1 → Fin 10, unifLaw u * φ (u ⟨0, by decide⟩) = (∑ d : Fin 10, φ d) / 10 := by
  have heq : ∑ u : Fin 1 → Fin 10, φ (u ⟨0, by decide⟩) = ∑ d : Fin 10, φ d := by
    let e : (Fin 1 → Fin 10) ≃ Fin 10 := Equiv.funUnique (Fin 1) (Fin 10)
    exact Fintype.sum_equiv e _ _ (fun _ => rfl)
  have hunif : ∀ u : Fin 1 → Fin 10, (unifLaw u : ℝ) = 1 / 10 := fun u => by
    unfold unifLaw; simp
  simp_rw [hunif, ← Finset.mul_sum, heq]
  ring

/-- Quantitative convergence rate for any digit observable `φ : Fin 10 → ℝ` along `D`. -/
theorem digit_emp_avg_rate {φ : Fin 10 → ℝ} {B : ℝ} (hB : 0 ≤ B) (hφ : ∀ d, |φ d| ≤ B)
    {M : ℕ} (hM : 2 ≤ M) :
    |(∑ n ∈ Finset.range M, φ ⟨D n, bounded n⟩) / (M : ℝ) - (∑ d : Fin 10, φ d) / 10| ≤
      2 * B * Real.sqrt (12500 / Real.logb 2 (M : ℝ)) := by
  rw [empLaw_one_sum_eq M (by omega) φ, ← unifLaw_one_sum_eq φ, ← Finset.sum_sub_distrib]
  have h1 : |∑ u : Fin 1 → Fin 10, (empLaw M 1 u * φ (u ⟨0, by decide⟩) - unifLaw u * φ (u ⟨0, by decide⟩))| ≤
      (∑ u : Fin 1 → Fin 10, |empLaw M 1 u - unifLaw u|) * B := by
    calc |∑ u, (empLaw M 1 u * φ (u ⟨0, by decide⟩) - unifLaw u * φ (u ⟨0, by decide⟩))|
        ≤ ∑ u, |empLaw M 1 u * φ (u ⟨0, by decide⟩) - unifLaw u * φ (u ⟨0, by decide⟩)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ u, |empLaw M 1 u - unifLaw u| * B := by
          apply Finset.sum_le_sum; intro u _
          rw [← sub_mul, abs_mul]
          exact mul_le_mul_of_nonneg_left (hφ _) (abs_nonneg _)
      _ = (∑ u, |empLaw M 1 u - unifLaw u|) * B := (Finset.sum_mul _ _ _).symm
  have hpinsk := pinsker_ineq (empLaw M 1) unifLaw (empLaw_nonneg M 1)
    (fun _ => by unfold unifLaw; positivity) (sum_empLaw (by omega) 1) (by unfold unifLaw; simp)
  have hkl := kl_bound hM (by decide : 1 ≤ 1)
  unfold kl at hkl
  have hdiv : klDiv (empLaw M 1) unifLaw / 2 ≤ 12500 / Real.logb 2 (M : ℝ) := by
    have hrew : (25000 * ((1 : ℕ) : ℝ) ^ 2 / Real.logb 2 (M : ℝ)) / 2 =
        12500 / Real.logb 2 (M : ℝ) := by norm_num; ring
    linarith
  have htv : ∑ u : Fin 1 → Fin 10, |empLaw M 1 u - unifLaw u| = 2 * tvDist (empLaw M 1) unifLaw := by
    unfold tvDist; ring
  have hsqrt := Real.sqrt_le_sqrt hdiv
  calc |∑ u, (empLaw M 1 u * φ (u ⟨0, by decide⟩) - unifLaw u * φ (u ⟨0, by decide⟩))|
      ≤ (∑ u, |empLaw M 1 u - unifLaw u|) * B := h1
    _ = 2 * tvDist (empLaw M 1) unifLaw * B := by rw [htv]
    _ ≤ 2 * Real.sqrt (12500 / Real.logb 2 (M : ℝ)) * B :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hpinsk.trans hsqrt) (by norm_num)) hB
    _ = 2 * B * Real.sqrt (12500 / Real.logb 2 (M : ℝ)) := by ring

private lemma jointBlockLaw_sum_eq {M h Δ : ℕ} (F G : (Fin h → Fin 10) → ℝ) :
    (∑ n ∈ Finset.range M,
        F (fun j : Fin h => ⟨D (n + j.val), bounded _⟩) *
        G (fun j : Fin h => ⟨D (n + Δ + j.val), bounded _⟩)) / (M : ℝ) =
      ∑ p : (Fin h → Fin 10) × (Fin h → Fin 10), jointBlockLaw M h Δ p * (F p.1 * G p.2) := by
  have hfib : ∑ n ∈ Finset.range M,
        F (fun j : Fin h => ⟨D (n + j.val), bounded _⟩) *
        G (fun j : Fin h => ⟨D (n + Δ + j.val), bounded _⟩) =
      ∑ p : (Fin h → Fin 10) × (Fin h → Fin 10),
        (((Finset.range M).filter fun n =>
            (∀ j : Fin h, D (n + j.val) = (p.1 j).val) ∧
            (∀ j : Fin h, D (n + Δ + j.val) = (p.2 j).val)).card : ℝ) * (F p.1 * G p.2) := by
    have h1 := (Finset.sum_fiberwise_of_maps_to (s := Finset.range M)
      (t := (Finset.univ : Finset ((Fin h → Fin 10) × (Fin h → Fin 10))))
      (g := fun n => ((fun j : Fin h => (⟨D (n + j.val), bounded _⟩ : Fin 10)),
                      (fun j : Fin h => (⟨D (n + Δ + j.val), bounded _⟩ : Fin 10))))
      (f := fun n => F (fun j : Fin h => ⟨D (n + j.val), bounded _⟩) *
                     G (fun j : Fin h => ⟨D (n + Δ + j.val), bounded _⟩))
      (fun _ _ => Finset.mem_univ _)).symm
    rw [h1]
    apply Finset.sum_congr rfl; intro p _
    have hfilt : (Finset.range M).filter
        (fun n => ((fun j : Fin h => (⟨D (n + j.val), bounded _⟩ : Fin 10)),
                   (fun j : Fin h => (⟨D (n + Δ + j.val), bounded _⟩ : Fin 10))) = p) =
        (Finset.range M).filter (fun n =>
          (∀ j : Fin h, D (n + j.val) = (p.1 j).val) ∧
          (∀ j : Fin h, D (n + Δ + j.val) = (p.2 j).val)) := by
      ext n; simp only [Finset.mem_filter, Finset.mem_range, and_congr_right_iff]
      intro _; constructor
      · intro h
        have h1' := congrArg Prod.fst h
        have h2' := congrArg Prod.snd h
        exact ⟨fun j => congrArg Fin.val (congrFun h1' j),
               fun j => congrArg Fin.val (congrFun h2' j)⟩
      · intro ⟨h1', h2'⟩
        apply Prod.ext
        · funext j; exact Fin.ext (h1' j)
        · funext j; exact Fin.ext (h2' j)
    rw [hfilt]
    have hcongr : ∑ n ∈ (Finset.range M).filter (fun n =>
          (∀ j : Fin h, D (n + j.val) = (p.1 j).val) ∧
          (∀ j : Fin h, D (n + Δ + j.val) = (p.2 j).val)),
        F (fun j : Fin h => ⟨D (n + j.val), bounded _⟩) *
        G (fun j : Fin h => ⟨D (n + Δ + j.val), bounded _⟩) =
        ∑ _n ∈ (Finset.range M).filter (fun n =>
          (∀ j : Fin h, D (n + j.val) = (p.1 j).val) ∧
          (∀ j : Fin h, D (n + Δ + j.val) = (p.2 j).val)),
        (F p.1 * G p.2) := by
      apply Finset.sum_congr rfl; intro n hn
      have ⟨hp1, hp2⟩ := (Finset.mem_filter.mp hn).2
      have hf1 : (fun j : Fin h => (⟨D (n + j.val), bounded _⟩ : Fin 10)) = p.1 := by
        funext j; exact Fin.ext (hp1 j)
      have hf2 : (fun j : Fin h => (⟨D (n + Δ + j.val), bounded _⟩ : Fin 10)) = p.2 := by
        funext j; exact Fin.ext (hp2 j)
      rw [hf1, hf2]
    rw [hcongr, Finset.sum_const, nsmul_eq_mul]
  rw [hfib, Finset.sum_div]
  apply Finset.sum_congr rfl; intro p _
  unfold jointBlockLaw; ring

/-- Quantitative lag-`Δ` pair ergodic bound for ANY digit observables `φ, ψ : Fin 10 → ℝ` and
EVERY lag `Δ ≥ 1`. -/
theorem digit_pair_ergodic_rate {φ ψ : Fin 10 → ℝ} {A B : ℝ}
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hφ : ∀ d, |φ d| ≤ A) (hψ : ∀ d, |ψ d| ≤ B)
    {M Δ : ℕ} (hM : 2 ≤ M) (hΔ : 1 ≤ Δ) :
    |(∑ n ∈ Finset.range M, φ ⟨D n, bounded n⟩ * ψ ⟨D (n + Δ), bounded _⟩) / (M : ℝ) -
      ((∑ d : Fin 10, φ d) / 10) * ((∑ d : Fin 10, ψ d) / 10)| ≤
      2 * A * B * Real.sqrt (12500 * ((Δ + 1 : ℕ) : ℝ) ^ 2 / Real.logb 2 (M : ℝ)) := by
  let F : (Fin 1 → Fin 10) → ℝ := fun u => φ (u ⟨0, by decide⟩)
  let G : (Fin 1 → Fin 10) → ℝ := fun v => ψ (v ⟨0, by decide⟩)
  have hrew : (∑ n ∈ Finset.range M, φ ⟨D n, bounded n⟩ * ψ ⟨D (n + Δ), bounded _⟩) / (M : ℝ) =
      ∑ p : (Fin 1 → Fin 10) × (Fin 1 → Fin 10), jointBlockLaw M 1 Δ p * (F p.1 * G p.2) := by
    rw [← jointBlockLaw_sum_eq (M := M) (h := 1) (Δ := Δ) F G]
    congr 1
  rw [hrew, ← unifLaw_one_sum_eq φ, ← unifLaw_one_sum_eq ψ]
  exact observable_mixing_bound hM (by decide : 1 ≤ 1) hΔ F G hA hB
    (fun u => hφ _) (fun v => hψ _)

private lemma sum_fin10_val : (∑ d : Fin 10, (d.val : ℝ)) / 10 = 9 / 2 := by
  norm_num [Fin.sum_univ_succ]

private lemma sum_fin10_centered_sq : (∑ d : Fin 10, ((d.val : ℝ) - 9 / 2) ^ 2) / 10 = 33 / 4 := by
  norm_num [Fin.sum_univ_succ]

private lemma sum_fin10_centered : (∑ d : Fin 10, ((d.val : ℝ) - 9 / 2)) / 10 = 0 := by
  norm_num [Fin.sum_univ_succ]

private lemma abs_fin10_centered_le (d : Fin 10) : |(d.val : ℝ) - 9 / 2| ≤ 9 / 2 := by
  have hd0 : (0 : ℝ) ≤ (d.val : ℝ) := Nat.cast_nonneg _
  have hd9 : (d.val : ℝ) ≤ 9 := by exact_mod_cast (show d.val ≤ 9 by omega)
  rw [abs_le]; constructor <;> linarith

/-- Quantitative empirical mean convergence for digits of `D`: `(1/M) ∑ D n → 9/2`. -/
theorem digit_mean_rate {M : ℕ} (hM : 2 ≤ M) :
    |(∑ n ∈ Finset.range M, (D n : ℝ)) / (M : ℝ) - 9 / 2| ≤
      18 * Real.sqrt (12500 / Real.logb 2 (M : ℝ)) := by
  have h := digit_emp_avg_rate (φ := fun d : Fin 10 => (d.val : ℝ)) (B := 9) (by norm_num)
    (fun d => by
      rw [abs_of_nonneg (Nat.cast_nonneg _)]
      exact_mod_cast (show d.val ≤ 9 by omega)) hM
  rw [sum_fin10_val] at h
  simpa [show (2 : ℝ) * 9 = 18 by norm_num] using h

/-- Quantitative empirical variance convergence for digits of `D`: `(1/M) ∑ (D n - 9/2)^2 → 33/4`. -/
theorem digit_variance_rate {M : ℕ} (hM : 2 ≤ M) :
    |(∑ n ∈ Finset.range M, ((D n : ℝ) - 9 / 2) ^ 2) / (M : ℝ) - 33 / 4| ≤
      (81 / 2) * Real.sqrt (12500 / Real.logb 2 (M : ℝ)) := by
  have h := digit_emp_avg_rate (φ := fun d : Fin 10 => ((d.val : ℝ) - 9 / 2) ^ 2) (B := 81 / 4)
    (by norm_num) (fun d => by
      rw [abs_of_nonneg (sq_nonneg _)]
      have hc := abs_le.mp (abs_fin10_centered_le d)
      nlinarith) hM
  rw [sum_fin10_centered_sq] at h
  have hrew : (2 : ℝ) * (81 / 4) = 81 / 2 := by norm_num
  simpa [hrew] using h

/-- Quantitative lag-`Δ` digit autocovariance bound: for EVERY lag `Δ ≥ 1`,
`|(1/M) ∑_{n < M} (D n - 9/2) (D (n + Δ) - 9/2)| ≤ (81/2) √(12500 (Δ + 1)^2 / log₂ M)`. -/
theorem digit_autocovariance_rate {M Δ : ℕ} (hM : 2 ≤ M) (hΔ : 1 ≤ Δ) :
    |(∑ n ∈ Finset.range M, ((D n : ℝ) - 9 / 2) * ((D (n + Δ) : ℝ) - 9 / 2)) / (M : ℝ)| ≤
      (81 / 2) * Real.sqrt (12500 * ((Δ + 1 : ℕ) : ℝ) ^ 2 / Real.logb 2 (M : ℝ)) := by
  have h := digit_pair_ergodic_rate (φ := fun d : Fin 10 => (d.val : ℝ) - 9 / 2)
    (ψ := fun d : Fin 10 => (d.val : ℝ) - 9 / 2) (A := 9 / 2) (B := 9 / 2)
    (by norm_num) (by norm_num) abs_fin10_centered_le abs_fin10_centered_le hM hΔ
  rw [sum_fin10_centered, mul_zero, sub_zero] at h
  have hrew : (2 : ℝ) * (9 / 2) * (9 / 2) = 81 / 2 := by norm_num
  simpa [hrew] using h

private lemma tendsto_sqrt_div_logb_zero (C : ℝ) :
    Filter.Tendsto (fun M : ℕ => Real.sqrt (C / Real.logb 2 (M : ℝ))) Filter.atTop (nhds 0) := by
  have hlog : Filter.Tendsto (fun M : ℕ => Real.logb 2 (M : ℝ)) Filter.atTop Filter.atTop := by
    have hlg := Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
    exact (hlg.atTop_div_const (Real.log_pos (by norm_num : (1 : ℝ) < 2))).congr fun M => by
      simp [Real.logb]
  have hinv := tendsto_const_nhds (x := C).div_atTop hlog
  have hsq := (Real.continuous_sqrt.tendsto 0).comp hinv
  rwa [Real.sqrt_zero] at hsq

/-- Exact zero digit autocovariance at every positive lag `Δ ≥ 1`. -/
theorem digit_autocovariance_tendsto_zero {Δ : ℕ} (hΔ : 1 ≤ Δ) :
    Filter.Tendsto
      (fun M : ℕ => (∑ n ∈ Finset.range M, ((D n : ℝ) - 9 / 2) * ((D (n + Δ) : ℝ) - 9 / 2)) / (M : ℝ))
      Filter.atTop (nhds 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have ht := (tendsto_sqrt_div_logb_zero (12500 * ((Δ + 1 : ℕ) : ℝ) ^ 2)).const_mul (81 / 2)
  rw [mul_zero] at ht
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp (ht.eventually (gt_mem_nhds hε))
  refine ⟨max N₀ 2, fun M hM => ?_⟩
  rw [Real.dist_eq, sub_zero]
  exact lt_of_le_of_lt (digit_autocovariance_rate (le_trans (le_max_right _ _) hM) hΔ)
    (hN₀ M (le_trans (le_max_left _ _) hM))

/-! ## 2. Orbit variance and exponential lag mixing of `{10^n · α_A303462}` -/

private lemma integral_sub_half_sq : ∫ x in (0 : ℝ)..1, (x - 1 / 2) ^ 2 = 1 / 12 := by
  have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun t : ℝ => (t - 1 / 2) ^ 3 / 3) ((x - 1 / 2) ^ 2) x := by
    intro x _
    have h1 : HasDerivAt (fun t : ℝ => t - 1 / 2) 1 x := (hasDerivAt_id x).sub_const (1 / 2)
    have h2 := (h1.pow 3).div_const 3
    have hEq : ((3 : ℕ) : ℝ) * (x - 1 / 2) ^ (3 - 1) * 1 / 3 = (x - 1 / 2) ^ 2 := by
      norm_num
    rwa [hEq] at h2
  have hint : IntervalIntegrable (fun x : ℝ => (x - 1 / 2) ^ 2) MeasureTheory.volume 0 1 :=
    ((continuous_id.sub continuous_const).pow 2).intervalIntegrable 0 1
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  norm_num

/-- Quantitative variance convergence for `{10^n · α_A303462}`:
`(1/M) ∑ ({10^n α} - 1/2)^2 → 1/12`. -/
theorem a303462Real_variance_rate {M h : ℕ} (hM : 2 ≤ M) (hh : 1 ≤ h) :
    |(∑ n ∈ Finset.range M, (Int.fract ((10 : ℝ) ^ n * a303462Real) - 1 / 2) ^ 2) / (M : ℝ) -
      1 / 12| ≤
      2 / (10 : ℝ) ^ h + (1 / 2) * Real.sqrt (12500 * (h : ℝ) ^ 2 / Real.logb 2 (M : ℝ)) := by
  have hlip : ∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) 1,
      |(x - 1 / 2) ^ 2 - (y - 1 / 2) ^ 2| ≤ 1 * |x - y| := by
    intro x hx y hy
    have hfact : (x - 1 / 2) ^ 2 - (y - 1 / 2) ^ 2 = (x + y - 1) * (x - y) := by ring
    rw [hfact, abs_mul, one_mul]
    have hsum : |x + y - 1| ≤ 1 := by rw [abs_le]; constructor <;> linarith [hx.1, hx.2, hy.1, hy.2]
    exact mul_le_of_le_one_left (abs_nonneg _) hsum
  have hbd : ∀ x ∈ Set.Icc (0 : ℝ) 1, |(x - 1 / 2) ^ 2| ≤ 1 / 4 := by
    intro x hx
    rw [abs_of_nonneg (sq_nonneg _)]
    nlinarith [hx.1, hx.2]
  rw [← integral_sub_half_sq]
  have hrate := a303462Real_lipschitz_integral_rate (f := fun x => (x - 1 / 2) ^ 2) (L := 1) (B := 1 / 4)
    (by norm_num) (by norm_num) hlip hbd hM hh
  have hrew : 2 * (1 : ℝ) / (10 : ℝ) ^ h + 2 * (1 / 4) * Real.sqrt (12500 * (h : ℝ) ^ 2 / Real.logb 2 (M : ℝ)) =
      2 / (10 : ℝ) ^ h + (1 / 2) * Real.sqrt (12500 * (h : ℝ) ^ 2 / Real.logb 2 (M : ℝ)) := by ring
  rwa [hrew] at hrate

/-- Asymptotic variance of `{10^n · α_A303462}` equals `1 / 12`. -/
theorem a303462Real_variance_tendsto :
    Filter.Tendsto
      (fun M : ℕ => (∑ n ∈ Finset.range M, (Int.fract ((10 : ℝ) ^ n * a303462Real) - 1 / 2) ^ 2) / (M : ℝ))
      Filter.atTop (nhds (1 / 12)) := by
  rw [← integral_sub_half_sq]
  refine a303462Real_lipschitz_ergodic (f := fun x => (x - 1 / 2) ^ 2) (L := 1) (B := 1 / 4)
    (by norm_num) (by norm_num) ?_ ?_
  · intro x hx y hy
    have hfact : (x - 1 / 2) ^ 2 - (y - 1 / 2) ^ 2 = (x + y - 1) * (x - y) := by ring
    rw [hfact, abs_mul, one_mul]
    have hsum : |x + y - 1| ≤ 1 := by rw [abs_le]; constructor <;> linarith [hx.1, hx.2, hy.1, hy.2]
    exact mul_le_of_le_one_left (abs_nonneg _) hsum
  · intro x hx
    rw [abs_of_nonneg (sq_nonneg _)]
    nlinarith [hx.1, hx.2]

private lemma fract_block_sand' (h n : ℕ) :
    ((blockNat h n : ℕ) : ℝ) / (10 : ℝ) ^ h ≤ Int.fract ((10 : ℝ) ^ n * a303462Real) ∧
    Int.fract ((10 : ℝ) ^ n * a303462Real) < ((blockNat h n + 1 : ℕ) : ℝ) / (10 : ℝ) ^ h := by
  rw [fract_pow_ten_a303462Real]
  have h10pos : (0 : ℝ) < (10 : ℝ) ^ h := by positivity
  have h1 := pow_ten_mul_tailReal h n
  have hnn := tailReal_nonneg (n + h)
  have hlt := tailReal_lt_one (n + h)
  constructor
  · rw [div_le_iff₀ h10pos]; linarith
  · rw [lt_div_iff₀ h10pos]; push_cast; linarith

private lemma riemann_err_from_lipschitz {f : ℝ → ℝ} {L : ℝ} (hL : 0 ≤ L)
    (hlip : ∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) 1, |f x - f y| ≤ L * |x - y|)
    (h : ℕ) :
    |(∑ c ∈ Finset.range (10 ^ h), f ((c : ℝ) / (10 : ℝ) ^ h)) / (10 : ℝ) ^ h -
      ∫ x in (0 : ℝ)..1, f x| ≤ L / (10 : ℝ) ^ h := by
  have hcont : ContinuousOn f (Set.Icc (0 : ℝ) 1) := by
    intro x hx
    rw [Metric.continuousWithinAt_iff]
    intro ε hε
    refine ⟨ε / (L + 1), by positivity, fun y hy hxy => ?_⟩
    rw [Real.dist_eq] at hxy ⊢
    calc |f y - f x| ≤ L * |y - x| := hlip y hy x hx
      _ ≤ (L + 1) * |y - x| := mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
      _ < (L + 1) * (ε / (L + 1)) := mul_lt_mul_of_pos_left hxy (by linarith)
      _ = ε := by field_simp [show L + 1 ≠ 0 by linarith]
  have h10pos : (0 : ℝ) < (10 : ℝ) ^ h := by positivity
  let pts : ℕ → ℝ := fun c => (c : ℝ) / (10 : ℝ) ^ h
  have hint_sub : ∀ c < 10 ^ h, IntervalIntegrable f MeasureTheory.volume (pts c) (pts (c + 1)) := by
    intro c hc
    apply ContinuousOn.intervalIntegrable
    refine hcont.mono ?_
    rw [Set.uIcc_of_le (by dsimp [pts]; gcongr; exact_mod_cast Nat.le_succ c)]
    intro x hx
    refine ⟨le_trans (by dsimp [pts]; positivity) hx.1, hx.2.trans ?_⟩
    dsimp [pts]; rw [div_le_one h10pos]; exact_mod_cast (show c + 1 ≤ 10 ^ h by omega)
  have hsplit : ∑ c ∈ Finset.range (10 ^ h), ∫ x in pts c..pts (c + 1), f x =
      ∫ x in (0 : ℝ)..1, f x := by
    have hsum := intervalIntegral.sum_integral_adjacent_intervals (a := pts) (n := 10 ^ h)
      (f := f) (μ := MeasureTheory.volume) hint_sub
    have h0 : pts 0 = 0 := by simp [pts]
    have h1 : pts (10 ^ h) = 1 := by simp [pts]
    rwa [h0, h1] at hsum
  have hleft_eq : (∑ c ∈ Finset.range (10 ^ h), f ((c : ℝ) / (10 : ℝ) ^ h)) / (10 : ℝ) ^ h =
      ∑ c ∈ Finset.range (10 ^ h), ∫ _x in pts c..pts (c + 1), f (pts c) := by
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl; intro c _
    rw [intervalIntegral.integral_const, smul_eq_mul]
    have hdiff : pts (c + 1) - pts c = 1 / (10 : ℝ) ^ h := by dsimp [pts]; push_cast; ring
    rw [hdiff]; dsimp [pts]; ring
  rw [hleft_eq, ← hsplit, ← Finset.sum_sub_distrib]
  calc |∑ c ∈ Finset.range (10 ^ h),
          ((∫ _x in pts c..pts (c + 1), f (pts c)) - ∫ x in pts c..pts (c + 1), f x)|
      ≤ ∑ c ∈ Finset.range (10 ^ h),
          |(∫ _x in pts c..pts (c + 1), f (pts c)) - ∫ x in pts c..pts (c + 1), f x| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _c ∈ Finset.range (10 ^ h), (L / (10 : ℝ) ^ h) / (10 : ℝ) ^ h := by
        apply Finset.sum_le_sum; intro c hc
        have hc_lt : c < 10 ^ h := Finset.mem_range.mp hc
        have hle : pts c ≤ pts (c + 1) := by dsimp [pts]; gcongr; exact_mod_cast Nat.le_succ c
        rw [← intervalIntegral.integral_sub intervalIntegrable_const (hint_sub c hc_lt)]
        have hbd_in : ∀ x ∈ Set.Icc (pts c) (pts (c + 1)), |f (pts c) - f x| ≤ L / (10 : ℝ) ^ h := by
          intro x hx
          have hpc_mem : pts c ∈ Set.Icc (0 : ℝ) 1 := by
            refine ⟨by dsimp [pts]; positivity, ?_⟩
            dsimp [pts]; rw [div_le_one h10pos]; exact_mod_cast hc_lt.le
          have hx_mem : x ∈ Set.Icc (0 : ℝ) 1 := by
            refine ⟨le_trans hpc_mem.1 hx.1, hx.2.trans ?_⟩
            dsimp [pts]; rw [div_le_one h10pos]; exact_mod_cast (show c + 1 ≤ 10 ^ h by omega)
          have hdist : |pts c - x| ≤ 1 / (10 : ℝ) ^ h := by
            rw [abs_sub_comm, abs_of_nonneg (by linarith [hx.1])]
            have hdiff : pts (c + 1) - pts c = 1 / (10 : ℝ) ^ h := by dsimp [pts]; push_cast; ring
            linarith [hx.2]
          calc |f (pts c) - f x| ≤ L * |pts c - x| := hlip _ hpc_mem _ hx_mem
            _ ≤ L * (1 / (10 : ℝ) ^ h) := mul_le_mul_of_nonneg_left hdist hL
            _ = L / (10 : ℝ) ^ h := by ring
        have hbound := intervalIntegral.norm_integral_le_of_norm_le_const (a := pts c) (b := pts (c + 1))
          (f := fun x => f (pts c) - f x) (C := L / (10 : ℝ) ^ h) fun x hx => by
            rw [Set.uIoc_of_le hle] at hx
            exact hbd_in x ⟨hx.1.le, hx.2⟩
        rw [Real.norm_eq_abs] at hbound
        have hlen : |pts (c + 1) - pts c| = 1 / (10 : ℝ) ^ h := by
          have : pts (c + 1) - pts c = 1 / (10 : ℝ) ^ h := by dsimp [pts]; push_cast; ring
          rw [this, abs_of_pos (by positivity)]
        rw [hlen] at hbound
        calc |∫ x in pts c..pts (c + 1), (f (pts c) - f x)|
            ≤ (L / (10 : ℝ) ^ h) * (1 / (10 : ℝ) ^ h) := hbound
          _ = (L / (10 : ℝ) ^ h) / (10 : ℝ) ^ h := by ring
    _ = L / (10 : ℝ) ^ h := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        push_cast; field_simp [h10pos.ne']

private lemma unifLaw_riemann_eq (f : ℝ → ℝ) (h : ℕ) :
    ∑ u : Fin h → Fin 10, unifLaw u * f ((wordToNat u : ℝ) / (10 : ℝ) ^ h) =
      (∑ c ∈ Finset.range (10 ^ h), f ((c : ℝ) / (10 : ℝ) ^ h)) / (10 : ℝ) ^ h := by
  have hunif : ∀ u : Fin h → Fin 10, (unifLaw u : ℝ) = 1 / (10 : ℝ) ^ h := fun u => by
    unfold unifLaw; simp
  simp_rw [hunif, ← Finset.mul_sum]
  have himg : (Finset.univ : Finset (Fin h → Fin 10)).image wordToNat = Finset.range (10 ^ h) := by
    apply Finset.eq_of_subset_of_card_le
    · intro c hc
      obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hc
      exact Finset.mem_range.mpr (wordToNat_lt u)
    · rw [Finset.card_image_of_injective _ wordToNat_injective, Finset.card_univ,
        Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, Finset.card_range]
  have hbij : ∑ u : Fin h → Fin 10, f ((wordToNat u : ℝ) / (10 : ℝ) ^ h) =
      ∑ c ∈ Finset.range (10 ^ h), f ((c : ℝ) / (10 : ℝ) ^ h) := by
    rw [← himg, Finset.sum_image (fun u₁ _ u₂ _ h => wordToNat_injective h)]
  rw [hbij]; ring

/-- Quantitative lagged pair-correlation / mixing bound for ANY two bounded Lipschitz observables
`f, g` on `[0, 1]` along `{10^n · α_A303462}` at lag `Δ ≥ h ≥ 1`. -/
theorem a303462Real_lag_product_rate {f g : ℝ → ℝ} {Lf Bf Lg Bg : ℝ}
    (hLf : 0 ≤ Lf) (hBf : 0 ≤ Bf) (hLg : 0 ≤ Lg) (hBg : 0 ≤ Bg)
    (hlipf : ∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) 1, |f x - f y| ≤ Lf * |x - y|)
    (hbdf : ∀ x ∈ Set.Icc (0 : ℝ) 1, |f x| ≤ Bf)
    (hlipg : ∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) 1, |g x - g y| ≤ Lg * |x - y|)
    (hbdg : ∀ x ∈ Set.Icc (0 : ℝ) 1, |g x| ≤ Bg)
    {M h Δ : ℕ} (hM : 2 ≤ M) (hh : 1 ≤ h) (hΔ : h ≤ Δ) :
    |(∑ n ∈ Finset.range M,
        f (Int.fract ((10 : ℝ) ^ n * a303462Real)) *
        g (Int.fract ((10 : ℝ) ^ (n + Δ) * a303462Real))) / (M : ℝ) -
      (∫ x in (0 : ℝ)..1, f x) * (∫ x in (0 : ℝ)..1, g x)| ≤
      2 * (Lf * Bg + Bf * Lg) / (10 : ℝ) ^ h +
      2 * Bf * Bg * Real.sqrt (12500 * ((Δ + h : ℕ) : ℝ) ^ 2 / Real.logb 2 (M : ℝ)) := by
  have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
  have h10pos : (0 : ℝ) < (10 : ℝ) ^ h := by positivity
  let F : (Fin h → Fin 10) → ℝ := fun u => f ((wordToNat u : ℝ) / (10 : ℝ) ^ h)
  let G : (Fin h → Fin 10) → ℝ := fun v => g ((wordToNat v : ℝ) / (10 : ℝ) ^ h)
  let Rf := (∑ c ∈ Finset.range (10 ^ h), f ((c : ℝ) / (10 : ℝ) ^ h)) / (10 : ℝ) ^ h
  let Rg := (∑ c ∈ Finset.range (10 ^ h), g ((c : ℝ) / (10 : ℝ) ^ h)) / (10 : ℝ) ^ h
  have hword_val : ∀ m : ℕ, wordToNat (fun j : Fin h => (⟨D (m + j.val), bounded _⟩ : Fin 10)) =
      blockNat h m := fun m => by
    unfold wordToNat blockNat
    apply Finset.sum_congr rfl; intro j hj; rw [dif_pos (Finset.mem_range.mp hj)]
  -- Step 1: discretization error from `{10^n α}` to `blockNat h n / 10^h`.
  have hstep1 :
      |(∑ n ∈ Finset.range M,
          f (Int.fract ((10 : ℝ) ^ n * a303462Real)) *
          g (Int.fract ((10 : ℝ) ^ (n + Δ) * a303462Real))) / (M : ℝ) -
        (∑ n ∈ Finset.range M,
          f (((blockNat h n : ℕ) : ℝ) / (10 : ℝ) ^ h) *
          g (((blockNat h (n + Δ) : ℕ) : ℝ) / (10 : ℝ) ^ h)) / (M : ℝ)| ≤
        (Lf * Bg + Bf * Lg) / (10 : ℝ) ^ h := by
    rw [← sub_div, ← Finset.sum_sub_distrib, abs_div, abs_of_pos hMpos, div_le_iff₀ hMpos]
    calc |∑ n ∈ Finset.range M,
            (f (Int.fract ((10 : ℝ) ^ n * a303462Real)) * g (Int.fract ((10 : ℝ) ^ (n + Δ) * a303462Real)) -
             f (((blockNat h n : ℕ) : ℝ) / (10 : ℝ) ^ h) * g (((blockNat h (n + Δ) : ℕ) : ℝ) / (10 : ℝ) ^ h))|
        ≤ ∑ n ∈ Finset.range M,
            |f (Int.fract ((10 : ℝ) ^ n * a303462Real)) * g (Int.fract ((10 : ℝ) ^ (n + Δ) * a303462Real)) -
             f (((blockNat h n : ℕ) : ℝ) / (10 : ℝ) ^ h) * g (((blockNat h (n + Δ) : ℕ) : ℝ) / (10 : ℝ) ^ h)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _n ∈ Finset.range M, ((Lf * Bg + Bf * Lg) / (10 : ℝ) ^ h) := by
          apply Finset.sum_le_sum; intro n _
          set x := Int.fract ((10 : ℝ) ^ n * a303462Real)
          set y := Int.fract ((10 : ℝ) ^ (n + Δ) * a303462Real)
          set x' := ((blockNat h n : ℕ) : ℝ) / (10 : ℝ) ^ h
          set y' := ((blockNat h (n + Δ) : ℕ) : ℝ) / (10 : ℝ) ^ h
          have hx : x ∈ Set.Icc (0 : ℝ) 1 := ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩
          have hy : y ∈ Set.Icc (0 : ℝ) 1 := ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩
          have hx' : x' ∈ Set.Icc (0 : ℝ) 1 :=
            ⟨by positivity, (div_le_one h10pos).mpr (by exact_mod_cast (blockNat_lt h n).le)⟩
          have hy' : y' ∈ Set.Icc (0 : ℝ) 1 :=
            ⟨by positivity, (div_le_one h10pos).mpr (by exact_mod_cast (blockNat_lt h (n + Δ)).le)⟩
          have hdx : |x - x'| ≤ 1 / (10 : ℝ) ^ h := by
            have hs := fract_block_sand' h n
            rw [abs_of_nonneg (by linarith [hs.1])]
            have h1 : ((blockNat h n + 1 : ℕ) : ℝ) / (10 : ℝ) ^ h - x' = 1 / (10 : ℝ) ^ h := by
              dsimp [x']; push_cast; ring
            linarith [hs.2]
          have hdy : |y - y'| ≤ 1 / (10 : ℝ) ^ h := by
            have hs := fract_block_sand' h (n + Δ)
            rw [abs_of_nonneg (by linarith [hs.1])]
            have h1 : ((blockNat h (n + Δ) + 1 : ℕ) : ℝ) / (10 : ℝ) ^ h - y' = 1 / (10 : ℝ) ^ h := by
              dsimp [y']; push_cast; ring
            linarith [hs.2]
          have hdecomp : f x * g y - f x' * g y' = (f x - f x') * g y + f x' * (g y - g y') := by ring
          rw [hdecomp]
          calc |(f x - f x') * g y + f x' * (g y - g y')|
              ≤ |(f x - f x') * g y| + |f x' * (g y - g y')| := abs_add_le _ _
            _ = |f x - f x'| * |g y| + |f x'| * |g y - g y'| := by rw [abs_mul, abs_mul]
            _ ≤ (Lf * |x - x'|) * Bg + Bf * (Lg * |y - y'|) :=
                add_le_add (mul_le_mul (hlipf x hx x' hx') (hbdg y hy) (abs_nonneg _) (mul_nonneg hLf (abs_nonneg _)))
                  (mul_le_mul (hbdf x' hx') (hlipg y hy y' hy') (abs_nonneg _) hBf)
            _ ≤ (Lf * (1 / (10 : ℝ) ^ h)) * Bg + Bf * (Lg * (1 / (10 : ℝ) ^ h)) :=
                add_le_add (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hdx hLf) hBg)
                  (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hdy hLg) hBf)
            _ = (Lf * Bg + Bf * Lg) / (10 : ℝ) ^ h := by ring
      _ = (Lf * Bg + Bf * Lg) / (10 : ℝ) ^ h * (M : ℝ) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
  -- Step 2: KL pairwise block mixing bound via `observable_mixing_bound`.
  have hstep2 :
      |(∑ n ∈ Finset.range M,
          f (((blockNat h n : ℕ) : ℝ) / (10 : ℝ) ^ h) *
          g (((blockNat h (n + Δ) : ℕ) : ℝ) / (10 : ℝ) ^ h)) / (M : ℝ) - Rf * Rg| ≤
        2 * Bf * Bg * Real.sqrt (12500 * ((Δ + h : ℕ) : ℝ) ^ 2 / Real.logb 2 (M : ℝ)) := by
    have heq1 : (∑ n ∈ Finset.range M,
          f (((blockNat h n : ℕ) : ℝ) / (10 : ℝ) ^ h) *
          g (((blockNat h (n + Δ) : ℕ) : ℝ) / (10 : ℝ) ^ h)) / (M : ℝ) =
        ∑ p : (Fin h → Fin 10) × (Fin h → Fin 10), jointBlockLaw M h Δ p * (F p.1 * G p.2) := by
      rw [← jointBlockLaw_sum_eq F G]
      congr 1; apply Finset.sum_congr rfl; intro n _
      dsimp [F, G]; rw [hword_val n, hword_val (n + Δ)]
    rw [heq1]
    have hRf : Rf = ∑ u : Fin h → Fin 10, unifLaw u * F u := (unifLaw_riemann_eq f h).symm
    have hRg : Rg = ∑ v : Fin h → Fin 10, unifLaw v * G v := (unifLaw_riemann_eq g h).symm
    rw [hRf, hRg]
    exact observable_mixing_bound hM hh hΔ F G hBf hBg
      (fun u => hbdf _ ⟨by positivity, (div_le_one h10pos).mpr (by exact_mod_cast (wordToNat_lt u).le)⟩)
      (fun v => hbdg _ ⟨by positivity, (div_le_one h10pos).mpr (by exact_mod_cast (wordToNat_lt v).le)⟩)
  -- Step 3: Riemann-sum product error `|Rf * Rg - (∫ f) * (∫ g)| ≤ (Lf * Bg + Bf * Lg) / 10^h`.
  have hstep3 : |Rf * Rg - (∫ x in (0 : ℝ)..1, f x) * (∫ x in (0 : ℝ)..1, g x)| ≤
      (Lf * Bg + Bf * Lg) / (10 : ℝ) ^ h := by
    have hRf_err := riemann_err_from_lipschitz hLf hlipf h
    have hRg_err := riemann_err_from_lipschitz hLg hlipg h
    have hRg_bd : |Rg| ≤ Bg := by
      dsimp [Rg]
      rw [abs_div, abs_of_pos h10pos, div_le_iff₀ h10pos]
      calc |∑ c ∈ Finset.range (10 ^ h), g ((c : ℝ) / (10 : ℝ) ^ h)|
          ≤ ∑ c ∈ Finset.range (10 ^ h), |g ((c : ℝ) / (10 : ℝ) ^ h)| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _c ∈ Finset.range (10 ^ h), Bg := by
            apply Finset.sum_le_sum; intro c hc
            exact hbdg _ ⟨by positivity, (div_le_one h10pos).mpr (by exact_mod_cast (Finset.mem_range.mp hc).le)⟩
        _ = Bg * (10 : ℝ) ^ h := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; ring
    have hIf_bd : |∫ x in (0 : ℝ)..1, f x| ≤ Bf := by
      have hb := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1) (f := f)
        (C := Bf) fun x hx => by
          rw [Set.uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hx
          exact hbdf x ⟨hx.1.le, hx.2⟩
      rw [Real.norm_eq_abs] at hb
      simpa using hb
    have hdecomp : Rf * Rg - (∫ x in (0 : ℝ)..1, f x) * (∫ x in (0 : ℝ)..1, g x) =
        (Rf - ∫ x in (0 : ℝ)..1, f x) * Rg + (∫ x in (0 : ℝ)..1, f x) * (Rg - ∫ x in (0 : ℝ)..1, g x) := by ring
    rw [hdecomp]
    calc |(Rf - ∫ x in (0 : ℝ)..1, f x) * Rg + (∫ x in (0 : ℝ)..1, f x) * (Rg - ∫ x in (0 : ℝ)..1, g x)|
        ≤ |(Rf - ∫ x in (0 : ℝ)..1, f x) * Rg| + |(∫ x in (0 : ℝ)..1, f x) * (Rg - ∫ x in (0 : ℝ)..1, g x)| :=
          abs_add_le _ _
      _ = |Rf - ∫ x in (0 : ℝ)..1, f x| * |Rg| + |∫ x in (0 : ℝ)..1, f x| * |Rg - ∫ x in (0 : ℝ)..1, g x| := by
          rw [abs_mul, abs_mul]
      _ ≤ (Lf / (10 : ℝ) ^ h) * Bg + Bf * (Lg / (10 : ℝ) ^ h) :=
          add_le_add (mul_le_mul hRf_err hRg_bd (abs_nonneg _) (by positivity))
            (mul_le_mul hIf_bd hRg_err (abs_nonneg _) hBf)
      _ = (Lf * Bg + Bf * Lg) / (10 : ℝ) ^ h := by ring
  have htri1 := abs_sub_le
    ((∑ n ∈ Finset.range M,
        f (Int.fract ((10 : ℝ) ^ n * a303462Real)) *
        g (Int.fract ((10 : ℝ) ^ (n + Δ) * a303462Real))) / (M : ℝ))
    ((∑ n ∈ Finset.range M,
        f (((blockNat h n : ℕ) : ℝ) / (10 : ℝ) ^ h) *
        g (((blockNat h (n + Δ) : ℕ) : ℝ) / (10 : ℝ) ^ h)) / (M : ℝ))
    ((∫ x in (0 : ℝ)..1, f x) * (∫ x in (0 : ℝ)..1, g x))
  have htri2 := abs_sub_le
    ((∑ n ∈ Finset.range M,
        f (((blockNat h n : ℕ) : ℝ) / (10 : ℝ) ^ h) *
        g (((blockNat h (n + Δ) : ℕ) : ℝ) / (10 : ℝ) ^ h)) / (M : ℝ))
    (Rf * Rg)
    ((∫ x in (0 : ℝ)..1, f x) * (∫ x in (0 : ℝ)..1, g x))
  have h2err : (Lf * Bg + Bf * Lg) / (10 : ℝ) ^ h + (Lf * Bg + Bf * Lg) / (10 : ℝ) ^ h =
      2 * (Lf * Bg + Bf * Lg) / (10 : ℝ) ^ h := by ring
  linarith

/-- Exponential lag mixing of the `×10` orbit `{10^n · α_A303462}`: for EVERY lag `Δ ≥ 1` and
bounded Lipschitz `f, g` on `[0, 1]`, the lagged pair average eventually stays within
`(2 (L_f B_g + B_f L_g) + 1) / 10^Δ` of `(∫_0^1 f)(∫_0^1 g)`. -/
theorem a303462Real_lag_product_exp_mixing {f g : ℝ → ℝ} {Lf Bf Lg Bg : ℝ}
    (hLf : 0 ≤ Lf) (hBf : 0 ≤ Bf) (hLg : 0 ≤ Lg) (hBg : 0 ≤ Bg)
    (hlipf : ∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) 1, |f x - f y| ≤ Lf * |x - y|)
    (hbdf : ∀ x ∈ Set.Icc (0 : ℝ) 1, |f x| ≤ Bf)
    (hlipg : ∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) 1, |g x - g y| ≤ Lg * |x - y|)
    (hbdg : ∀ x ∈ Set.Icc (0 : ℝ) 1, |g x| ≤ Bg)
    {Δ : ℕ} (hΔ : 1 ≤ Δ) :
    ∀ᶠ M : ℕ in Filter.atTop,
      |(∑ n ∈ Finset.range M,
          f (Int.fract ((10 : ℝ) ^ n * a303462Real)) *
          g (Int.fract ((10 : ℝ) ^ (n + Δ) * a303462Real))) / (M : ℝ) -
        (∫ x in (0 : ℝ)..1, f x) * (∫ x in (0 : ℝ)..1, g x)| ≤
        (2 * (Lf * Bg + Bf * Lg) + 1) / (10 : ℝ) ^ Δ := by
  have ht := (tendsto_sqrt_div_logb_zero (12500 * ((Δ + Δ : ℕ) : ℝ) ^ 2)).const_mul (2 * Bf * Bg)
  rw [mul_zero] at ht
  have hev1 := ht.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < 1 / (10 : ℝ) ^ Δ))
  have hev2 : ∀ᶠ M : ℕ in Filter.atTop, 2 ≤ M := Filter.eventually_ge_atTop 2
  filter_upwards [hev1, hev2] with M hsmall hM2
  have hrate := a303462Real_lag_product_rate hLf hBf hLg hBg hlipf hbdf hlipg hbdg hM2 hΔ (le_refl Δ)
  have hadd : 2 * (Lf * Bg + Bf * Lg) / (10 : ℝ) ^ Δ + 1 / (10 : ℝ) ^ Δ =
      (2 * (Lf * Bg + Bf * Lg) + 1) / (10 : ℝ) ^ Δ := by ring
  linarith

/-- Quantitative lag-`Δ` orbit autocovariance bound for `{10^n · α_A303462}` (`Δ ≥ 1`, `M ≥ 2`). -/
theorem a303462Real_lag_autocovariance_rate {M Δ : ℕ} (hM : 2 ≤ M) (hΔ : 1 ≤ Δ) :
    |(∑ n ∈ Finset.range M,
        (Int.fract ((10 : ℝ) ^ n * a303462Real) - 1 / 2) *
        (Int.fract ((10 : ℝ) ^ (n + Δ) * a303462Real) - 1 / 2)) / (M : ℝ)| ≤
      2 / (10 : ℝ) ^ Δ +
      (1 / 2) * Real.sqrt (12500 * ((Δ + Δ : ℕ) : ℝ) ^ 2 / Real.logb 2 (M : ℝ)) := by
  have hint : ∫ x in (0 : ℝ)..1, (x - 1 / 2) = 0 := by
    have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun t : ℝ => (t - 1 / 2) ^ 2 / 2) (x - 1 / 2) x := by
      intro x _
      have h1 : HasDerivAt (fun t : ℝ => t - 1 / 2) 1 x := (hasDerivAt_id x).sub_const (1 / 2)
      have h2 := (h1.pow 2).div_const 2
      have hEq : ((2 : ℕ) : ℝ) * (x - 1 / 2) ^ (2 - 1) * 1 / 2 = x - 1 / 2 := by
        norm_num
      rwa [hEq] at h2
    have hint' : IntervalIntegrable (fun x : ℝ => x - 1 / 2) MeasureTheory.volume 0 1 :=
      (continuous_id.sub continuous_const).intervalIntegrable 0 1
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint']
    norm_num
  have hlip : ∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) 1, |(x - 1 / 2) - (y - 1 / 2)| ≤ 1 * |x - y| := by
    intro x _ y _; simp
  have hbd : ∀ x ∈ Set.Icc (0 : ℝ) 1, |x - 1 / 2| ≤ 1 / 2 := by
    intro x hx; rw [abs_le]; constructor <;> linarith [hx.1, hx.2]
  have hrate := a303462Real_lag_product_rate (f := fun x => x - 1 / 2) (g := fun x => x - 1 / 2)
    (Lf := 1) (Bf := 1 / 2) (Lg := 1) (Bg := 1 / 2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    hlip hbd hlip hbd hM hΔ (le_refl Δ)
  rw [hint, mul_zero, sub_zero] at hrate
  have hrew : 2 * ((1 : ℝ) * (1 / 2) + (1 / 2) * 1) / (10 : ℝ) ^ Δ +
      2 * (1 / 2) * (1 / 2) * Real.sqrt (12500 * ((Δ + Δ : ℕ) : ℝ) ^ 2 / Real.logb 2 (M : ℝ)) =
      2 / (10 : ℝ) ^ Δ + (1 / 2) * Real.sqrt (12500 * ((Δ + Δ : ℕ) : ℝ) ^ 2 / Real.logb 2 (M : ℝ)) := by ring
  rwa [hrew] at hrate

/-- Exponential decay of the lag-`Δ` orbit autocovariance: eventually `≤ 3 / 10^Δ`. -/
theorem a303462Real_lag_autocovariance_exp_decay {Δ : ℕ} (hΔ : 1 ≤ Δ) :
    ∀ᶠ M : ℕ in Filter.atTop,
      |(∑ n ∈ Finset.range M,
          (Int.fract ((10 : ℝ) ^ n * a303462Real) - 1 / 2) *
          (Int.fract ((10 : ℝ) ^ (n + Δ) * a303462Real) - 1 / 2)) / (M : ℝ)| ≤
        3 / (10 : ℝ) ^ Δ := by
  have ht := (tendsto_sqrt_div_logb_zero (12500 * ((Δ + Δ : ℕ) : ℝ) ^ 2)).const_mul (1 / 2)
  rw [mul_zero] at ht
  have hev1 := ht.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < 1 / (10 : ℝ) ^ Δ))
  have hev2 : ∀ᶠ M : ℕ in Filter.atTop, 2 ≤ M := Filter.eventually_ge_atTop 2
  filter_upwards [hev1, hev2] with M hsmall hM2
  have hrate := a303462Real_lag_autocovariance_rate hM2 hΔ
  have hadd : 2 / (10 : ℝ) ^ Δ + 1 / (10 : ℝ) ^ Δ = 3 / (10 : ℝ) ^ Δ := by ring
  linarith

end
end Suffix303

#print axioms Suffix303.digit_emp_avg_rate
#print axioms Suffix303.digit_pair_ergodic_rate
#print axioms Suffix303.digit_mean_rate
#print axioms Suffix303.digit_variance_rate
#print axioms Suffix303.digit_autocovariance_rate
#print axioms Suffix303.digit_autocovariance_tendsto_zero
#print axioms Suffix303.a303462Real_variance_rate
#print axioms Suffix303.a303462Real_variance_tendsto
#print axioms Suffix303.a303462Real_lag_product_rate
#print axioms Suffix303.a303462Real_lag_product_exp_mixing
#print axioms Suffix303.a303462Real_lag_autocovariance_rate
#print axioms Suffix303.a303462Real_lag_autocovariance_exp_decay
