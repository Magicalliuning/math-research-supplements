import A303462Constant

/-!
# Quantitative Weyl Exponential Sums, Lipschitz Ergodic Averages, and Moments of `α_A303462`

Extends `A303462Constant` with quantitative harmonic-analytic and ergodic laws for the decimal
shift orbit `{10^n · α_A303462}` of `a303462Real = ∑' n, D n / 10^(n + 1)`:

* `a303462Real_lipschitz_riemann_rate`: explicit discretization error comparing the Birkhoff
  average `(1/M) ∑_{n < M} f({10^n · α})` to the `10^(-h)` Riemann sum of any `L`-Lipschitz,
  `B`-bounded function `f` on `[0, 1]`.
* `a303462Real_lipschitz_integral_rate`: explicit error
  `|(1/M) ∑_{n < M} f({10^n · α}) - ∫_0^1 f| ≤ 2 L / 10^h + 2 B √(12500 h^2 / log₂ M)`.
* `a303462Real_lipschitz_ergodic`: Birkhoff ergodic convergence `(1/M) ∑_{n < M} f({10^n · α}) → ∫_0^1 f`
  for every Lipschitz observable `f` on `[0, 1]`.
* `a303462Real_weyl_cos_rate`, `a303462Real_weyl_sin_rate`: explicit quantitative decay of real
  trigonometric Weyl sums for every nonzero frequency `k : ℤ`.
* `a303462Real_weyl_exp_sum_rate`, `a303462Real_weyl_exp_sum_tendsto_zero`: quantitative decay and
  vanishing of complex Weyl exponential sums `(1/M) ∑_{n < M} exp(2 π i k · 10^n · α) → 0` for
  every nonzero integer `k ≠ 0`.
* `a303462Real_moments_rate`, `a303462Real_moments_tendsto`: quantitative convergence of all
  polynomial moments `(1/M) ∑_{n < M} {10^n · α}^p → 1 / (p + 1)`.
* `a303462Real_rational_affine_irrational`: `p * a303462Real + q` is irrational for all `p, q : ℚ`
  with `p ≠ 0`.
-/

open OMA.S_oeis_a303462 OMA.R_oeis_a303462_R1 Erasure
namespace Suffix303
noncomputable section
open scoped Classical

private lemma wordOf_val (h n : ℕ) :
    wordToNat (fun j : Fin h => (⟨D (n + j.val), bounded _⟩ : Fin 10)) = blockNat h n := by
  unfold wordToNat blockNat
  apply Finset.sum_congr rfl; intro j hj
  rw [dif_pos (Finset.mem_range.mp hj)]

private lemma fract_block_sand (h n : ℕ) :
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

private lemma l1_empLaw_unif_bound {M h : ℕ} (hM : 2 ≤ M) (hh : 1 ≤ h) :
    ∑ u : Fin h → Fin 10, |empLaw M h u - unifLaw u| ≤
      2 * Real.sqrt (12500 * (h : ℝ) ^ 2 / Real.logb 2 (M : ℝ)) := by
  have hpinsk := pinsker_ineq (empLaw M h) unifLaw (empLaw_nonneg M h)
    (fun _ => by unfold unifLaw; positivity) (sum_empLaw (by omega) h) (by unfold unifLaw; simp)
  have hkl := kl_bound hM hh
  unfold kl at hkl
  have hdiv : klDiv (empLaw M h) unifLaw / 2 ≤ 12500 * (h : ℝ) ^ 2 / Real.logb 2 (M : ℝ) := by
    have : (25000 * (h : ℝ) ^ 2 / Real.logb 2 (M : ℝ)) / 2 =
        12500 * (h : ℝ) ^ 2 / Real.logb 2 (M : ℝ) := by ring
    linarith
  have htv : tvDist (empLaw M h) unifLaw = (1 / 2 : ℝ) * ∑ u : Fin h → Fin 10, |empLaw M h u - unifLaw u| := rfl
  have hsqrt := Real.sqrt_le_sqrt hdiv
  linarith

/-- Explicit discretization error comparing the Birkhoff average of a Lipschitz bounded function on
`[0, 1]` along `{10^n · α}` to the `10^(-h)` left Riemann sum. -/
theorem a303462Real_lipschitz_riemann_rate {f : ℝ → ℝ} {L B : ℝ}
    (hL : 0 ≤ L) (hB : 0 ≤ B)
    (hlip : ∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) 1, |f x - f y| ≤ L * |x - y|)
    (hbd : ∀ x ∈ Set.Icc (0 : ℝ) 1, |f x| ≤ B)
    {M h : ℕ} (hM : 2 ≤ M) (hh : 1 ≤ h) :
    |(∑ n ∈ Finset.range M, f (Int.fract ((10 : ℝ) ^ n * a303462Real))) / (M : ℝ) -
      (∑ c ∈ Finset.range (10 ^ h), f ((c : ℝ) / (10 : ℝ) ^ h)) / (10 : ℝ) ^ h| ≤
      L / (10 : ℝ) ^ h + 2 * B * Real.sqrt (12500 * (h : ℝ) ^ 2 / Real.logb 2 (M : ℝ)) := by
  have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
  have h10pos : (0 : ℝ) < (10 : ℝ) ^ h := by positivity
  -- Step 1: approximate `f(fract(10^n α))` by `f(blockNat h n / 10^h)`.
  have hstep1 :
      |(∑ n ∈ Finset.range M, f (Int.fract ((10 : ℝ) ^ n * a303462Real))) / (M : ℝ) -
        (∑ n ∈ Finset.range M, f (((blockNat h n : ℕ) : ℝ) / (10 : ℝ) ^ h)) / (M : ℝ)| ≤
        L / (10 : ℝ) ^ h := by
    rw [← sub_div, ← Finset.sum_sub_distrib, abs_div, abs_of_pos hMpos]
    rw [div_le_iff₀ hMpos]
    calc |∑ n ∈ Finset.range M, (f (Int.fract ((10 : ℝ) ^ n * a303462Real)) -
            f (((blockNat h n : ℕ) : ℝ) / (10 : ℝ) ^ h))|
        ≤ ∑ n ∈ Finset.range M, |f (Int.fract ((10 : ℝ) ^ n * a303462Real)) -
            f (((blockNat h n : ℕ) : ℝ) / (10 : ℝ) ^ h)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _n ∈ Finset.range M, (L / (10 : ℝ) ^ h) := by
          apply Finset.sum_le_sum; intro n _
          have hs := fract_block_sand h n
          have hx_mem : Int.fract ((10 : ℝ) ^ n * a303462Real) ∈ Set.Icc (0 : ℝ) 1 :=
            ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩
          have hy_mem : ((blockNat h n : ℕ) : ℝ) / (10 : ℝ) ^ h ∈ Set.Icc (0 : ℝ) 1 := by
            refine ⟨by positivity, ?_⟩
            rw [div_le_one h10pos]
            exact_mod_cast (blockNat_lt h n).le
          have hdist : |Int.fract ((10 : ℝ) ^ n * a303462Real) -
              ((blockNat h n : ℕ) : ℝ) / (10 : ℝ) ^ h| ≤ 1 / (10 : ℝ) ^ h := by
            rw [abs_of_nonneg (by linarith [hs.1])]
            have hup : ((blockNat h n + 1 : ℕ) : ℝ) / (10 : ℝ) ^ h =
                ((blockNat h n : ℕ) : ℝ) / (10 : ℝ) ^ h + 1 / (10 : ℝ) ^ h := by
              push_cast; ring
            linarith [hs.2]
          calc |f (Int.fract ((10 : ℝ) ^ n * a303462Real)) -
                  f (((blockNat h n : ℕ) : ℝ) / (10 : ℝ) ^ h)|
              ≤ L * |Int.fract ((10 : ℝ) ^ n * a303462Real) -
                  ((blockNat h n : ℕ) : ℝ) / (10 : ℝ) ^ h| := hlip _ hx_mem _ hy_mem
            _ ≤ L * (1 / (10 : ℝ) ^ h) := mul_le_mul_of_nonneg_left hdist hL
            _ = L / (10 : ℝ) ^ h := by ring
      _ = (L / (10 : ℝ) ^ h) * (M : ℝ) := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
  -- Step 2: rewrite discretized Birkhoff average as `∑_u empLaw M h u * f(wordToNat u / 10^h)`.
  have hrew_emp :
      (∑ n ∈ Finset.range M, f (((blockNat h n : ℕ) : ℝ) / (10 : ℝ) ^ h)) / (M : ℝ) =
        ∑ u : Fin h → Fin 10, empLaw M h u * f (((wordToNat u : ℕ) : ℝ) / (10 : ℝ) ^ h) := by
    have hfib := Finset.sum_fiberwise_of_maps_to (s := Finset.range M)
      (t := (Finset.univ : Finset (Fin h → Fin 10)))
      (g := fun n (j : Fin h) => (⟨D (n + j.val), bounded _⟩ : Fin 10))
      (f := fun n => f (((blockNat h n : ℕ) : ℝ) / (10 : ℝ) ^ h))
      (fun _ _ => Finset.mem_univ _)
    rw [← hfib, Finset.sum_div]
    apply Finset.sum_congr rfl; intro u _
    have hconst : ∑ n ∈ (Finset.range M).filter (fun n => (fun j : Fin h => (⟨D (n + j.val), bounded _⟩ : Fin 10)) = u),
        f (((blockNat h n : ℕ) : ℝ) / (10 : ℝ) ^ h) =
        (((Finset.range M).filter fun y => ∀ j : Fin h, D (y + j.val) = (u j).val).card : ℝ) *
          f (((wordToNat u : ℕ) : ℝ) / (10 : ℝ) ^ h) := by
      have hset : (Finset.range M).filter (fun n => (fun j : Fin h => (⟨D (n + j.val), bounded _⟩ : Fin 10)) = u) =
          (Finset.range M).filter fun y => ∀ j : Fin h, D (y + j.val) = (u j).val := by
        ext y; simp only [Finset.mem_filter, Finset.mem_range]
        constructor
        · rintro ⟨hy, hfun⟩; exact ⟨hy, fun j => congrArg Fin.val (congrFun hfun j)⟩
        · rintro ⟨hy, hall⟩; exact ⟨hy, by funext j; exact Fin.ext (hall j)⟩
      rw [hset]
      have hval : ∀ n ∈ (Finset.range M).filter (fun y => ∀ j : Fin h, D (y + j.val) = (u j).val),
          f (((blockNat h n : ℕ) : ℝ) / (10 : ℝ) ^ h) = f (((wordToNat u : ℕ) : ℝ) / (10 : ℝ) ^ h) := by
        intro n hn
        have hall := (Finset.mem_filter.mp hn).2
        have hfun : (fun j : Fin h => (⟨D (n + j.val), bounded _⟩ : Fin 10)) = u := by
          funext j; exact Fin.ext (hall j)
        rw [← wordOf_val h n, hfun]
      rw [Finset.sum_congr rfl hval, Finset.sum_const, nsmul_eq_mul]
    rw [hconst]; unfold empLaw; ring
  have hrew_unif :
      (∑ c ∈ Finset.range (10 ^ h), f ((c : ℝ) / (10 : ℝ) ^ h)) / (10 : ℝ) ^ h =
        ∑ u : Fin h → Fin 10, unifLaw u * f (((wordToNat u : ℕ) : ℝ) / (10 : ℝ) ^ h) := by
    have hbij : ∑ u : Fin h → Fin 10, f (((wordToNat u : ℕ) : ℝ) / (10 : ℝ) ^ h) =
        ∑ c ∈ Finset.range (10 ^ h), f ((c : ℝ) / (10 : ℝ) ^ h) := by
      apply Finset.sum_bij (fun u _ => wordToNat u)
      · intro u _; exact Finset.mem_range.mpr (wordToNat_lt u)
      · intro u₁ _ u₂ _ heq; exact wordToNat_injective heq
      · intro c hc; exact ⟨natToWord h c, Finset.mem_univ _, wordToNat_natToWord (Finset.mem_range.mp hc)⟩
      · intro _ _; rfl
    rw [← hbij, Finset.sum_div]
    apply Finset.sum_congr rfl; intro u _
    unfold unifLaw; simp [Fintype.card_fin]; ring
  -- Step 3: bound `|∑_u (empLaw - unifLaw) * f|` via L1/Pinsker.
  have hstep2 :
      |(∑ n ∈ Finset.range M, f (((blockNat h n : ℕ) : ℝ) / (10 : ℝ) ^ h)) / (M : ℝ) -
        (∑ c ∈ Finset.range (10 ^ h), f ((c : ℝ) / (10 : ℝ) ^ h)) / (10 : ℝ) ^ h| ≤
        2 * B * Real.sqrt (12500 * (h : ℝ) ^ 2 / Real.logb 2 (M : ℝ)) := by
    rw [hrew_emp, hrew_unif, ← Finset.sum_sub_distrib]
    calc |∑ u : Fin h → Fin 10,
            (empLaw M h u * f (((wordToNat u : ℕ) : ℝ) / (10 : ℝ) ^ h) -
             unifLaw u * f (((wordToNat u : ℕ) : ℝ) / (10 : ℝ) ^ h))|
        ≤ ∑ u : Fin h → Fin 10,
            |empLaw M h u * f (((wordToNat u : ℕ) : ℝ) / (10 : ℝ) ^ h) -
             unifLaw u * f (((wordToNat u : ℕ) : ℝ) / (10 : ℝ) ^ h)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ u : Fin h → Fin 10, |empLaw M h u - unifLaw u| * B := by
          apply Finset.sum_le_sum; intro u _
          rw [← sub_mul, abs_mul]
          have hmem : ((wordToNat u : ℕ) : ℝ) / (10 : ℝ) ^ h ∈ Set.Icc (0 : ℝ) 1 := by
            refine ⟨by positivity, ?_⟩
            rw [div_le_one h10pos]
            exact_mod_cast (wordToNat_lt u).le
          exact mul_le_mul_of_nonneg_left (hbd _ hmem) (abs_nonneg _)
      _ = B * ∑ u : Fin h → Fin 10, |empLaw M h u - unifLaw u| := by rw [← Finset.sum_mul, mul_comm]
      _ ≤ B * (2 * Real.sqrt (12500 * (h : ℝ) ^ 2 / Real.logb 2 (M : ℝ))) :=
          mul_le_mul_of_nonneg_left (l1_empLaw_unif_bound hM hh) hB
      _ = 2 * B * Real.sqrt (12500 * (h : ℝ) ^ 2 / Real.logb 2 (M : ℝ)) := by ring
  have htri : |(∑ n ∈ Finset.range M, f (Int.fract ((10 : ℝ) ^ n * a303462Real))) / (M : ℝ) -
      (∑ c ∈ Finset.range (10 ^ h), f ((c : ℝ) / (10 : ℝ) ^ h)) / (10 : ℝ) ^ h| ≤
      |(∑ n ∈ Finset.range M, f (Int.fract ((10 : ℝ) ^ n * a303462Real))) / (M : ℝ) -
       (∑ n ∈ Finset.range M, f (((blockNat h n : ℕ) : ℝ) / (10 : ℝ) ^ h)) / (M : ℝ)| +
      |(∑ n ∈ Finset.range M, f (((blockNat h n : ℕ) : ℝ) / (10 : ℝ) ^ h)) / (M : ℝ) -
       (∑ c ∈ Finset.range (10 ^ h), f ((c : ℝ) / (10 : ℝ) ^ h)) / (10 : ℝ) ^ h| :=
    abs_sub_le _ _ _
  linarith

private lemma riemann_sum_integral_err {f : ℝ → ℝ} {L : ℝ} (hL : 0 ≤ L)
    (hlip : ∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) 1, |f x - f y| ≤ L * |x - y|)
    (hcont : ContinuousOn f (Set.Icc (0 : ℝ) 1)) (h : ℕ) :
    |(∑ c ∈ Finset.range (10 ^ h), f ((c : ℝ) / (10 : ℝ) ^ h)) / (10 : ℝ) ^ h -
      ∫ x in (0 : ℝ)..1, f x| ≤ L / (10 : ℝ) ^ h := by
  have h10pos : (0 : ℝ) < (10 : ℝ) ^ h := by positivity
  let pts : ℕ → ℝ := fun c => (c : ℝ) / (10 : ℝ) ^ h
  have hint_sub : ∀ c < 10 ^ h, IntervalIntegrable f MeasureTheory.volume (pts c) (pts (c + 1)) := by
    intro c hc
    apply ContinuousOn.intervalIntegrable
    apply hcont.mono
    have hle : pts c ≤ pts (c + 1) := by
      dsimp [pts]; apply div_le_div_of_nonneg_right _ h10pos.le; push_cast; linarith
    rw [Set.uIcc_of_le hle]
    intro x hx
    refine ⟨le_trans (by dsimp [pts]; positivity) hx.1, hx.2.trans ?_⟩
    dsimp [pts]; rw [div_le_one h10pos]; exact_mod_cast (show c + 1 ≤ 10 ^ h by omega)
  have hsplit : ∑ c ∈ Finset.range (10 ^ h), ∫ x in pts c..pts (c + 1), f x =
      ∫ x in (0 : ℝ)..1, f x := by
    have hsum := intervalIntegral.sum_integral_adjacent_intervals (a := pts) (n := 10 ^ h)
      (f := f) (μ := MeasureTheory.volume) hint_sub
    have h0 : pts 0 = 0 := by simp [pts]
    have h1 : pts (10 ^ h) = 1 := by dsimp [pts]; push_cast; exact div_self h10pos.ne'
    rw [h0, h1] at hsum
    exact hsum
  have hleft_eq : (∑ c ∈ Finset.range (10 ^ h), f ((c : ℝ) / (10 : ℝ) ^ h)) / (10 : ℝ) ^ h =
      ∑ c ∈ Finset.range (10 ^ h), ∫ _x in pts c..pts (c + 1), f (pts c) := by
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl; intro c _
    rw [intervalIntegral.integral_const, smul_eq_mul]
    dsimp [pts]; push_cast; ring
  rw [hleft_eq, ← hsplit, ← Finset.sum_sub_distrib]
  calc |∑ c ∈ Finset.range (10 ^ h),
          ((∫ _x in pts c..pts (c + 1), f (pts c)) - ∫ x in pts c..pts (c + 1), f x)|
      ≤ ∑ c ∈ Finset.range (10 ^ h),
          |(∫ _x in pts c..pts (c + 1), f (pts c)) - ∫ x in pts c..pts (c + 1), f x| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _c ∈ Finset.range (10 ^ h), (L / (10 : ℝ) ^ h) / (10 : ℝ) ^ h := by
        apply Finset.sum_le_sum; intro c hc
        have hc_lt : c < 10 ^ h := Finset.mem_range.mp hc
        have hle : pts c ≤ pts (c + 1) := by
          dsimp [pts]; apply div_le_div_of_nonneg_right _ h10pos.le; push_cast; linarith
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
            have hdiff : pts (c + 1) - pts c = 1 / (10 : ℝ) ^ h := by
              dsimp [pts]; push_cast; ring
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

/-- Quantitative Birkhoff ergodic error rate for every Lipschitz bounded function on `[0, 1]`. -/
theorem a303462Real_lipschitz_integral_rate {f : ℝ → ℝ} {L B : ℝ}
    (hL : 0 ≤ L) (hB : 0 ≤ B)
    (hlip : ∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) 1, |f x - f y| ≤ L * |x - y|)
    (hbd : ∀ x ∈ Set.Icc (0 : ℝ) 1, |f x| ≤ B)
    {M h : ℕ} (hM : 2 ≤ M) (hh : 1 ≤ h) :
    |(∑ n ∈ Finset.range M, f (Int.fract ((10 : ℝ) ^ n * a303462Real))) / (M : ℝ) -
      ∫ x in (0 : ℝ)..1, f x| ≤
      2 * L / (10 : ℝ) ^ h + 2 * B * Real.sqrt (12500 * (h : ℝ) ^ 2 / Real.logb 2 (M : ℝ)) := by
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
  have h1 := a303462Real_lipschitz_riemann_rate hL hB hlip hbd hM hh
  have h2 := riemann_sum_integral_err hL hlip hcont h
  have htri := abs_sub_le
    ((∑ n ∈ Finset.range M, f (Int.fract ((10 : ℝ) ^ n * a303462Real))) / (M : ℝ))
    ((∑ c ∈ Finset.range (10 ^ h), f ((c : ℝ) / (10 : ℝ) ^ h)) / (10 : ℝ) ^ h)
    (∫ x in (0 : ℝ)..1, f x)
  have h2L : L / (10 : ℝ) ^ h + L / (10 : ℝ) ^ h = 2 * L / (10 : ℝ) ^ h := by ring
  linarith

/-- Birkhoff ergodic theorem for every Lipschitz observable on `[0, 1]` along `{10^n · α_A303462}`. -/
theorem a303462Real_lipschitz_ergodic {f : ℝ → ℝ} {L B : ℝ}
    (hL : 0 ≤ L) (hB : 0 ≤ B)
    (hlip : ∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) 1, |f x - f y| ≤ L * |x - y|)
    (hbd : ∀ x ∈ Set.Icc (0 : ℝ) 1, |f x| ≤ B) :
    Filter.Tendsto
      (fun M : ℕ => (∑ n ∈ Finset.range M, f (Int.fract ((10 : ℝ) ^ n * a303462Real))) / (M : ℝ))
      Filter.atTop (nhds (∫ x in (0 : ℝ)..1, f x)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  -- Pick `h ≥ 1` with `2 * L / 10^h < ε / 2`.
  have hpow0 : Filter.Tendsto (fun h : ℕ => 2 * L / (10 : ℝ) ^ h) Filter.atTop (nhds 0) := by
    have h0 : Filter.Tendsto (fun h : ℕ => (1 / 10 : ℝ) ^ h) Filter.atTop (nhds 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    have hmul := h0.const_mul (2 * L)
    rw [mul_zero] at hmul
    refine hmul.congr fun h => ?_
    rw [one_div, inv_pow]; ring
  obtain ⟨h₀, hh₀⟩ := Filter.eventually_atTop.mp (hpow0.eventually (gt_mem_nhds (by linarith : (0 : ℝ) < ε / 2)))
  let h := max h₀ 1
  have hh1 : 1 ≤ h := le_max_right _ _
  have hLsmall : 2 * L / (10 : ℝ) ^ h < ε / 2 := hh₀ h (le_max_left _ _)
  -- Pick `N` with `2 * B * √(12500 * h^2 / log₂ M) < ε / 2` for all `M ≥ N`.
  have hlog_top : Filter.Tendsto (fun M : ℕ => Real.logb 2 (M : ℝ)) Filter.atTop Filter.atTop := by
    have hnat : Filter.Tendsto (fun M : ℕ => (M : ℝ)) Filter.atTop Filter.atTop :=
      tendsto_natCast_atTop_atTop
    have hlg := Real.tendsto_log_atTop.comp hnat
    have hpos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
    have hdiv := hlg.atTop_div_const hpos
    exact hdiv.congr fun M => by simp [Real.logb]
  have hterm0 : Filter.Tendsto
      (fun M : ℕ => 2 * B * Real.sqrt (12500 * (h : ℝ) ^ 2 / Real.logb 2 (M : ℝ)))
      Filter.atTop (nhds 0) := by
    have hinv : Filter.Tendsto (fun M : ℕ => (12500 * (h : ℝ) ^ 2) / Real.logb 2 (M : ℝ))
        Filter.atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop hlog_top
    have hsq : Filter.Tendsto (fun M : ℕ => Real.sqrt (12500 * (h : ℝ) ^ 2 / Real.logb 2 (M : ℝ)))
        Filter.atTop (nhds (Real.sqrt 0)) := (Real.continuous_sqrt.tendsto 0).comp hinv
    rw [Real.sqrt_zero] at hsq
    have hmul := hsq.const_mul (2 * B)
    rw [mul_zero] at hmul
    exact hmul
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp (hterm0.eventually (gt_mem_nhds (by linarith : (0 : ℝ) < ε / 2)))
  refine ⟨max N₀ 2, fun M hM => ?_⟩
  rw [Real.dist_eq]
  have hrate := a303462Real_lipschitz_integral_rate hL hB hlip hbd (le_trans (le_max_right _ _) hM) hh1
  have hBsmall := hN₀ M (le_trans (le_max_left _ _) hM)
  linarith

/-! ## Quantitative Weyl exponential sums (real cos/sin and complex `exp(2πik · 10^n · α)`) -/

private lemma cos_two_pi_int_fract (k : ℤ) (x : ℝ) :
    Real.cos (2 * Real.pi * (k : ℝ) * x) = Real.cos (2 * Real.pi * (k : ℝ) * Int.fract x) := by
  have hx : x = Int.fract x + (⌊x⌋ : ℝ) := (Int.fract_add_floor x).symm
  conv_lhs => rw [hx]
  rw [mul_add, show 2 * Real.pi * (k : ℝ) * (⌊x⌋ : ℝ) = ((k * ⌊x⌋ : ℤ) : ℝ) * (2 * Real.pi) by
    push_cast; ring]
  exact Real.cos_add_int_mul_two_pi _ _

private lemma sin_two_pi_int_fract (k : ℤ) (x : ℝ) :
    Real.sin (2 * Real.pi * (k : ℝ) * x) = Real.sin (2 * Real.pi * (k : ℝ) * Int.fract x) := by
  have hx : x = Int.fract x + (⌊x⌋ : ℝ) := (Int.fract_add_floor x).symm
  conv_lhs => rw [hx]
  rw [mul_add, show 2 * Real.pi * (k : ℝ) * (⌊x⌋ : ℝ) = ((k * ⌊x⌋ : ℤ) : ℝ) * (2 * Real.pi) by
    push_cast; ring]
  exact Real.sin_add_int_mul_two_pi _ _

private lemma integral_cos_two_pi_int {k : ℤ} (hk : k ≠ 0) :
    ∫ x in (0 : ℝ)..1, Real.cos (2 * Real.pi * (k : ℝ) * x) = 0 := by
  have hc_ne : 2 * Real.pi * (k : ℝ) ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero) (Int.cast_ne_zero.mpr hk)
  have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun t => Real.sin (2 * Real.pi * (k : ℝ) * t) / (2 * Real.pi * (k : ℝ)))
        (Real.cos (2 * Real.pi * (k : ℝ) * x)) x := by
    intro x _
    have h1 : HasDerivAt (fun t => 2 * Real.pi * (k : ℝ) * t) (2 * Real.pi * (k : ℝ)) x := by
      simpa using (hasDerivAt_id x).const_mul (2 * Real.pi * (k : ℝ))
    have h2 := (Real.hasDerivAt_sin _).comp x h1
    have h3 := h2.div_const (2 * Real.pi * (k : ℝ))
    simpa [mul_div_cancel_right₀ _ hc_ne] using h3
  have hint : IntervalIntegrable (fun x => Real.cos (2 * Real.pi * (k : ℝ) * x)) MeasureTheory.volume 0 1 :=
    (Real.continuous_cos.comp (continuous_const.mul continuous_id)).intervalIntegrable 0 1
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  have hsin1 : Real.sin (2 * Real.pi * (k : ℝ) * 1) = 0 := by
    rw [mul_one, show 2 * Real.pi * (k : ℝ) = (k : ℝ) * (2 * Real.pi) by ring, ← zero_add ((k : ℝ) * (2 * Real.pi)),
      Real.sin_add_int_mul_two_pi, Real.sin_zero]
  rw [hsin1, mul_zero, Real.sin_zero]
  ring

private lemma integral_sin_two_pi_int {k : ℤ} (hk : k ≠ 0) :
    ∫ x in (0 : ℝ)..1, Real.sin (2 * Real.pi * (k : ℝ) * x) = 0 := by
  have hc_ne : 2 * Real.pi * (k : ℝ) ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero) (Int.cast_ne_zero.mpr hk)
  have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun t => -Real.cos (2 * Real.pi * (k : ℝ) * t) / (2 * Real.pi * (k : ℝ)))
        (Real.sin (2 * Real.pi * (k : ℝ) * x)) x := by
    intro x _
    have h1 : HasDerivAt (fun t => 2 * Real.pi * (k : ℝ) * t) (2 * Real.pi * (k : ℝ)) x := by
      simpa using (hasDerivAt_id x).const_mul (2 * Real.pi * (k : ℝ))
    have h2 := ((Real.hasDerivAt_cos _).comp x h1).neg
    have h3 := h2.div_const (2 * Real.pi * (k : ℝ))
    simpa [neg_neg, mul_div_cancel_right₀ _ hc_ne] using h3
  have hint : IntervalIntegrable (fun x => Real.sin (2 * Real.pi * (k : ℝ) * x)) MeasureTheory.volume 0 1 :=
    (Real.continuous_sin.comp (continuous_const.mul continuous_id)).intervalIntegrable 0 1
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  have hcos1 : Real.cos (2 * Real.pi * (k : ℝ) * 1) = 1 := by
    rw [mul_one, show 2 * Real.pi * (k : ℝ) = (k : ℝ) * (2 * Real.pi) by ring, ← zero_add ((k : ℝ) * (2 * Real.pi)),
      Real.cos_add_int_mul_two_pi, Real.cos_zero]
  rw [hcos1, mul_zero, Real.cos_zero]
  ring

/-- Quantitative cosine Weyl sum bound for `a303462Real`. -/
theorem a303462Real_weyl_cos_rate {k : ℤ} (hk : k ≠ 0) {M h : ℕ} (hM : 2 ≤ M) (hh : 1 ≤ h) :
    |(∑ n ∈ Finset.range M, Real.cos (2 * Real.pi * (k : ℝ) * ((10 : ℝ) ^ n * a303462Real))) / (M : ℝ)| ≤
      4 * Real.pi * |(k : ℝ)| / (10 : ℝ) ^ h +
      2 * Real.sqrt (12500 * (h : ℝ) ^ 2 / Real.logb 2 (M : ℝ)) := by
  have hrew : ∑ n ∈ Finset.range M, Real.cos (2 * Real.pi * (k : ℝ) * ((10 : ℝ) ^ n * a303462Real)) =
      ∑ n ∈ Finset.range M, Real.cos (2 * Real.pi * (k : ℝ) * Int.fract ((10 : ℝ) ^ n * a303462Real)) :=
    Finset.sum_congr rfl fun n _ => cos_two_pi_int_fract k _
  rw [hrew]
  have hlip : ∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) 1,
      |Real.cos (2 * Real.pi * (k : ℝ) * x) - Real.cos (2 * Real.pi * (k : ℝ) * y)| ≤
        (2 * Real.pi * |(k : ℝ)|) * |x - y| := by
    intro x _ y _
    calc |Real.cos (2 * Real.pi * (k : ℝ) * x) - Real.cos (2 * Real.pi * (k : ℝ) * y)|
        ≤ |2 * Real.pi * (k : ℝ) * x - 2 * Real.pi * (k : ℝ) * y| := Real.abs_cos_sub_cos_le _ _
      _ = |2 * Real.pi * (k : ℝ)| * |x - y| := by rw [← mul_sub, abs_mul]
      _ = (2 * Real.pi * |(k : ℝ)|) * |x - y| := by
          rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)]
  have hrate := a303462Real_lipschitz_integral_rate (f := fun x => Real.cos (2 * Real.pi * (k : ℝ) * x))
    (L := 2 * Real.pi * |(k : ℝ)|) (B := 1) (by positivity) (by norm_num) hlip
    (fun x _ => Real.abs_cos_le_one _) hM hh
  rw [integral_cos_two_pi_int hk, sub_zero] at hrate
  have hrew2 : 2 * (2 * Real.pi * |(k : ℝ)|) / (10 : ℝ) ^ h +
      2 * 1 * Real.sqrt (12500 * (h : ℝ) ^ 2 / Real.logb 2 (M : ℝ)) =
      4 * Real.pi * |(k : ℝ)| / (10 : ℝ) ^ h +
      2 * Real.sqrt (12500 * (h : ℝ) ^ 2 / Real.logb 2 (M : ℝ)) := by ring
  rwa [hrew2] at hrate

/-- Quantitative sine Weyl sum bound for `a303462Real`. -/
theorem a303462Real_weyl_sin_rate {k : ℤ} (hk : k ≠ 0) {M h : ℕ} (hM : 2 ≤ M) (hh : 1 ≤ h) :
    |(∑ n ∈ Finset.range M, Real.sin (2 * Real.pi * (k : ℝ) * ((10 : ℝ) ^ n * a303462Real))) / (M : ℝ)| ≤
      4 * Real.pi * |(k : ℝ)| / (10 : ℝ) ^ h +
      2 * Real.sqrt (12500 * (h : ℝ) ^ 2 / Real.logb 2 (M : ℝ)) := by
  have hrew : ∑ n ∈ Finset.range M, Real.sin (2 * Real.pi * (k : ℝ) * ((10 : ℝ) ^ n * a303462Real)) =
      ∑ n ∈ Finset.range M, Real.sin (2 * Real.pi * (k : ℝ) * Int.fract ((10 : ℝ) ^ n * a303462Real)) :=
    Finset.sum_congr rfl fun n _ => sin_two_pi_int_fract k _
  rw [hrew]
  have hlip : ∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) 1,
      |Real.sin (2 * Real.pi * (k : ℝ) * x) - Real.sin (2 * Real.pi * (k : ℝ) * y)| ≤
        (2 * Real.pi * |(k : ℝ)|) * |x - y| := by
    intro x _ y _
    calc |Real.sin (2 * Real.pi * (k : ℝ) * x) - Real.sin (2 * Real.pi * (k : ℝ) * y)|
        ≤ |2 * Real.pi * (k : ℝ) * x - 2 * Real.pi * (k : ℝ) * y| := Real.abs_sin_sub_sin_le _ _
      _ = |2 * Real.pi * (k : ℝ)| * |x - y| := by rw [← mul_sub, abs_mul]
      _ = (2 * Real.pi * |(k : ℝ)|) * |x - y| := by
          rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)]
  have hrate := a303462Real_lipschitz_integral_rate (f := fun x => Real.sin (2 * Real.pi * (k : ℝ) * x))
    (L := 2 * Real.pi * |(k : ℝ)|) (B := 1) (by positivity) (by norm_num) hlip
    (fun x _ => Real.abs_sin_le_one _) hM hh
  rw [integral_sin_two_pi_int hk, sub_zero] at hrate
  have hrew2 : 2 * (2 * Real.pi * |(k : ℝ)|) / (10 : ℝ) ^ h +
      2 * 1 * Real.sqrt (12500 * (h : ℝ) ^ 2 / Real.logb 2 (M : ℝ)) =
      4 * Real.pi * |(k : ℝ)| / (10 : ℝ) ^ h +
      2 * Real.sqrt (12500 * (h : ℝ) ^ 2 / Real.logb 2 (M : ℝ)) := by ring
  rwa [hrew2] at hrate

/-- Quantitative complex Weyl exponential sum bound for every nonzero integer frequency `k ≠ 0`. -/
theorem a303462Real_weyl_exp_sum_rate {k : ℤ} (hk : k ≠ 0) {M h : ℕ} (hM : 2 ≤ M) (hh : 1 ≤ h) :
    ‖(∑ n ∈ Finset.range M,
        Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (((10 : ℝ) ^ n * a303462Real : ℝ) : ℂ))) /
        (M : ℂ)‖ ≤
      8 * Real.pi * |(k : ℝ)| / (10 : ℝ) ^ h +
      4 * Real.sqrt (12500 * (h : ℝ) ^ 2 / Real.logb 2 (M : ℝ)) := by
  let S : ℂ := (∑ n ∈ Finset.range M,
      Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (((10 : ℝ) ^ n * a303462Real : ℝ) : ℂ))) /
      (M : ℂ)
  have hre : S.re = (∑ n ∈ Finset.range M,
      Real.cos (2 * Real.pi * (k : ℝ) * ((10 : ℝ) ^ n * a303462Real))) / (M : ℝ) := by
    dsimp [S]
    rw [show (M : ℂ) = ((M : ℝ) : ℂ) by norm_cast, Complex.div_ofReal_re, Complex.re_sum]
    congr 1; apply Finset.sum_congr rfl; intro n _
    have harg : 2 * Real.pi * Complex.I * (k : ℂ) * (((10 : ℝ) ^ n * a303462Real : ℝ) : ℂ) =
        (((2 * Real.pi * (k : ℝ) * ((10 : ℝ) ^ n * a303462Real) : ℝ) : ℂ) * Complex.I) := by
      push_cast; ring
    rw [harg, Complex.exp_mul_I, Complex.add_re, Complex.mul_I_re,
      Complex.cos_ofReal_re, Complex.sin_ofReal_im]
    ring
  have him : S.im = (∑ n ∈ Finset.range M,
      Real.sin (2 * Real.pi * (k : ℝ) * ((10 : ℝ) ^ n * a303462Real))) / (M : ℝ) := by
    dsimp [S]
    rw [show (M : ℂ) = ((M : ℝ) : ℂ) by norm_cast, Complex.div_ofReal_im, Complex.im_sum]
    congr 1; apply Finset.sum_congr rfl; intro n _
    have harg : 2 * Real.pi * Complex.I * (k : ℂ) * (((10 : ℝ) ^ n * a303462Real : ℝ) : ℂ) =
        (((2 * Real.pi * (k : ℝ) * ((10 : ℝ) ^ n * a303462Real) : ℝ) : ℂ) * Complex.I) := by
      push_cast; ring
    rw [harg, Complex.exp_mul_I, Complex.add_im, Complex.mul_I_im,
      Complex.cos_ofReal_im, Complex.sin_ofReal_re]
    ring
  have hnorm_le : ‖S‖ ≤ |S.re| + |S.im| := Complex.norm_le_abs_re_add_abs_im S
  have hc := a303462Real_weyl_cos_rate hk hM hh
  have hs := a303462Real_weyl_sin_rate hk hM hh
  rw [hre, him] at hnorm_le
  have h8 : 4 * Real.pi * |(k : ℝ)| / (10 : ℝ) ^ h + 4 * Real.pi * |(k : ℝ)| / (10 : ℝ) ^ h =
      8 * Real.pi * |(k : ℝ)| / (10 : ℝ) ^ h := by ring
  linarith

/-- Weyl's exponential-sum criterion for `a303462Real`: for every nonzero integer `k ≠ 0`,
`(1/M) ∑_{n < M} exp(2 π i k · 10^n · α_A303462) → 0` as `M → ∞`. -/
theorem a303462Real_weyl_exp_sum_tendsto_zero {k : ℤ} (hk : k ≠ 0) :
    Filter.Tendsto
      (fun M : ℕ => (∑ n ∈ Finset.range M,
        Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (((10 : ℝ) ^ n * a303462Real : ℝ) : ℂ))) /
        (M : ℂ))
      Filter.atTop (nhds 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hpow0 : Filter.Tendsto (fun h : ℕ => 8 * Real.pi * |(k : ℝ)| / (10 : ℝ) ^ h)
      Filter.atTop (nhds 0) := by
    have h0 : Filter.Tendsto (fun h : ℕ => (1 / 10 : ℝ) ^ h) Filter.atTop (nhds 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    have hmul := h0.const_mul (8 * Real.pi * |(k : ℝ)|)
    rw [mul_zero] at hmul
    refine hmul.congr fun h => ?_; rw [one_div, inv_pow]; ring
  obtain ⟨h₀, hh₀⟩ := Filter.eventually_atTop.mp (hpow0.eventually (gt_mem_nhds (by linarith : (0 : ℝ) < ε / 2)))
  let h := max h₀ 1
  have hh1 : 1 ≤ h := le_max_right _ _
  have h1 := hh₀ h (le_max_left _ _)
  have hlog_top : Filter.Tendsto (fun M : ℕ => Real.logb 2 (M : ℝ)) Filter.atTop Filter.atTop := by
    have hlg := Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
    exact (hlg.atTop_div_const (Real.log_pos (by norm_num : (1 : ℝ) < 2))).congr fun M => by simp [Real.logb]
  have hterm0 : Filter.Tendsto
      (fun M : ℕ => 4 * Real.sqrt (12500 * (h : ℝ) ^ 2 / Real.logb 2 (M : ℝ)))
      Filter.atTop (nhds 0) := by
    have hsq : Filter.Tendsto (fun M : ℕ => Real.sqrt (12500 * (h : ℝ) ^ 2 / Real.logb 2 (M : ℝ)))
        Filter.atTop (nhds (Real.sqrt 0)) :=
      (Real.continuous_sqrt.tendsto 0).comp (tendsto_const_nhds.div_atTop hlog_top)
    rw [Real.sqrt_zero] at hsq
    have hmul := hsq.const_mul 4
    rw [mul_zero] at hmul; exact hmul
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp (hterm0.eventually (gt_mem_nhds (by linarith : (0 : ℝ) < ε / 2)))
  refine ⟨max N₀ 2, fun M hM => ?_⟩
  rw [dist_zero_right]
  have hrate := a303462Real_weyl_exp_sum_rate hk (le_trans (le_max_right _ _) hM) hh1
  have h2 := hN₀ M (le_trans (le_max_left _ _) hM)
  linarith

/-! ## Quantitative polynomial moments & rational-affine irrationality -/

private lemma pow_lipschitz_unit (p : ℕ) :
    ∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) 1, |x ^ p - y ^ p| ≤ (p : ℝ) * |x - y| := by
  induction p with
  | zero => intro _ _ _ _; simp
  | succ p ih =>
    intro x hx y hy
    have hdecomp : x ^ (p + 1) - y ^ (p + 1) = x * (x ^ p - y ^ p) + (x - y) * y ^ p := by
      rw [pow_succ', pow_succ']; ring
    rw [hdecomp]
    have hx_le : |x| ≤ 1 := by rw [abs_of_nonneg hx.1]; exact hx.2
    have hy_le : |y ^ p| ≤ 1 := by
      rw [abs_of_nonneg (pow_nonneg hy.1 p)]
      exact pow_le_one₀ hy.1 hy.2
    calc |x * (x ^ p - y ^ p) + (x - y) * y ^ p|
        ≤ |x * (x ^ p - y ^ p)| + |(x - y) * y ^ p| := abs_add_le _ _
      _ = |x| * |x ^ p - y ^ p| + |x - y| * |y ^ p| := by rw [abs_mul, abs_mul]
      _ ≤ 1 * ((p : ℝ) * |x - y|) + |x - y| * 1 := by
          apply add_le_add
          · exact mul_le_mul hx_le (ih x hx y hy) (abs_nonneg _) (by norm_num)
          · exact mul_le_mul_of_nonneg_left hy_le (abs_nonneg _)
      _ = ((p + 1 : ℕ) : ℝ) * |x - y| := by push_cast; ring

/-- Quantitative convergence rate for all polynomial moments of `{10^n · α_A303462}`. -/
theorem a303462Real_moments_rate (p : ℕ) {M h : ℕ} (hM : 2 ≤ M) (hh : 1 ≤ h) :
    |(∑ n ∈ Finset.range M, (Int.fract ((10 : ℝ) ^ n * a303462Real)) ^ p) / (M : ℝ) -
      1 / ((p : ℝ) + 1)| ≤
      2 * (p : ℝ) / (10 : ℝ) ^ h + 2 * Real.sqrt (12500 * (h : ℝ) ^ 2 / Real.logb 2 (M : ℝ)) := by
  have hint : ∫ x in (0 : ℝ)..1, x ^ p = 1 / ((p : ℝ) + 1) := by
    rw [integral_pow]; simp
  rw [← hint]
  have hrate := a303462Real_lipschitz_integral_rate (f := fun x => x ^ p) (L := (p : ℝ)) (B := 1)
    (Nat.cast_nonneg p) (by norm_num) (pow_lipschitz_unit p)
    (fun x hx => by rw [abs_of_nonneg (pow_nonneg hx.1 p)]; exact pow_le_one₀ hx.1 hx.2) hM hh
  rwa [mul_one] at hrate

/-- Every polynomial moment `(1/M) ∑_{n < M} {10^n · α_A303462}^p` converges to `1 / (p + 1)`. -/
theorem a303462Real_moments_tendsto (p : ℕ) :
    Filter.Tendsto
      (fun M : ℕ => (∑ n ∈ Finset.range M, (Int.fract ((10 : ℝ) ^ n * a303462Real)) ^ p) / (M : ℝ))
      Filter.atTop (nhds (1 / ((p : ℝ) + 1))) := by
  have hint : ∫ x in (0 : ℝ)..1, x ^ p = 1 / ((p : ℝ) + 1) := by
    rw [integral_pow]; simp
  rw [← hint]
  exact a303462Real_lipschitz_ergodic (f := fun x => x ^ p) (L := (p : ℝ)) (B := 1)
    (Nat.cast_nonneg p) (by norm_num) (pow_lipschitz_unit p)
    (fun x hx => by rw [abs_of_nonneg (pow_nonneg hx.1 p)]; exact pow_le_one₀ hx.1 hx.2)

/-- Every nonconstant rational affine image `p * a303462Real + q` (`p ≠ 0`) is irrational. -/
theorem a303462Real_rational_affine_irrational {p q : ℚ} (hp : p ≠ 0) :
    Irrational ((p : ℝ) * a303462Real + (q : ℝ)) :=
  (a303462Real_irrational.ratCast_mul hp).add_ratCast q

end
end Suffix303

#print axioms Suffix303.a303462Real_lipschitz_riemann_rate
#print axioms Suffix303.a303462Real_lipschitz_integral_rate
#print axioms Suffix303.a303462Real_lipschitz_ergodic
#print axioms Suffix303.a303462Real_weyl_cos_rate
#print axioms Suffix303.a303462Real_weyl_sin_rate
#print axioms Suffix303.a303462Real_weyl_exp_sum_rate
#print axioms Suffix303.a303462Real_weyl_exp_sum_tendsto_zero
#print axioms Suffix303.a303462Real_moments_rate
#print axioms Suffix303.a303462Real_moments_tendsto
#print axioms Suffix303.a303462Real_rational_affine_irrational
