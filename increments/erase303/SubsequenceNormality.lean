import KLMixing
/-!
# Arithmetic-Progression-Start Normality & Power-Base `10^h` Normality of OEIS A303462

Combines `KLMixing.joint_block_kl_bound` (`klDiv` of disjoint length-`h` blocks at lag `Δ ≥ h`)
with a second-moment (Chebyshev / van der Corput) block-average argument to prove
unconditionally that EVERY arithmetic progression of starting positions `y ≡ r (mod m)` in
the true greedy digit stream `D` of OEIS A303462 is base-10 normal:

* `apStartCount m r u Q`: number of `q < Q` such that `D[m * q + r .. m * q + r + h) = u`.
* `nonOverlapCount u Q := apStartCount h 0 u Q`: number of non-overlapping base-`10^h` digits
  `D[h * q .. h * (q + 1)) = u` among the first `Q` blocks.
* `apStart_explicit_error`: for EVERY `m ≥ 1`, `r < m`, `h ≥ 1`, `K ≥ 1`, `Q ≥ 1`,
  explicit quantitative error bound
  `|(apStartCount m r u Q : ℝ) / Q - 1 / 10^h| ≤
    2 * K * h / Q + √(2 * m * (1 / K + 6 * K * m * h / (m * Q + m) +
      6 * √(12500 * (K * m * h + h)^2 / log₂ (m * Q + m))))`.
* `ap_start_block_normality`: for EVERY modulus `m ≥ 1`, EVERY residue `r < m`, EVERY
  block length `h ≥ 1`, and EVERY decimal word `u : Fin h → Fin 10`,
  `apStartCount m r u Q / Q → 1 / 10^h` as `Q → ∞`.
* `power_base_normality`: for EVERY `h ≥ 1` and EVERY `h`-digit block `u : Fin h → Fin 10`,
  the non-overlapping base-`10^h` digit frequency `nonOverlapCount u Q / Q → 1 / 10^h`
  (unconditional normality of `0.D(0)D(1)D(2)...` in every power base `10^h`).
* `even_odd_start_normality`: both the even-start blocks `D[2q .. 2q + h)` and the odd-start
  blocks `D[2q + 1 .. 2q + 1 + h)` have asymptotic frequency `1 / 10^h`.
-/
open OMA.S_oeis_a303462 OMA.R_oeis_a303462_R1 Erasure
namespace Suffix303
noncomputable section
open scoped Classical

/-- Indicator `1_{D[y .. y + h) = u}` as a real number in `{0, 1}`. -/
def indBlock {h : ℕ} (u : Fin h → Fin 10) (y : ℕ) : ℝ :=
  if ∀ j : Fin h, D (y + j.val) = (u j).val then 1 else 0

theorem indBlock_nonneg {h : ℕ} (u : Fin h → Fin 10) (y : ℕ) : 0 ≤ indBlock u y := by
  unfold indBlock; split_ifs <;> norm_num

theorem indBlock_le_one {h : ℕ} (u : Fin h → Fin 10) (y : ℕ) : indBlock u y ≤ 1 := by
  unfold indBlock; split_ifs <;> norm_num

theorem abs_indBlock_le_one {h : ℕ} (u : Fin h → Fin 10) (y : ℕ) : |indBlock u y| ≤ 1 := by
  rw [abs_of_nonneg (indBlock_nonneg u y)]; exact indBlock_le_one u y

/-- Number of `q < Q` such that `D[m * q + r .. m * q + r + h) = u`. -/
def apStartCount (m r : ℕ) {h : ℕ} (u : Fin h → Fin 10) (Q : ℕ) : ℕ :=
  ((Finset.range Q).filter fun q => ∀ j : Fin h, D (m * q + r + j.val) = (u j).val).card

/-- Number of non-overlapping base-`10^h` digits `D[h * q .. h * (q + 1)) = u` for `q < Q`. -/
def nonOverlapCount {h : ℕ} (u : Fin h → Fin 10) (Q : ℕ) : ℕ :=
  apStartCount h 0 u Q

/-- `K`-term step-`step` Cesàro average of `indBlock u` starting at `y`. -/
def shiftedAvg (step K : ℕ) {h : ℕ} (u : Fin h → Fin 10) (y : ℕ) : ℝ :=
  (∑ j ∈ Finset.range K, indBlock u (y + j * step)) / (K : ℝ)

/-! ## 1. Elementary shift-boundary bound -/

private theorem sum_shift_diff_le (M s : ℕ) (f : ℕ → ℝ) (hf : ∀ y, |f y| ≤ 1) :
    |(∑ y ∈ Finset.range M, f (y + s)) - (∑ y ∈ Finset.range M, f y)| ≤ 2 * (s : ℝ) := by
  by_cases hMs : M ≤ s
  · have h1 : |∑ y ∈ Finset.range M, f (y + s)| ≤ (M : ℝ) :=
      (Finset.abs_sum_le_sum_abs _ _).trans
        ((Finset.sum_le_sum fun y _ => hf (y + s)).trans (by simp))
    have h2 : |∑ y ∈ Finset.range M, f y| ≤ (M : ℝ) :=
      (Finset.abs_sum_le_sum_abs _ _).trans
        ((Finset.sum_le_sum fun y _ => hf y).trans (by simp))
    have hMsR : (M : ℝ) ≤ (s : ℝ) := by exact_mod_cast hMs
    calc |(∑ y ∈ Finset.range M, f (y + s)) - (∑ y ∈ Finset.range M, f y)|
        ≤ |∑ y ∈ Finset.range M, f (y + s)| + |∑ y ∈ Finset.range M, f y| := abs_sub _ _
      _ ≤ (M : ℝ) + (M : ℝ) := add_le_add h1 h2
      _ ≤ 2 * (s : ℝ) := by linarith
  · have hsM : s ≤ M := by omega
    have hshift : ∑ y ∈ Finset.range M, f (y + s) = ∑ z ∈ Finset.Ico s (M + s), f z := by
      rw [← Nat.Ico_zero_eq_range]
      have h := Finset.sum_Ico_add' (f := f) 0 M s
      simpa only [zero_add] using h
    have horig : ∑ y ∈ Finset.range M, f y = ∑ z ∈ Finset.Ico 0 M, f z := by
      rw [Nat.Ico_zero_eq_range]
    rw [hshift, horig,
      ← Finset.sum_Ico_consecutive f hsM (Nat.le_add_right M s),
      ← Finset.sum_Ico_consecutive f (Nat.zero_le s) hsM]
    have hcancel :
        (∑ z ∈ Finset.Ico s M, f z + ∑ z ∈ Finset.Ico M (M + s), f z) -
        (∑ z ∈ Finset.Ico 0 s, f z + ∑ z ∈ Finset.Ico s M, f z) =
        (∑ z ∈ Finset.Ico M (M + s), f z) - (∑ z ∈ Finset.Ico 0 s, f z) := by ring
    rw [hcancel]
    have h1 : |∑ z ∈ Finset.Ico M (M + s), f z| ≤ (s : ℝ) :=
      (Finset.abs_sum_le_sum_abs _ _).trans
        ((Finset.sum_le_sum fun z _ => hf z).trans (by simp))
    have h2 : |∑ z ∈ Finset.Ico 0 s, f z| ≤ (s : ℝ) :=
      (Finset.abs_sum_le_sum_abs _ _).trans
        ((Finset.sum_le_sum fun z _ => hf z).trans (by simp))
    calc |(∑ z ∈ Finset.Ico M (M + s), f z) - (∑ z ∈ Finset.Ico 0 s, f z)|
        ≤ |∑ z ∈ Finset.Ico M (M + s), f z| + |∑ z ∈ Finset.Ico 0 s, f z| := abs_sub _ _
      _ ≤ (s : ℝ) + (s : ℝ) := add_le_add h1 h2
      _ = 2 * (s : ℝ) := by ring

private theorem apStart_vs_shiftedAvg_le {m r h K Q : ℕ} (hK : 1 ≤ K) (hQ : 1 ≤ Q)
    (u : Fin h → Fin 10) :
    |((∑ q ∈ Finset.range Q, shiftedAvg (m * h) K u (m * q + r)) / (Q : ℝ)) -
      (apStartCount m r u Q : ℝ) / (Q : ℝ)| ≤ 2 * ((K * h : ℕ) : ℝ) / (Q : ℝ) := by
  have hKpos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK
  have hQpos : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast hQ
  have hcount : (apStartCount m r u Q : ℝ) = ∑ q ∈ Finset.range Q, indBlock u (m * q + r) := by
    unfold apStartCount indBlock
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  have hsum_avg : ∑ q ∈ Finset.range Q, shiftedAvg (m * h) K u (m * q + r) =
      (∑ j ∈ Finset.range K, ∑ q ∈ Finset.range Q, indBlock u (m * (q + j * h) + r)) / (K : ℝ) := by
    unfold shiftedAvg
    rw [← Finset.sum_div, Finset.sum_comm]
    apply congrArg (· / (K : ℝ))
    apply Finset.sum_congr rfl; intro j _
    apply Finset.sum_congr rfl; intro q _
    exact congrArg (indBlock u) (by ring)
  have hdiff_num :
      (∑ q ∈ Finset.range Q, shiftedAvg (m * h) K u (m * q + r)) - (apStartCount m r u Q : ℝ) =
      (∑ j ∈ Finset.range K,
        ((∑ q ∈ Finset.range Q, indBlock u (m * (q + j * h) + r)) -
         (∑ q ∈ Finset.range Q, indBlock u (m * q + r)))) / (K : ℝ) := by
    rw [hsum_avg, hcount, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    field_simp [hKpos.ne']
  rw [← sub_div, abs_div, abs_of_pos hQpos]
  apply div_le_div_of_nonneg_right _ hQpos.le
  rw [hdiff_num, abs_div, abs_of_pos hKpos]
  have hle : |∑ j ∈ Finset.range K,
      ((∑ q ∈ Finset.range Q, indBlock u (m * (q + j * h) + r)) -
       (∑ q ∈ Finset.range Q, indBlock u (m * q + r)))| ≤
      ∑ j ∈ Finset.range K, 2 * ((K * h : ℕ) : ℝ) := by
    calc |∑ j ∈ Finset.range K, _|
        ≤ ∑ j ∈ Finset.range K,
            |(∑ q ∈ Finset.range Q, indBlock u (m * (q + j * h) + r)) -
             (∑ q ∈ Finset.range Q, indBlock u (m * q + r))| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j ∈ Finset.range K, 2 * ((K * h : ℕ) : ℝ) := by
          apply Finset.sum_le_sum; intro j hj
          have hj_lt : j < K := Finset.mem_range.mp hj
          have h1 := sum_shift_diff_le Q (j * h) (fun q => indBlock u (m * q + r))
            (fun q => abs_indBlock_le_one u _)
          have h2 : ((j * h : ℕ) : ℝ) ≤ ((K * h : ℕ) : ℝ) := by
            exact_mod_cast Nat.mul_le_mul_right h hj_lt.le
          linarith
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hle
  rw [div_le_iff₀ hKpos]
  linarith

/-! ## 2. Single-block and pair-correlation bounds from `KLMixing` -/

private theorem single_block_err {M h : ℕ} (hM : 2 ≤ M) (hh : 1 ≤ h) (u : Fin h → Fin 10) :
    |(∑ y ∈ Finset.range M, indBlock u y) / (M : ℝ) - 1 / (10 : ℝ) ^ h| ≤
      2 * Real.sqrt (12500 * (h : ℝ) ^ 2 / Real.logb 2 (M : ℝ)) := by
  have heq : (∑ y ∈ Finset.range M, indBlock u y) / (M : ℝ) = empLaw M h u := by
    unfold indBlock empLaw
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  have hunif : (unifLaw u : ℝ) = 1 / (10 : ℝ) ^ h := by
    unfold unifLaw; simp [Fintype.card_fin]
  rw [heq, ← hunif]
  have hdiff : |empLaw M h u - unifLaw u| ≤ 2 * tvDist (empLaw M h) unifLaw := by
    unfold tvDist
    have hs := Finset.single_le_sum (f := fun w => |empLaw M h w - unifLaw w|)
      (fun w _ => abs_nonneg _) (Finset.mem_univ u)
    linarith
  have hpinsk := pinsker_ineq (empLaw M h) unifLaw (empLaw_nonneg M h)
    (fun _ => by unfold unifLaw; positivity) (sum_empLaw (by omega) h) (by unfold unifLaw; simp)
  have hkl : klDiv (empLaw M h) unifLaw ≤ 25000 * (h : ℝ) ^ 2 / Real.logb 2 (M : ℝ) :=
    kl_bound hM hh
  have hdiv : klDiv (empLaw M h) unifLaw / 2 ≤ 12500 * (h : ℝ) ^ 2 / Real.logb 2 (M : ℝ) := by
    have : (25000 * (h : ℝ) ^ 2 / Real.logb 2 (M : ℝ)) / 2 =
        12500 * (h : ℝ) ^ 2 / Real.logb 2 (M : ℝ) := by ring
    linarith
  have hsq := Real.sqrt_le_sqrt hdiv
  linarith

private theorem pair_block_err {M h Δ : ℕ} (hM : 2 ≤ M) (hh : 1 ≤ h) (hΔ : h ≤ Δ)
    (u : Fin h → Fin 10) :
    |(∑ y ∈ Finset.range M, indBlock u y * indBlock u (y + Δ)) / (M : ℝ) -
      (1 / (10 : ℝ) ^ h) ^ 2| ≤
      2 * Real.sqrt (12500 * ((Δ + h : ℕ) : ℝ) ^ 2 / Real.logb 2 (M : ℝ)) := by
  have heq : (∑ y ∈ Finset.range M, indBlock u y * indBlock u (y + Δ)) / (M : ℝ) =
      jointBlockLaw M h Δ (u, u) := by
    unfold indBlock jointBlockLaw
    congr 1
    have hterm : ∀ y ∈ Finset.range M,
        (if ∀ j : Fin h, D (y + j.val) = (u j).val then (1 : ℝ) else 0) *
        (if ∀ j : Fin h, D (y + Δ + j.val) = (u j).val then (1 : ℝ) else 0) =
        if (∀ j : Fin h, D (y + j.val) = (u j).val) ∧
           (∀ j : Fin h, D (y + Δ + j.val) = (u j).val) then 1 else 0 := fun y _ => by
      by_cases h1 : ∀ j : Fin h, D (y + j.val) = (u j).val <;>
        by_cases h2 : ∀ j : Fin h, D (y + Δ + j.val) = (u j).val <;>
        simp [h1, h2]
    rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  have hunif : (unifLaw (u, u) : ℝ) = (1 / (10 : ℝ) ^ h) ^ 2 := by
    unfold unifLaw
    simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Nat.cast_mul,
      Nat.cast_pow, Nat.cast_ofNat]
    ring
  rw [heq, ← hunif]
  have hP_nn : ∀ p, 0 ≤ jointBlockLaw M h Δ p := fun p => by
    rw [jointBlockLaw_eq_coord hΔ]; exact coordEmpLaw_nonneg M _ _
  have hsumP : ∑ p, jointBlockLaw M h Δ p = 1 := by
    have h1 : ∑ p, jointBlockLaw M h Δ p =
        ∑ w : Fin (2 * h) → Fin 10, coordEmpLaw M (twoBlockIdx hΔ) w := by
      rw [← Equiv.sum_comp (splitBlockEquiv h)]
      apply Finset.sum_congr rfl; intro w _
      rw [jointBlockLaw_eq_coord hΔ, Equiv.symm_apply_apply]
    rw [h1]; exact sum_coordEmpLaw (by omega) _
  have hdiff : |jointBlockLaw M h Δ (u, u) - unifLaw (u, u)| ≤
      2 * tvDist (jointBlockLaw M h Δ) unifLaw := by
    unfold tvDist
    have hs := Finset.single_le_sum (f := fun p => |jointBlockLaw M h Δ p - unifLaw p|)
      (fun p _ => abs_nonneg _) (Finset.mem_univ (u, u))
    linarith
  have hpinsk := pinsker_ineq (jointBlockLaw M h Δ) unifLaw hP_nn
    (fun _ => by unfold unifLaw; positivity) hsumP (by unfold unifLaw; simp; field_simp)
  have hkl := joint_block_kl_bound hM hh hΔ
  have hdiv : klDiv (jointBlockLaw M h Δ) unifLaw / 2 ≤
      12500 * ((Δ + h : ℕ) : ℝ) ^ 2 / Real.logb 2 (M : ℝ) := by
    have : (25000 * ((Δ + h : ℕ) : ℝ) ^ 2 / Real.logb 2 (M : ℝ)) / 2 =
        12500 * ((Δ + h : ℕ) : ℝ) ^ 2 / Real.logb 2 (M : ℝ) := by ring
    linarith
  have hsq := Real.sqrt_le_sqrt hdiv
  linarith

/-! ## 3. Second-moment bound over all starting positions `y < M` -/

private theorem second_moment_all_y {M h step K : ℕ} (hM : 2 ≤ M) (hh : 1 ≤ h)
    (hstep : h ≤ step) (hK : 1 ≤ K) (u : Fin h → Fin 10) :
    (∑ y ∈ Finset.range M, (shiftedAvg step K u y - 1 / (10 : ℝ) ^ h) ^ 2) / (M : ℝ) ≤
      1 / (K : ℝ) +
      6 * ((K * step : ℕ) : ℝ) / (M : ℝ) +
      6 * Real.sqrt (12500 * ((K * step + h : ℕ) : ℝ) ^ 2 / Real.logb 2 (M : ℝ)) := by
  let p : ℝ := 1 / (10 : ℝ) ^ h
  have hp0 : 0 ≤ p := by dsimp [p]; positivity
  have hp1 : p ≤ 1 := by
    dsimp [p]
    have h1 : (1 : ℝ) ≤ (10 : ℝ) ^ h := one_le_pow₀ (by norm_num)
    exact div_le_one_of_le₀ h1 (by positivity)
  have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
  have hKpos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK
  have hlog_pos : 0 < Real.logb 2 (M : ℝ) := by
    have h2M : (2 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
    have := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by norm_num) h2M
    rw [Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)] at this
    linarith
  -- Expand `(shiftedAvg - p)^2 = (∑_{i, j < K} (X_{y+i*step} - p)(X_{y+j*step} - p)) / K^2`.
  have hexpand : ∀ y : ℕ, (shiftedAvg step K u y - p) ^ 2 =
      (∑ i ∈ Finset.range K, ∑ j ∈ Finset.range K,
        (indBlock u (y + i * step) - p) * (indBlock u (y + j * step) - p)) / (K : ℝ) ^ 2 := by
    intro y
    have hdiff : shiftedAvg step K u y - p =
        (∑ i ∈ Finset.range K, (indBlock u (y + i * step) - p)) / (K : ℝ) := by
      unfold shiftedAvg
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      field_simp [hKpos.ne']
    rw [hdiff, div_pow, sq (∑ i ∈ Finset.range K, (indBlock u (y + i * step) - p)),
      Finset.sum_mul_sum]
  have hswap :
      (∑ y ∈ Finset.range M, (shiftedAvg step K u y - p) ^ 2) / (M : ℝ) =
      (∑ i ∈ Finset.range K, ∑ j ∈ Finset.range K,
        (∑ y ∈ Finset.range M,
          (indBlock u (y + i * step) - p) * (indBlock u (y + j * step) - p)) / (M : ℝ)) /
      (K : ℝ) ^ 2 := by
    rw [Finset.sum_congr rfl (fun y _ => hexpand y), ← Finset.sum_div, div_right_comm]
    congr 1
    rw [Finset.sum_comm]
    have h1 : ∀ i ∈ Finset.range K,
        (∑ y ∈ Finset.range M, ∑ j ∈ Finset.range K,
          (indBlock u (y + i * step) - p) * (indBlock u (y + j * step) - p)) / (M : ℝ) =
        ∑ j ∈ Finset.range K,
          (∑ y ∈ Finset.range M,
            (indBlock u (y + i * step) - p) * (indBlock u (y + j * step) - p)) / (M : ℝ) := by
      intro i _
      rw [Finset.sum_comm, Finset.sum_div]
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl h1
  rw [hswap]
  -- Bound each pair `(i, j) ∈ range K × range K`.
  let E := 6 * ((K * step : ℕ) : ℝ) / (M : ℝ) +
      6 * Real.sqrt (12500 * ((K * step + h : ℕ) : ℝ) ^ 2 / Real.logb 2 (M : ℝ))
  have hpair_bd : ∀ i ∈ Finset.range K, ∀ j ∈ Finset.range K,
      (∑ y ∈ Finset.range M,
        (indBlock u (y + i * step) - p) * (indBlock u (y + j * step) - p)) / (M : ℝ) ≤
      if i = j then 1 else E := by
    intro i hi j hj
    have hiK : i < K := Finset.mem_range.mp hi
    have hjK : j < K := Finset.mem_range.mp hj
    by_cases hij : i = j
    · rw [if_pos hij]
      have hterm : ∀ y ∈ Finset.range M,
          (indBlock u (y + i * step) - p) * (indBlock u (y + j * step) - p) ≤ 1 := fun y _ => by
        subst hij
        have h0 := indBlock_nonneg u (y + i * step)
        have h1 := indBlock_le_one u (y + i * step)
        nlinarith
      calc (∑ y ∈ Finset.range M, _) / (M : ℝ)
          ≤ (∑ _y ∈ Finset.range M, (1 : ℝ)) / (M : ℝ) :=
            div_le_div_of_nonneg_right (Finset.sum_le_sum hterm) hMpos.le
        _ = 1 := by simp [div_self hMpos.ne']
    · rw [if_neg hij]
      -- Symmetric reduction to `a < b`:
      have hcov_ordered : ∀ a b : ℕ, a < b → b < K →
          |(∑ y ∈ Finset.range M,
            (indBlock u (y + a * step) - p) * (indBlock u (y + b * step) - p)) / (M : ℝ)| ≤ E := by
        intro a b hab hbK
        let Δ := (b - a) * step
        have hΔ_ge : h ≤ Δ := by
          dsimp [Δ]
          calc h ≤ step := hstep
            _ = 1 * step := (one_mul step).symm
            _ ≤ (b - a) * step := Nat.mul_le_mul_right step (by omega)
        have hΔ_le : Δ + h ≤ K * step + h := by
          dsimp [Δ]; exact Nat.add_le_add_right (Nat.mul_le_mul_right step (by omega)) h
        have ha_le : a * step ≤ K * step := Nat.mul_le_mul_right step (by omega)
        have hb_le : b * step ≤ K * step := Nat.mul_le_mul_right step hbK.le
        -- Algebraic split: `(X_a - p)(X_b - p) = (X_a X_b - p^2) - p (X_a - p) - p (X_b - p)`.
        have hsplit :
            (∑ y ∈ Finset.range M,
              (indBlock u (y + a * step) - p) * (indBlock u (y + b * step) - p)) / (M : ℝ) =
            ((∑ y ∈ Finset.range M, indBlock u (y + a * step) * indBlock u (y + b * step)) / (M : ℝ) - p ^ 2) -
            p * ((∑ y ∈ Finset.range M, indBlock u (y + a * step)) / (M : ℝ) - p) -
            p * ((∑ y ∈ Finset.range M, indBlock u (y + b * step)) / (M : ℝ) - p) := by
          have hsum_id : ∑ y ∈ Finset.range M,
              (indBlock u (y + a * step) - p) * (indBlock u (y + b * step) - p) =
              (∑ y ∈ Finset.range M, indBlock u (y + a * step) * indBlock u (y + b * step)) -
              p * (∑ y ∈ Finset.range M, indBlock u (y + a * step)) -
              p * (∑ y ∈ Finset.range M, indBlock u (y + b * step)) + (M : ℝ) * p ^ 2 := by
            have h1 : ∀ y, (indBlock u (y + a * step) - p) * (indBlock u (y + b * step) - p) =
                indBlock u (y + a * step) * indBlock u (y + b * step) -
                p * indBlock u (y + a * step) - p * indBlock u (y + b * step) + p ^ 2 := fun _ => by ring
            simp only [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
              Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          rw [hsum_id]; field_simp [hMpos.ne']; ring
        have hshift_single (c : ℕ) (hc : c * step ≤ K * step) :
            |(∑ y ∈ Finset.range M, indBlock u (y + c * step)) / (M : ℝ) - p| ≤
              2 * ((K * step : ℕ) : ℝ) / (M : ℝ) +
              2 * Real.sqrt (12500 * ((K * step + h : ℕ) : ℝ) ^ 2 / Real.logb 2 (M : ℝ)) := by
          have hs := sum_shift_diff_le M (c * step) (indBlock u) (abs_indBlock_le_one u)
          have h1 := single_block_err hM hh u
          have hcR : ((c * step : ℕ) : ℝ) ≤ ((K * step : ℕ) : ℝ) := by exact_mod_cast hc
          have hsq_mono : Real.sqrt (12500 * (h : ℝ) ^ 2 / Real.logb 2 (M : ℝ)) ≤
              Real.sqrt (12500 * ((K * step + h : ℕ) : ℝ) ^ 2 / Real.logb 2 (M : ℝ)) := by
            apply Real.sqrt_le_sqrt
            apply div_le_div_of_nonneg_right _ hlog_pos.le
            have hle : (h : ℝ) ≤ ((K * step + h : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_left h (K * step)
            nlinarith
          have htri : |(∑ y ∈ Finset.range M, indBlock u (y + c * step)) / (M : ℝ) - p| ≤
              |((∑ y ∈ Finset.range M, indBlock u (y + c * step)) -
                (∑ y ∈ Finset.range M, indBlock u y)) / (M : ℝ)| +
              |(∑ y ∈ Finset.range M, indBlock u y) / (M : ℝ) - p| := by
            have heq : (∑ y ∈ Finset.range M, indBlock u (y + c * step)) / (M : ℝ) - p =
                ((∑ y ∈ Finset.range M, indBlock u (y + c * step)) -
                  (∑ y ∈ Finset.range M, indBlock u y)) / (M : ℝ) +
                ((∑ y ∈ Finset.range M, indBlock u y) / (M : ℝ) - p) := by ring
            rw [heq]; exact abs_add_le _ _
          rw [abs_div, abs_of_pos hMpos] at htri
          have hs_div : |(∑ y ∈ Finset.range M, indBlock u (y + c * step)) -
              (∑ y ∈ Finset.range M, indBlock u y)| / (M : ℝ) ≤
              2 * ((K * step : ℕ) : ℝ) / (M : ℝ) :=
            div_le_div_of_nonneg_right (hs.trans (by linarith)) hMpos.le
          linarith
        have hshift_pair :
            |(∑ y ∈ Finset.range M, indBlock u (y + a * step) * indBlock u (y + b * step)) / (M : ℝ) - p ^ 2| ≤
              2 * ((K * step : ℕ) : ℝ) / (M : ℝ) +
              2 * Real.sqrt (12500 * ((K * step + h : ℕ) : ℝ) ^ 2 / Real.logb 2 (M : ℝ)) := by
          have heq_f : ∀ y, indBlock u (y + a * step) * indBlock u (y + b * step) =
              indBlock u (y + a * step) * indBlock u ((y + a * step) + Δ) := fun y => by
            congr 2; dsimp [Δ]
            have : a * step + (b - a) * step = b * step := by
              rw [← Nat.add_mul, Nat.add_sub_cancel' hab.le]
            omega
          have hfab : ∀ y, |indBlock u y * indBlock u (y + Δ)| ≤ 1 := fun y => by
            rw [abs_mul]
            exact mul_le_one₀ (abs_indBlock_le_one u y) (abs_nonneg _) (abs_indBlock_le_one u _)
          have hs := sum_shift_diff_le M (a * step) (fun y => indBlock u y * indBlock u (y + Δ)) hfab
          have h1 := pair_block_err hM hh hΔ_ge u
          have haR : ((a * step : ℕ) : ℝ) ≤ ((K * step : ℕ) : ℝ) := by exact_mod_cast ha_le
          have hsq_mono : Real.sqrt (12500 * ((Δ + h : ℕ) : ℝ) ^ 2 / Real.logb 2 (M : ℝ)) ≤
              Real.sqrt (12500 * ((K * step + h : ℕ) : ℝ) ^ 2 / Real.logb 2 (M : ℝ)) := by
            apply Real.sqrt_le_sqrt
            apply div_le_div_of_nonneg_right _ hlog_pos.le
            have hle : ((Δ + h : ℕ) : ℝ) ≤ ((K * step + h : ℕ) : ℝ) := by exact_mod_cast hΔ_le
            have hnn : (0 : ℝ) ≤ ((Δ + h : ℕ) : ℝ) := by positivity
            nlinarith
          rw [Finset.sum_congr rfl (fun y _ => heq_f y)]
          have htri : |(∑ y ∈ Finset.range M, indBlock u (y + a * step) * indBlock u (y + a * step + Δ)) / (M : ℝ) - p ^ 2| ≤
              |((∑ y ∈ Finset.range M, indBlock u (y + a * step) * indBlock u (y + a * step + Δ)) -
                (∑ y ∈ Finset.range M, indBlock u y * indBlock u (y + Δ))) / (M : ℝ)| +
              |(∑ y ∈ Finset.range M, indBlock u y * indBlock u (y + Δ)) / (M : ℝ) - p ^ 2| := by
            have heq : (∑ y ∈ Finset.range M, indBlock u (y + a * step) * indBlock u (y + a * step + Δ)) / (M : ℝ) - p ^ 2 =
                ((∑ y ∈ Finset.range M, indBlock u (y + a * step) * indBlock u (y + a * step + Δ)) -
                  (∑ y ∈ Finset.range M, indBlock u y * indBlock u (y + Δ))) / (M : ℝ) +
                ((∑ y ∈ Finset.range M, indBlock u y * indBlock u (y + Δ)) / (M : ℝ) - p ^ 2) := by ring
            rw [heq]; exact abs_add_le _ _
          rw [abs_div, abs_of_pos hMpos] at htri
          have hs_div : |(∑ y ∈ Finset.range M, indBlock u (y + a * step) * indBlock u (y + a * step + Δ)) -
              (∑ y ∈ Finset.range M, indBlock u y * indBlock u (y + Δ))| / (M : ℝ) ≤
              2 * ((K * step : ℕ) : ℝ) / (M : ℝ) :=
            div_le_div_of_nonneg_right (hs.trans (by linarith)) hMpos.le
          linarith
        have ha_err := hshift_single a ha_le
        have hb_err := hshift_single b hb_le
        rw [hsplit]
        have htri1 := abs_sub
          (((∑ y ∈ Finset.range M, indBlock u (y + a * step) * indBlock u (y + b * step)) / (M : ℝ) - p ^ 2) -
            p * ((∑ y ∈ Finset.range M, indBlock u (y + a * step)) / (M : ℝ) - p))
          (p * ((∑ y ∈ Finset.range M, indBlock u (y + b * step)) / (M : ℝ) - p))
        have htri2 := abs_sub
          ((∑ y ∈ Finset.range M, indBlock u (y + a * step) * indBlock u (y + b * step)) / (M : ℝ) - p ^ 2)
          (p * ((∑ y ∈ Finset.range M, indBlock u (y + a * step)) / (M : ℝ) - p))
        have hpa : |p * ((∑ y ∈ Finset.range M, indBlock u (y + a * step)) / (M : ℝ) - p)| ≤
            |(∑ y ∈ Finset.range M, indBlock u (y + a * step)) / (M : ℝ) - p| := by
          rw [abs_mul, abs_of_nonneg hp0]
          exact mul_le_of_le_one_left (abs_nonneg _) hp1
        have hpb : |p * ((∑ y ∈ Finset.range M, indBlock u (y + b * step)) / (M : ℝ) - p)| ≤
            |(∑ y ∈ Finset.range M, indBlock u (y + b * step)) / (M : ℝ) - p| := by
          rw [abs_mul, abs_of_nonneg hp0]
          exact mul_le_of_le_one_left (abs_nonneg _) hp1
        have hadd : (2 * ((K * step : ℕ) : ℝ) / (M : ℝ) + 2 * Real.sqrt (12500 * ((K * step + h : ℕ) : ℝ) ^ 2 / Real.logb 2 (M : ℝ))) +
            (2 * ((K * step : ℕ) : ℝ) / (M : ℝ) + 2 * Real.sqrt (12500 * ((K * step + h : ℕ) : ℝ) ^ 2 / Real.logb 2 (M : ℝ))) +
            (2 * ((K * step : ℕ) : ℝ) / (M : ℝ) + 2 * Real.sqrt (12500 * ((K * step + h : ℕ) : ℝ) ^ 2 / Real.logb 2 (M : ℝ))) = E := by
          dsimp only [E]; ring
        linarith
      rcases lt_or_gt_of_ne hij with hlt | hgt
      · exact (le_abs_self _).trans (hcov_ordered i j hlt hjK)
      · have hcomm : ∀ y, (indBlock u (y + i * step) - p) * (indBlock u (y + j * step) - p) =
            (indBlock u (y + j * step) - p) * (indBlock u (y + i * step) - p) := fun _ => mul_comm _ _
        rw [Finset.sum_congr rfl (fun y _ => hcomm y)]
        exact (le_abs_self _).trans (hcov_ordered j i hgt hiK)
  have hsum_bd :
      (∑ i ∈ Finset.range K, ∑ j ∈ Finset.range K,
        (∑ y ∈ Finset.range M,
          (indBlock u (y + i * step) - p) * (indBlock u (y + j * step) - p)) / (M : ℝ)) ≤
      (K : ℝ) + (K : ℝ) ^ 2 * E := by
    have hE_nn : 0 ≤ E := by dsimp [E]; positivity
    have hstep1 : ∀ i ∈ Finset.range K,
        (∑ j ∈ Finset.range K,
          (∑ y ∈ Finset.range M,
            (indBlock u (y + i * step) - p) * (indBlock u (y + j * step) - p)) / (M : ℝ)) ≤
        1 + (K : ℝ) * E := by
      intro i hi
      calc ∑ j ∈ Finset.range K, _
          ≤ ∑ j ∈ Finset.range K, (if i = j then (1 : ℝ) else E) :=
            Finset.sum_le_sum fun j hj => hpair_bd i hi j hj
        _ ≤ ∑ j ∈ Finset.range K, ((if i = j then (1 : ℝ) else 0) + E) := by
            apply Finset.sum_le_sum; intro j _; split_ifs <;> linarith
        _ = (∑ j ∈ Finset.range K, if i = j then (1 : ℝ) else 0) + (K : ℝ) * E := by
            rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        _ = 1 + (K : ℝ) * E := by simp [hi]
    calc ∑ i ∈ Finset.range K, _
        ≤ ∑ _i ∈ Finset.range K, (1 + (K : ℝ) * E) := Finset.sum_le_sum hstep1
      _ = (K : ℝ) + (K : ℝ) ^ 2 * E := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
  calc (∑ i ∈ Finset.range K, ∑ j ∈ Finset.range K, _) / (K : ℝ) ^ 2
      ≤ ((K : ℝ) + (K : ℝ) ^ 2 * E) / (K : ℝ) ^ 2 :=
        div_le_div_of_nonneg_right hsum_bd (sq_nonneg _)
    _ = 1 / (K : ℝ) + E := by field_simp [hKpos.ne']
    _ = 1 / (K : ℝ) + 6 * ((K * step : ℕ) : ℝ) / (M : ℝ) +
          6 * Real.sqrt (12500 * ((K * step + h : ℕ) : ℝ) ^ 2 / Real.logb 2 (M : ℝ)) := by
        dsimp only [E]; ring

/-! ## 4. Main Theorems: Explicit AP-Start Error, AP-Start Normality, and Power-Base Normality -/

/-- Explicit finite-`Q` quantitative error bound for the frequency of any `h`-digit block `u`
along ANY arithmetic progression of starting positions `m * q + r` (`q < Q`, `m ≥ 1`, `r < m`). -/
theorem apStart_explicit_error {m r h K Q : ℕ} (hm : 1 ≤ m) (hr : r < m) (hh : 1 ≤ h)
    (hK : 1 ≤ K) (hQ : 1 ≤ Q) (u : Fin h → Fin 10) :
    |(apStartCount m r u Q : ℝ) / (Q : ℝ) - 1 / (10 : ℝ) ^ h| ≤
      2 * ((K * h : ℕ) : ℝ) / (Q : ℝ) +
      Real.sqrt (2 * (m : ℝ) * (1 / (K : ℝ) +
        6 * ((K * (m * h) : ℕ) : ℝ) / ((m * Q + m : ℕ) : ℝ) +
        6 * Real.sqrt (12500 * ((K * (m * h) + h : ℕ) : ℝ) ^ 2 /
          Real.logb 2 ((m * Q + m : ℕ) : ℝ)))) := by
  let M := m * Q + m
  have hM2 : 2 ≤ M := by
    dsimp [M]; have : 1 ≤ m * Q := Nat.mul_pos hm hQ; omega
  have hstep : h ≤ m * h := Nat.le_mul_of_pos_left h hm
  have hQpos : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast hQ
  have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
  let p : ℝ := 1 / (10 : ℝ) ^ h
  -- Embed `{m * q + r | q < Q}` injectively into `Finset.range M`.
  have hsub_sum :
      ∑ q ∈ Finset.range Q, (shiftedAvg (m * h) K u (m * q + r) - p) ^ 2 ≤
      ∑ y ∈ Finset.range M, (shiftedAvg (m * h) K u y - p) ^ 2 := by
    let img := (Finset.range Q).image fun q => m * q + r
    have hinj : Set.InjOn (fun q => m * q + r) (Finset.range Q) := fun q₁ _ q₂ _ heq => by
      dsimp only at heq
      have hmul : m * q₁ = m * q₂ := by omega
      exact Nat.eq_of_mul_eq_mul_left hm hmul
    have hsub : img ⊆ Finset.range M := by
      intro y hy
      obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hy
      have hqQ : q < Q := Finset.mem_range.mp hq
      refine Finset.mem_range.mpr ?_
      have h1 : m * q + m ≤ m * Q := by
        have : q + 1 ≤ Q := by omega
        calc m * q + m = m * (q + 1) := by ring
          _ ≤ m * Q := Nat.mul_le_mul_left m this
      dsimp [M]; omega
    calc ∑ q ∈ Finset.range Q, (shiftedAvg (m * h) K u (m * q + r) - p) ^ 2
        = ∑ y ∈ img, (shiftedAvg (m * h) K u y - p) ^ 2 := by
          dsimp only [img]
          exact (Finset.sum_image (f := fun y => (shiftedAvg (m * h) K u y - p) ^ 2)
            (fun q₁ h1 q₂ h2 h => hinj h1 h2 h)).symm
      _ ≤ ∑ y ∈ Finset.range M, (shiftedAvg (m * h) K u y - p) ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => sq_nonneg _)
  -- Cauchy-Schwarz: `|(1/Q) ∑_{q < Q} (S_K - p)| ≤ √((1/Q) ∑_{q < Q} (S_K - p)^2)`.
  have hcs : |((∑ q ∈ Finset.range Q, shiftedAvg (m * h) K u (m * q + r)) / (Q : ℝ)) - p| ≤
      Real.sqrt ((∑ q ∈ Finset.range Q, (shiftedAvg (m * h) K u (m * q + r) - p) ^ 2) / (Q : ℝ)) := by
    have hdiff : ((∑ q ∈ Finset.range Q, shiftedAvg (m * h) K u (m * q + r)) / (Q : ℝ)) - p =
        (∑ q ∈ Finset.range Q, (shiftedAvg (m * h) K u (m * q + r) - p)) / (Q : ℝ) := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      field_simp [hQpos.ne']
    rw [hdiff]
    have hsq : (∑ q ∈ Finset.range Q, (shiftedAvg (m * h) K u (m * q + r) - p)) ^ 2 ≤
        (Q : ℝ) * ∑ q ∈ Finset.range Q, (shiftedAvg (m * h) K u (m * q + r) - p) ^ 2 := by
      let f : ℕ → ℝ := fun q => shiftedAvg (m * h) K u (m * q + r) - p
      have hnn : (0 : ℝ) ≤ ∑ a ∈ Finset.range Q, ∑ b ∈ Finset.range Q, (f a - f b) ^ 2 :=
        Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
      have hexp : ∑ a ∈ Finset.range Q, ∑ b ∈ Finset.range Q, (f a - f b) ^ 2 =
          2 * (Q : ℝ) * (∑ a ∈ Finset.range Q, (f a) ^ 2) - 2 * (∑ a ∈ Finset.range Q, f a) ^ 2 := by
        have h1 : ∀ a ∈ Finset.range Q,
            ∑ b ∈ Finset.range Q, (f a - f b) ^ 2 =
              (Q : ℝ) * (f a) ^ 2 - 2 * f a * (∑ b ∈ Finset.range Q, f b) +
              ∑ b ∈ Finset.range Q, (f b) ^ 2 := fun a _ => by
          have hsub : ∀ b ∈ Finset.range Q, (f a - f b) ^ 2 = (f a) ^ 2 - 2 * f a * f b + (f b) ^ 2 :=
            fun b _ => by ring
          rw [Finset.sum_congr rfl hsub, Finset.sum_add_distrib, Finset.sum_sub_distrib,
            Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← Finset.mul_sum]
        rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, Finset.sum_sub_distrib,
          ← Finset.mul_sum, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        have hcross : ∑ a ∈ Finset.range Q, 2 * f a * (∑ b ∈ Finset.range Q, f b) =
            2 * (∑ a ∈ Finset.range Q, f a) ^ 2 := by
          rw [← Finset.sum_mul, ← Finset.mul_sum]; ring
        rw [hcross]; ring
      linarith
    have hdiv_sq : ((∑ q ∈ Finset.range Q, (shiftedAvg (m * h) K u (m * q + r) - p)) / (Q : ℝ)) ^ 2 ≤
        (∑ q ∈ Finset.range Q, (shiftedAvg (m * h) K u (m * q + r) - p) ^ 2) / (Q : ℝ) := by
      rw [div_pow, div_le_div_iff₀ (sq_pos_of_pos hQpos) hQpos]
      nlinarith
    have hsqrt := Real.sqrt_le_sqrt hdiv_sq
    rwa [Real.sqrt_sq_eq_abs] at hsqrt
  have hM_le_2mQ : (M : ℝ) / (Q : ℝ) ≤ 2 * (m : ℝ) := by
    rw [div_le_iff₀ hQpos]
    have h1 : (M : ℝ) = (m : ℝ) * (Q : ℝ) + (m : ℝ) := by dsimp [M]; push_cast; ring
    have hQ1 : (1 : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hQ
    have hm0 : (0 : ℝ) ≤ (m : ℝ) := by positivity
    nlinarith
  have hsm := second_moment_all_y hM2 hh hstep hK u
  have h2m_bd :
      (∑ q ∈ Finset.range Q, (shiftedAvg (m * h) K u (m * q + r) - p) ^ 2) / (Q : ℝ) ≤
      2 * (m : ℝ) * (1 / (K : ℝ) +
        6 * ((K * (m * h) : ℕ) : ℝ) / (M : ℝ) +
        6 * Real.sqrt (12500 * ((K * (m * h) + h : ℕ) : ℝ) ^ 2 / Real.logb 2 (M : ℝ))) := by
    have hnn_all : 0 ≤ (∑ y ∈ Finset.range M, (shiftedAvg (m * h) K u y - p) ^ 2) / (M : ℝ) :=
      div_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) hMpos.le
    calc (∑ q ∈ Finset.range Q, (shiftedAvg (m * h) K u (m * q + r) - p) ^ 2) / (Q : ℝ)
        ≤ (∑ y ∈ Finset.range M, (shiftedAvg (m * h) K u y - p) ^ 2) / (Q : ℝ) :=
          div_le_div_of_nonneg_right hsub_sum hQpos.le
      _ = ((M : ℝ) / (Q : ℝ)) *
          ((∑ y ∈ Finset.range M, (shiftedAvg (m * h) K u y - p) ^ 2) / (M : ℝ)) := by
          field_simp [hQpos.ne', hMpos.ne']
      _ ≤ (2 * (m : ℝ)) *
          (1 / (K : ℝ) + 6 * ((K * (m * h) : ℕ) : ℝ) / (M : ℝ) +
            6 * Real.sqrt (12500 * ((K * (m * h) + h : ℕ) : ℝ) ^ 2 / Real.logb 2 (M : ℝ))) :=
          mul_le_mul hM_le_2mQ hsm hnn_all (by positivity)
  have hsqrt_bd := hcs.trans (Real.sqrt_le_sqrt h2m_bd)
  have havg_bd := apStart_vs_shiftedAvg_le (m := m) (r := r) hK hQ u
  have htri : |(apStartCount m r u Q : ℝ) / (Q : ℝ) - p| ≤
      |((∑ q ∈ Finset.range Q, shiftedAvg (m * h) K u (m * q + r)) / (Q : ℝ)) -
        (apStartCount m r u Q : ℝ) / (Q : ℝ)| +
      |((∑ q ∈ Finset.range Q, shiftedAvg (m * h) K u (m * q + r)) / (Q : ℝ)) - p| := by
    have := abs_sub_le ((apStartCount m r u Q : ℝ) / (Q : ℝ))
      ((∑ q ∈ Finset.range Q, shiftedAvg (m * h) K u (m * q + r)) / (Q : ℝ)) p
    rw [abs_sub_comm ((apStartCount m r u Q : ℝ) / (Q : ℝ))
      ((∑ q ∈ Finset.range Q, shiftedAvg (m * h) K u (m * q + r)) / (Q : ℝ))] at this
    exact this
  linarith

/-- Unconditional arithmetic-progression-start base-10 normality on the greedy digit stream `D`:
for EVERY modulus `m ≥ 1`, residue `r < m`, block length `h ≥ 1`, and word `u : Fin h → Fin 10`,
`#{q < Q | D[m * q + r .. m * q + r + h) = u} / Q → 1 / 10^h` as `Q → ∞`. -/
theorem ap_start_block_normality {m r h : ℕ} (hm : 1 ≤ m) (hr : r < m) (hh : 1 ≤ h)
    (u : Fin h → Fin 10) :
    Filter.Tendsto (fun Q : ℕ => (apStartCount m r u Q : ℝ) / (Q : ℝ))
      Filter.atTop (nhds (1 / (10 : ℝ) ^ h)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  -- Pick `K ≥ 1` so `2 * m / K ≤ (ε / 2)^2 / 3`, i.e., `6 * m / (ε / 2)^2 < K`.
  have hδ : 0 < (ε / 2) ^ 2 := sq_pos_of_pos (by linarith)
  obtain ⟨K₀, hK₀⟩ := exists_nat_gt (6 * (m : ℝ) / (ε / 2) ^ 2)
  let K := max K₀ 1
  have hK1 : 1 ≤ K := le_max_right _ _
  have hKpos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK1
  have h1K : 2 * (m : ℝ) * (1 / (K : ℝ)) < (ε / 2) ^ 2 / 3 := by
    have hKgt : 6 * (m : ℝ) / (ε / 2) ^ 2 < (K : ℝ) :=
      lt_of_lt_of_le hK₀ (by exact_mod_cast le_max_left K₀ 1)
    rw [div_lt_iff₀ hδ] at hKgt
    have hm0 : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
    have : 2 * (m : ℝ) * (1 / (K : ℝ)) = 2 * (m : ℝ) / (K : ℝ) := by ring
    rw [this, div_lt_div_iff₀ hKpos (by norm_num : (0 : ℝ) < 3)]
    linarith
  -- Choose `Q` large enough so the three `Q → ∞` error terms vanish below the remaining budget.
  have hM_tend : Filter.Tendsto (fun Q : ℕ => ((m * Q + m : ℕ) : ℝ)) Filter.atTop Filter.atTop := by
    have h1 : Filter.Tendsto (fun Q : ℕ => (m : ℝ) * (Q : ℝ) + (m : ℝ)) Filter.atTop Filter.atTop :=
      (Filter.Tendsto.const_mul_atTop (by exact_mod_cast hm) tendsto_natCast_atTop_atTop).atTop_add
        tendsto_const_nhds
    refine h1.congr fun Q => ?_; push_cast; ring
  have hlogM : Filter.Tendsto (fun Q : ℕ => Real.logb 2 ((m * Q + m : ℕ) : ℝ))
      Filter.atTop Filter.atTop := by
    have h1 : Filter.Tendsto (fun Q : ℕ => Real.log ((m * Q + m : ℕ) : ℝ))
        Filter.atTop Filter.atTop := Real.tendsto_log_atTop.comp hM_tend
    have hpos : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
    have heq : (fun Q : ℕ => Real.logb 2 ((m * Q + m : ℕ) : ℝ)) =
        fun Q => Real.log ((m * Q + m : ℕ) : ℝ) * (Real.log 2)⁻¹ := by
      funext Q; rw [Real.logb, div_eq_mul_inv]
    rw [heq]; exact Filter.Tendsto.atTop_mul_const (inv_pos.mpr hpos) h1
  have ht1 : Filter.Tendsto (fun Q : ℕ => 2 * ((K * h : ℕ) : ℝ) / (Q : ℝ))
      Filter.atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have ht2 : Filter.Tendsto
      (fun Q : ℕ => 2 * (m : ℝ) * (6 * ((K * (m * h) : ℕ) : ℝ) / ((m * Q + m : ℕ) : ℝ)))
      Filter.atTop (nhds 0) := by
    have hinner : Filter.Tendsto
        (fun Q : ℕ => 6 * ((K * (m * h) : ℕ) : ℝ) / ((m * Q + m : ℕ) : ℝ))
        Filter.atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop hM_tend
    simpa [mul_zero] using hinner.const_mul (2 * (m : ℝ))
  have ht3 : Filter.Tendsto
      (fun Q : ℕ => 2 * (m : ℝ) * (6 * Real.sqrt (12500 * ((K * (m * h) + h : ℕ) : ℝ) ^ 2 /
        Real.logb 2 ((m * Q + m : ℕ) : ℝ))))
      Filter.atTop (nhds 0) := by
    have hinner : Filter.Tendsto
        (fun Q : ℕ => 12500 * ((K * (m * h) + h : ℕ) : ℝ) ^ 2 /
          Real.logb 2 ((m * Q + m : ℕ) : ℝ))
        Filter.atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop hlogM
    have hsq := (Real.continuous_sqrt.tendsto 0).comp hinner
    simpa [Real.sqrt_zero] using (hsq.const_mul 6).const_mul (2 * (m : ℝ))
  obtain ⟨Q₁, hQ₁⟩ := (Metric.tendsto_atTop.mp ht1) (ε / 2) (by linarith)
  obtain ⟨Q₂, hQ₂⟩ := (Metric.tendsto_atTop.mp ht2) ((ε / 2) ^ 2 / 3) (by positivity)
  obtain ⟨Q₃, hQ₃⟩ := (Metric.tendsto_atTop.mp ht3) ((ε / 2) ^ 2 / 3) (by positivity)
  refine ⟨max (max Q₁ Q₂) (max Q₃ 1), fun Q hQ => ?_⟩
  have hQ_ge1 : 1 ≤ Q := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hQ
  have hQ_ge1' : Q₁ ≤ Q := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hQ
  have hQ_ge2' : Q₂ ≤ Q := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hQ
  have hQ_ge3' : Q₃ ≤ Q := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hQ
  have he1 := hQ₁ Q hQ_ge1'
  have he2 := hQ₂ Q hQ_ge2'
  have he3 := hQ₃ Q hQ_ge3'
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at he1 he2 he3
  have herr := apStart_explicit_error hm hr hh hK1 hQ_ge1 u
  have hrad_lt :
      2 * (m : ℝ) * (1 / (K : ℝ) +
        6 * ((K * (m * h) : ℕ) : ℝ) / ((m * Q + m : ℕ) : ℝ) +
        6 * Real.sqrt (12500 * ((K * (m * h) + h : ℕ) : ℝ) ^ 2 /
          Real.logb 2 ((m * Q + m : ℕ) : ℝ))) < (ε / 2) ^ 2 := by
    have hdist : 2 * (m : ℝ) * (1 / (K : ℝ) +
        6 * ((K * (m * h) : ℕ) : ℝ) / ((m * Q + m : ℕ) : ℝ) +
        6 * Real.sqrt (12500 * ((K * (m * h) + h : ℕ) : ℝ) ^ 2 /
          Real.logb 2 ((m * Q + m : ℕ) : ℝ))) =
        2 * (m : ℝ) * (1 / (K : ℝ)) +
        2 * (m : ℝ) * (6 * ((K * (m * h) : ℕ) : ℝ) / ((m * Q + m : ℕ) : ℝ)) +
        2 * (m : ℝ) * (6 * Real.sqrt (12500 * ((K * (m * h) + h : ℕ) : ℝ) ^ 2 /
          Real.logb 2 ((m * Q + m : ℕ) : ℝ))) := by ring
    linarith
  have hsq_lt : Real.sqrt (2 * (m : ℝ) * (1 / (K : ℝ) +
      6 * ((K * (m * h) : ℕ) : ℝ) / ((m * Q + m : ℕ) : ℝ) +
      6 * Real.sqrt (12500 * ((K * (m * h) + h : ℕ) : ℝ) ^ 2 /
        Real.logb 2 ((m * Q + m : ℕ) : ℝ)))) ≤ ε / 2 := by
    calc Real.sqrt _ ≤ Real.sqrt ((ε / 2) ^ 2) := Real.sqrt_le_sqrt hrad_lt.le
      _ = ε / 2 := Real.sqrt_sq (by linarith)
  rw [Real.dist_eq]
  linarith

/-- Unconditional normality of `D` in EVERY power base `10^h` (`h ≥ 1`): the non-overlapping
`h`-digit blocks `D[h * q .. h * (q + 1))` (`q < Q`) have asymptotic frequency `1 / 10^h`. -/
theorem power_base_normality {h : ℕ} (hh : 1 ≤ h) (u : Fin h → Fin 10) :
    Filter.Tendsto (fun Q : ℕ => (nonOverlapCount u Q : ℝ) / (Q : ℝ))
      Filter.atTop (nhds (1 / (10 : ℝ) ^ h)) :=
  ap_start_block_normality hh (by omega) hh u

/-- Unconditional normality of BOTH even-start blocks `D[2q .. 2q + h)` and odd-start blocks
`D[2q + 1 .. 2q + 1 + h)` for every `h ≥ 1` and every `u : Fin h → Fin 10`. -/
theorem even_odd_start_normality {h : ℕ} (hh : 1 ≤ h) (u : Fin h → Fin 10) :
    Filter.Tendsto (fun Q : ℕ => (apStartCount 2 0 u Q : ℝ) / (Q : ℝ))
      Filter.atTop (nhds (1 / (10 : ℝ) ^ h)) ∧
    Filter.Tendsto (fun Q : ℕ => (apStartCount 2 1 u Q : ℝ) / (Q : ℝ))
      Filter.atTop (nhds (1 / (10 : ℝ) ^ h)) :=
  ⟨ap_start_block_normality (by decide) (by decide) hh u,
   ap_start_block_normality (by decide) (by decide) hh u⟩

end
end Suffix303
#print axioms Suffix303.apStart_explicit_error
#print axioms Suffix303.ap_start_block_normality
#print axioms Suffix303.power_base_normality
#print axioms Suffix303.even_odd_start_normality
