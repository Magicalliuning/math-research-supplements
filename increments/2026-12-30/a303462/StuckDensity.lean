import ShellDensityLock
import Repunits
import ZeroSparse

/-!
# Stuck-Set Quantitative Bounds, 1-Digit Shift Duality, and Missing-Shell Coupling

Connects the one-leading-digit-descent failure set `stuckSet n` (from `R1.H2.R2.H2.R1.H3`) to the
missing-shell hierarchy `shellMissing d` (`ShellDensityLock`), parity locks (`ArrivalParity`), and
excluded families (`Repunits`, `ZeroSparse`):

* `stuck_shift_duality`: exact 1-digit shift duality `Fits s (c * 10^d + r) ↔ Fits (s ++ [c]) r`
  for every `1 ≤ c ≤ 9` and `10^(d - 1) ≤ r < 10^d`.
* `stuck_shell_inj_mod`: on each decimal shell `[10^d, 10^(d + 1))`, `x ↦ x % 10^d` injects
  `stuckShell n d` into `{r ∈ [1, 10^d) : ∀ i ≥ 1, a i ≠ r}` (at most ONE stuck element per
  missing remainder `r` in each shell).
* `stuck_shell_card_le_sum_missing`: `|(stuckShell n d)| ≤ ∑ j ∈ Finset.Icc 1 d, |shellMissing j|`.
* `stuck_card_le_weighted_missing`: `|stuckSet n| ≤ ∑ j ∈ Finset.Icc 1 (n - 1), (n - j) * |shellMissing j|`.
* `stuck_card_le_four_thirds_missing_prev_shell`: universal constant bound
  `3 * |stuckSet n| ≤ 4 * |shellMissing (n - 1)|` for ALL `n ≥ 2`.
* `stuck_card_le_four_27ths_missing_shell`: universal constant bound
  `27 * |stuckSet n| ≤ 4 * |shellMissing n|` for ALL `n ≥ 2`.
* `stuck_card_absolute_density_bound`: unconditional density ceiling
  `3 * |stuckSet n| ≤ 4 * 10^(n - 1)` (i.e. `|stuckSet n| / 10^n ≤ 2/15 < 13.4%`) for ALL `n ≥ 2`.
* `stuck_not_repunit_and_not_odd_zero`: no `x ∈ stuckSet n` can have `x % 10^d` equal to a decimal
  repunit or an even-length odd-zero-digit integer.
* `stuck_parity_or_lead_one`: every `x = a (k + 1) ∈ stuckSet n` with `k ≥ 10` satisfies either
  `cut k % 2 = 0` or (`cut k % 2 = 1` ∧ leading digit `= 1`).
* `missing_shell_little_o_attained_implies_vanishing_stuck`: if `|shellMissing n| / |attained (< 10^n)| → 0`,
  then `|stuckSet n| / |attained (< 10^n)| → 0`.
-/

open OMA.S_oeis_a303462 OMA.R_oeis_a303462_R1 Erasure
namespace Suffix303
noncomputable section
open scoped Classical

/-- Attained values (with `0`) below `10^n`. -/
def attainedWithZero (n : ℕ) : Finset ℕ :=
  (Finset.range (10 ^ n)).filter fun x => x = 0 ∨ ∃ i : ℕ, 1 ≤ i ∧ a i = x

/-- Stuck values below `10^n`: attained positive integers failing one-leading-digit descent
(matching `OMA.R_oeis_a303462_R1_H2_R2_H2_R1.H3`). -/
def stuckSet (n : ℕ) : Finset ℕ :=
  (attainedWithZero n).filter fun x =>
    ∃ d : ℕ, 10 ^ d ≤ x ∧ x < 10 ^ (d + 1) ∧ 0 < x % 10 ^ d ∧
      ∀ y < x, y % 10 ^ d = x % 10 ^ d → ¬(y = 0 ∨ ∃ i : ℕ, 1 ≤ i ∧ a i = y)

/-- Stuck values in the `(d + 1)`-digit decimal shell `[10^d, 10^(d + 1))`. -/
def stuckShell (n d : ℕ) : Finset ℕ :=
  (stuckSet n).filter fun x => 10 ^ d ≤ x ∧ x < 10 ^ (d + 1)

/-! ## Exact 1-digit shift duality -/

private lemma word_prepend_digit {c d r : ℕ} (hc1 : 1 ≤ c) (hc9 : c ≤ 9)
    (hd : 1 ≤ d) (hlo : 10 ^ (d - 1) ≤ r) (hhi : r < 10 ^ d) :
    word (c * 10 ^ d + r) = c :: word r := by
  have hr_ne : r ≠ 0 := by have := Nat.one_le_pow (d - 1) 10 (by decide); omega
  have hr_len : (Nat.digits 10 r).length = d := by
    rw [Nat.length_digits 10 r (by decide) hr_ne]
    have hge : d - 1 ≤ Nat.log 10 r := Nat.le_log_of_pow_le (by decide) hlo
    have hlt : Nat.log 10 r < d := (Nat.log_lt_iff_lt_pow (by decide) hr_ne).mpr hhi
    omega
  have hof : Nat.ofDigits 10 (Nat.digits 10 r ++ [c]) = c * 10 ^ d + r := by
    rw [Nat.ofDigits_append, hr_len, Nat.ofDigits_digits]
    simp [Nat.ofDigits_singleton]; ring
  have hdig : Nat.digits 10 (c * 10 ^ d + r) = Nat.digits 10 r ++ [c] := by
    rw [← hof]
    apply Nat.digits_ofDigits 10 (by decide)
    · intro x hx
      rcases List.mem_append.mp hx with hx1 | hx2
      · exact Nat.digits_lt_base (by decide) hx1
      · simp only [List.mem_singleton] at hx2; omega
    · intro _
      rw [List.getLast_append_singleton]; omega
  unfold word
  rw [hdig, List.reverse_append, List.reverse_singleton, List.singleton_append]

/-- Exact 1-digit shift duality: for every `1 ≤ c ≤ 9` and `d`-digit integer `r ∈ [10^(d-1), 10^d)`,
eligibility of `c * 10^d + r` after prefix `s` is literally equivalent to eligibility of `r` after
the 1-digit shifted prefix `s ++ [c]`. -/
theorem stuck_shift_duality (s : List ℕ) {c d r : ℕ} (hc1 : 1 ≤ c) (hc9 : c ≤ 9)
    (hd : 1 ≤ d) (hlo : 10 ^ (d - 1) ≤ r) (hhi : r < 10 ^ d) :
    Fits s (c * 10 ^ d + r) ↔ Fits (s ++ [c]) r := by
  have hw : word (c * 10 ^ d + r) = c :: word r := word_prepend_digit hc1 hc9 hd hlo hhi
  have happ : s ++ word (c * 10 ^ d + r) = (s ++ [c]) ++ word r := by
    rw [hw, List.append_assoc, List.singleton_append]
  unfold Fits
  rw [happ]

/-! ## Shell-by-shell injective map from `stuckShell` to missing remainders -/

/-- On each shell `[10^d, 10^(d + 1))`, `x ↦ x % 10^d` injects `stuckShell n d` into the missing
positive integers `< 10^d`. -/
theorem stuck_shell_inj_mod (n d : ℕ) :
    Set.InjOn (fun x => x % 10 ^ d) (stuckShell n d) ∧
    ∀ x ∈ stuckShell n d, 1 ≤ x % 10 ^ d ∧ x % 10 ^ d < 10 ^ d ∧
      ∀ i : ℕ, 1 ≤ i → a i ≠ x % 10 ^ d := by
  constructor
  · intro x₁ hx₁ x₂ hx₂ hmod
    obtain ⟨hx1S, hlo1, hhi1⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hx₁)
    obtain ⟨hx2S, hlo2, hhi2⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hx₂)
    obtain ⟨hx1A, d₁, hd1lo, hd1hi, _, hno1⟩ := Finset.mem_filter.mp hx1S
    obtain ⟨hx2A, d₂, hd2lo, hd2hi, _, hno2⟩ := Finset.mem_filter.mp hx2S
    have hd1 : d₁ = d := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have : 10 ^ (d₁ + 1) ≤ 10 ^ d := Nat.pow_le_pow_right (by decide) (by omega)
        omega
      · have : 10 ^ (d + 1) ≤ 10 ^ d₁ := Nat.pow_le_pow_right (by decide) (by omega)
        omega
    have hd2 : d₂ = d := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have : 10 ^ (d₂ + 1) ≤ 10 ^ d := Nat.pow_le_pow_right (by decide) (by omega)
        omega
      · have : 10 ^ (d + 1) ≤ 10 ^ d₂ := Nat.pow_le_pow_right (by decide) (by omega)
        omega
    subst hd1; subst hd2
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact hno2 x₁ hlt hmod (Finset.mem_filter.mp hx1A).2
    · exact hno1 x₂ hgt hmod.symm (Finset.mem_filter.mp hx2A).2
  · intro x hx
    obtain ⟨hxS, hlo, hhi⟩ := Finset.mem_filter.mp hx
    obtain ⟨_, d', hd'lo, hd'hi, hrem_pos, hno⟩ := Finset.mem_filter.mp hxS
    have hd' : d' = d := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have : 10 ^ (d' + 1) ≤ 10 ^ d := Nat.pow_le_pow_right (by decide) (by omega)
        omega
      · have : 10 ^ (d + 1) ≤ 10 ^ d' := Nat.pow_le_pow_right (by decide) (by omega)
        omega
    rw [hd'] at hd'lo hd'hi hrem_pos hno
    have hlt : x % 10 ^ d < 10 ^ d := Nat.mod_lt x (by positivity)
    refine ⟨hrem_pos, hlt, fun i hi hai => ?_⟩
    exact hno (x % 10 ^ d) (lt_of_lt_of_le hlt hlo) (Nat.mod_mod _ _) (Or.inr ⟨i, hi, hai⟩)

/-- Every `(d + 1)`-digit shell of `stuckSet n` has size bounded by the cumulative missing shells
`∑ j = 1..d |shellMissing j|`. -/
theorem stuck_shell_card_le_sum_missing (n d : ℕ) :
    (stuckShell n d).card ≤ ∑ j ∈ Finset.Icc 1 d, (shellMissing j).card := by
  obtain ⟨hinj, hmem⟩ := stuck_shell_inj_mod n d
  let U : Finset ℕ := (Finset.Icc 1 d).biUnion shellMissing
  have hmaps : ∀ x ∈ stuckShell n d, x % 10 ^ d ∈ U := by
    intro x hx
    obtain ⟨hpos, hlt, hmiss⟩ := hmem x hx
    let j := (Nat.digits 10 (x % 10 ^ d)).length
    have hne : x % 10 ^ d ≠ 0 := by omega
    have hj1 : 1 ≤ j := List.length_pos_iff.mpr (Nat.digits_ne_nil_iff_ne_zero.mpr hne)
    have hlog := Nat.length_digits 10 (x % 10 ^ d) (by decide) hne
    have hlog_lt : Nat.log 10 (x % 10 ^ d) < d := (Nat.log_lt_iff_lt_pow (by decide) hne).mpr hlt
    have hjd : j ≤ d := by dsimp [j]; omega
    have hlo_j : 10 ^ (j - 1) ≤ x % 10 ^ d := by
      rw [show j - 1 = Nat.log 10 (x % 10 ^ d) by dsimp [j]; omega]
      exact Nat.pow_log_le_self 10 hne
    have hhi_j : x % 10 ^ d < 10 ^ j := Nat.lt_base_pow_length_digits (by decide)
    exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_Icc.mpr ⟨hj1, hjd⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hlo_j, hhi_j⟩, hmiss⟩⟩
  calc (stuckShell n d).card
      ≤ U.card := Finset.card_le_card_of_injOn (fun x => x % 10 ^ d) hmaps hinj
    _ ≤ ∑ j ∈ Finset.Icc 1 d, (shellMissing j).card := Finset.card_biUnion_le

/-- Weighted missing-shell upper bound for `stuckSet n`:
`|stuckSet n| ≤ ∑ j ∈ Finset.Icc 1 (n - 1), (n - j) * |shellMissing j|`. -/
theorem stuck_card_le_weighted_missing (n : ℕ) :
    (stuckSet n).card ≤ ∑ j ∈ Finset.Icc 1 (n - 1), (n - j) * (shellMissing j).card := by
  have hsub : stuckSet n ⊆ (Finset.Icc 1 (n - 1)).biUnion (stuckShell n) := by
    intro x hx
    obtain ⟨hxA, d, hlo, hhi, hrem, _⟩ := Finset.mem_filter.mp hx
    have hxlt : x < 10 ^ n := Finset.mem_range.mp (Finset.mem_filter.mp hxA).1
    have hd_pos : 1 ≤ d := by
      by_contra h0
      have hd0 : d = 0 := by omega
      subst hd0; simp only [pow_zero, Nat.mod_one] at hrem; omega
    have hd_lt : d ≤ n - 1 := by
      by_contra hgt
      have : 10 ^ n ≤ 10 ^ d := Nat.pow_le_pow_right (by decide) (by omega)
      omega
    exact Finset.mem_biUnion.mpr ⟨d, Finset.mem_Icc.mpr ⟨hd_pos, hd_lt⟩,
      Finset.mem_filter.mpr ⟨hx, hlo, hhi⟩⟩
  calc (stuckSet n).card
      ≤ ((Finset.Icc 1 (n - 1)).biUnion (stuckShell n)).card := Finset.card_le_card hsub
    _ ≤ ∑ d ∈ Finset.Icc 1 (n - 1), (stuckShell n d).card := Finset.card_biUnion_le
    _ ≤ ∑ d ∈ Finset.Icc 1 (n - 1), ∑ j ∈ Finset.Icc 1 d, (shellMissing j).card :=
        Finset.sum_le_sum fun d _ => stuck_shell_card_le_sum_missing n d
    _ = ∑ j ∈ Finset.Icc 1 (n - 1), (n - j) * (shellMissing j).card := by
        -- Swap order of summation over `1 ≤ j ≤ d ≤ n - 1`.
        have hswap : ∀ m : ℕ,
            ∑ d ∈ Finset.Icc 1 m, ∑ j ∈ Finset.Icc 1 d, (shellMissing j).card =
              ∑ j ∈ Finset.Icc 1 m, (m + 1 - j) * (shellMissing j).card := by
          intro m
          induction m with
          | zero => simp
          | succ m ih =>
            have hIcc : Finset.Icc 1 (m + 1) = ({m + 1} : Finset ℕ) ∪ Finset.Icc 1 m := by
              ext x; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_singleton]; omega
            have hdisj : Disjoint ({m + 1} : Finset ℕ) (Finset.Icc 1 m) := by
              rw [Finset.disjoint_singleton_left]; simp only [Finset.mem_Icc]; omega
            have hsplit : ∑ j ∈ Finset.Icc 1 (m + 1), (shellMissing j).card =
                (shellMissing (m + 1)).card + ∑ j ∈ Finset.Icc 1 m, (shellMissing j).card := by
              rw [hIcc, Finset.sum_union hdisj, Finset.sum_singleton]
            rw [hIcc, Finset.sum_union hdisj, Finset.sum_singleton, ih,
              Finset.sum_union hdisj, Finset.sum_singleton]
            have h1 : m + 1 + 1 - (m + 1) = 1 := by omega
            rw [h1, one_mul, hsplit]
            have hcongr : ∑ j ∈ Finset.Icc 1 m, ((m + 1 - j) * (shellMissing j).card + (shellMissing j).card) =
                ∑ j ∈ Finset.Icc 1 m, (m + 1 + 1 - j) * (shellMissing j).card := by
              apply Finset.sum_congr rfl; intro j hj
              have hjm := (Finset.mem_Icc.mp hj).2
              have hstep : m + 1 + 1 - j = (m + 1 - j) + 1 := by omega
              rw [hstep, add_mul, one_mul]
            rw [← hcongr, Finset.sum_add_distrib]
            ring
        cases n with
        | zero => simp
        | succ m =>
          have := hswap m
          simpa using this

/-! ## Universal constant bounds `3 |F(n)| ≤ 4 |shellMissing (n - 1)|` and `27 |F(n)| ≤ 4 |shellMissing n|` -/

private lemma linear_le_three_pow_five (t : ℕ) (ht : 1 ≤ t) : t + 2 ≤ 3 * 5 ^ (t - 1) := by
  induction t, ht using Nat.le_induction with
  | base => decide
  | succ t ht ih =>
    have hpow : 5 ^ (t + 1 - 1) = 5 * 5 ^ (t - 1) := by
      rw [show t + 1 - 1 = (t - 1) + 1 by omega, pow_succ']
    rw [hpow]
    have hpos : 1 ≤ 5 ^ (t - 1) := Nat.one_le_pow _ _ (by decide)
    omega

private lemma geom_half_sum_lt_one (m : ℕ) :
    ∑ t ∈ Finset.Icc 1 m, (1 / (2 : ℝ) ^ t) ≤ 1 := by
  induction m with
  | zero => simp
  | succ m _ =>
    have hclosed : ∀ k : ℕ, ∑ t ∈ Finset.Icc 1 k, (1 / (2 : ℝ) ^ t) = 1 - 1 / (2 : ℝ) ^ k := by
      intro k
      induction k with
      | zero => simp
      | succ k ihk =>
        have hIcc : Finset.Icc 1 (k + 1) = ({k + 1} : Finset ℕ) ∪ Finset.Icc 1 k := by
          ext x; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_singleton]; omega
        have hdisj : Disjoint ({k + 1} : Finset ℕ) (Finset.Icc 1 k) := by
          rw [Finset.disjoint_singleton_left]; simp only [Finset.mem_Icc]; omega
        rw [hIcc, Finset.sum_union hdisj, Finset.sum_singleton, ihk, pow_succ]
        ring
    rw [hclosed (m + 1)]
    have hpos : (0 : ℝ) ≤ 1 / (2 : ℝ) ^ (m + 1) := by positivity
    linarith

/-- Sharp universal constant coupling between stuck values and the previous missing shell:
for EVERY `n ≥ 2`, `3 * (stuckSet n).card ≤ 4 * (shellMissing (n - 1)).card`. -/
theorem stuck_card_le_four_thirds_missing_prev_shell {n : ℕ} (hn : 2 ≤ n) :
    3 * (stuckSet n).card ≤ 4 * (shellMissing (n - 1)).card := by
  have hwt := stuck_card_le_weighted_missing n
  -- Cast to ℝ and bound the weighted sum by `(1 + 2/9 + (3/45) * 1) * |shellMissing (n - 1)| < (4/3) * |shellMissing (n - 1)|`.
  have hsumR : ((stuckSet n).card : ℝ) ≤ (4 / 3 : ℝ) * ((shellMissing (n - 1)).card : ℝ) := by
    have h1 : ((stuckSet n).card : ℝ) ≤
        ∑ j ∈ Finset.Icc 1 (n - 1), ((n - j : ℕ) : ℝ) * ((shellMissing j).card : ℝ) := by
      exact_mod_cast hwt
    let u := ((shellMissing (n - 1)).card : ℝ)
    have hu_nn : 0 ≤ u := Nat.cast_nonneg _
    have hIcc_top : Finset.Icc 1 (n - 1) = ({n - 1} : Finset ℕ) ∪ Finset.Icc 1 (n - 2) := by
      ext j; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_singleton]; omega
    have hdisj_top : Disjoint ({n - 1} : Finset ℕ) (Finset.Icc 1 (n - 2)) := by
      rw [Finset.disjoint_singleton_left]; simp only [Finset.mem_Icc]; omega
    rw [hIcc_top, Finset.sum_union hdisj_top, Finset.sum_singleton] at h1
    have htop_coef : ((n - (n - 1) : ℕ) : ℝ) * ((shellMissing (n - 1)).card : ℝ) = u := by
      rw [show n - (n - 1) = 1 by omega]; simp [u]
    rw [htop_coef] at h1
    -- Bound each term `j ∈ [1, n - 2]` via `missing_shell_hereditary_growth`.
    have hterm : ∀ j ∈ Finset.Icc 1 (n - 2),
        ((n - j : ℕ) : ℝ) * ((shellMissing j).card : ℝ) ≤
          (if j = n - 2 then (2 / 9 : ℝ) else (1 / 15 : ℝ) * (1 / (2 : ℝ) ^ (n - 2 - j))) * u := by
      intro j hj
      obtain ⟨hj1, hjn2⟩ := Finset.mem_Icc.mp hj
      let k := (n - 1) - j
      have hk1 : 1 ≤ k := by dsimp [k]; omega
      have hgrow := missing_shell_hereditary_growth hj1 hk1
      rw [show j + k = n - 1 by dsimp [k]; omega] at hgrow
      have hgrowR : (9 : ℝ) * (10 : ℝ) ^ (k - 1) * ((shellMissing j).card : ℝ) ≤ u := by
        dsimp [u]; exact_mod_cast hgrow
      have hpos10 : (0 : ℝ) < 9 * (10 : ℝ) ^ (k - 1) := by positivity
      have huj : ((shellMissing j).card : ℝ) ≤ u / (9 * (10 : ℝ) ^ (k - 1)) :=
        (le_div_iff₀ hpos10).mpr (by linarith)
      by_cases hjeq : j = n - 2
      · rw [if_pos hjeq]
        have hnj : n - j = 2 := by omega
        have hk1eq : k - 1 = 0 := by dsimp [k]; omega
        rw [hk1eq, pow_zero, mul_one] at huj
        rw [hnj]
        have hmul := mul_le_mul_of_nonneg_left huj (by norm_num : (0 : ℝ) ≤ 2)
        push_cast; linarith
      · rw [if_neg hjeq]
        let t := n - 2 - j
        have ht1 : 1 ≤ t := by dsimp [t]; omega
        have hkt : k - 1 = t := by dsimp [k, t]; omega
        have hnj : n - j = t + 2 := by dsimp [t]; omega
        have hlin : ((t + 2 : ℕ) : ℝ) ≤ 3 * (5 : ℝ) ^ (t - 1) := by
          exact_mod_cast linear_le_three_pow_five t ht1
        have h10t : (10 : ℝ) ^ t = (2 : ℝ) ^ t * (5 : ℝ) ^ t := by rw [← mul_pow]; norm_num
        have h5t : (5 : ℝ) ^ t = 5 * (5 : ℝ) ^ (t - 1) := by
          conv_lhs => rw [show t = (t - 1) + 1 by omega, pow_succ']
        have hcoef : ((t + 2 : ℕ) : ℝ) / (9 * (10 : ℝ) ^ t) ≤ (1 / 15 : ℝ) * (1 / (2 : ℝ) ^ t) := by
          rw [h10t, h5t]
          have hden1 : (0 : ℝ) < 9 * ((2 : ℝ) ^ t * (5 * (5 : ℝ) ^ (t - 1))) := by positivity
          have hden2 : (0 : ℝ) < 15 * (2 : ℝ) ^ t := by positivity
          rw [show (1 / 15 : ℝ) * (1 / (2 : ℝ) ^ t) = 1 / (15 * (2 : ℝ) ^ t) by ring]
          rw [div_le_div_iff₀ hden1 hden2]
          have h2pos : (0 : ℝ) < (2 : ℝ) ^ t := by positivity
          nlinarith
        rw [hkt] at huj
        rw [hnj]
        change ((t + 2 : ℕ) : ℝ) * ((shellMissing j).card : ℝ) ≤ (1 / 15 : ℝ) * (1 / (2 : ℝ) ^ t) * u
        calc ((t + 2 : ℕ) : ℝ) * ((shellMissing j).card : ℝ)
            ≤ ((t + 2 : ℕ) : ℝ) * (u / (9 * (10 : ℝ) ^ t)) :=
              mul_le_mul_of_nonneg_left huj (Nat.cast_nonneg _)
          _ = (((t + 2 : ℕ) : ℝ) / (9 * (10 : ℝ) ^ t)) * u := by ring
          _ ≤ ((1 / 15 : ℝ) * (1 / (2 : ℝ) ^ t)) * u := mul_le_mul_of_nonneg_right hcoef hu_nn
    have hsum_bound : ∑ j ∈ Finset.Icc 1 (n - 2),
        ((n - j : ℕ) : ℝ) * ((shellMissing j).card : ℝ) ≤ (2 / 9 + 1 / 15 : ℝ) * u := by
      have hle1 := Finset.sum_le_sum hterm
      by_cases hn2 : n = 2
      · subst hn2; simp only [Nat.sub_self, Finset.Icc_eq_empty (by decide : ¬1 ≤ 0),
          Finset.sum_empty]; positivity
      · have hIcc2 : Finset.Icc 1 (n - 2) = ({n - 2} : Finset ℕ) ∪ Finset.Icc 1 (n - 3) := by
          ext j; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_singleton]; omega
        have hdisj2 : Disjoint ({n - 2} : Finset ℕ) (Finset.Icc 1 (n - 3)) := by
          rw [Finset.disjoint_singleton_left]; simp only [Finset.mem_Icc]; omega
        have hrhs : ∑ j ∈ Finset.Icc 1 (n - 2),
            (if j = n - 2 then (2 / 9 : ℝ) else (1 / 15 : ℝ) * (1 / (2 : ℝ) ^ (n - 2 - j))) * u =
            (2 / 9 : ℝ) * u + (1 / 15 : ℝ) * u * ∑ j ∈ Finset.Icc 1 (n - 3), (1 / (2 : ℝ) ^ (n - 2 - j)) := by
          rw [hIcc2, Finset.sum_union hdisj2, Finset.sum_singleton, if_pos rfl, Finset.mul_sum]
          congr 1
          apply Finset.sum_congr rfl; intro j hj
          have hjne : j ≠ n - 2 := by have := (Finset.mem_Icc.mp hj).2; omega
          rw [if_neg hjne]; ring
        rw [hrhs] at hle1
        have hbij : ∑ j ∈ Finset.Icc 1 (n - 3), (1 / (2 : ℝ) ^ (n - 2 - j)) =
            ∑ t ∈ Finset.Icc 1 (n - 3), (1 / (2 : ℝ) ^ t) := by
          apply Finset.sum_bij (fun j _ => n - 2 - j)
          · intro j hj; obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hj; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
          · intro j₁ hj₁ j₂ hj₂ heq
            have h1 := (Finset.mem_Icc.mp hj₁).2; have h2 := (Finset.mem_Icc.mp hj₂).2; omega
          · intro t ht; obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp ht
            exact ⟨n - 2 - t, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
          · intro _ _; rfl
        rw [hbij] at hle1
        have hgeom := geom_half_sum_lt_one (n - 3)
        have hmul := mul_le_mul_of_nonneg_left hgeom (by positivity : (0 : ℝ) ≤ (1 / 15 : ℝ) * u)
        linarith
    linarith
  have hcast : (3 : ℝ) * ((stuckSet n).card : ℝ) ≤ (4 : ℝ) * ((shellMissing (n - 1)).card : ℝ) := by
    linarith
  exact_mod_cast hcast

/-- Universal constant coupling between stuck values below `10^n` and the top missing shell
`shellMissing n`: for EVERY `n ≥ 2`, `27 * (stuckSet n).card ≤ 4 * (shellMissing n).card`. -/
theorem stuck_card_le_four_27ths_missing_shell {n : ℕ} (hn : 2 ≤ n) :
    27 * (stuckSet n).card ≤ 4 * (shellMissing n).card := by
  have h1 := stuck_card_le_four_thirds_missing_prev_shell hn
  have h2 := missing_shell_hereditary_growth (d := n - 1) (k := 1) (by omega) (by decide)
  rw [show n - 1 + 1 = n by omega, Nat.sub_self, pow_zero, mul_one] at h2
  omega

/-- Unconditional absolute density ceiling on stuck values: for EVERY `n ≥ 2`,
`3 * (stuckSet n).card ≤ 4 * 10 ^ (n - 1)` (i.e. `|stuckSet n| / 10^n ≤ 2/15`). -/
theorem stuck_card_absolute_density_bound {n : ℕ} (hn : 2 ≤ n) :
    3 * (stuckSet n).card ≤ 4 * 10 ^ (n - 1) := by
  have h1 := stuck_card_le_four_27ths_missing_shell hn
  have h2 : (shellMissing n).card ≤ 9 * 10 ^ (n - 1) := by
    calc (shellMissing n).card ≤ (Finset.Ico (10 ^ (n - 1)) (10 ^ n)).card := Finset.card_filter_le _ _
      _ = 10 ^ n - 10 ^ (n - 1) := Nat.card_Ico _ _
      _ = 9 * 10 ^ (n - 1) := by
          have : 10 ^ n = 10 * 10 ^ (n - 1) := by
            conv_lhs => rw [show n = (n - 1) + 1 by omega, pow_succ']
          omega
  omega

/-! ## Excluded families & parity lock on `stuckSet n` -/

/-- No element `x ∈ stuckSet n` in shell `[10^d, 10^(d + 1))` can have `x % 10^d` equal to a
decimal repunit `c * (10^k - 1) / 9` or an even-length odd-zero-digit integer. -/
theorem stuck_not_repunit_and_not_odd_zero {n d x : ℕ} (hx : x ∈ stuckShell n d) :
    (∀ c k : ℕ, 1 ≤ c → c ≤ 9 → 1 ≤ k → x % 10 ^ d ≠ c * (10 ^ k - 1) / 9) ∧
    (∀ m : ℕ, 1 ≤ m → (word m).length % 2 = 0 →
      (∀ t < (word m).length, t % 2 = 1 → (word m).getD t 0 = 0) →
      x % 10 ^ d ≠ m) := by
  have hmiss := (stuck_shell_inj_mod n d).2 x hx
  refine ⟨fun c k hc1 hc9 hk heq => ?_, fun m hm hlen hzero heq => ?_⟩
  · obtain ⟨i, hi, hai⟩ := repunit_attained hc1 (by omega) hk
    exact hmiss.2.2 i hi (hai.trans heq.symm)
  · obtain ⟨i, hi, hai⟩ := even_len_odd_zeros_attained hm hlen hzero
    exact hmiss.2.2 i hi (hai.trans heq.symm)

/-- Every `x = a (k + 1) ∈ stuckSet n` occurring at index `k ≥ 10` satisfies either even start
parity (`cut k % 2 = 0`) or odd start parity with leading digit `1` (`(word x).getD 0 0 = 1`). -/
theorem stuck_parity_or_lead_one {n x k : ℕ} (hk : 10 ≤ k) (hax : a (k + 1) = x)
    (hx : x ∈ stuckSet n) :
    cut k % 2 = 0 ∨ (cut k % 2 = 1 ∧ (word x).getD 0 0 = 1) := by
  obtain ⟨_, d, hlo, hhi, hrem, hno⟩ := Finset.mem_filter.mp hx
  have hst : StuckVal x :=
    ⟨d, hlo, hhi, hrem, fun y hlt hmod j hj => hno y hlt hmod (Or.inr ⟨j + 1, by omega, hj⟩)⟩
  by_cases hpar : cut k % 2 = 0
  · exact Or.inl hpar
  · right
    refine ⟨by omega, ?_⟩
    have hpos : 1 ≤ (word x).getD 0 0 := by
      have : (word x).getD 0 0 ≠ 0 := lead (by have := (step k).1.1; omega)
      omega
    by_contra hne1
    have hge2 : 2 ≤ (word x).getD 0 0 := by omega
    have hev := (stuck_lead_ge_two_even_cut hk hax hst hge2).1
    omega

/-- Coupling to `R1.H2.R2.H2.R1.H3`: if `|shellMissing n| = o(|attainedWithZero n|)` (for every
`C ≥ 1`, eventually `C * |shellMissing n| ≤ |attainedWithZero n|`), then the stuck fraction vanishes
(`∀ C ≥ 1, ∃ N, ∀ n ≥ N, C * |stuckSet n| ≤ |attainedWithZero n|`). -/
theorem missing_shell_little_o_attained_implies_vanishing_stuck
    (ho : ∀ C : ℕ, 1 ≤ C → ∃ N : ℕ, ∀ n ≥ N, C * (shellMissing n).card ≤ (attainedWithZero n).card) :
    ∀ C : ℕ, 1 ≤ C → ∃ N : ℕ, ∀ n ≥ N, C * (stuckSet n).card ≤ (attainedWithZero n).card := by
  intro C hC
  obtain ⟨N, hN⟩ := ho C hC
  refine ⟨max N 2, fun n hn => ?_⟩
  have h1 := stuck_card_le_four_27ths_missing_shell (le_trans (le_max_right N 2) hn)
  have h2 := hN n (le_trans (le_max_left N 2) hn)
  have hle : (stuckSet n).card ≤ (shellMissing n).card := by omega
  exact (Nat.mul_le_mul_left C hle).trans h2

end
end Suffix303

#print axioms Suffix303.stuck_shift_duality
#print axioms Suffix303.stuck_shell_inj_mod
#print axioms Suffix303.stuck_shell_card_le_sum_missing
#print axioms Suffix303.stuck_card_le_weighted_missing
#print axioms Suffix303.stuck_card_le_four_thirds_missing_prev_shell
#print axioms Suffix303.stuck_card_le_four_27ths_missing_shell
#print axioms Suffix303.stuck_card_absolute_density_bound
#print axioms Suffix303.stuck_not_repunit_and_not_odd_zero
#print axioms Suffix303.stuck_parity_or_lead_one
#print axioms Suffix303.missing_shell_little_o_attained_implies_vanishing_stuck
