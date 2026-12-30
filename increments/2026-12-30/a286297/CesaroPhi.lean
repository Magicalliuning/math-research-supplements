import ShiftFreeL1

/-!
# Cesàro-Average Early Bound + Constant-Free Upper-Slope-Free Two-Sided `Φ`-Energy Reduction

Strictly weakens BOTH `H1` and `H2` of `ShiftFreeL1` (`oeis-a286297.R1.H2.R5`) and
`ShiftFreeLogCost` (`oeis-a286297.R1.H2.R4`) simultaneously for ALL `v ≥ 1`:

1. **`H1` (Pure Cesàro-average one-sided early bound, zero pointwise bound!)**:
   For every `v ≥ 1` whose smaller values cover all columns, for the `v`-rays `r`:
   `∃ C : ℝ, ∀ s ≥ 2, ∑_{i < s, i < r i} max 0 (√2 (r i - i) - i) ≤ (log s / √2 + C) * s`.
   Allows arbitrary sparse early spikes (e.g. `√2 g - x(g) = √g`)!
2. **`H2` (Constant-free, shift-free, upper-slope-free two-sided logarithmic `Φ`-energy)**:
   For every `v ≥ 1` whose smaller values cover all columns, for `r`, `g₀`, `x` (`V (x g + g) (-g) = v`),
   `∀ ε > 0, ∀ M₁, ∃ M ≥ M₁`,
   `(∑_{i < M, 1 ≤ i < r i} log(1 + (i - √2(r i - i))² / ((r i - i) * i))) +`
   `(∑_{g ∈ Icc g₀ M, 1 ≤ x g} log(1 + (x g - √2 g)² / (g * x g))) ≤ ε * log M`.
   Eliminates BOTH the worst-case upper slope `x(g) ≤ (1 + δ) √2 g` AND any fixed constant `1/20`!

Zero `sorry`, zero `set_option`, default 200,000 heartbeats.
-/

namespace OMA.CesaroPhi
open Finset MeasureTheory intervalIntegral
open OMA.S_oeis_a286297 OMA.R_oeis_a286297_R1_H2_R1
open OMA.R_oeis_a286297_R1_H2_R1.Diag
open OMA.R_oeis_a286297_R1_H2_R1_H2_R4
open OMA.TriangleSlack
open OMA.LogCost
open OMA.ShiftFreeLogCost
open scoped Classical

section Sec_CesaroHelpers

/-- `Phi` is monotone increasing on `[1, ∞)`, by `(b - 1)²/b - (a - 1)²/a = (b - a)(a b - 1)/(a b) ≥ 0`. -/
lemma Phi_mono_ge_one {a b : ℝ} (ha : 1 ≤ a) (hab : a ≤ b) : Phi a ≤ Phi b := by
  unfold Phi
  have ha_pos : 0 < a := by linarith
  have hb_pos : 0 < b := by linarith
  have huv_nn : 0 ≤ u0 * v0 := mul_nonneg u0_pos.le v0_pos.le
  have h1a : 0 < 1 + u0 * v0 * (a - 1) ^ 2 / a := by
    have : 0 ≤ u0 * v0 * (a - 1) ^ 2 / a := by positivity
    linarith
  apply Real.log_le_log h1a
  have hdiff : (b - 1) ^ 2 / b - (a - 1) ^ 2 / a = (b - a) * (a * b - 1) / (a * b) := by
    field_simp [ha_pos.ne', hb_pos.ne']; ring
  have hnn : 0 ≤ (b - a) * (a * b - 1) / (a * b) := by
    have h1 : 0 ≤ b - a := by linarith
    have h2 : 0 ≤ a * b - 1 := by nlinarith
    positivity
  have hle : (a - 1) ^ 2 / a ≤ (b - 1) ^ 2 / b := by linarith
  have hmul : u0 * v0 * ((a - 1) ^ 2 / a) ≤ u0 * v0 * ((b - 1) ^ 2 / b) :=
    mul_le_mul_of_nonneg_left hle huv_nn
  have heq1 : u0 * v0 * (a - 1) ^ 2 / a = u0 * v0 * ((a - 1) ^ 2 / a) := by ring
  have heq2 : u0 * v0 * (b - 1) ^ 2 / b = u0 * v0 * ((b - 1) ^ 2 / b) := by ring
  linarith

/-- Truncation `z_cut(i, N)` never increases `Phi` relative to `i / (s2 * k)`. -/
lemma Phi_zcut_le_Phi {i k : ℕ} {N : ℝ} (_hi : 1 ≤ i) (hk : 1 ≤ k) :
    Phi (min (i : ℝ) (max N (s2 * (k : ℝ))) / (s2 * (k : ℝ))) ≤
      Phi ((i : ℝ) / (s2 * (k : ℝ))) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hsk_pos : 0 < s2 * (k : ℝ) := mul_pos s2_pos hk_pos
  by_cases hle : (i : ℝ) ≤ s2 * (k : ℝ)
  · have hmin : min (i : ℝ) (max N (s2 * (k : ℝ))) = (i : ℝ) :=
      min_eq_left (hle.trans (le_max_right _ _))
    rw [hmin]
  · push Not at hle
    have hge1 : 1 ≤ min (i : ℝ) (max N (s2 * (k : ℝ))) / (s2 * (k : ℝ)) := by
      rw [one_le_div hsk_pos]
      exact le_min hle.le (le_max_right _ _)
    have hle2 : min (i : ℝ) (max N (s2 * (k : ℝ))) / (s2 * (k : ℝ)) ≤ (i : ℝ) / (s2 * (k : ℝ)) :=
      div_le_div_of_nonneg_right (min_le_left _ _) hsk_pos.le
    exact Phi_mono_ge_one hge1 hle2

/-- Universal two-sided shift-free pointwise `Φ`-bound for ALL `1 ≤ i`, ALL `k ≥ 20 * |c|`
(both early `i < √2 k` AND late `i > √2 k`, with ZERO upper-slope or pointwise early assumption!). -/
lemma phi_shift_free_two_sided {k g i : ℕ} {c : ℤ}
    (hi : 1 ≤ i) (hg : 1 ≤ g) (hk_abs : 20 * c.natAbs ≤ k) (hg_int : (g : ℤ) = (k : ℤ) - c) :
    Phi ((i : ℝ) / (s2 * (k : ℝ))) ≤
      Real.log (1 + ((i : ℝ) - s2 * (g : ℝ)) ^ 2 / ((g : ℝ) * (i : ℝ))) +
        100 * (c : ℝ) ^ 2 / (k : ℝ) ^ 2 := by
  have hi_pos : (0 : ℝ) < (i : ℝ) := by exact_mod_cast hi
  have hg_pos : (0 : ℝ) < (g : ℝ) := by exact_mod_cast hg
  have hk_pos_n : 0 < k := by omega
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk_pos_n
  have hsk_pos : 0 < s2 * (k : ℝ) := mul_pos s2_pos hk_pos
  have hgR : (g : ℝ) = (k : ℝ) - (c : ℝ) := by exact_mod_cast hg_int
  have hc_abs : |(c : ℝ)| = (c.natAbs : ℝ) := by
    rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
  have h20c : 20 * |(c : ℝ)| ≤ (k : ℝ) := by rw [hc_abs]; exact_mod_cast hk_abs
  have hg_le_k : (g : ℝ) ≤ (21 / 20 : ℝ) * (k : ℝ) := by
    have hneg := neg_le_abs (c : ℝ)
    linarith
  have huv_nn : 0 ≤ u0 * v0 := mul_nonneg u0_pos.le v0_pos.le
  have huv_lt : u0 * v0 < 1 / 4 := u0_mul_v0_lt_quarter
  have harg_eq : u0 * v0 * ((i : ℝ) / (s2 * (k : ℝ)) - 1) ^ 2 / ((i : ℝ) / (s2 * (k : ℝ))) =
      u0 * v0 * ((i : ℝ) - s2 * (k : ℝ)) ^ 2 / (s2 * (k : ℝ) * (i : ℝ)) := by
    field_simp [hsk_pos.ne', hi_pos.ne', s2_pos.ne', hk_pos.ne']
  have hlog_nn : 0 ≤ Real.log (1 + ((i : ℝ) - s2 * (g : ℝ)) ^ 2 / ((g : ℝ) * (i : ℝ))) := by
    apply Real.log_nonneg
    have : 0 ≤ ((i : ℝ) - s2 * (g : ℝ)) ^ 2 / ((g : ℝ) * (i : ℝ)) := by positivity
    linarith
  have hshift : (i : ℝ) - s2 * (k : ℝ) = ((i : ℝ) - s2 * (g : ℝ)) - s2 * (c : ℝ) := by
    rw [hgR]; ring
  by_cases hsmall : |(i : ℝ) - s2 * (g : ℝ)| ≤ 10 * s2 * |(c : ℝ)|
  · -- Small deviation: `|i - √2 k| ≤ 11 √2 |c|` and `i ≥ (9/20) √2 k`, giving `≤ 100 c² / k²`!
    have hdiff_le : |(i : ℝ) - s2 * (k : ℝ)| ≤ 11 * s2 * |(c : ℝ)| := by
      rw [hshift]
      have h1 := abs_sub ((i : ℝ) - s2 * (g : ℝ)) (s2 * (c : ℝ))
      rw [abs_mul, abs_of_pos s2_pos] at h1
      linarith
    have hi_ge : (9 / 20 : ℝ) * (s2 * (k : ℝ)) ≤ (i : ℝ) := by
      have h1 := (abs_le.mp hdiff_le).1
      have h2 : 11 * s2 * |(c : ℝ)| ≤ (11 / 20 : ℝ) * (s2 * (k : ℝ)) := by nlinarith [s2_pos]
      linarith
    have hsq_le : ((i : ℝ) - s2 * (k : ℝ)) ^ 2 ≤ 242 * (c : ℝ) ^ 2 := by
      have h1 : ((i : ℝ) - s2 * (k : ℝ)) ^ 2 ≤ (11 * s2 * |(c : ℝ)|) ^ 2 := by
        rw [← sq_abs ((i : ℝ) - s2 * (k : ℝ))]
        exact sq_le_sq' (by nlinarith [abs_nonneg ((i : ℝ) - s2 * (k : ℝ)), abs_nonneg (c : ℝ), s2_pos]) hdiff_le
      have h2 : (11 * s2 * |(c : ℝ)|) ^ 2 = 242 * (c : ℝ) ^ 2 := by
        rw [mul_pow, mul_pow, s2_sq, sq_abs]; ring
      linarith
    have hden_ge : (9 / 10 : ℝ) * (k : ℝ) ^ 2 ≤ s2 * (k : ℝ) * (i : ℝ) := by
      have h1 : (9 / 20 : ℝ) * (s2 * (k : ℝ)) * (s2 * (k : ℝ)) ≤ s2 * (k : ℝ) * (i : ℝ) := by
        nlinarith [hsk_pos]
      have h2 : (9 / 20 : ℝ) * (s2 * (k : ℝ)) * (s2 * (k : ℝ)) = (9 / 10 : ℝ) * (k : ℝ) ^ 2 := by
        nlinarith [s2_sq]
      linarith
    have hfrac : u0 * v0 * ((i : ℝ) - s2 * (k : ℝ)) ^ 2 / (s2 * (k : ℝ) * (i : ℝ)) ≤
        100 * (c : ℝ) ^ 2 / (k : ℝ) ^ 2 := by
      rw [div_le_div_iff₀ (mul_pos hsk_pos hi_pos) (sq_pos_of_pos hk_pos)]
      have hnum : u0 * v0 * ((i : ℝ) - s2 * (k : ℝ)) ^ 2 ≤ 61 * (c : ℝ) ^ 2 := by
        nlinarith [sq_nonneg ((i : ℝ) - s2 * (k : ℝ)), sq_nonneg (c : ℝ)]
      have hc2_nn : 0 ≤ (c : ℝ) ^ 2 := sq_nonneg _
      have hk2_pos : 0 < (k : ℝ) ^ 2 := sq_pos_of_pos hk_pos
      nlinarith
    have hphi_le : Phi ((i : ℝ) / (s2 * (k : ℝ))) ≤
        u0 * v0 * ((i : ℝ) - s2 * (k : ℝ)) ^ 2 / (s2 * (k : ℝ) * (i : ℝ)) := by
      unfold Phi
      rw [harg_eq]
      have hpos : 0 < 1 + u0 * v0 * ((i : ℝ) - s2 * (k : ℝ)) ^ 2 / (s2 * (k : ℝ) * (i : ℝ)) := by
        have : 0 ≤ u0 * v0 * ((i : ℝ) - s2 * (k : ℝ)) ^ 2 / (s2 * (k : ℝ) * (i : ℝ)) := by positivity
        linarith
      linarith [Real.log_le_sub_one_of_pos hpos]
    linarith
  · -- Large deviation: `|i - √2 k| ≤ (11/10) |i - √2 g|` and `k ≥ (20/21) g`!
    push Not at hsmall
    have hdiff_le : |(i : ℝ) - s2 * (k : ℝ)| ≤ (11 / 10 : ℝ) * |(i : ℝ) - s2 * (g : ℝ)| := by
      rw [hshift]
      have h1 := abs_sub ((i : ℝ) - s2 * (g : ℝ)) (s2 * (c : ℝ))
      rw [abs_mul, abs_of_pos s2_pos] at h1
      linarith only [h1, hsmall]
    have hsq_le : ((i : ℝ) - s2 * (k : ℝ)) ^ 2 ≤ (121 / 100 : ℝ) * ((i : ℝ) - s2 * (g : ℝ)) ^ 2 := by
      have h1 : ((i : ℝ) - s2 * (k : ℝ)) ^ 2 ≤ ((11 / 10 : ℝ) * |(i : ℝ) - s2 * (g : ℝ)|) ^ 2 := by
        rw [← sq_abs ((i : ℝ) - s2 * (k : ℝ))]
        exact sq_le_sq' (by linarith only [abs_nonneg ((i : ℝ) - s2 * (k : ℝ)), abs_nonneg ((i : ℝ) - s2 * (g : ℝ))]) hdiff_le
      have h2 : ((11 / 10 : ℝ) * |(i : ℝ) - s2 * (g : ℝ)|) ^ 2 = (121 / 100 : ℝ) * ((i : ℝ) - s2 * (g : ℝ)) ^ 2 := by
        rw [mul_pow, sq_abs]; ring
      linarith only [h1, h2]
    have hsk_ge : (g : ℝ) ≤ s2 * (k : ℝ) := by
      have hgk : (20 / 21 : ℝ) * (g : ℝ) ≤ (k : ℝ) := by linarith only [hg_le_k]
      nlinarith only [hgk, s2_gt, hg_pos]
    have hfrac : u0 * v0 * ((i : ℝ) - s2 * (k : ℝ)) ^ 2 / (s2 * (k : ℝ) * (i : ℝ)) ≤
        ((i : ℝ) - s2 * (g : ℝ)) ^ 2 / ((g : ℝ) * (i : ℝ)) := by
      rw [div_le_div_iff₀ (mul_pos hsk_pos hi_pos) (mul_pos hg_pos hi_pos)]
      have hsq_nn : 0 ≤ ((i : ℝ) - s2 * (g : ℝ)) ^ 2 := sq_nonneg _
      have hnum : u0 * v0 * ((i : ℝ) - s2 * (k : ℝ)) ^ 2 ≤ ((i : ℝ) - s2 * (g : ℝ)) ^ 2 := by
        have h1 : u0 * v0 * ((i : ℝ) - s2 * (k : ℝ)) ^ 2 ≤ (1 / 4 : ℝ) * ((121 / 100 : ℝ) * ((i : ℝ) - s2 * (g : ℝ)) ^ 2) :=
          mul_le_mul huv_lt.le hsq_le (sq_nonneg _) (by norm_num)
        linarith only [h1, hsq_nn]
      have hden : (g : ℝ) * (i : ℝ) ≤ s2 * (k : ℝ) * (i : ℝ) :=
        mul_le_mul_of_nonneg_right hsk_ge hi_pos.le
      exact mul_le_mul hnum hden (mul_nonneg hg_pos.le hi_pos.le) hsq_nn
    have hphi_le : Phi ((i : ℝ) / (s2 * (k : ℝ))) ≤
        Real.log (1 + ((i : ℝ) - s2 * (g : ℝ)) ^ 2 / ((g : ℝ) * (i : ℝ))) := by
      unfold Phi
      rw [harg_eq]
      have hpos : 0 < 1 + u0 * v0 * ((i : ℝ) - s2 * (k : ℝ)) ^ 2 / (s2 * (k : ℝ) * (i : ℝ)) := by
        have : 0 ≤ u0 * v0 * ((i : ℝ) - s2 * (k : ℝ)) ^ 2 / (s2 * (k : ℝ) * (i : ℝ)) := by positivity
        linarith only [this]
      exact Real.log_le_log hpos (by linarith only [hfrac])
    have htail_nn : 0 ≤ 100 * (c : ℝ) ^ 2 / (k : ℝ) ^ 2 := by positivity
    linarith only [hphi_le, htail_nn]

/-- Arithmetic progression upper bound: `∑_{k ∈ Icc 1 m} max 0 (s - √2 k) ≤ s² / (2 √2)` with ZERO error! -/
lemma sum_max_sub_s2_le (s : ℝ) (hs : 0 ≤ s) (m : ℕ) :
    ∑ k ∈ Icc 1 m, max 0 (s - s2 * (k : ℝ)) ≤ s ^ 2 / (2 * s2) := by
  let m₀ : ℕ := min m ⌊s / s2⌋₊
  have hsub : ∑ k ∈ Icc 1 m, max 0 (s - s2 * (k : ℝ)) = ∑ k ∈ Icc 1 m₀, (s - s2 * (k : ℝ)) := by
    have hsplit : Icc 1 m = Icc 1 m₀ ∪ Icc (m₀ + 1) m := by
      ext k; simp only [mem_Icc, mem_union]; omega
    have hdisj : Disjoint (Icc 1 m₀) (Icc (m₀ + 1) m) := by
      rw [disjoint_left]; intro k h1 h2; simp only [mem_Icc] at h1 h2; omega
    rw [hsplit, sum_union hdisj]
    have h1 : ∑ k ∈ Icc 1 m₀, max 0 (s - s2 * (k : ℝ)) = ∑ k ∈ Icc 1 m₀, (s - s2 * (k : ℝ)) := by
      apply sum_congr rfl; intro k hk
      have hk_le : k ≤ ⌊s / s2⌋₊ := le_trans (mem_Icc.mp hk).2 (min_le_right _ _)
      have hkR : (k : ℝ) ≤ s / s2 := le_trans (by exact_mod_cast hk_le) (Nat.floor_le (div_nonneg hs s2_pos.le))
      have hsk : s2 * (k : ℝ) ≤ s := by
        have := (le_div_iff₀ s2_pos).mp hkR; linarith
      exact max_eq_right (by linarith)
    have h2 : ∑ k ∈ Icc (m₀ + 1) m, max 0 (s - s2 * (k : ℝ)) = 0 := by
      apply sum_eq_zero; intro k hk
      have hkm := mem_Icc.mp hk
      have hlt : ⌊s / s2⌋₊ < k := by dsimp [m₀] at hkm; omega
      have hgt : s / s2 < (k : ℝ) := (Nat.floor_lt (div_nonneg hs s2_pos.le)).mp hlt
      have hsk : s < s2 * (k : ℝ) := by
        have := (div_lt_iff₀ s2_pos).mp hgt; linarith
      exact max_eq_left (by linarith)
    rw [h1, h2, add_zero]
  rw [hsub]
  have hsum_k : (∑ k ∈ Icc 1 m₀, (k : ℝ)) = (m₀ : ℝ) * ((m₀ : ℝ) + 1) / 2 := by
    have h1 : ∑ k ∈ Icc 1 m₀, k = ∑ k ∈ range (m₀ + 1), k := by
      have : range (m₀ + 1) = insert 0 (Icc 1 m₀) := by
        ext k; simp only [mem_range, mem_insert, mem_Icc]; omega
      rw [this, sum_insert (by simp), zero_add]
    have h2 : 2 * (∑ k ∈ range (m₀ + 1), k) = m₀ * (m₀ + 1) := by
      have := Finset.sum_range_id_mul_two (m₀ + 1)
      simp only [Nat.add_sub_cancel] at this
      linarith
    have h3 : (2 : ℝ) * (∑ k ∈ Icc 1 m₀, (k : ℝ)) = (m₀ : ℝ) * ((m₀ : ℝ) + 1) := by
      have hcast : ((2 * ∑ k ∈ Icc 1 m₀, k : ℕ) : ℝ) = ((m₀ * (m₀ + 1) : ℕ) : ℝ) := by
        rw [h1, h2]
      push_cast at hcast; linarith
    linarith
  have heval : ∑ k ∈ Icc 1 m₀, (s - s2 * (k : ℝ)) =
      (m₀ : ℝ) * s - s2 * ((m₀ : ℝ) * ((m₀ : ℝ) + 1) / 2) := by
    rw [sum_sub_distrib, sum_const, Nat.card_Icc, nsmul_eq_mul, ← mul_sum, hsum_k]
    have hcard : ((m₀ + 1 - 1 : ℕ) : ℝ) = (m₀ : ℝ) := by simp
    rw [hcard]
  rw [heval]
  have hid : s ^ 2 / (2 * s2) - ((m₀ : ℝ) * s - s2 * ((m₀ : ℝ) * ((m₀ : ℝ) + 1) / 2)) =
      (s - s2 * (m₀ : ℝ)) ^ 2 / (2 * s2) + s2 * (m₀ : ℝ) / 2 := by
    field_simp [s2_pos.ne']
    nlinarith [s2_sq]
  have hnn : 0 ≤ (s - s2 * (m₀ : ℝ)) ^ 2 / (2 * s2) + s2 * (m₀ : ℝ) / 2 := by
    have := s2_pos; positivity
  linarith

/-- Pure shift-free Cesàro-average early bound implies the exact `D(s) ≤ (A / √2 + 2) * s` upper bound
needed by the FTC telescoping integral! -/
lemma D_upper_from_cesaro {v : ℕ} (r : ℕ → ℕ)
    (hr : ∀ i, i ≤ 2 * r i ∧ a (r i * r i + i) = v)
    (c : ℤ) (C_ces : ℝ) (hCces_nn : 0 ≤ C_ces)
    (hces : ∀ s : ℕ, 2 ≤ s →
      (∑ i ∈ (range s).filter (fun i => i < r i),
        max 0 (s2 * ((r i - i : ℕ) : ℝ) - (i : ℝ))) ≤
        (Real.log (s : ℝ) / s2 + C_ces) * (s : ℝ)) :
    let J := (-c).toNat
    let C := c.toNat
    let U (i : ℕ) := i + J < r i + C
    let K_ces : ℝ := s2 * (2 * C_ces + 2 * s2 * |(c : ℝ)| + s2 * (C : ℝ) ^ 2 + 4)
    ∀ (N : ℕ) (s : ℝ), 10 ≤ N → u0 * (N : ℝ) ≤ s → s ≤ (N : ℝ) →
      Hsum U s - s ^ 2 / (2 * s2) ≤ ((Real.log (N : ℝ) + K_ces) / s2 + 2) * s := by
  intro J C U K_ces N s hN10 hs_lo hs_hi
  let h (i : ℕ) : ℕ := r i + C - (i + J)
  have hh_pos (i : ℕ) (hUi : U i) : 1 ≤ h i := by dsimp [U, h] at hUi ⊢; omega
  have hh_inj (i₁ i₂ : ℕ) (h1 : U i₁) (h2 : U i₂) (heq : h i₁ = h i₂) : i₁ = i₂ :=
    projection_inj_Y r hr i₁ i₂ (Or.inl (by dsimp [U, h] at h1 h2 heq; omega))
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hs_ge2 : (2 : ℝ) ≤ s := by
    have hN10R : (10 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN10
    have hu0 : (4 / 10 : ℝ) < u0 := by unfold u0; linarith [s2_gt_1414]
    nlinarith
  have hs_nn : 0 ≤ s := by linarith
  let n : ℕ := ⌊s⌋₊ + 1
  have hn_gt : ⌊s⌋₊ < n := by dsimp [n]; omega
  have hn_ge2 : 2 ≤ n := by
    have : 2 ≤ ⌊s⌋₊ := Nat.le_floor hs_ge2
    dsimp [n]; omega
  have hn_le_s1 : (n : ℝ) ≤ s + 1 := by
    dsimp [n]; push_cast; linarith [Nat.floor_le hs_nn]
  have hn_le_2s : (n : ℝ) ≤ 2 * s := by linarith
  have hH_eq := Hsum_eq_sum_range_max U hs_nn hn_gt
  -- Split `max 0 (s - i) ≤ max 0 (s - √2 h i) + max 0 (√2 h i - i)`
  have hpt (i : ℕ) : max 0 (s - (i : ℝ)) ≤ max 0 (s - s2 * (h i : ℝ)) + max 0 (s2 * (h i : ℝ) - (i : ℝ)) :=
    max_le (add_nonneg (le_max_left _ _) (le_max_left _ _))
      (by linarith only [le_max_right (0 : ℝ) (s - s2 * (h i : ℝ)), le_max_right (0 : ℝ) (s2 * (h i : ℝ) - (i : ℝ))])
  have hsum_split : Hsum U s ≤
      (∑ i ∈ (range n).filter U, max 0 (s - s2 * (h i : ℝ))) +
      (∑ i ∈ (range n).filter U, max 0 (s2 * (h i : ℝ) - (i : ℝ))) := by
    rw [hH_eq, ← sum_add_distrib]
    exact sum_le_sum (fun i _ => hpt i)
  -- First sum `≤ s² / (2 √2)` via injectivity of `h` and `sum_max_sub_s2_le`!
  have hsum1 : ∑ i ∈ (range n).filter U, max 0 (s - s2 * (h i : ℝ)) ≤ s ^ 2 / (2 * s2) := by
    let M : ℕ := ((range n).filter U).sup h
    have hsub : ((range n).filter U).image h ⊆ Icc 1 M := by
      intro k hk
      obtain ⟨i, hi, rfl⟩ := mem_image.mp hk
      exact mem_Icc.mpr ⟨hh_pos i (mem_filter.mp hi).2, le_sup (f := h) hi⟩
    calc ∑ i ∈ (range n).filter U, max 0 (s - s2 * (h i : ℝ))
        = ∑ k ∈ ((range n).filter U).image h, max 0 (s - s2 * (k : ℝ)) := by
          rw [sum_image (fun i₁ hi₁ i₂ hi₂ heq =>
            hh_inj i₁ i₂ (mem_filter.mp hi₁).2 (mem_filter.mp hi₂).2 heq)]
      _ ≤ ∑ k ∈ Icc 1 M, max 0 (s - s2 * (k : ℝ)) :=
          sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => le_max_left _ _)
      _ ≤ s ^ 2 / (2 * s2) := sum_max_sub_s2_le s hs_nn M
  -- Second sum: split `U` into `i < r i` (zero-cut) vs `r i ≤ i` (at most `C` elements with `h i ≤ C`)!
  let S_neg := (range n).filter (fun i => U i ∧ i < r i)
  let S_pos := (range n).filter (fun i => U i ∧ ¬ (i < r i))
  have hpart : (range n).filter U = S_neg ∪ S_pos := by
    ext i; simp only [S_neg, S_pos, mem_filter, mem_union]; tauto
  have hdisj : Disjoint S_neg S_pos := by
    rw [disjoint_left]; intro i h1 h2
    exact (mem_filter.mp h2).2.2 (mem_filter.mp h1).2.2
  have hS_neg_bd : ∑ i ∈ S_neg, max 0 (s2 * (h i : ℝ) - (i : ℝ)) ≤
      (∑ i ∈ (range n).filter (fun i => i < r i), max 0 (s2 * ((r i - i : ℕ) : ℝ) - (i : ℝ))) +
      s2 * |(c : ℝ)| * (n : ℝ) := by
    have hpt_n (i : ℕ) (hi : i ∈ S_neg) :
        max 0 (s2 * (h i : ℝ) - (i : ℝ)) ≤
          max 0 (s2 * ((r i - i : ℕ) : ℝ) - (i : ℝ)) + s2 * |(c : ℝ)| := by
      have ⟨hUi, hilt⟩ := (mem_filter.mp hi).2
      have hhi : (h i : ℝ) = ((r i - i : ℕ) : ℝ) + (c : ℝ) := by
        have hint : ((h i : ℕ) : ℤ) = (((r i - i : ℕ) : ℤ)) + c := by
          dsimp [h, J, C, U] at hUi ⊢; omega
        exact_mod_cast hint
      rw [hhi]
      have hc_le : (c : ℝ) ≤ |(c : ℝ)| := le_abs_self _
      have hnn : 0 ≤ s2 * |(c : ℝ)| := mul_nonneg s2_pos.le (abs_nonneg _)
      exact max_le (by linarith [le_max_left (0 : ℝ) (s2 * ((r i - i : ℕ) : ℝ) - (i : ℝ))])
        (by nlinarith [s2_pos, le_max_right (0 : ℝ) (s2 * ((r i - i : ℕ) : ℝ) - (i : ℝ))])
    calc ∑ i ∈ S_neg, max 0 (s2 * (h i : ℝ) - (i : ℝ))
        ≤ ∑ i ∈ S_neg, (max 0 (s2 * ((r i - i : ℕ) : ℝ) - (i : ℝ)) + s2 * |(c : ℝ)|) :=
          sum_le_sum hpt_n
      _ = (∑ i ∈ S_neg, max 0 (s2 * ((r i - i : ℕ) : ℝ) - (i : ℝ))) + (S_neg.card : ℝ) * (s2 * |(c : ℝ)|) := by
          rw [sum_add_distrib, sum_const, nsmul_eq_mul]
      _ ≤ (∑ i ∈ (range n).filter (fun i => i < r i), max 0 (s2 * ((r i - i : ℕ) : ℝ) - (i : ℝ))) +
          (n : ℝ) * (s2 * |(c : ℝ)|) := by
          have hsub1 : S_neg ⊆ (range n).filter (fun i => i < r i) := fun i hi =>
            mem_filter.mpr ⟨(mem_filter.mp hi).1, (mem_filter.mp hi).2.2⟩
          have hle1 := sum_le_sum_of_subset_of_nonneg hsub1 (fun i _ _ => le_max_left (0 : ℝ) (s2 * ((r i - i : ℕ) : ℝ) - (i : ℝ)))
          have hcard : (S_neg.card : ℝ) ≤ (n : ℝ) := by
            have : S_neg.card ≤ (range n).card := card_le_card (filter_subset _ _)
            rw [card_range] at this; exact_mod_cast this
          have hnn : 0 ≤ s2 * |(c : ℝ)| := mul_nonneg s2_pos.le (abs_nonneg _)
          have hmul := mul_le_mul_of_nonneg_right hcard hnn
          linarith only [hle1, hmul]
      _ = _ := by ring
  have hS_pos_bd : ∑ i ∈ S_pos, max 0 (s2 * (h i : ℝ) - (i : ℝ)) ≤ s2 * (C : ℝ) ^ 2 := by
    have hcard_le : S_pos.card ≤ C := by
      have himg : S_pos.image h ⊆ Icc 1 C := by
        intro k hk
        obtain ⟨i, hi, rfl⟩ := mem_image.mp hk
        have ⟨hUi, hnlt⟩ := (mem_filter.mp hi).2
        refine mem_Icc.mpr ⟨hh_pos i hUi, ?_⟩
        dsimp [h, U, J, C] at hUi hnlt ⊢; omega
      have h1 := card_le_card himg
      rw [card_image_of_injOn (fun i₁ hi₁ i₂ hi₂ heq =>
        hh_inj i₁ i₂ (mem_filter.mp hi₁).2.1 (mem_filter.mp hi₂).2.1 heq), Nat.card_Icc] at h1
      omega
    have hpt_p (i : ℕ) (hi : i ∈ S_pos) : max 0 (s2 * (h i : ℝ) - (i : ℝ)) ≤ s2 * (C : ℝ) := by
      have ⟨hUi, hnlt⟩ := (mem_filter.mp hi).2
      have hhiC : h i ≤ C := by dsimp [h, U, J, C] at hUi hnlt ⊢; omega
      have hhiR : (h i : ℝ) ≤ (C : ℝ) := by exact_mod_cast hhiC
      exact max_le (mul_nonneg s2_pos.le (Nat.cast_nonneg C)) (by nlinarith [s2_pos, Nat.cast_nonneg (α := ℝ) i])
    calc ∑ i ∈ S_pos, max 0 (s2 * (h i : ℝ) - (i : ℝ))
        ≤ ∑ _i ∈ S_pos, (s2 * (C : ℝ)) := sum_le_sum hpt_p
      _ = (S_pos.card : ℝ) * (s2 * (C : ℝ)) := by rw [sum_const, nsmul_eq_mul]
      _ ≤ (C : ℝ) * (s2 * (C : ℝ)) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hcard_le) (mul_nonneg s2_pos.le (Nat.cast_nonneg C))
      _ = s2 * (C : ℝ) ^ 2 := by ring
  -- Combine with `hces n hn_ge2`
  have hces_n := hces n hn_ge2
  have hlog_n : Real.log (n : ℝ) ≤ Real.log (N : ℝ) + 1 := by
    have hn_le_2N : (n : ℝ) ≤ 2 * (N : ℝ) := by
      have hN10R : (10 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN10
      linarith
    have hlog2 : Real.log 2 ≤ 1 := by
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num); linarith
    calc Real.log (n : ℝ) ≤ Real.log (2 * (N : ℝ)) :=
          Real.log_le_log (by exact_mod_cast (show 0 < n by omega)) hn_le_2N
      _ = Real.log 2 + Real.log (N : ℝ) := Real.log_mul (by norm_num) hN_pos.ne'
      _ ≤ Real.log (N : ℝ) + 1 := by linarith
  have hlogN_nn : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ N by omega))
  have hlogN_le_s : Real.log (N : ℝ) / s2 ≤ s := by
    have h1' : Real.log (N : ℝ) ≤ (N : ℝ) / 2 := by
      have h2 := Real.log_le_sub_one_of_pos (show 0 < (N : ℝ) / 2 by positivity)
      rw [Real.log_div hN_pos.ne' (by norm_num)] at h2
      have hlog2 : Real.log 2 ≤ 1 := by
        have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num); linarith
      linarith
    have hu0s2 : (1 / 2 : ℝ) < u0 * s2 := by
      have : u0 * s2 = 2 - s2 := by unfold u0; nlinarith [s2_sq]
      linarith [s2_lt]
    have hsu : u0 * (N : ℝ) * s2 ≤ s * s2 := mul_le_mul_of_nonneg_right hs_lo s2_pos.le
    rw [div_le_iff₀ s2_pos]
    nlinarith only [hsu, h1', hu0s2, hN_pos]
  have hsum2 : ∑ i ∈ (range n).filter U, max 0 (s2 * (h i : ℝ) - (i : ℝ)) ≤
      ((Real.log (N : ℝ) + K_ces) / s2 + 2) * s := by
    rw [hpart, sum_union hdisj]
    have h1 : (Real.log (n : ℝ) / s2 + C_ces) * (n : ℝ) ≤
        (Real.log (N : ℝ) / s2 + 1 / s2 + C_ces) * (s + 1) := by
      have hdiv : Real.log (n : ℝ) / s2 ≤ (Real.log (N : ℝ) + 1) / s2 :=
        div_le_div_of_nonneg_right hlog_n s2_pos.le
      have hnn : 0 ≤ Real.log (N : ℝ) / s2 + 1 / s2 + C_ces := by have := s2_pos; positivity
      have hrew : (Real.log (N : ℝ) + 1) / s2 = Real.log (N : ℝ) / s2 + 1 / s2 := by ring
      exact mul_le_mul (by linarith only [hdiv, hrew]) hn_le_s1 (Nat.cast_nonneg n) hnn
    have h1_s2 : (1 / s2 : ℝ) ≤ 1 := by rw [div_le_one s2_pos]; linarith [s2_gt]
    have hK_eq : (Real.log (N : ℝ) + K_ces) / s2 + 2 =
        Real.log (N : ℝ) / s2 + 2 * C_ces + 2 * s2 * |(c : ℝ)| + s2 * (C : ℝ) ^ 2 + 6 := by
      dsimp [K_ces]; field_simp [s2_pos.ne']; ring
    rw [hK_eq]
    have h_c_extra : s2 * |(c : ℝ)| * (n : ℝ) ≤ 2 * s2 * |(c : ℝ)| * s := by
      have hnn : 0 ≤ s2 * |(c : ℝ)| := mul_nonneg s2_pos.le (abs_nonneg _)
      have := mul_le_mul_of_nonneg_left hn_le_2s hnn
      linarith only [this]
    have h_C2_extra : s2 * (C : ℝ) ^ 2 ≤ s2 * (C : ℝ) ^ 2 * s := by
      have hnn : 0 ≤ s2 * (C : ℝ) ^ 2 := by have := s2_pos; positivity
      nlinarith only [hnn, hs_ge2]
    have h_exp : (Real.log (N : ℝ) / s2 + 1 / s2 + C_ces) * (s + 1) ≤
        (Real.log (N : ℝ) / s2 + 2 * C_ces + 4) * s := by
      nlinarith only [hlogN_le_s, h1_s2, hCces_nn, hs_ge2]
    have h_rem : (Real.log (N : ℝ) / s2 + 2 * C_ces + 4) * s + 2 * s2 * |(c : ℝ)| * s + s2 * (C : ℝ) ^ 2 * s ≤
        (Real.log (N : ℝ) / s2 + 2 * C_ces + 2 * s2 * |(c : ℝ)| + s2 * (C : ℝ) ^ 2 + 6) * s := by
      nlinarith only [hs_ge2]
    linarith only [hS_neg_bd, hS_pos_bd, hces_n, h1, h_c_extra, h_C2_extra, h_exp, h_rem]
  linarith

end Sec_CesaroHelpers

-- SPLICE_CESARO_LOG_COST_HERE

section Sec_CesaroMain

/-- **UNCONDITIONAL CESÀRO + TWO-SIDED `Φ`-ENERGY REFUTATION FOR ANY `v ≥ 1`**:
Refutes any least omitted column `c` for any `v ≥ 1` using ONLY:
1. Shift-free Cesàro-average one-sided early bound (`∑_{i < s, i < r i} max 0 (√2(r i - i) - i) ≤ (log s / √2 + C_ces) * s`),
2. Constant-free, shift-free, upper-slope-free two-sided logarithmic `Φ`-energy (`o(log M)` along arbitrarily large `M`). -/
theorem least_omission_cesaro_phi_refuted {v : ℕ} (r : ℕ → ℕ)
    (hr : ∀ i, i ≤ 2 * r i ∧ a (r i * r i + i) = v)
    (c : ℤ) (mc : ¬ ∃ n : ℕ, |c| ≤ n ∧ V n c = v)
    (hleft : ∀ t : ℤ, t < c → ∃ n : ℕ, |t| ≤ n ∧ V n t = v)
    (C_ces : ℝ) (hCces_nn : 0 ≤ C_ces)
    (hces : ∀ s : ℕ, 2 ≤ s →
      (∑ i ∈ (range s).filter (fun i => i < r i),
        max 0 (s2 * ((r i - i : ℕ) : ℝ) - (i : ℝ))) ≤
        (Real.log (s : ℝ) / s2 + C_ces) * (s : ℝ))
    (g₀ : ℕ) (x : ℕ → ℕ) (hx : ∀ g : ℕ, g₀ ≤ g → V (x g + g) (-(g : ℤ)) = v)
    (hphi_small : ∀ ε : ℝ, 0 < ε → ∀ M₁ : ℕ, ∃ M : ℕ, M₁ ≤ M ∧
      (∑ i ∈ (range M).filter (fun i => 1 ≤ i ∧ i < r i),
        Real.log (1 + ((i : ℝ) - s2 * ((r i - i : ℕ) : ℝ)) ^ 2 /
          (((r i - i : ℕ) : ℝ) * (i : ℝ)))) +
      (∑ g ∈ (Icc g₀ M).filter (fun g => 1 ≤ x g),
        Real.log (1 + ((x g : ℝ) - s2 * (g : ℝ)) ^ 2 / ((g : ℝ) * (x g : ℝ)))) ≤
        ε * Real.log (M : ℝ)) :
    False := by
  let J := (-c).toNat
  let C := c.toNat
  let U (i : ℕ) := i + J < r i + C
  let h (i : ℕ) := r i + C - (i + J)
  have hh_pos (i : ℕ) (hUi : U i) : 1 ≤ h i := by dsimp [U, h] at hUi ⊢; omega
  have hh_inj (i₁ i₂ : ℕ) (h1 : U i₁) (h2 : U i₂) (heq : h i₁ = h i₂) : i₁ = i₂ :=
    projection_inj_Y r hr i₁ i₂ (Or.inl (by dsimp [U, h] at h1 h2 heq; omega))
  obtain ⟨invH, K0, H₀, hinvH, hmaster⟩ := least_omission_log_cost_cesaro r hr c mc hleft
  have hinv_eq (i : ℕ) (hUi : U i) : invH (h i) = i :=
    hh_inj _ _ (hinvH (h i) (hh_pos i hUi)).1 hUi (hinvH (h i) (hh_pos i hUi)).2
  have hD_ub_all := D_upper_from_cesaro r hr c C_ces hCces_nn hces
  let K_ces : ℝ := s2 * (2 * C_ces + 2 * s2 * |(c : ℝ)| + s2 * (C : ℝ) ^ 2 + 4)
  have hKces_nn : 0 ≤ K_ces := by dsimp [K_ces]; have := s2_pos; positivity
  let K_cut : ℕ := max g₀ (20 * c.natAbs + 1) + c.natAbs + 1
  let K_small : ℝ := ∑ i ∈ (Icc 1 K_cut).image invH,
    if 1 ≤ i then Phi ((i : ℝ) / (s2 * (h i : ℝ))) else 0
  have hKsmall_nn : 0 ≤ K_small := by
    apply sum_nonneg; intro i _; split_ifs with hi
    · exact Phi_nonneg (div_pos (by exact_mod_cast hi) (mul_pos s2_pos (by
        have : 1 ≤ h i := by
          obtain ⟨k, hk, rfl⟩ := mem_image.mp ‹_›
          have hk1 : 1 ≤ k := (mem_Icc.mp hk).1
          exact hh_pos _ (hinvH k hk1).1
        exact_mod_cast this)))
    · exact le_rfl
  let K_tot : ℝ := (muLog / s2) * K_ces + K_small + 200 * (c : ℝ) ^ 2 + 1 + K0
  let N_min : ℕ := max (max H₀ 10) (max (c.natAbs + 1) (⌈Real.exp (200 * (|K_tot| + 1))⌉₊ + 1))
  obtain ⟨M, hM_ge, hM_phi⟩ := hphi_small (1 / 500 : ℝ) (by norm_num) (N_min + c.natAbs)
  let N : ℕ := M - c.natAbs
  have hN_ge : N_min ≤ N := by dsimp [N]; omega
  have hN_H0 : H₀ ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hN_ge
  have hN_10 : 10 ≤ N := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hN_ge
  have hN_c : c.natAbs + 1 ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hN_ge
  have hM_eq : M = N + c.natAbs := by
    dsimp [N]
    exact (Nat.sub_add_cancel (le_trans (Nat.le_add_left c.natAbs N_min) hM_ge)).symm
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hlogN_nn : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ N by omega))
  have hA_nn : 0 ≤ Real.log (N : ℝ) + K_ces := add_nonneg hlogN_nn hKces_nn
  have hmain := hmaster N (Real.log (N : ℝ) + K_ces) hN_H0 hA_nn
    (fun s hs_lo hs_hi => hD_ub_all N s hN_10 hs_lo hs_hi)
  -- Bound the truncated `Φ`-sum over `Active = (range N).filter U ∪ (Icc 1 N).image invH`!
  let Active : Finset ℕ := (range N).filter U ∪ (Icc 1 N).image invH
  have hAct_U (i : ℕ) (hi : i ∈ Active) : U i := by
    rcases mem_union.mp hi with h1 | h2
    · exact (mem_filter.mp h1).2
    · obtain ⟨k, hk, rfl⟩ := mem_image.mp h2
      exact (hinvH k (mem_Icc.mp hk).1).1
  let SmallK := Active.filter (fun i => h i < K_cut)
  let BigK := Active.filter (fun i => K_cut ≤ h i)
  have hpart1 : Active = SmallK ∪ BigK := by
    ext i; simp only [SmallK, BigK, mem_filter, mem_union]
    by_cases hk : h i < K_cut
    · simp [hk]
    · simp [hk, show K_cut ≤ h i by omega]
  have hdisj1 : Disjoint SmallK BigK := by
    rw [disjoint_left]; intro i h1 h2
    have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2; omega
  have hSmall_bd : (∑ i ∈ SmallK,
      if 1 ≤ i then Phi (min (i : ℝ) (max (N : ℝ) (s2 * (h i : ℝ))) / (s2 * (h i : ℝ))) else 0) ≤ K_small := by
    have hsub : SmallK ⊆ (Icc 1 K_cut).image invH := by
      intro i hi
      have hUi := hAct_U i (mem_filter.mp hi).1
      have hhi1 := hh_pos i hUi
      have hhilt := (mem_filter.mp hi).2
      exact mem_image.mpr ⟨h i, mem_Icc.mpr ⟨hhi1, le_of_lt hhilt⟩, hinv_eq i hUi⟩
    calc (∑ i ∈ SmallK, if 1 ≤ i then Phi (min (i : ℝ) (max (N : ℝ) (s2 * (h i : ℝ))) / (s2 * (h i : ℝ))) else 0)
        ≤ ∑ i ∈ SmallK, (if 1 ≤ i then Phi ((i : ℝ) / (s2 * (h i : ℝ))) else 0) := by
          apply sum_le_sum; intro i hi; split_ifs with hi1
          · exact Phi_zcut_le_Phi hi1 (hh_pos i (hAct_U i (mem_filter.mp hi).1))
          · exact le_rfl
      _ ≤ K_small := by
          apply sum_le_sum_of_subset_of_nonneg hsub
          intro i hi _; split_ifs with hi1
          · obtain ⟨k, hk, rfl⟩ := mem_image.mp hi
            exact Phi_nonneg (div_pos (by exact_mod_cast hi1)
              (mul_pos s2_pos (by exact_mod_cast hh_pos _ (hinvH k (mem_Icc.mp hk).1).1)))
          · exact le_rfl
  -- Bound `BigK`: split `BigK` into `BigK1 = {i ∈ BigK | 1 ≤ i}` then `i < N` vs `N ≤ i`!
  let BigK1 := BigK.filter (fun i => 1 ≤ i)
  have hBig_eq : (∑ i ∈ BigK,
      if 1 ≤ i then Phi (min (i : ℝ) (max (N : ℝ) (s2 * (h i : ℝ))) / (s2 * (h i : ℝ))) else 0) =
      ∑ i ∈ BigK1, Phi (min (i : ℝ) (max (N : ℝ) (s2 * (h i : ℝ))) / (s2 * (h i : ℝ))) :=
    (Finset.sum_filter (fun i => 1 ≤ i) _).symm
  have hBig_pt (i : ℕ) (hi : i ∈ BigK1) :
      Phi (min (i : ℝ) (max (N : ℝ) (s2 * (h i : ℝ))) / (s2 * (h i : ℝ))) ≤
        Real.log (1 + ((i : ℝ) - s2 * ((r i - i : ℕ) : ℝ)) ^ 2 / (((r i - i : ℕ) : ℝ) * (i : ℝ))) +
          100 * (c : ℝ) ^ 2 / (h i : ℝ) ^ 2 := by
    have hi1 : 1 ≤ i := (mem_filter.mp hi).2
    have hBig_m := (mem_filter.mp hi).1
    have hUi := hAct_U i (mem_filter.mp hBig_m).1
    have hK_le : K_cut ≤ h i := (mem_filter.mp hBig_m).2
    have hhi_abs : 20 * c.natAbs ≤ h i := by dsimp [K_cut] at hK_le; omega
    have hilt_r : i < r i := by dsimp [h, U, J, C, K_cut] at hUi hK_le ⊢; omega
    have hg1 : 1 ≤ r i - i := by omega
    have hg_int : ((r i - i : ℕ) : ℤ) = ((h i : ℕ) : ℤ) - c := by
      dsimp [h, U, J, C] at hUi ⊢; omega
    exact (Phi_zcut_le_Phi hi1 (hh_pos i hUi)).trans (phi_shift_free_two_sided hi1 hg1 hhi_abs hg_int)
  have hBig_tail : (∑ i ∈ BigK1, 100 * (c : ℝ) ^ 2 / (h i : ℝ) ^ 2) ≤ 200 * (c : ℝ) ^ 2 := by
    let Mh : ℕ := BigK1.sup h
    have himg : BigK1.image h ⊆ Icc 2 Mh := by
      intro k hk; obtain ⟨i, hi, rfl⟩ := mem_image.mp hk
      have hK_le : K_cut ≤ h i := (mem_filter.mp (mem_filter.mp hi).1).2
      have hge2 : 2 ≤ h i := by dsimp [K_cut] at hK_le; omega
      exact mem_Icc.mpr ⟨hge2, le_sup (f := h) hi⟩
    have hrew : (∑ i ∈ BigK1, 100 * (c : ℝ) ^ 2 / (h i : ℝ) ^ 2) =
        100 * (c : ℝ) ^ 2 * ∑ k ∈ BigK1.image h, (1 : ℝ) / (k : ℝ) ^ 2 := by
      rw [sum_image (fun i₁ h₁ i₂ h₂ heq =>
        hh_inj i₁ i₂ (hAct_U i₁ (mem_filter.mp (mem_filter.mp h₁).1).1)
          (hAct_U i₂ (mem_filter.mp (mem_filter.mp h₂).1).1) heq), mul_sum]
      apply sum_congr rfl; intro i _; ring
    rw [hrew]
    have hsub_le := sum_le_sum_of_subset_of_nonneg himg (fun k _ _ => div_nonneg zero_le_one (sq_nonneg (k : ℝ)))
    have h2 := sum_inv_sq_le Mh
    have hinv_nn : (0 : ℝ) ≤ 1 / ((max 1 Mh : ℕ) : ℝ) := by positivity
    nlinarith [sq_nonneg (c : ℝ), hsub_le, h2, hinv_nn]
  -- Split `BigK1` into `BigK_lt` (`i < N`) and `BigK_ge` (`N ≤ i`, hence `h i ≤ N`)!
  let BigK_lt := BigK1.filter (fun i => i < N)
  let BigK_ge := BigK1.filter (fun i => ¬ (i < N))
  have hpart2 : BigK1 = BigK_lt ∪ BigK_ge := by
    ext i; simp only [BigK_lt, BigK_ge, mem_filter, mem_union]; tauto
  have hdisj2 : Disjoint BigK_lt BigK_ge := by
    rw [disjoint_left]; intro i h1 h2; exact (mem_filter.mp h2).2 (mem_filter.mp h1).2
  have hlog_nn (g i : ℕ) : 0 ≤ Real.log (1 + ((i : ℝ) - s2 * (g : ℝ)) ^ 2 / ((g : ℝ) * (i : ℝ))) := by
    apply Real.log_nonneg; have : 0 ≤ ((i : ℝ) - s2 * (g : ℝ)) ^ 2 / ((g : ℝ) * (i : ℝ)) := by positivity
    linarith
  have hlt_bd : (∑ i ∈ BigK_lt,
      Real.log (1 + ((i : ℝ) - s2 * ((r i - i : ℕ) : ℝ)) ^ 2 / (((r i - i : ℕ) : ℝ) * (i : ℝ)))) ≤
      ∑ i ∈ (range M).filter (fun i => 1 ≤ i ∧ i < r i),
        Real.log (1 + ((i : ℝ) - s2 * ((r i - i : ℕ) : ℝ)) ^ 2 / (((r i - i : ℕ) : ℝ) * (i : ℝ))) := by
    apply sum_le_sum_of_subset_of_nonneg _ (fun i _ _ => hlog_nn _ _)
    intro i hi
    have hi_lt : i < N := (mem_filter.mp hi).2
    have hi1 : 1 ≤ i := (mem_filter.mp (mem_filter.mp hi).1).2
    have hBig_m := (mem_filter.mp (mem_filter.mp hi).1).1
    have hUi := hAct_U i (mem_filter.mp hBig_m).1
    have hK_le : K_cut ≤ h i := (mem_filter.mp hBig_m).2
    have hilt_r : i < r i := by dsimp [h, U, J, C, K_cut] at hUi hK_le ⊢; omega
    exact mem_filter.mpr ⟨mem_range.mpr (by omega), hi1, hilt_r⟩
  have hge_bd : (∑ i ∈ BigK_ge,
      Real.log (1 + ((i : ℝ) - s2 * ((r i - i : ℕ) : ℝ)) ^ 2 / (((r i - i : ℕ) : ℝ) * (i : ℝ)))) ≤
      ∑ g ∈ (Icc g₀ M).filter (fun g => 1 ≤ x g),
        Real.log (1 + ((x g : ℝ) - s2 * (g : ℝ)) ^ 2 / ((g : ℝ) * (x g : ℝ))) := by
    have hx_eq (i : ℕ) (hi : i ∈ BigK_ge) : x (r i - i) = i := by
      have hBig_m := (mem_filter.mp (mem_filter.mp hi).1).1
      have hUi := hAct_U i (mem_filter.mp hBig_m).1
      have hK_le : K_cut ≤ h i := (mem_filter.mp hBig_m).2
      have hg_ge : g₀ ≤ r i - i := by dsimp [h, U, J, C, K_cut] at hUi hK_le ⊢; omega
      have hV := hx (r i - i) hg_ge
      have ha_x : a ((x (r i - i) + (r i - i)) * (x (r i - i) + (r i - i)) + x (r i - i)) = v := by
        unfold V at hV
        have heq : (((x (r i - i) + (r i - i) : ℕ) : ℤ) ^ 2 + ((x (r i - i) + (r i - i) : ℕ) : ℤ) +
            -((r i - i : ℕ) : ℤ)).toNat =
            (x (r i - i) + (r i - i)) * (x (r i - i) + (r i - i)) + x (r i - i) := by
          rw [sq]; omega
        rwa [heq] at hV
      have hr_x : r (x (r i - i)) = x (r i - i) + (r i - i) :=
        actual_left_injective (hr (x (r i - i))).1 (by omega) ((hr (x (r i - i))).2.trans ha_x.symm)
      have hilt_r : i < r i := by dsimp [h, U, J, C, K_cut] at hUi hK_le ⊢; omega
      exact projection_inj_Y r hr (x (r i - i)) i (Or.inl (by omega))
    have hinj : Set.InjOn (fun i => r i - i) ↑BigK_ge := by
      intro i₁ h₁ i₂ h₂ heq
      dsimp only at heq
      rw [← hx_eq i₁ h₁, ← hx_eq i₂ h₂, heq]
    have himg : BigK_ge.image (fun i => r i - i) ⊆ (Icc g₀ M).filter (fun g => 1 ≤ x g) := by
      intro g hg
      obtain ⟨i, hi, rfl⟩ := mem_image.mp hg
      have hnlt : ¬ (i < N) := (mem_filter.mp hi).2
      have hi1 : 1 ≤ i := (mem_filter.mp (mem_filter.mp hi).1).2
      have hBig_m := (mem_filter.mp (mem_filter.mp hi).1).1
      have hAct_m := (mem_filter.mp hBig_m).1
      have hUi := hAct_U i hAct_m
      have hK_le : K_cut ≤ h i := (mem_filter.mp hBig_m).2
      have hh_le_N : h i ≤ N := by
        rcases mem_union.mp hAct_m with h1 | h2
        · exact (hnlt (mem_range.mp (mem_filter.mp h1).1)).elim
        · obtain ⟨k, hk, rfl⟩ := mem_image.mp h2
          have hkeq : h (invH k) = k := (hinvH k (mem_Icc.mp hk).1).2
          rw [hkeq]
          exact (mem_Icc.mp hk).2
      have hg_ge : g₀ ≤ r i - i := by dsimp [h, U, J, C, K_cut] at hUi hK_le ⊢; omega
      have hg_le : r i - i ≤ M := by dsimp [h, U, J, C] at hUi hh_le_N ⊢; omega
      refine mem_filter.mpr ⟨mem_Icc.mpr ⟨hg_ge, hg_le⟩, ?_⟩
      rw [hx_eq i hi]; exact hi1
    calc (∑ i ∈ BigK_ge,
            Real.log (1 + ((i : ℝ) - s2 * ((r i - i : ℕ) : ℝ)) ^ 2 / (((r i - i : ℕ) : ℝ) * (i : ℝ))))
        = ∑ i ∈ BigK_ge,
            Real.log (1 + ((x (r i - i) : ℝ) - s2 * ((r i - i : ℕ) : ℝ)) ^ 2 /
              (((r i - i : ℕ) : ℝ) * (x (r i - i) : ℝ))) := by
          apply sum_congr rfl; intro i hi; rw [hx_eq i hi]
      _ = ∑ g ∈ BigK_ge.image (fun i => r i - i),
            Real.log (1 + ((x g : ℝ) - s2 * (g : ℝ)) ^ 2 / ((g : ℝ) * (x g : ℝ))) := by
          rw [sum_image hinj]
      _ ≤ ∑ g ∈ (Icc g₀ M).filter (fun g => 1 ≤ x g),
            Real.log (1 + ((x g : ℝ) - s2 * (g : ℝ)) ^ 2 / ((g : ℝ) * (x g : ℝ))) :=
          sum_le_sum_of_subset_of_nonneg himg (fun g _ _ => hlog_nn _ _)
  have hBig_bd : (∑ i ∈ BigK,
      if 1 ≤ i then Phi (min (i : ℝ) (max (N : ℝ) (s2 * (h i : ℝ))) / (s2 * (h i : ℝ))) else 0) ≤
      (1 / 500 : ℝ) * Real.log (M : ℝ) + 200 * (c : ℝ) ^ 2 := by
    rw [hBig_eq]
    have h1 : (∑ i ∈ BigK1, Phi (min (i : ℝ) (max (N : ℝ) (s2 * (h i : ℝ))) / (s2 * (h i : ℝ)))) ≤
        (∑ i ∈ BigK1, Real.log (1 + ((i : ℝ) - s2 * ((r i - i : ℕ) : ℝ)) ^ 2 / (((r i - i : ℕ) : ℝ) * (i : ℝ)))) +
        (∑ i ∈ BigK1, 100 * (c : ℝ) ^ 2 / (h i : ℝ) ^ 2) := by
      rw [← sum_add_distrib]; exact sum_le_sum hBig_pt
    have hsplit_log : (∑ i ∈ BigK1,
        Real.log (1 + ((i : ℝ) - s2 * ((r i - i : ℕ) : ℝ)) ^ 2 / (((r i - i : ℕ) : ℝ) * (i : ℝ)))) =
        (∑ i ∈ BigK_lt,
          Real.log (1 + ((i : ℝ) - s2 * ((r i - i : ℕ) : ℝ)) ^ 2 / (((r i - i : ℕ) : ℝ) * (i : ℝ)))) +
        (∑ i ∈ BigK_ge,
          Real.log (1 + ((i : ℝ) - s2 * ((r i - i : ℕ) : ℝ)) ^ 2 / (((r i - i : ℕ) : ℝ) * (i : ℝ)))) := by
      rw [hpart2, sum_union hdisj2]
    linarith [h1, hsplit_log, hlt_bd, hge_bd, hM_phi, hBig_tail]
  have hlogM_le : Real.log (M : ℝ) ≤ Real.log (N : ℝ) + 1 := by
    have hM_le_2N : (M : ℝ) ≤ 2 * (N : ℝ) := by exact_mod_cast (show M ≤ 2 * N by omega)
    have hlog2 : Real.log 2 ≤ 1 := by
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num); linarith
    calc Real.log (M : ℝ) ≤ Real.log (2 * (N : ℝ)) :=
          Real.log_le_log (by exact_mod_cast (show 0 < M by omega)) hM_le_2N
      _ = Real.log 2 + Real.log (N : ℝ) := Real.log_mul (by norm_num) hN_pos.ne'
      _ ≤ Real.log (N : ℝ) + 1 := by linarith
  have hphi_tot : (∑ i ∈ Active,
      if 1 ≤ i then Phi (min (i : ℝ) (max (N : ℝ) (s2 * (h i : ℝ))) / (s2 * (h i : ℝ))) else 0) ≤
      K_small + (1 / 500 : ℝ) * Real.log (N : ℝ) + 200 * (c : ℝ) ^ 2 + 1 := by
    rw [hpart1, sum_union hdisj1]
    linarith [hSmall_bd, hBig_bd, hlogM_le]
  have hmu := muLog_div_s2_lt
  have hmu_log : (muLog / s2) * Real.log (N : ℝ) ≤ (49 / 100 : ℝ) * Real.log (N : ℝ) :=
    mul_le_mul_of_nonneg_right hmu.le hlogN_nn
  have hlogN_big : 200 * (|K_tot| + 1) < Real.log (N : ℝ) := by
    have h1 : Real.exp (200 * (|K_tot| + 1)) < (N : ℝ) := by
      have hceil : ⌈Real.exp (200 * (|K_tot| + 1))⌉₊ + 1 ≤ N :=
        le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hN_ge
      have hceilR : (⌈Real.exp (200 * (|K_tot| + 1))⌉₊ : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast hceil
      linarith [Nat.le_ceil (Real.exp (200 * (|K_tot| + 1)))]
    rw [Real.lt_log_iff_exp_lt hN_pos]; exact h1
  have hK_le : K_tot ≤ |K_tot| := le_abs_self K_tot
  dsimp [K_tot] at hlogN_big hK_le ⊢
  linarith [hmain, hphi_tot, hmu_log, hlogN_big, hK_le, abs_nonneg K_tot]

end Sec_CesaroMain

end OMA.CesaroPhi
