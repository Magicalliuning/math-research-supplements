import TriangleSlack

/-!
# Unconditional logarithmic `Φ`-cost bound at the least omitted column for ANY `v ≥ 1`

For ANY value `v : ℕ` with a least omitted column `c : ℤ` (i.e. `c` omits `v`, while every
column `t < c` contains `v` — which holds automatically for `v = 1` by `nonpositive_one_Y`
and for any `v` with an omitted column by `three_columns_Y`), we prove **unconditionally**:

Let `J = (-c).toNat`, `C = c.toNat`, `U i := i + J < r i + C`, `h i := r i + C - (i + J)`,
`u0 = √2 - 1`, `v0 = 2 - √2`, `μ = - u0 log u0 - v0 log v0 ≈ 0.67836`, and
`Φ(z) = log(1 + u0 * v0 * (z - 1)² / z)`.

Then there exist constants `K : ℝ` and `H₀ : ℕ` (depending only on `v, r, c`) such that for
every integer `N ≥ H₀` and every `A ≥ 0` controlling early counts on `[0, N]`
(`∀ s ∈ [0, N], #{i ≤ ⌊s⌋₊ | U i} ≤ s / √2 + A / √2 + 1`):

    (1 / 2) * log N ≤ (μ / √2) * A + ∑_{i ∈ Active(N), 1 ≤ i} Φ(z_cut(i, N)) + K,

where `z_cut(i, N) = min(i, max(N, √2 · h i)) / (√2 · h i)` and
`Active(N) = {i | U i ∧ (i < N ∨ h i ≤ N)}`.

Since `μ / √2 < 49 / 100 < 1 / 2`, any early-count margin `A ≤ (1 / 2) log N` (or even
`A ≤ (1 - δ) log N`) forces a linear-in-`log N` lower bound on the truncated `Φ`-cost sum
`∑ Φ(z_cut(i, N))`.
-/

namespace OMA.LogCost
open Finset MeasureTheory intervalIntegral
open OMA.S_oeis_a286297 OMA.R_oeis_a286297_R1_H2_R1
open OMA.R_oeis_a286297_R1_H2_R1.Diag
open OMA.R_oeis_a286297_R1_H2_R1_H2_R4
open OMA.TriangleSlack
open scoped Classical

section Sec_LogCostElem

/-- Exact logarithmic triangle cost `Φ(z) = log(1 + u0 * v0 * (z - 1)² / z)`. -/
noncomputable def Phi (z : ℝ) : ℝ :=
  Real.log (1 + u0 * v0 * (z - 1) ^ 2 / z)

/-- Entropy constant `μ = - u0 * log u0 - v0 * log v0 ≈ 0.67836`. -/
noncomputable def muLog : ℝ :=
  - u0 * Real.log u0 - v0 * Real.log v0

lemma Phi_nonneg {z : ℝ} (hz : 0 < z) : 0 ≤ Phi z := by
  unfold Phi
  apply Real.log_nonneg
  have h1 : 0 ≤ u0 * v0 * (z - 1) ^ 2 / z := by
    have := u0_pos; have := v0_pos; positivity
  linarith

lemma s2_gt_1414 : (1414 / 1000 : ℝ) < s2 := by
  have hsq : ((1414 / 1000 : ℝ)) ^ 2 < s2 ^ 2 := by rw [s2_sq]; norm_num
  nlinarith [s2_pos]

lemma s2_lt_1415 : s2 < (1415 / 1000 : ℝ) := by
  have hsq : s2 ^ 2 < ((1415 / 1000 : ℝ)) ^ 2 := by rw [s2_sq]; norm_num
  nlinarith [s2_pos]

lemma neg_log_u0_lt : - Real.log u0 < 89 / 100 := by
  have h1 : - Real.log u0 = Real.log (1 / u0) := by rw [one_div, Real.log_inv]
  rw [h1, Real.log_lt_iff_lt_exp (one_div_pos.mpr u0_pos)]
  have hinv : 1 / u0 = s2 + 1 := by
    rw [div_eq_iff u0_pos.ne']; unfold u0; nlinarith [s2_sq]
  rw [hinv]
  have hexp : ∑ i ∈ range 5, ((89 / 100 : ℝ) ^ i / (Nat.factorial i : ℝ)) ≤ Real.exp (89 / 100) :=
    Real.sum_le_exp_of_nonneg (by norm_num) 5
  have hnum : (2415 / 1000 : ℝ) < ∑ i ∈ range 5, ((89 / 100 : ℝ) ^ i / (Nat.factorial i : ℝ)) := by
    norm_num [Finset.sum_range_succ, Nat.factorial]
  linarith [s2_lt_1415]

lemma neg_log_v0_lt : - Real.log v0 < 54 / 100 := by
  have h1 : - Real.log v0 = Real.log (1 / v0) := by rw [one_div, Real.log_inv]
  rw [h1, Real.log_lt_iff_lt_exp (one_div_pos.mpr v0_pos)]
  have hinv : 1 / v0 = 1 + s2 / 2 := by
    rw [div_eq_iff v0_pos.ne']; unfold v0; nlinarith [s2_sq]
  rw [hinv]
  have hexp : ∑ i ∈ range 4, ((54 / 100 : ℝ) ^ i / (Nat.factorial i : ℝ)) ≤ Real.exp (54 / 100) :=
    Real.sum_le_exp_of_nonneg (by norm_num) 4
  have hnum : (1708 / 1000 : ℝ) < ∑ i ∈ range 4, ((54 / 100 : ℝ) ^ i / (Nat.factorial i : ℝ)) := by
    norm_num [Finset.sum_range_succ, Nat.factorial]
  linarith [s2_lt_1415]

lemma muLog_pos : 0 < muLog := by
  unfold muLog
  have hu : Real.log u0 < 0 := Real.log_neg u0_pos u0_lt_one
  have hv : Real.log v0 < 0 := Real.log_neg v0_pos v0_lt_one
  have := u0_pos; have := v0_pos
  nlinarith

lemma muLog_div_s2_lt : muLog / s2 < 49 / 100 := by
  rw [div_lt_iff₀ s2_pos]
  have hu_ub : u0 < 415 / 1000 := by unfold u0; linarith [s2_lt_1415]
  have hv_ub : v0 < 586 / 1000 := by unfold v0; linarith [s2_gt_1414]
  have hu_log_pos : 0 < - Real.log u0 := by linarith [Real.log_neg u0_pos u0_lt_one]
  have hv_log_pos : 0 < - Real.log v0 := by linarith [Real.log_neg v0_pos v0_lt_one]
  have hmu : muLog < (415 / 1000 : ℝ) * (89 / 100) + (586 / 1000 : ℝ) * (54 / 100) := by
    unfold muLog
    have h1 : u0 * (- Real.log u0) < (415 / 1000 : ℝ) * (89 / 100) :=
      mul_lt_mul'' hu_ub neg_log_u0_lt u0_pos.le hu_log_pos.le
    have h2 : v0 * (- Real.log v0) < (586 / 1000 : ℝ) * (54 / 100) :=
      mul_lt_mul'' hv_ub neg_log_v0_lt v0_pos.le hv_log_pos.le
    linarith
  nlinarith [s2_gt_1414]

/-- Exact integral of a single triangle `(tri (a t - x) (b t - y)) / t²` over its support
`[x/a, y/b]` when `x/a ≤ y/b`. -/
lemma tri_div_sq_integral_ordered {a b x y : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : a + b = 1)
    (hx : 0 < x) (hy : 0 < y) (hxy : x / a ≤ y / b) :
    ∫ t in (x / a)..(y / b), tri (a * t - x) (b * t - y) / t ^ 2 =
      Real.log (a * (b * x / (a * y)) + b) - a * Real.log (b * x / (a * y)) := by
  have hp_pos : 0 < x / a := div_pos hx ha
  have hq_pos : 0 < y / b := div_pos hy hb
  have hm_pos : 0 < x + y := by linarith
  have hpm : x / a ≤ x + y := by
    rw [div_le_iff₀ ha]
    have h1 : x * b ≤ y * a := by
      have := (div_le_div_iff₀ ha hb).mp hxy
      linarith
    nlinarith [hab]
  have hmq : x + y ≤ y / b := by
    rw [le_div_iff₀ hb]
    have h1 : x * b ≤ y * a := by
      have := (div_le_div_iff₀ ha hb).mp hxy
      linarith
    nlinarith [hab]
  have hcont : ContinuousOn (fun t : ℝ => tri (a * t - x) (b * t - y) / t ^ 2)
      (Set.uIcc (x / a) (y / b)) := by
    refine ContinuousOn.div ?_ (continuous_pow 2).continuousOn ?_
    · unfold tri
      fun_prop
    · intro t ht
      rw [Set.uIcc_of_le hxy] at ht
      have ht_pos : 0 < t := lt_of_lt_of_le hp_pos ht.1
      positivity
  have hint1 : IntervalIntegrable (fun t : ℝ => tri (a * t - x) (b * t - y) / t ^ 2) volume (x / a) (x + y) :=
    (hcont.mono (Set.uIcc_subset_uIcc (Set.left_mem_uIcc) (by rw [Set.uIcc_of_le hxy]; exact ⟨hpm, hmq⟩))).intervalIntegrable
  have hint2 : IntervalIntegrable (fun t : ℝ => tri (a * t - x) (b * t - y) / t ^ 2) volume (x + y) (y / b) :=
    (hcont.mono (Set.uIcc_subset_uIcc (by rw [Set.uIcc_of_le hxy]; exact ⟨hpm, hmq⟩) (Set.right_mem_uIcc))).intervalIntegrable
  rw [← integral_add_adjacent_intervals hint1 hint2]
  -- Part 1: on `[x/a, x+y]`, `tri (a t - x) (b t - y) = a t - x`.
  have hpart1 : ∫ t in (x / a)..(x + y), tri (a * t - x) (b * t - y) / t ^ 2 =
      (a * Real.log (x + y) + x / (x + y)) - (a * Real.log (x / a) + a) := by
    have heq1 : Set.EqOn (fun t : ℝ => tri (a * t - x) (b * t - y) / t ^ 2)
        (fun t : ℝ => (a * t - x) / t ^ 2) (Set.uIcc (x / a) (x + y)) := by
      intro t ht
      rw [Set.uIcc_of_le hpm] at ht
      have h1 : 0 ≤ a * t - x := by
        have := (div_le_iff₀ ha).mp ht.1; linarith
      have h2 : b * t - y ≤ 0 := by
        have := (le_div_iff₀ hb).mp (ht.2.trans hmq); linarith
      have h3 : (a * t - x) + (b * t - y) ≤ 0 := by
        have : (a * t - x) + (b * t - y) = t - (x + y) := by linear_combination t * hab
        linarith [ht.2]
      dsimp only
      unfold tri
      rw [max_eq_right h1, max_eq_left h2, max_eq_left h3]; ring
    rw [integral_congr heq1]
    have hftc := integral_eq_sub_of_hasDerivAt (f := fun t : ℝ => a * Real.log t + x / t)
      (f' := fun t : ℝ => (a * t - x) / t ^ 2) (a := x / a) (b := x + y)
      (fun t ht => by
        rw [Set.uIcc_of_le hpm] at ht
        have ht0 : t ≠ 0 := (lt_of_lt_of_le hp_pos ht.1).ne'
        have hd1 : HasDerivAt (fun s : ℝ => a * Real.log s) (a * t⁻¹) t :=
          (Real.hasDerivAt_log ht0).const_mul a
        have hd2 : HasDerivAt (fun s : ℝ => x / s) (x * (-(t ^ 2)⁻¹)) t := by
          simpa only [div_eq_mul_inv] using (hasDerivAt_inv ht0).const_mul x
        exact (hd1.add hd2).congr_deriv (by field_simp [ht0]; ring))
      (by
        apply ContinuousOn.intervalIntegrable
        refine ContinuousOn.div (by fun_prop) (continuous_pow 2).continuousOn ?_
        intro t ht; rw [Set.uIcc_of_le hpm] at ht
        have := lt_of_lt_of_le hp_pos ht.1; positivity)
    rw [hftc]
    have hxa : x / (x / a) = a := by field_simp [ha.ne', hx.ne']
    rw [hxa]
  -- Part 2: on `[x+y, y/b]`, `tri (a t - x) (b t - y) = y - b t`.
  have hpart2 : ∫ t in (x + y)..(y / b), tri (a * t - x) (b * t - y) / t ^ 2 =
      (- b - b * Real.log (y / b)) - (- y / (x + y) - b * Real.log (x + y)) := by
    have heq2 : Set.EqOn (fun t : ℝ => tri (a * t - x) (b * t - y) / t ^ 2)
        (fun t : ℝ => (y - b * t) / t ^ 2) (Set.uIcc (x + y) (y / b)) := by
      intro t ht
      rw [Set.uIcc_of_le hmq] at ht
      have h1 : 0 ≤ a * t - x := by
        have := (div_le_iff₀ ha).mp (hpm.trans ht.1); linarith
      have h2 : b * t - y ≤ 0 := by
        have := (le_div_iff₀ hb).mp ht.2; linarith
      have h3 : 0 ≤ (a * t - x) + (b * t - y) := by
        have : (a * t - x) + (b * t - y) = t - (x + y) := by linear_combination t * hab
        linarith [ht.1]
      dsimp only
      unfold tri
      rw [max_eq_right h1, max_eq_left h2, max_eq_right h3]; ring
    rw [integral_congr heq2]
    have hftc := integral_eq_sub_of_hasDerivAt (f := fun t : ℝ => - y / t - b * Real.log t)
      (f' := fun t : ℝ => (y - b * t) / t ^ 2) (a := x + y) (b := y / b)
      (fun t ht => by
        rw [Set.uIcc_of_le hmq] at ht
        have ht0 : t ≠ 0 := (lt_of_lt_of_le hm_pos ht.1).ne'
        have hd1 : HasDerivAt (fun s : ℝ => - y / s) ((-y) * (-(t ^ 2)⁻¹)) t := by
          simpa only [div_eq_mul_inv] using (hasDerivAt_inv ht0).const_mul (-y)
        have hd2 : HasDerivAt (fun s : ℝ => b * Real.log s) (b * t⁻¹) t :=
          (Real.hasDerivAt_log ht0).const_mul b
        exact (hd1.sub hd2).congr_deriv (by field_simp [ht0]))
      (by
        apply ContinuousOn.intervalIntegrable
        refine ContinuousOn.div (by fun_prop) (continuous_pow 2).continuousOn ?_
        intro t ht; rw [Set.uIcc_of_le hmq] at ht
        have := lt_of_lt_of_le hm_pos ht.1; positivity)
    rw [hftc]
    have hyb : - y / (y / b) = - b := by field_simp [hb.ne', hy.ne']
    rw [hyb]
  rw [hpart1, hpart2]
  have hxy_cancel : x / (x + y) - a + (-b - (- y / (x + y))) = 0 := by
    have hdiv : x / (x + y) - (-y / (x + y)) = 1 := by field_simp [hm_pos.ne']; ring
    linarith [hab, hdiv]
  have hlog_lhs : (a * Real.log (x + y) + x / (x + y)) - (a * Real.log (x / a) + a) +
      ((-b - b * Real.log (y / b)) - (-y / (x + y) - b * Real.log (x + y))) =
      Real.log (x + y) - a * Real.log (x / a) - b * Real.log (y / b) := by
    have h1 : a * Real.log (x + y) + b * Real.log (x + y) = Real.log (x + y) := by
      linear_combination Real.log (x + y) * hab
    linarith
  rw [hlog_lhs]
  have hz_pos : 0 < b * x / (a * y) := by positivity
  have harg : a * (b * x / (a * y)) + b = b * (x + y) / y := by
    field_simp [ha.ne', hy.ne']
  rw [harg, Real.log_div (by positivity) hy.ne', Real.log_mul hb.ne' hm_pos.ne',
      Real.log_div hx.ne' ha.ne', Real.log_div hy.ne' hb.ne',
      Real.log_div (by positivity) (by positivity),
      Real.log_mul hb.ne' hx.ne', Real.log_mul ha.ne' hy.ne']
  linear_combination (Real.log b - Real.log y) * hab

/-- Exact upper bound on `∫_L^R tri(a t - x, b t - y) / t² dt` for ANY `0 < L ≤ R` and
ANY `x, y > 0` (`a + b = 1`). -/
lemma tri_div_sq_integral_le {a b x y L R : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : a + b = 1)
    (hx : 0 < x) (hy : 0 < y) (hL : 0 < L) (hLR : L ≤ R) :
    ∫ t in L..R, tri (a * t - x) (b * t - y) / t ^ 2 ≤
      Real.log (a * (b * x / (a * y)) + b) - a * Real.log (b * x / (a * y)) := by
  let p := min (x / a) (y / b)
  let q := max (x / a) (y / b)
  let L' := min L p
  let R' := max R q
  have hp_pos : 0 < p := lt_min (div_pos hx ha) (div_pos hy hb)
  have hL'_pos : 0 < L' := lt_min hL hp_pos
  have hpq : p ≤ q := min_le_max
  have hL'p : L' ≤ p := min_le_right _ _
  have hqR' : q ≤ R' := le_max_right _ _
  have hL'L : L' ≤ L := min_le_left _ _
  have hRR' : R ≤ R' := le_max_left _ _
  let f : ℝ → ℝ := fun t => tri (a * t - x) (b * t - y) / t ^ 2
  have hf_nn (t : ℝ) : 0 ≤ f t := div_nonneg (tri_nonneg _ _) (sq_nonneg _)
  have hf_cont : ContinuousOn f (Set.uIcc L' R') := by
    refine ContinuousOn.div ?_ (continuous_pow 2).continuousOn ?_
    · unfold tri; fun_prop
    · intro t ht; rw [Set.uIcc_of_le (by linarith)] at ht
      have := lt_of_lt_of_le hL'_pos ht.1; positivity
  have hint_full : IntervalIntegrable f volume L' R' := hf_cont.intervalIntegrable
  have hsub_int : ∫ t in L..R, f t ≤ ∫ t in L'..R', f t :=
    integral_mono_interval hL'L hLR hRR' (Filter.Eventually.of_forall hf_nn) hint_full
  have hf_zero_lo : ∀ t ∈ Set.uIcc L' p, f t = 0 := by
    intro t ht
    rw [Set.uIcc_of_le hL'p] at ht
    have h1 : a * t - x ≤ 0 := by
      have : t ≤ x / a := ht.2.trans (min_le_left _ _)
      linarith [(le_div_iff₀ ha).mp this]
    have h2 : b * t - y ≤ 0 := by
      have : t ≤ y / b := ht.2.trans (min_le_right _ _)
      linarith [(le_div_iff₀ hb).mp this]
    dsimp [f]; unfold tri
    rw [max_eq_left h1, max_eq_left h2, max_eq_left (by linarith)]; ring
  have hf_zero_hi : ∀ t ∈ Set.uIcc q R', f t = 0 := by
    intro t ht
    rw [Set.uIcc_of_le hqR'] at ht
    have h1 : 0 ≤ a * t - x := by
      have : x / a ≤ t := (le_max_left _ _).trans ht.1
      linarith [(div_le_iff₀ ha).mp this]
    have h2 : 0 ≤ b * t - y := by
      have : y / b ≤ t := (le_max_right _ _).trans ht.1
      linarith [(div_le_iff₀ hb).mp this]
    dsimp [f]; unfold tri
    rw [max_eq_right h1, max_eq_right h2, max_eq_right (by linarith)]; ring
  have hint1 : IntervalIntegrable f volume L' p :=
    (hf_cont.mono (Set.uIcc_subset_uIcc Set.left_mem_uIcc (by rw [Set.uIcc_of_le (by linarith)]; exact ⟨hL'p, hpq.trans hqR'⟩))).intervalIntegrable
  have hint2 : IntervalIntegrable f volume p q :=
    (hf_cont.mono (Set.uIcc_subset_uIcc (by rw [Set.uIcc_of_le (by linarith)]; exact ⟨hL'p, hpq.trans hqR'⟩)
      (by rw [Set.uIcc_of_le (by linarith)]; exact ⟨hL'p.trans hpq, hqR'⟩))).intervalIntegrable
  have hint3 : IntervalIntegrable f volume q R' :=
    (hf_cont.mono (Set.uIcc_subset_uIcc (by rw [Set.uIcc_of_le (by linarith)]; exact ⟨hL'p.trans hpq, hqR'⟩) Set.right_mem_uIcc)).intervalIntegrable
  have hfull_eq : ∫ t in L'..R', f t = ∫ t in p..q, f t := by
    rw [← integral_add_adjacent_intervals (hint1.trans hint2) hint3,
        ← integral_add_adjacent_intervals hint1 hint2]
    have h01 : ∫ t in L'..p, f t = 0 := by rw [integral_congr hf_zero_lo]; simp
    have h03 : ∫ t in q..R', f t = 0 := by rw [integral_congr hf_zero_hi]; simp
    linarith
  have hpq_eq : ∫ t in p..q, f t = Real.log (a * (b * x / (a * y)) + b) - a * Real.log (b * x / (a * y)) := by
    rcases le_total (x / a) (y / b) with hle | hle
    · have hp : p = x / a := min_eq_left hle
      have hq : q = y / b := max_eq_right hle
      rw [hp, hq]
      exact tri_div_sq_integral_ordered ha hb hab hx hy hle
    · have hp : p = y / b := min_eq_right hle
      have hq : q = x / a := max_eq_left hle
      rw [hp, hq]
      have hswap : (fun t : ℝ => f t) = (fun t : ℝ => tri (b * t - y) (a * t - x) / t ^ 2) := by
        funext t; dsimp [f]; unfold tri; ring_nf
      rw [hswap, tri_div_sq_integral_ordered hb ha (by linarith) hy hx hle]
      have hz_pos : 0 < b * x / (a * y) := by positivity
      have hrec : a * y / (b * x) = (b * x / (a * y))⁻¹ := by field_simp
      rw [hrec, Real.log_inv]
      have harg : b * (b * x / (a * y))⁻¹ + a = (a * (b * x / (a * y)) + b) / (b * x / (a * y)) := by
        field_simp [hz_pos.ne']; ring
      rw [harg, Real.log_div (by positivity) hz_pos.ne']
      linear_combination Real.log (b * x / (a * y)) * hab
  exact hsub_int.trans (by rw [hfull_eq, hpq_eq])

/-- Combined exact `Φ`-cost integral bound for the two triangles of a mark `(x, h)`. -/
lemma two_tri_div_sq_integral_le {x h L R : ℝ} (hx : 0 < x) (hh : 0 < h) (hL : 0 < L) (hLR : L ≤ R) :
    ∫ t in L..R, (tri (v0 * t - x) (u0 * t - h) + tri (u0 * t - x) (v0 * t - 2 * h)) / t ^ 2 ≤
      Phi (x / (s2 * h)) := by
  have hint1 : IntervalIntegrable (fun t : ℝ => tri (v0 * t - x) (u0 * t - h) / t ^ 2) volume L R := by
    apply ContinuousOn.intervalIntegrable
    refine ContinuousOn.div (by unfold tri; fun_prop) (continuous_pow 2).continuousOn ?_
    intro t ht; rw [Set.uIcc_of_le hLR] at ht; have := lt_of_lt_of_le hL ht.1; positivity
  have hint2 : IntervalIntegrable (fun t : ℝ => tri (u0 * t - x) (v0 * t - 2 * h) / t ^ 2) volume L R := by
    apply ContinuousOn.intervalIntegrable
    refine ContinuousOn.div (by unfold tri; fun_prop) (continuous_pow 2).continuousOn ?_
    intro t ht; rw [Set.uIcc_of_le hLR] at ht; have := lt_of_lt_of_le hL ht.1; positivity
  have hadd : (fun t : ℝ => (tri (v0 * t - x) (u0 * t - h) + tri (u0 * t - x) (v0 * t - 2 * h)) / t ^ 2) =
      (fun t : ℝ => tri (v0 * t - x) (u0 * t - h) / t ^ 2 + tri (u0 * t - x) (v0 * t - 2 * h) / t ^ 2) := by
    funext t; ring
  rw [hadd, integral_add hint1 hint2]
  have hb1 := tri_div_sq_integral_le v0_pos u0_pos (by linarith [u0_add_v0]) hx hh hL hLR
  have hb2 := tri_div_sq_integral_le u0_pos v0_pos u0_add_v0 hx (show 0 < 2 * h by linarith) hL hLR
  have hz1 : u0 * x / (v0 * h) = x / (s2 * h) := by
    rw [v0_eq_s2_mul_u0]; field_simp [u0_pos.ne', s2_pos.ne', hh.ne']
  have hz2 : v0 * x / (u0 * (2 * h)) = x / (s2 * h) := by
    rw [v0_eq_s2_mul_u0]; field_simp [u0_pos.ne', s2_pos.ne', hh.ne']; nlinarith [s2_sq]
  rw [hz1] at hb1; rw [hz2] at hb2
  let z := x / (s2 * h)
  have hz_pos : 0 < z := by dsimp [z]; have := s2_pos; positivity
  have hprod : (v0 * z + u0) * (u0 * z + v0) / z = 1 + u0 * v0 * (z - 1) ^ 2 / z := by
    have huv : u0 ^ 2 + v0 ^ 2 = 1 - 2 * u0 * v0 := by linear_combination (u0 + v0 + 1) * u0_add_v0
    field_simp [hz_pos.ne']
    nlinarith [huv]
  have hcomb : (Real.log (v0 * z + u0) - v0 * Real.log z) + (Real.log (u0 * z + v0) - u0 * Real.log z) = Phi z := by
    unfold Phi
    rw [← hprod, Real.log_div (by have := u0_pos; have := v0_pos; positivity) hz_pos.ne',
        Real.log_mul (by have := u0_pos; have := v0_pos; positivity) (by have := u0_pos; have := v0_pos; positivity)]
    linear_combination - Real.log z * u0_add_v0
  dsimp [z] at hcomb
  linarith

/-- Replacing a late label `x ≥ R` by `max R (s2 * h)` leaves both triangles unchanged on `[0, R]`. -/
lemma two_tri_trunc_eq {x h t R : ℝ} (ht : 0 ≤ t) (htR : t ≤ R) (hh : 0 ≤ h) (hxR : R ≤ x) :
    tri (v0 * t - x) (u0 * t - h) + tri (u0 * t - x) (v0 * t - 2 * h) =
      tri (v0 * t - max R (s2 * h)) (u0 * t - h) + tri (u0 * t - max R (s2 * h)) (v0 * t - 2 * h) := by
  have hx' : R ≤ max R (s2 * h) := le_max_left _ _
  have hv1 : v0 * t - x ≤ 0 := by nlinarith [v0_lt_one]
  have hv2 : v0 * t - max R (s2 * h) ≤ 0 := by nlinarith [v0_lt_one]
  have hu1 : u0 * t - x ≤ 0 := by nlinarith [u0_lt_one]
  have hu2 : u0 * t - max R (s2 * h) ≤ 0 := by nlinarith [u0_lt_one]
  have hs1 : (v0 * t - x) + (u0 * t - h) ≤ 0 := by
    have : (v0 * t - x) + (u0 * t - h) = t - x - h := by linear_combination t * u0_add_v0
    linarith
  have hs2 : (v0 * t - max R (s2 * h)) + (u0 * t - h) ≤ 0 := by
    have : (v0 * t - max R (s2 * h)) + (u0 * t - h) = t - max R (s2 * h) - h := by linear_combination t * u0_add_v0
    linarith
  have hs3 : (u0 * t - x) + (v0 * t - 2 * h) ≤ 0 := by
    have : (u0 * t - x) + (v0 * t - 2 * h) = t - x - 2 * h := by linear_combination t * u0_add_v0
    linarith
  have hs4 : (u0 * t - max R (s2 * h)) + (v0 * t - 2 * h) ≤ 0 := by
    have : (u0 * t - max R (s2 * h)) + (v0 * t - 2 * h) = t - max R (s2 * h) - 2 * h := by linear_combination t * u0_add_v0
    linarith
  unfold tri
  rw [max_eq_left hv1, max_eq_left hv2, max_eq_left hu1, max_eq_left hu2,
      max_eq_left hs1, max_eq_left hs2, max_eq_left hs3, max_eq_left hs4]

/-- Marks with BOTH `x ≥ R` and `h ≥ R` contribute identically zero to both triangles on `[0, R]`. -/
lemma two_tri_zero_of_ge {x h t R : ℝ} (ht : 0 ≤ t) (htR : t ≤ R) (hx : R ≤ x) (hh : R ≤ h) :
    tri (v0 * t - x) (u0 * t - h) + tri (u0 * t - x) (v0 * t - 2 * h) = 0 := by
  have h1 : v0 * t - x ≤ 0 := by nlinarith [v0_lt_one]
  have h2 : u0 * t - h ≤ 0 := by nlinarith [u0_lt_one]
  have h3 : u0 * t - x ≤ 0 := by nlinarith [u0_lt_one]
  have h4 : v0 * t - 2 * h ≤ 0 := by nlinarith [v0_lt_one]
  unfold tri
  rw [max_eq_left h1, max_eq_left h2, max_eq_left (by linarith),
      max_eq_left h3, max_eq_left h4, max_eq_left (by linarith)]; ring

/-- `Hsum U` is continuous on `[0, R]` for any `R ≥ 0`. -/
lemma Hsum_continuousOn (U : ℕ → Prop) [DecidablePred U] (R : ℝ) (_hR : 0 ≤ R) :
    ContinuousOn (Hsum U) (Set.Icc 0 R) := by
  have hcont : ContinuousOn (fun t : ℝ => ∑ x ∈ (range (⌊R⌋₊ + 1)).filter U, max 0 (t - (x : ℝ))) (Set.Icc 0 R) := by
    apply Continuous.continuousOn
    apply continuous_finsetSum; intro x _
    exact continuous_const.max (continuous_id.sub continuous_const)
  refine hcont.congr ?_
  intro t ht
  exact Hsum_eq_sum_range_max U ht.1 (Nat.lt_succ_of_le (Nat.floor_mono ht.2))

/-- Upper bound on `Hsum U s - s² / (2 √2)` from an early-count upper bound on `[0, N]`. -/
lemma D_upper_of_cnt (U : ℕ → Prop) [DecidablePred U] (N A : ℝ) (_hN : 0 ≤ N) (_hA : 0 ≤ A)
    (hcnt : ∀ s : ℝ, 0 ≤ s → s ≤ N → (((range (⌊s⌋₊ + 1)).filter U).card : ℝ) ≤ s / s2 + A / s2 + 1)
    {s : ℝ} (hs0 : 0 ≤ s) (hsN : s ≤ N) :
    Hsum U s - s ^ 2 / (2 * s2) ≤ (A / s2 + 2) * s := by
  let m : ℕ := ⌊s⌋₊
  have hm_le : (m : ℝ) ≤ s := Nat.floor_le hs0
  have hnat_ub (k : ℕ) (hk : (k : ℝ) ≤ N) :
      Hsum U (k : ℝ) ≤ (k : ℝ) ^ 2 / (2 * s2) + (A / s2 + 1) * (k : ℝ) := by
    induction k with
    | zero =>
      rw [Nat.cast_zero]
      have h0 : Hsum U 0 = 0 := by
        simpa using Hsum_nat U 0
      rw [h0]; norm_num
    | succ k ih =>
      have hk1 : (k : ℝ) ≤ N := by push_cast at hk; linarith
      have hih := ih hk1
      rw [Hsum_nat_succ]
      have hc := hcnt (k : ℝ) (Nat.cast_nonneg k) hk1
      rw [Nat.floor_natCast] at hc
      have hstep : (k : ℝ) ^ 2 / (2 * s2) + (k : ℝ) / s2 ≤ ((k + 1 : ℕ) : ℝ) ^ 2 / (2 * s2) := by
        push_cast
        have : ((k : ℝ) + 1) ^ 2 / (2 * s2) - ((k : ℝ) ^ 2 / (2 * s2) + (k : ℝ) / s2) = 1 / (2 * s2) := by
          field_simp [s2_pos.ne']; ring
        have : 0 ≤ 1 / (2 * s2) := by have := s2_pos; positivity
        linarith
      push_cast at hstep ⊢
      linarith
  have hm_ub := hnat_ub m (hm_le.trans hsN)
  have hdiff : Hsum U s = Hsum U (m : ℝ) + (s - (m : ℝ)) * (((range (m + 1)).filter U).card : ℝ) := by
    rw [Hsum_eq_sum_range_max U hs0 (N := m + 1) (by dsimp [m]; omega),
        Hsum_eq_sum_range_max U (Nat.cast_nonneg m) (N := m + 1) (by rw [Nat.floor_natCast]; omega)]
    have h1 : ∑ x ∈ (range (m + 1)).filter U, max 0 (s - (x : ℝ)) =
        ∑ x ∈ (range (m + 1)).filter U, (max 0 ((m : ℝ) - (x : ℝ)) + (s - (m : ℝ))) := by
      apply sum_congr rfl; intro x hx
      have hxm : (x : ℝ) ≤ (m : ℝ) := by
        exact_mod_cast (Nat.lt_succ_iff.mp (mem_range.mp (mem_filter.mp hx).1))
      rw [max_eq_right (by linarith), max_eq_right (by linarith)]; ring
    rw [h1, sum_add_distrib, sum_const, nsmul_eq_mul]; ring
  have hcm : (((range (m + 1)).filter U).card : ℝ) ≤ (m : ℝ) / s2 + A / s2 + 1 := by
    simpa [Nat.floor_natCast] using hcnt (m : ℝ) (Nat.cast_nonneg m) (hm_le.trans hsN)
  have hfm_nn : 0 ≤ s - (m : ℝ) := sub_nonneg.mpr hm_le
  have hfm_lt : s - (m : ℝ) < 1 := by linarith [Nat.lt_floor_add_one s]
  have hmul : (s - (m : ℝ)) * (((range (m + 1)).filter U).card : ℝ) ≤
      (s - (m : ℝ)) * ((m : ℝ) / s2 + A / s2 + 1) :=
    mul_le_mul_of_nonneg_left hcm hfm_nn
  have hquad : (m : ℝ) ^ 2 / (2 * s2) + (s - (m : ℝ)) * ((m : ℝ) / s2) ≤ s ^ 2 / (2 * s2) := by
    have : s ^ 2 / (2 * s2) - ((m : ℝ) ^ 2 / (2 * s2) + (s - (m : ℝ)) * ((m : ℝ) / s2)) =
        (s - (m : ℝ)) ^ 2 / (2 * s2) := by field_simp [s2_pos.ne']; ring
    have : 0 ≤ (s - (m : ℝ)) ^ 2 / (2 * s2) := by have := s2_pos; positivity
    linarith
  have hlin : (A / s2 + 1) * (m : ℝ) + (s - (m : ℝ)) * (A / s2 + 1) = (A / s2 + 1) * s := by ring
  nlinarith [hdiff, hm_ub, hmul, hquad, hlin, hs0]

/-- Exact change-of-variables telescoping bound for `∫_{H₁}^N (D(t) - D(u0 t) - D(v0 t)) / t² dt`. -/
lemma D_integral_tel (U : ℕ → Prop) [DecidablePred U] (H₁ N : ℝ) (hH₁ : 1 ≤ H₁) (hHN : H₁ ≤ N)
    (A : ℝ) (hA : 0 ≤ A)
    (hcnt : ∀ s : ℝ, 0 ≤ s → s ≤ N → (((range (⌊s⌋₊ + 1)).filter U).card : ℝ) ≤ s / s2 + A / s2 + 1) :
    let D (t : ℝ) := Hsum U t - t ^ 2 / (2 * s2)
    ∫ t in H₁..N, (D t - D (u0 * t) - D (v0 * t)) / t ^ 2 ≤
      (muLog / s2) * A + 2 * muLog + (2 * H₁ + 4) := by
  intro D
  have hN_nn : 0 ≤ N := by linarith
  have hD_cont : ContinuousOn D (Set.Icc 0 N) :=
    (Hsum_continuousOn U N hN_nn).sub ((continuous_pow 2).div_const _).continuousOn
  have hg_cont : ContinuousOn (fun s : ℝ => D s / s ^ 2) (Set.Icc (u0 * H₁) N) := by
    refine ContinuousOn.div (hD_cont.mono (fun s hs => ⟨by nlinarith [u0_pos, hs.1], hs.2⟩))
      (continuous_pow 2).continuousOn ?_
    intro s hs; have : 0 < s := lt_of_lt_of_le (by nlinarith [u0_pos]) hs.1; positivity
  have hint_g {a b : ℝ} (ha : u0 * H₁ ≤ a) (hb : b ≤ N) (hab : a ≤ b) :
      IntervalIntegrable (fun s : ℝ => D s / s ^ 2) volume a b :=
    (hg_cont.mono (by rw [Set.uIcc_of_le hab]; exact fun s hs => ⟨ha.trans hs.1, hs.2.trans hb⟩)).intervalIntegrable
  have hscale (c : ℝ) (hc : 0 < c) :
      ∫ t in H₁..N, D (c * t) / t ^ 2 = c * ∫ s in (c * H₁)..(c * N), D s / s ^ 2 := by
    have heq : (fun t : ℝ => D (c * t) / t ^ 2) = (fun t : ℝ => c ^ 2 * (D (c * t) / (c * t) ^ 2)) := by
      funext t; field_simp [hc.ne']
    rw [heq, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_comp_mul_left (fun s : ℝ => D s / s ^ 2) hc.ne', smul_eq_mul]
    field_simp [hc.ne']
  have hiu := hscale u0 u0_pos
  have hiv := hscale v0 v0_pos
  have hint0 : IntervalIntegrable (fun t : ℝ => D t / t ^ 2) volume H₁ N :=
    hint_g (by nlinarith [u0_lt_one]) le_rfl hHN
  have hintu : IntervalIntegrable (fun t : ℝ => D (u0 * t) / t ^ 2) volume H₁ N := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le hHN]
    refine ContinuousOn.div (hD_cont.comp (continuous_const.mul continuous_id).continuousOn
      (fun t ht => ⟨by nlinarith [u0_pos, ht.1, hH₁], by nlinarith [u0_lt_one, ht.1, ht.2, hH₁]⟩))
      (continuous_pow 2).continuousOn (fun t ht => by
        have ht0 : (0 : ℝ) < t := by linarith [ht.1, hH₁]
        exact pow_ne_zero 2 ht0.ne')
  have hintv : IntervalIntegrable (fun t : ℝ => D (v0 * t) / t ^ 2) volume H₁ N := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le hHN]
    refine ContinuousOn.div (hD_cont.comp (continuous_const.mul continuous_id).continuousOn
      (fun t ht => ⟨by nlinarith [v0_pos, ht.1, hH₁], by nlinarith [v0_lt_one, ht.1, ht.2, hH₁]⟩))
      (continuous_pow 2).continuousOn (fun t ht => by
        have ht0 : (0 : ℝ) < t := by linarith [ht.1, hH₁]
        exact pow_ne_zero 2 ht0.ne')
  have hrew : (fun t : ℝ => (D t - D (u0 * t) - D (v0 * t)) / t ^ 2) =
      (fun t : ℝ => D t / t ^ 2 - D (u0 * t) / t ^ 2 - D (v0 * t) / t ^ 2) := by
    funext t; ring
  rw [hrew, integral_sub (hint0.sub hintu) hintv, integral_sub hint0 hintu, hiu, hiv]
  -- Split `∫_{c H₁}^{c N} = ∫_{c H₁}^{H₁} + ∫_{H₁}^{N} - ∫_{c N}^{N}` via `integral_add_adjacent_intervals`!
  have hsplit_c (c : ℝ) (hc_ge : u0 ≤ c) (hc_le : c ≤ 1) :
      ∫ s in (c * H₁)..(c * N), D s / s ^ 2 =
        (∫ s in (c * H₁)..H₁, D s / s ^ 2) + (∫ s in H₁..N, D s / s ^ 2) -
          (∫ s in (c * N)..N, D s / s ^ 2) := by
    have h1 := integral_add_adjacent_intervals (a := c * H₁) (b := H₁) (c := N)
      (hint_g (by nlinarith) (by linarith) (by nlinarith))
      (hint_g (by nlinarith [u0_lt_one]) le_rfl hHN)
    have h2 := integral_add_adjacent_intervals (a := c * H₁) (b := c * N) (c := N)
      (hint_g (by nlinarith) (by nlinarith [hc_le]) (by nlinarith [u0_pos, hc_ge]))
      (hint_g (by nlinarith [u0_pos, hc_ge, hHN]) le_rfl (by nlinarith [hc_le]))
    linarith
  rw [hsplit_c u0 le_rfl u0_lt_one.le,
      hsplit_c v0 (by unfold u0 v0; linarith [s2_lt]) v0_lt_one.le]
  have hcancel : (∫ s in H₁..N, D s / s ^ 2) -
      u0 * ((∫ s in (u0 * H₁)..H₁, D s / s ^ 2) + (∫ s in H₁..N, D s / s ^ 2) - (∫ s in (u0 * N)..N, D s / s ^ 2)) -
      v0 * ((∫ s in (v0 * H₁)..H₁, D s / s ^ 2) + (∫ s in H₁..N, D s / s ^ 2) - (∫ s in (v0 * N)..N, D s / s ^ 2)) =
      u0 * (∫ s in (u0 * N)..N, D s / s ^ 2) + v0 * (∫ s in (v0 * N)..N, D s / s ^ 2) -
      u0 * (∫ s in (u0 * H₁)..H₁, D s / s ^ 2) - v0 * (∫ s in (v0 * H₁)..H₁, D s / s ^ 2) := by
    linear_combination - (∫ s in H₁..N, D s / s ^ 2) * u0_add_v0
  rw [hcancel]
  -- Bound the two upper integrals `[c N, N]` using `D s ≤ (A / s2 + 2) * s`!
  have hup_c (c : ℝ) (hc : 0 < c) (hc_ge : u0 ≤ c) (hc_le : c ≤ 1) :
      c * (∫ s in (c * N)..N, D s / s ^ 2) ≤ (A / s2 + 2) * (- c * Real.log c) := by
    have hle : ∫ s in (c * N)..N, D s / s ^ 2 ≤ ∫ s in (c * N)..N, (A / s2 + 2) * s⁻¹ := by
      refine integral_mono_on (by nlinarith)
        (hint_g (by nlinarith [hc_ge, hHN]) le_rfl (by nlinarith))
        (by
          apply ContinuousOn.intervalIntegrable
          rw [Set.uIcc_of_le (by nlinarith)]
          exact continuousOn_const.mul (continuousOn_inv₀.mono (fun s hs => (lt_of_lt_of_le (by nlinarith) hs.1).ne')))
        (fun s hs => ?_)
      have hs_pos : 0 < s := lt_of_lt_of_le (by nlinarith) hs.1
      have hDu := D_upper_of_cnt U N A hN_nn hA hcnt hs_pos.le hs.2
      have h1 : D s / s ^ 2 ≤ ((A / s2 + 2) * s) / s ^ 2 :=
        div_le_div_of_nonneg_right hDu (sq_nonneg s)
      have h2 : ((A / s2 + 2) * s) / s ^ 2 = (A / s2 + 2) * s⁻¹ := by field_simp [hs_pos.ne']
      linarith
    rw [intervalIntegral.integral_const_mul,
        integral_inv_of_pos (by nlinarith : 0 < c * N) (by linarith : 0 < N)] at hle
    have hlog : Real.log (N / (c * N)) = - Real.log c := by
      have hNpos : 0 < N := by linarith
      have : N / (c * N) = c⁻¹ := by field_simp [hc.ne', hNpos.ne']
      rw [this, Real.log_inv]
    rw [hlog] at hle
    have := mul_le_mul_of_nonneg_left hle hc.le
    linarith
  -- Bound the two lower integrals `[c H₁, H₁]` using `- s² / (2 s2) ≤ D s` (since `Hsum U s ≥ 0`!)!
  have hlo_c (c : ℝ) (hc : 0 < c) (hc_ge : u0 ≤ c) (hc_le : c ≤ 1) :
      - (c * ∫ s in (c * H₁)..H₁, D s / s ^ 2) ≤ H₁ := by
    have hge : ∫ s in (c * H₁)..H₁, (- (1 / (2 * s2)) : ℝ) ≤ ∫ s in (c * H₁)..H₁, D s / s ^ 2 := by
      refine integral_mono_on (by nlinarith)
        intervalIntegrable_const
        (hint_g (by nlinarith) (by linarith) (by nlinarith))
        (fun s hs => ?_)
      have hs_pos : 0 < s := lt_of_lt_of_le (by nlinarith) hs.1
      have hH_nn : 0 ≤ Hsum U s := Hsum_nonneg U hs_pos.le
      have hD_ge : - (s ^ 2 / (2 * s2)) ≤ D s := by dsimp [D]; linarith
      have h1 : (- (s ^ 2 / (2 * s2))) / s ^ 2 ≤ D s / s ^ 2 :=
        div_le_div_of_nonneg_right hD_ge (sq_nonneg s)
      have h2 : (- (s ^ 2 / (2 * s2))) / s ^ 2 = - (1 / (2 * s2)) := by field_simp [hs_pos.ne']
      linarith
    rw [intervalIntegral.integral_const, smul_eq_mul] at hge
    have hmul := mul_le_mul_of_nonneg_left hge hc.le
    have h1 : c * ((H₁ - c * H₁) * (1 / (2 * s2))) ≤ H₁ := by
      have h12 : 1 / (2 * s2) ≤ 1 := by
        rw [div_le_one (by linarith [s2_pos])]; linarith [s2_gt]
      have hsub : 0 ≤ H₁ - c * H₁ := by nlinarith
      have hstep1 : (H₁ - c * H₁) * (1 / (2 * s2)) ≤ H₁ - c * H₁ := by nlinarith
      nlinarith
    linarith
  have hu_up := hup_c u0 u0_pos le_rfl u0_lt_one.le
  have hv_up := hup_c v0 v0_pos (by unfold u0 v0; linarith [s2_lt]) v0_lt_one.le
  have hu_lo := hlo_c u0 u0_pos le_rfl u0_lt_one.le
  have hv_lo := hlo_c v0 v0_pos (by unfold u0 v0; linarith [s2_lt]) v0_lt_one.le
  have hmu_eq : (A / s2 + 2) * (- u0 * Real.log u0) + (A / s2 + 2) * (- v0 * Real.log v0) =
      (muLog / s2) * A + 2 * muLog := by unfold muLog; ring
  linarith

end Sec_LogCostElem

section Sec_LogCostMain

/-- Real-valued exact-tail identity at ANY omitted column `c` for ALL real `t ≥ H₁`:
`Hsum U t - Hsum M t - Hsum Y t = q₀ * t + z₀`. -/
lemma single_omission_real_line {v : ℕ} (r : ℕ → ℕ)
    (hr : ∀ i, i ≤ 2 * r i ∧ a (r i * r i + i) = v)
    (c : ℤ) (mc : ¬ ∃ n : ℕ, |c| ≤ n ∧ V n c = v) :
    let J := (-c).toNat
    let C := c.toNat
    let U (i : ℕ) := i + J < r i + C
    let M (x : ℕ) := ∃ i, U i ∧ r i + C = x + J
    let Y (x : ℕ) := ∃ i, U i ∧ 2 * (r i + C) = x + 2 * J + i
    ∃ (H₁ : ℕ) (q₀ z₀ : ℤ), 1 ≤ q₀ ∧ ∀ t : ℝ, (H₁ : ℝ) ≤ t →
      Hsum U t - Hsum M t - Hsum Y t = (q₀ : ℝ) * t + (z₀ : ℝ) := by
  intro J C U M Y
  have miss (i : ℕ) : r i + C ≠ i + J := fun e =>
    mc (occurs_at_Y r hr c i (by dsimp [J, C] at e; omega))
  obtain ⟨H₁, q₀, z₀, hq₀, hex1, hline, _⟩ := single_omission_props r hr J C miss
  refine ⟨H₁, q₀, z₀, hq₀, fun t ht => ?_⟩
  have hnat (n : ℕ) (hn : H₁ ≤ n) :
      Hsum U (n : ℝ) - Hsum M (n : ℝ) - Hsum Y (n : ℝ) = (q₀ : ℝ) * (n : ℝ) + (z₀ : ℝ) := by
    have hl := hline n hn
    have hU : Hsum U (n : ℝ) = ((∑ i ∈ (range n).filter U, ((n - i : ℕ) : ℤ) : ℤ) : ℝ) := by
      rw [Hsum_nat]; push_cast; rfl
    have hM : Hsum M (n : ℝ) = ((∑ i ∈ range n, (if M i then ((n - i : ℕ) : ℤ) else 0) : ℤ) : ℝ) := by
      rw [Hsum_nat]; push_cast; rw [sum_filter]
    have hY : Hsum Y (n : ℝ) = ((∑ i ∈ range n, (if Y i then ((n - i : ℕ) : ℤ) else 0) : ℤ) : ℝ) := by
      rw [Hsum_nat]; push_cast; rw [sum_filter]
    have hl' : (∑ i ∈ (range n).filter U, ((n - i : ℕ) : ℤ)) -
        (∑ i ∈ range n, if M i then ((n - i : ℕ) : ℤ) else 0) -
        (∑ i ∈ range n, if Y i then ((n - i : ℕ) : ℤ) else 0) = q₀ * n + z₀ := by
      have hl_cast : 2 * (∑ i ∈ (range n).filter U, ((n - i : ℕ) : ℤ)) -
          2 * (∑ i ∈ range n, if M i then ((n - i : ℕ) : ℤ) else 0) -
          2 * (∑ i ∈ range n, if Y i then ((n - i : ℕ) : ℤ) else 0) = 2 * q₀ * n + 2 * z₀ := by
        simpa only [U, M, Y, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sum, apply_ite Nat.cast, Nat.cast_zero] using hl
      linarith [hl_cast]
    have hlR : ((∑ i ∈ (range n).filter U, ((n - i : ℕ) : ℤ) : ℤ) : ℝ) -
        ((∑ i ∈ range n, (if M i then ((n - i : ℕ) : ℤ) else 0) : ℤ) : ℝ) -
        ((∑ i ∈ range n, (if Y i then ((n - i : ℕ) : ℤ) else 0) : ℤ) : ℝ) =
        (q₀ : ℝ) * (n : ℝ) + (z₀ : ℝ) := by exact_mod_cast hl'
    linarith
  let m : ℕ := ⌊t⌋₊
  have hm_ge : H₁ ≤ m := Nat.le_floor ht
  have hm_le : (m : ℝ) ≤ t := Nat.floor_le (by linarith [Nat.cast_nonneg (α := ℝ) H₁])
  have hlin_P (P : ℕ → Prop) [DecidablePred P] :
      Hsum P t = Hsum P (m : ℝ) + (t - (m : ℝ)) * (((range (m + 1)).filter P).card : ℝ) := by
    rw [Hsum_eq_sum_range_max P (by linarith [Nat.cast_nonneg (α := ℝ) H₁]) (N := m + 1) (by dsimp [m]; omega),
        Hsum_eq_sum_range_max P (Nat.cast_nonneg m) (N := m + 1) (by rw [Nat.floor_natCast]; omega)]
    have h1 : ∑ x ∈ (range (m + 1)).filter P, max 0 (t - (x : ℝ)) =
        ∑ x ∈ (range (m + 1)).filter P, (max 0 ((m : ℝ) - (x : ℝ)) + (t - (m : ℝ))) := by
      apply sum_congr rfl; intro x hx
      have hxm : (x : ℝ) ≤ (m : ℝ) := by
        exact_mod_cast (Nat.lt_succ_iff.mp (mem_range.mp (mem_filter.mp hx).1))
      rw [max_eq_right (by linarith), max_eq_right (by linarith)]; ring
    rw [h1, sum_add_distrib, sum_const, nsmul_eq_mul]; ring
  have hslope : (((range (m + 1)).filter U).card : ℝ) - (((range (m + 1)).filter M).card : ℝ) -
      (((range (m + 1)).filter Y).card : ℝ) = (q₀ : ℝ) := by
    have h0 := hnat m hm_ge
    have h1 := hnat (m + 1) (by omega)
    rw [Hsum_nat_succ, Hsum_nat_succ, Hsum_nat_succ] at h1
    push_cast at h1; linarith
  have h0 := hnat m hm_ge
  rw [hlin_P U, hlin_P M, hlin_P Y]
  nlinarith [h0, hslope]

/-- **UNCONDITIONAL LOGARITHMIC `Φ`-COST BOUND** at ANY least omitted column `c` for ANY value `v : ℕ`
(zero finite search, zero two-omission assumption, exact `O(1)` error!). -/
theorem least_omission_log_cost {v : ℕ} (r : ℕ → ℕ)
    (hr : ∀ i, i ≤ 2 * r i ∧ a (r i * r i + i) = v)
    (c : ℤ) (mc : ¬ ∃ n : ℕ, |c| ≤ n ∧ V n c = v)
    (hleft : ∀ t : ℤ, t < c → ∃ n : ℕ, |t| ≤ n ∧ V n t = v) :
    let J := (-c).toNat
    let C := c.toNat
    let U (i : ℕ) := i + J < r i + C
    let h (i : ℕ) := r i + C - (i + J)
    ∃ (invH : ℕ → ℕ) (K : ℝ) (H₀ : ℕ),
      (∀ k, 1 ≤ k → U (invH k) ∧ h (invH k) = k) ∧
      ∀ (N : ℕ) (A : ℝ), H₀ ≤ N → 0 ≤ A →
        (∀ s : ℝ, 0 ≤ s → s ≤ (N : ℝ) → (((range (⌊s⌋₊ + 1)).filter U).card : ℝ) ≤ s / s2 + A / s2 + 1) →
        (1 / 2 : ℝ) * Real.log (N : ℝ) ≤
          (muLog / s2) * A +
          (∑ i ∈ (range N).filter U ∪ (Icc 1 N).image invH,
            if 1 ≤ i then
              Phi (min (i : ℝ) (max (N : ℝ) (s2 * (h i : ℝ))) / (s2 * (h i : ℝ)))
            else 0) + K := by
  intro J C U h
  have hsurj (k : ℕ) : ∃ i, 1 ≤ k → U i ∧ h i = k := by
    by_cases hk : 1 ≤ k
    · obtain ⟨n, hle, hV⟩ := hleft (c - (k : ℤ)) (by omega)
      have habs := abs_le.mp hle
      let i : ℕ := (n + (c - (k : ℤ))).toNat
      have hi_int : (i : ℤ) = (n : ℤ) + (c - (k : ℤ)) := by dsimp [i]; omega
      have hi_le : i ≤ 2 * n := by omega
      have hr_eq : r i = n := by
        have ha_eq : a (n * n + i) = v := by
          have hV' := hV; unfold V at hV'
          have heq : ((n : ℤ) ^ 2 + (n : ℤ) + (c - (k : ℤ))).toNat = n * n + i := by
            rw [sq]; omega
          rw [heq] at hV'; exact hV'
        exact actual_left_injective (hr i).1 hi_le ((hr i).2.trans ha_eq.symm)
      refine ⟨i, fun _ => ⟨?_, ?_⟩⟩
      · dsimp [U, J, C]; omega
      · dsimp [h, J, C]; omega
    · exact ⟨0, fun h1 => False.elim (hk h1)⟩
  choose invH hinvH using hsurj
  have hh_pos (i : ℕ) (hUi : U i) : 1 ≤ h i := by dsimp [U, h] at hUi ⊢; omega
  have hh_inj (i₁ i₂ : ℕ) (h1 : U i₁) (h2 : U i₂) (heq : h i₁ = h i₂) : i₁ = i₂ :=
    projection_inj_Y r hr i₁ i₂ (Or.inl (by dsimp [U, h] at h1 h2 heq; omega))
  let M (x : ℕ) : Prop := ∃ i, U i ∧ r i + C = x + J
  let Y (x : ℕ) : Prop := ∃ i, U i ∧ 2 * (r i + C) = x + 2 * J + i
  have hM_inj (i₁ i₂ : ℕ) (h1 : U i₁) (h2 : U i₂) (heq : i₁ + h i₁ = i₂ + h i₂) : i₁ = i₂ :=
    row_inj_Y r hr (by dsimp [U, h] at h1 h2 heq; omega)
  have hM_iff (x : ℕ) : M x ↔ ∃ i, U i ∧ i + h i = x := by
    constructor <;> (rintro ⟨i, hUi, he⟩; exact ⟨i, hUi, by dsimp [U, h] at hUi he ⊢; omega⟩)
  have hY_inj (i₁ i₂ : ℕ) (h1 : U i₁) (h2 : U i₂) (heq : i₁ + 2 * h i₁ = i₂ + 2 * h i₂) : i₁ = i₂ :=
    projection_inj_Y r hr i₁ i₂ (Or.inr (by dsimp [U, h] at h1 h2 heq; omega))
  have hY_iff (x : ℕ) : Y x ↔ ∃ i, U i ∧ i + 2 * h i = x := by
    constructor <;> (rintro ⟨i, hUi, he⟩; exact ⟨i, hUi, by dsimp [U, h] at hUi he ⊢; omega⟩)
  obtain ⟨H₁, q₀, z₀, hq₀, hline⟩ := single_omission_real_line r hr c mc
  let H₀ : ℕ := max H₁ 2
  have hH₀_ge1 : (1 : ℝ) ≤ (H₀ : ℝ) := by exact_mod_cast (show 1 ≤ H₀ by dsimp [H₀]; omega)
  let K0 : ℝ := (1 / 2 : ℝ) * Real.log (H₀ : ℝ) + |((z₀ : ℝ))| + (2 * muLog + 2 * (H₀ : ℝ) + 4) +
    (if U 0 then 3 * (h 0 : ℝ) else 0) + 1
  refine ⟨invH, K0, H₀, hinvH, fun N A hN hA hcnt => ?_⟩
  have hHN : (H₀ : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hH₀_pos : (0 : ℝ) < (H₀ : ℝ) := by linarith
  have hN_pos : (0 : ℝ) < (N : ℝ) := by linarith
  let N_big : ℕ := max (N + 1) ((Icc 1 (N + 1)).sup invH + 1)
  let D (t : ℝ) : ℝ := Hsum U t - t ^ 2 / (2 * s2)
  -- Pointwise master inequality on `[H₀, N]`:
  have hpt (t : ℝ) (ht : t ∈ Set.Icc (H₀ : ℝ) (N : ℝ)) :
      ((1 / 2 : ℝ) * t + (z₀ : ℝ)) / t ^ 2 ≤
        (D t - D (u0 * t) - D (v0 * t)) / t ^ 2 +
        (∑ i ∈ (range N_big).filter U,
          (tri (v0 * t - (i : ℝ)) (u0 * t - (h i : ℝ)) +
           tri (u0 * t - (i : ℝ)) (v0 * t - 2 * (h i : ℝ)))) / t ^ 2 := by
    have ht0 : 0 ≤ t := by linarith [ht.1]
    have ht_H1 : (H₁ : ℝ) ≤ t := le_trans (by exact_mod_cast le_max_left H₁ 2) ht.1
    have hfl_le : ⌊t⌋₊ ≤ N := by
      have : ⌊t⌋₊ ≤ ⌊(N : ℝ)⌋₊ := Nat.floor_mono ht.2
      rwa [Nat.floor_natCast] at this
    have hNbig : max (⌊t⌋₊ + 1) ((Icc 1 (⌊t⌋₊ + 1)).sup invH + 1) ≤ N_big := by
      apply max_le
      · exact le_trans (by omega) (le_max_left _ _)
      · have hsup : (Icc 1 (⌊t⌋₊ + 1)).sup invH ≤ (Icc 1 (N + 1)).sup invH :=
          Finset.sup_mono (Icc_subset_Icc_right (by omega))
        exact le_trans (by omega) (le_max_right _ _)
    have hCA := CA_sum_identity U M h invH hh_pos hh_inj hinvH hM_inj hM_iff ht0 hNbig
    have hCB := CB_sum_identity U Y h invH hh_pos hh_inj hinvH hY_inj hY_iff ht0 hNbig
    have hL : Hsum U t - Hsum M t - Hsum Y t = (q₀ : ℝ) * t + (z₀ : ℝ) := hline t ht_H1
    have hFJ1 := (FJ_approx (mul_nonneg u0_pos.le ht0)).1
    have hFJ2 := (FJ_approx (div_nonneg (mul_nonneg v0_pos.le ht0) (by norm_num : (0 : ℝ) ≤ 2))).1
    have hsum_tri : (∑ i ∈ (range N_big).filter U,
          (tri (v0 * t - (i : ℝ)) (u0 * t - (h i : ℝ)) +
           tri (u0 * t - (i : ℝ)) (v0 * t - 2 * (h i : ℝ)))) =
        (Hsum U (v0 * t) + FJ (u0 * t) - Hsum M t) +
        (Hsum U (u0 * t) + 2 * FJ (v0 * t / 2) - Hsum Y t) := by
      rw [sum_add_distrib, hCA, hCB]
    have hq1 : (1 : ℝ) ≤ (q₀ : ℝ) := by exact_mod_cast hq₀
    have hcore : (1 / 2 : ℝ) * t + (z₀ : ℝ) ≤
        (D t - D (u0 * t) - D (v0 * t)) +
        ∑ i ∈ (range N_big).filter U,
          (tri (v0 * t - (i : ℝ)) (u0 * t - (h i : ℝ)) +
           tri (u0 * t - (i : ℝ)) (v0 * t - 2 * (h i : ℝ))) := by
      rw [hsum_tri]; dsimp [D]
      have hquad : (u0 * t) ^ 2 / (2 * s2) + (v0 * t) ^ 2 / (2 * s2) - t ^ 2 / (2 * s2) +
          (u0 * t) ^ 2 / 2 + 2 * ((v0 * t / 2) ^ 2 / 2) = 0 := by
        have hfac : (u0 * t) ^ 2 / (2 * s2) + (v0 * t) ^ 2 / (2 * s2) - t ^ 2 / (2 * s2) +
            (u0 * t) ^ 2 / 2 + 2 * ((v0 * t / 2) ^ 2 / 2) =
            t ^ 2 * ((v0 ^ 2 + u0 ^ 2 - 1) / (2 * s2) + u0 ^ 2 / 2 + v0 ^ 2 / 4) := by ring
        rw [hfac, quad_cancel_1, mul_zero]
      have hlin : (u0 * t) / 2 + 2 * (v0 * t / 2 / 2) = (1 / 2 : ℝ) * t := by linear_combination (t / 2) * u0_add_v0
      nlinarith [hL, hFJ1, hFJ2, hquad, hlin, hq1, ht0]
    have hdiv := div_le_div_of_nonneg_right hcore (sq_nonneg t)
    have hsplit_rhs : ((D t - D (u0 * t) - D (v0 * t)) +
        ∑ i ∈ (range N_big).filter U,
          (tri (v0 * t - (i : ℝ)) (u0 * t - (h i : ℝ)) +
           tri (u0 * t - (i : ℝ)) (v0 * t - 2 * (h i : ℝ)))) / t ^ 2 =
        (D t - D (u0 * t) - D (v0 * t)) / t ^ 2 +
        (∑ i ∈ (range N_big).filter U,
          (tri (v0 * t - (i : ℝ)) (u0 * t - (h i : ℝ)) +
           tri (u0 * t - (i : ℝ)) (v0 * t - 2 * (h i : ℝ)))) / t ^ 2 := add_div _ _ _
    linarith
  -- Integrate `hpt` over `[H₀, N]`:
  have hint_lhs : IntervalIntegrable (fun t : ℝ => ((1 / 2 : ℝ) * t + (z₀ : ℝ)) / t ^ 2) volume (H₀ : ℝ) (N : ℝ) := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le hHN]
    refine ContinuousOn.div (by fun_prop) (continuous_pow 2).continuousOn ?_
    intro t ht; have : 0 < t := lt_of_lt_of_le hH₀_pos ht.1; positivity
  have hint_D : IntervalIntegrable (fun t : ℝ => (D t - D (u0 * t) - D (v0 * t)) / t ^ 2) volume (H₀ : ℝ) (N : ℝ) := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le hHN]
    have hDc : ContinuousOn D (Set.Icc 0 (N : ℝ)) :=
      (Hsum_continuousOn U (N : ℝ) hN_pos.le).sub ((continuous_pow 2).div_const _).continuousOn
    refine ContinuousOn.div ?_ (continuous_pow 2).continuousOn ?_
    · refine ((hDc.mono (fun t ht => ⟨by linarith [ht.1, hH₀_pos], ht.2⟩)).sub
        (hDc.comp (continuous_const.mul continuous_id).continuousOn
          (fun t ht => by
            have ht0 : 0 ≤ t := by linarith [ht.1, hH₀_pos]
            exact ⟨mul_nonneg u0_pos.le ht0, (mul_le_of_le_one_left ht0 u0_lt_one.le).trans ht.2⟩))).sub
        (hDc.comp (continuous_const.mul continuous_id).continuousOn
          (fun t ht => by
            have ht0 : 0 ≤ t := by linarith [ht.1, hH₀_pos]
            exact ⟨mul_nonneg v0_pos.le ht0, (mul_le_of_le_one_left ht0 v0_lt_one.le).trans ht.2⟩))
    · intro t ht; have : 0 < t := lt_of_lt_of_le hH₀_pos ht.1; positivity
  have hint_tr (i : ℕ) : IntervalIntegrable
      (fun t : ℝ => (tri (v0 * t - (i : ℝ)) (u0 * t - (h i : ℝ)) +
        tri (u0 * t - (i : ℝ)) (v0 * t - 2 * (h i : ℝ))) / t ^ 2) volume (H₀ : ℝ) (N : ℝ) := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le hHN]
    refine ContinuousOn.div (by unfold tri; fun_prop) (continuous_pow 2).continuousOn ?_
    intro t ht; have : 0 < t := lt_of_lt_of_le hH₀_pos ht.1; positivity
  have hint_sum : IntervalIntegrable (fun t : ℝ =>
      (∑ i ∈ (range N_big).filter U,
        (tri (v0 * t - (i : ℝ)) (u0 * t - (h i : ℝ)) +
         tri (u0 * t - (i : ℝ)) (v0 * t - 2 * (h i : ℝ)))) / t ^ 2) volume (H₀ : ℝ) (N : ℝ) := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le hHN]
    refine ContinuousOn.div (continuousOn_finsetSum _ (fun i _ => by unfold tri; fun_prop))
      (continuous_pow 2).continuousOn (fun t ht => by have : 0 < t := lt_of_lt_of_le hH₀_pos ht.1; positivity)
  have hint_le := integral_mono_on hHN hint_lhs (hint_D.add hint_sum) hpt
  rw [integral_add hint_D hint_sum] at hint_le
  -- Compute LHS integral exactly: `(1/2) * log(N / H₀) + z₀ * (1/H₀ - 1/N)`
  have hlhs_eval : (1 / 2 : ℝ) * Real.log (N : ℝ) - (1 / 2 : ℝ) * Real.log (H₀ : ℝ) - |(z₀ : ℝ)| ≤
      ∫ t in (H₀ : ℝ)..(N : ℝ), ((1 / 2 : ℝ) * t + (z₀ : ℝ)) / t ^ 2 := by
    have hrew : (fun t : ℝ => ((1 / 2 : ℝ) * t + (z₀ : ℝ)) / t ^ 2) =
        (fun t : ℝ => (1 / 2 : ℝ) * t⁻¹ + (z₀ : ℝ) * t ^ (-2 : ℤ)) := by
      funext t; by_cases ht0 : t = 0
      · subst ht0; simp
      · rw [zpow_neg, zpow_two]; field_simp [ht0]
    rw [hrew]
    have hi1 : IntervalIntegrable (fun t : ℝ => (1 / 2 : ℝ) * t⁻¹) volume (H₀ : ℝ) (N : ℝ) := by
      apply ContinuousOn.intervalIntegrable; rw [Set.uIcc_of_le hHN]
      exact continuousOn_const.mul (continuousOn_inv₀.mono (fun t ht => (lt_of_lt_of_le hH₀_pos ht.1).ne'))
    have hi2 : IntervalIntegrable (fun t : ℝ => (z₀ : ℝ) * t ^ (-2 : ℤ)) volume (H₀ : ℝ) (N : ℝ) := by
      apply ContinuousOn.intervalIntegrable; rw [Set.uIcc_of_le hHN]
      exact continuousOn_const.mul (continuousOn_zpow₀ (-2) |>.mono (fun t ht => (lt_of_lt_of_le hH₀_pos ht.1).ne'))
    rw [integral_add hi1 hi2, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
        integral_inv_of_pos hH₀_pos hN_pos,
        integral_zpow (Or.inr ⟨by norm_num, fun h0 => by rw [Set.uIcc_of_le hHN] at h0; linarith [h0.1, hH₀_pos]⟩)]
    have hlog : Real.log ((N : ℝ) / (H₀ : ℝ)) = Real.log (N : ℝ) - Real.log (H₀ : ℝ) :=
      Real.log_div hN_pos.ne' hH₀_pos.ne'
    have hinv_bd : (0 : ℝ) ≤ (H₀ : ℝ)⁻¹ - (N : ℝ)⁻¹ ∧ (H₀ : ℝ)⁻¹ - (N : ℝ)⁻¹ ≤ 1 := by
      constructor
      · have := inv_anti₀ hH₀_pos hHN; linarith
      · have h1 : (H₀ : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hH₀_ge1
        have h2 : 0 ≤ (N : ℝ)⁻¹ := inv_nonneg.mpr hN_pos.le
        linarith
    have hz_eval : ((N : ℝ) ^ (-2 + 1 : ℤ) - (H₀ : ℝ) ^ (-2 + 1 : ℤ)) / ((-2 : ℤ) + 1 : ℝ) =
        (H₀ : ℝ)⁻¹ - (N : ℝ)⁻¹ := by
      norm_num [zpow_neg_one]; ring
    rw [hlog, hz_eval]
    have hab := abs_le.mp (le_refl |(z₀ : ℝ)|)
    nlinarith [hinv_bd.1, hinv_bd.2, hab.1, hab.2]
  -- Bound the `D` integral by `D_integral_tel`:
  have hD_bd := D_integral_tel U (H₀ : ℝ) (N : ℝ) hH₀_ge1 hHN A hA hcnt
  -- Bound the triangle sum integral term-by-term!
  have htri_sum_bd : ∫ t in (H₀ : ℝ)..(N : ℝ),
      (∑ i ∈ (range N_big).filter U,
        (tri (v0 * t - (i : ℝ)) (u0 * t - (h i : ℝ)) +
         tri (u0 * t - (i : ℝ)) (v0 * t - 2 * (h i : ℝ)))) / t ^ 2 ≤
      (∑ i ∈ (range N).filter U ∪ (Icc 1 N).image invH,
        if 1 ≤ i then
          Phi (min (i : ℝ) (max (N : ℝ) (s2 * (h i : ℝ))) / (s2 * (h i : ℝ)))
        else 0) + (if U 0 then 3 * (h 0 : ℝ) else 0) := by
    have hrew : (fun t : ℝ => (∑ i ∈ (range N_big).filter U,
        (tri (v0 * t - (i : ℝ)) (u0 * t - (h i : ℝ)) +
         tri (u0 * t - (i : ℝ)) (v0 * t - 2 * (h i : ℝ)))) / t ^ 2) =
        (fun t : ℝ => ∑ i ∈ (range N_big).filter U,
          (tri (v0 * t - (i : ℝ)) (u0 * t - (h i : ℝ)) +
           tri (u0 * t - (i : ℝ)) (v0 * t - 2 * (h i : ℝ))) / t ^ 2) := by
      funext t; rw [sum_div]
    rw [hrew, intervalIntegral.integral_finsetSum (fun i _ => hint_tr i)]
    let Active := (range N).filter U ∪ (Icc 1 N).image invH
    have hAct_sub : Active ⊆ (range N_big).filter U := by
      intro i hi
      rcases mem_union.mp hi with hi1 | hi2
      · exact mem_filter.mpr ⟨mem_range.mpr (lt_of_lt_of_le (mem_range.mp (mem_filter.mp hi1).1)
          (le_trans (by omega) (le_max_left _ _))), (mem_filter.mp hi1).2⟩
      · obtain ⟨k, hk, rfl⟩ := mem_image.mp hi2
        have hk1 := (mem_Icc.mp hk).1; have hk2 := (mem_Icc.mp hk).2
        have hsup : invH k ≤ (Icc 1 (N + 1)).sup invH :=
          le_sup (f := invH) (mem_Icc.mpr ⟨hk1, by omega⟩)
        exact mem_filter.mpr ⟨mem_range.mpr (lt_of_le_of_lt hsup (lt_of_lt_of_le (by omega) (le_max_right _ _))),
          (hinvH k hk1).1⟩
    -- Any `i ∈ (range N_big).filter U \ Active` has `i ≥ N` and `h i > N`, hence zero integral!
    have hsplit : ∑ i ∈ (range N_big).filter U,
        ∫ t in (H₀ : ℝ)..(N : ℝ), (tri (v0 * t - (i : ℝ)) (u0 * t - (h i : ℝ)) +
          tri (u0 * t - (i : ℝ)) (v0 * t - 2 * (h i : ℝ))) / t ^ 2 =
        ∑ i ∈ Active, ∫ t in (H₀ : ℝ)..(N : ℝ), (tri (v0 * t - (i : ℝ)) (u0 * t - (h i : ℝ)) +
          tri (u0 * t - (i : ℝ)) (v0 * t - 2 * (h i : ℝ))) / t ^ 2 := by
      rw [← sum_subset hAct_sub]
      intro i hi hnot
      have hUi : U i := (mem_filter.mp hi).2
      have hiN : N ≤ i := by
        by_contra! hlt
        exact hnot (mem_union_left _ (mem_filter.mpr ⟨mem_range.mpr hlt, hUi⟩))
      have hhN : N < h i := by
        by_contra! hle
        have hh1 : 1 ≤ h i := hh_pos i hUi
        have hinv_eq : invH (h i) = i := hh_inj _ _ (hinvH (h i) hh1).1 hUi (hinvH (h i) hh1).2
        exact hnot (mem_union_right _ (mem_image.mpr ⟨h i, mem_Icc.mpr ⟨hh1, hle⟩, hinv_eq⟩))
      have hzero : Set.EqOn (fun t : ℝ => (tri (v0 * t - (i : ℝ)) (u0 * t - (h i : ℝ)) +
          tri (u0 * t - (i : ℝ)) (v0 * t - 2 * (h i : ℝ))) / t ^ 2)
          (fun _ => (0 : ℝ)) (Set.uIcc (H₀ : ℝ) (N : ℝ)) := by
        intro t ht; rw [Set.uIcc_of_le hHN] at ht
        dsimp only
        rw [two_tri_zero_of_ge (by linarith [ht.1, hH₀_pos]) ht.2 (Nat.cast_le.mpr hiN) (Nat.cast_le.mpr hhN.le), zero_div]
      rw [integral_congr hzero]; simp
    rw [hsplit]
    have hterm (i : ℕ) (hi : i ∈ Active) :
        ∫ t in (H₀ : ℝ)..(N : ℝ), (tri (v0 * t - (i : ℝ)) (u0 * t - (h i : ℝ)) +
          tri (u0 * t - (i : ℝ)) (v0 * t - 2 * (h i : ℝ))) / t ^ 2 ≤
        (if 1 ≤ i then Phi (min (i : ℝ) (max (N : ℝ) (s2 * (h i : ℝ))) / (s2 * (h i : ℝ))) else 0) +
        (if i = 0 then (if U 0 then 3 * (h 0 : ℝ) else 0) else 0) := by
      have hUi : U i := (mem_filter.mp (hAct_sub hi)).2
      have hh_posR : (0 : ℝ) < (h i : ℝ) := by exact_mod_cast (hh_pos i hUi)
      by_cases hi0 : i = 0
      · subst hi0
        simp only [show ¬ (1 ≤ (0 : ℕ)) by omega, ↓reduceIte, zero_add, hUi]
        have htri0 (t : ℝ) (ht : t ∈ Set.Icc (H₀ : ℝ) (N : ℝ)) :
            (tri (v0 * t - ((0 : ℕ) : ℝ)) (u0 * t - (h 0 : ℝ)) +
             tri (u0 * t - ((0 : ℕ) : ℝ)) (v0 * t - 2 * (h 0 : ℝ))) / t ^ 2 ≤
            (3 * (h 0 : ℝ)) * t ^ (-2 : ℤ) := by
          have ht_pos : 0 < t := lt_of_lt_of_le hH₀_pos ht.1
          have htri_le (a b : ℝ) (ha : 0 ≤ a) : tri a b ≤ max 0 (-b) := by
            unfold tri
            rw [max_eq_right ha]
            have h1 : a + b ≤ max 0 (a + b) := le_max_right _ _
            rcases le_total 0 b with hb | hb
            · rw [max_eq_right hb, max_eq_right (by linarith)]
              linarith [le_max_left (0 : ℝ) (-b)]
            · rw [max_eq_left hb]
              linarith [le_max_right (0 : ℝ) (-b)]
          have h1 : tri (v0 * t - ((0 : ℕ) : ℝ)) (u0 * t - (h 0 : ℝ)) ≤ (h 0 : ℝ) := by
            have hv0t : 0 ≤ v0 * t - ((0 : ℕ) : ℝ) := by simp; exact mul_nonneg v0_pos.le ht_pos.le
            have hu0t : 0 ≤ u0 * t := mul_nonneg u0_pos.le ht_pos.le
            calc tri (v0 * t - ((0 : ℕ) : ℝ)) (u0 * t - (h 0 : ℝ))
                ≤ max 0 (-(u0 * t - (h 0 : ℝ))) := htri_le _ _ hv0t
              _ ≤ (h 0 : ℝ) := max_le hh_posR.le (by linarith)
          have h2 : tri (u0 * t - ((0 : ℕ) : ℝ)) (v0 * t - 2 * (h 0 : ℝ)) ≤ 2 * (h 0 : ℝ) := by
            have hu0t : 0 ≤ u0 * t - ((0 : ℕ) : ℝ) := by simp; exact mul_nonneg u0_pos.le ht_pos.le
            have hv0t : 0 ≤ v0 * t := mul_nonneg v0_pos.le ht_pos.le
            calc tri (u0 * t - ((0 : ℕ) : ℝ)) (v0 * t - 2 * (h 0 : ℝ))
                ≤ max 0 (-(v0 * t - 2 * (h 0 : ℝ))) := htri_le _ _ hu0t
              _ ≤ 2 * (h 0 : ℝ) := max_le (by linarith) (by linarith)
          have h3 : (tri (v0 * t - ((0 : ℕ) : ℝ)) (u0 * t - (h 0 : ℝ)) +
              tri (u0 * t - ((0 : ℕ) : ℝ)) (v0 * t - 2 * (h 0 : ℝ))) / t ^ 2 ≤ (3 * (h 0 : ℝ)) / t ^ 2 :=
            div_le_div_of_nonneg_right (by linarith) (sq_nonneg t)
          have h4 : (3 * (h 0 : ℝ)) / t ^ 2 = (3 * (h 0 : ℝ)) * t ^ (-2 : ℤ) := by
            rw [zpow_neg, zpow_two]; field_simp [ht_pos.ne']
          linarith
        have hint_r : IntervalIntegrable (fun t : ℝ => (3 * (h 0 : ℝ)) * t ^ (-2 : ℤ)) volume (H₀ : ℝ) (N : ℝ) := by
          apply ContinuousOn.intervalIntegrable; rw [Set.uIcc_of_le hHN]
          exact continuousOn_const.mul (continuousOn_zpow₀ (-2) |>.mono (fun t ht => (lt_of_lt_of_le hH₀_pos ht.1).ne'))
        have hle := integral_mono_on hHN (hint_tr 0) hint_r htri0
        rw [intervalIntegral.integral_const_mul,
            integral_zpow (Or.inr ⟨by norm_num, fun h0 => by rw [Set.uIcc_of_le hHN] at h0; linarith [h0.1, hH₀_pos]⟩)] at hle
        have heval : ((N : ℝ) ^ (-2 + 1 : ℤ) - (H₀ : ℝ) ^ (-2 + 1 : ℤ)) / ((-2 : ℤ) + 1 : ℝ) ≤ 1 := by
          have : ((N : ℝ) ^ (-2 + 1 : ℤ) - (H₀ : ℝ) ^ (-2 + 1 : ℤ)) / ((-2 : ℤ) + 1 : ℝ) =
              (H₀ : ℝ)⁻¹ - (N : ℝ)⁻¹ := by norm_num [zpow_neg_one]; ring
          rw [this]
          have h1 : (H₀ : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hH₀_ge1
          have h2 : 0 ≤ (N : ℝ)⁻¹ := inv_nonneg.mpr hN_pos.le
          linarith
        nlinarith [hh_posR]
      · have hi1 : 1 ≤ i := by omega
        simp only [hi1, ↓reduceIte, hi0, add_zero]
        by_cases hleN : (i : ℝ) ≤ max (N : ℝ) (s2 * (h i : ℝ))
        · rw [min_eq_left hleN]
          exact two_tri_div_sq_integral_le (by exact_mod_cast hi1) hh_posR hH₀_pos hHN
        · push Not at hleN
          rw [min_eq_right hleN.le]
          have hiN : (N : ℝ) ≤ (i : ℝ) := le_trans (le_max_left _ _) hleN.le
          have hcongr : Set.EqOn (fun t : ℝ => (tri (v0 * t - (i : ℝ)) (u0 * t - (h i : ℝ)) +
              tri (u0 * t - (i : ℝ)) (v0 * t - 2 * (h i : ℝ))) / t ^ 2)
              (fun t : ℝ => (tri (v0 * t - max (N : ℝ) (s2 * (h i : ℝ))) (u0 * t - (h i : ℝ)) +
              tri (u0 * t - max (N : ℝ) (s2 * (h i : ℝ))) (v0 * t - 2 * (h i : ℝ))) / t ^ 2)
              (Set.uIcc (H₀ : ℝ) (N : ℝ)) := by
            intro t ht; rw [Set.uIcc_of_le hHN] at ht
            dsimp only
            rw [two_tri_trunc_eq (by linarith [ht.1, hH₀_pos]) ht.2 hh_posR.le hiN]
          rw [integral_congr hcongr]
          exact two_tri_div_sq_integral_le (lt_of_lt_of_le hN_pos (le_max_left _ _)) hh_posR hH₀_pos hHN
    have hsum := sum_le_sum hterm
    rw [sum_add_distrib] at hsum
    have h0_le : (∑ i ∈ Active, if i = 0 then (if U 0 then 3 * (h 0 : ℝ) else 0) else 0) ≤
        if U 0 then 3 * (h 0 : ℝ) else 0 := by
      rw [sum_ite_eq']
      by_cases h0 : 0 ∈ Active
      · simp [h0]
      · simp only [h0, ↓reduceIte]
        by_cases hU0 : U 0
        · simp only [hU0, ↓reduceIte]; positivity
        · simp [hU0]
    linarith
  dsimp [K0]
  linarith [hlhs_eval, hint_le, hD_bd, htri_sum_bd]

/-- Immediate refutation corollary: if under a least omitted column `c` for value `v`,
early counts satisfy `A ≤ (1 / 2) log N` (which is >2× weaker than `WideOnes` and >4× weaker
than `LRC07`) AND along infinitely many scales `N` the truncated `Φ`-cost sum satisfies
`≤ (1 / 4) log N`, we reach a contradiction. -/
theorem least_omission_refuted_by_log_cost {v : ℕ} (r : ℕ → ℕ)
    (hr : ∀ i, i ≤ 2 * r i ∧ a (r i * r i + i) = v)
    (c : ℤ) (mc : ¬ ∃ n : ℕ, |c| ≤ n ∧ V n c = v)
    (hleft : ∀ t : ℤ, t < c → ∃ n : ℕ, |t| ≤ n ∧ V n t = v)
    (hsmall : ∀ N₁ : ℕ, ∃ N : ℕ, N₁ ≤ N ∧
      let J := (-c).toNat
      let C := c.toNat
      let U (i : ℕ) := i + J < r i + C
      let h (i : ℕ) := r i + C - (i + J)
      (∀ s : ℝ, 0 ≤ s → s ≤ (N : ℝ) →
        (((range (⌊s⌋₊ + 1)).filter U).card : ℝ) ≤ s / s2 + ((1 / 2 : ℝ) * Real.log (N : ℝ)) / s2 + 1) ∧
      (∀ invH : ℕ → ℕ, (∀ k, 1 ≤ k → U (invH k) ∧ h (invH k) = k) →
        (∑ i ∈ (range N).filter U ∪ (Icc 1 N).image invH,
          if 1 ≤ i then Phi (min (i : ℝ) (max (N : ℝ) (s2 * (h i : ℝ))) / (s2 * (h i : ℝ))) else 0) ≤
        (1 / 4 : ℝ) * Real.log (N : ℝ))) :
    False := by
  obtain ⟨invH, K, H₀, hinvH, hlog⟩ := least_omission_log_cost r hr c mc hleft
  let N₁ : ℕ := max H₀ (Nat.ceil (Real.exp (200 * (|K| + 1))) + 2)
  obtain ⟨N, hN, hcnt, hphi⟩ := hsmall N₁
  have hN_ge0 : H₀ ≤ N := le_trans (le_max_left _ _) hN
  have hN_big : Real.exp (200 * (|K| + 1)) < (N : ℝ) := by
    have h1 : Nat.ceil (Real.exp (200 * (|K| + 1))) + 2 ≤ N := le_trans (le_max_right _ _) hN
    have h2 : Real.exp (200 * (|K| + 1)) ≤ (Nat.ceil (Real.exp (200 * (|K| + 1))) : ℝ) := Nat.le_ceil _
    have h3 : (Nat.ceil (Real.exp (200 * (|K| + 1))) : ℝ) + 2 ≤ (N : ℝ) := by exact_mod_cast h1
    linarith
  have hlog_big : 200 * (|K| + 1) < Real.log (N : ℝ) := by
    have hN_pos : (0 : ℝ) < (N : ℝ) := lt_trans (Real.exp_pos _) hN_big
    rw [← Real.log_exp (200 * (|K| + 1))]
    exact Real.log_lt_log (Real.exp_pos _) hN_big
  have hlog_pos : 0 < Real.log (N : ℝ) := by linarith [abs_nonneg K]
  have hA_nn : 0 ≤ (1 / 2 : ℝ) * Real.log (N : ℝ) := by linarith
  have hcost := hlog N ((1 / 2 : ℝ) * Real.log (N : ℝ)) hN_ge0 hA_nn hcnt
  have hphi' := hphi invH hinvH
  have hmu := muLog_div_s2_lt
  have hK_le : K ≤ |K| := le_abs_self K
  nlinarith

end Sec_LogCostMain

end OMA.LogCost
